// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Footprints (`#[kani::footprint(...)]`): the accesses a function makes through its pointer
//! arguments, in order, for the aliasing checks (`-Z aliasing-checks -Z aliasing-footprints`).
//!
//! ```ignore
//! #[kani::footprint(wr(r), rd(p))]
//! unsafe fn bump(r: &mut u8, p: *const u8) -> u8 { *r = 1; *p }
//! ```
//!
//! An item is one of:
//! - `rd(src)` or `wr(src)`, a read or a write through the source `src` of its whole pointee, of
//!   elements `src[lo..hi]` of its pointee (of the element type for arrays and slices), or of
//!   bytes `src.bytes[lo..hi]`, relative to the pointer. A source is an argument, a pointer field
//!   of one (`arg.field`), or a static (`static PATH`), accessed through its allocation's root;
//! - `frees(b)`, the deallocation of the pointee of the `Box` argument `b`;
//! - `if cond { items } else { items }`;
//! - `returns([ret.path =] kept)` and `stores((*arg).field = kept)`, a pointer the function
//!   returns (at the path, through fields and enum variants: `ret.0`, `ret.Some.0`; the result's
//!   only pointer if omitted) or stores at a place, which must be a `modifies` target. A
//!   variant's enum comes from the result type, through tuples and the payloads of `Option` and
//!   `Result`; elsewhere the path names it (`ret.f.Enum::Variant.0`). `kept` is
//!   `keep_mut(src)` or `keep_shr(src)` (a new mutable or shared borrow from `src`, with the
//!   permission `as Perm` inside its pointee, `where src range as Perm` at other bytes of `src`,
//!   and otherwise that of a new borrow of its type), `same(src)` (the source's own pointer), or
//!   `same(ret.path)` (the tag of the pointer another `returns` item keeps).
//!
//! Conditions, ranges and stored places are evaluated once, when the function starts, as
//! specifications.
//!
//! The footprint goes into the check closure (the proof: the snapshot, the footprint's accesses
//! in the aliasing checks' simulation, and the end check, which also checks every kept pointer)
//! and into the replace closure (the stub: the placement check, the footprint's accesses against
//! the caller's state, and, after the postconditions, the keeps; the stub forgets its by-value
//! arguments instead of dropping them, and drops the `Box` of each `frees`, in specification
//! mode). Each access is a call of `kani::internal::footprint_item`, each keep one of
//! `kani::internal::footprint_keep_source`, `footprint_keep_where`, `footprint_kept` and
//! `footprint_keep_stub`, and each step without a source one of
//! `kani::internal::footprint_mark`, which do nothing; the aliasing checks replace them by the
//! monitor's events (`check_aliasing.rs`, `Action::FpItem`, `Action::FpMark`, `Action::FpKeep*`).

use proc_macro2::{Literal, Span, TokenStream as TokenStream2};
use quote::{ToTokens, quote, quote_spanned};
use syn::parse::{Parse, ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{Expr, Ident, Member, RangeLimits, Token, braced, bracketed, parenthesized};

use super::INTERNAL_RESULT_IDENT;
use super::helpers::{bracket_clause_expr, bracket_spec_stmt, in_own_closure};

/// A parsed footprint.
pub struct Footprint {
    pub items: Vec<FpItem>,
    /// The number of keeps (`returns` and `stores` items).
    pub keeps: usize,
    /// The paths of the statics the footprint names, by their number.
    pub statics: Vec<syn::Path>,
}

/// One item of a footprint.
pub enum FpItem {
    /// `source` numbers the distinct sources of the footprint (by their path): the placement
    /// check of a stub counts sources, not tags (see `watched_fp_place`).
    Access {
        write: bool,
        src: FpSrc,
        range: FpRange,
        id: usize,
        source: u8,
    },
    /// `frees(src)`: the deallocation of the pointee of the `Box` argument `src`.
    Free {
        src: FpSrc,
        id: usize,
        source: u8,
    },
    Cond {
        cond: Box<Expr>,
        then: Vec<FpItem>,
        els: Vec<FpItem>,
        id: usize,
    },
    /// `returns(...)` or `stores(...)`; `keep` numbers the keeps.
    Keep {
        target: KeepTarget,
        kept: Kept,
        id: usize,
        keep: u8,
        span: Span,
    },
}

/// The root of a source: an argument, or a static (with its number in `Footprint::statics`).
pub enum SrcRoot {
    Arg(Ident),
    Static(syn::Path, usize),
}

/// The source of an access: an argument, a pointer field of one, or a static.
pub struct FpSrc {
    pub root: SrcRoot,
    pub fields: Vec<Ident>,
    pub span: Span,
    /// For a source that names a field of an argument (`w.r`): its number among the footprint's
    /// distinct sources (`number_sources`), which names the local that holds its holder
    /// (`holder_ident`).
    pub holder: u8,
}

/// The range of an access, relative to its source pointer.
pub enum FpRange {
    Whole,
    Elems(Box<Expr>, Box<Expr>),
    Bytes(Box<Expr>, Box<Expr>),
}

/// Which pointer a keep is about: one of the result (a path of fields and enum variants, empty
/// for the result's only pointer), or the pointer stored at a place `(*arg).fields`.
pub enum KeepTarget {
    Ret(Vec<RetStep>),
    Store { arg: Ident, fields: Vec<Member> },
}

/// One step of a path into the result. A step named with an initial capital is an enum variant
/// (`Variant`), whose enum the result type gives (`Footprint::resolve_variants`, which turns it
/// into `Qualified`); a step that names the enum too (`Enum::Variant`) is `Qualified`.
#[derive(Clone, PartialEq)]
pub enum RetStep {
    Field(Member),
    Variant(Ident),
    Qualified(syn::Path),
}

/// What a keep keeps.
pub enum Kept {
    /// `keep_mut(src)` (`shared` false) or `keep_shr(src)`, with its `as` permission and its
    /// `where` clauses.
    New { shared: bool, src: FpSrc, perm: Option<u8>, wheres: Vec<FpWhere>, source: u8 },
    /// `same(src)`.
    SameSrc { src: FpSrc, source: u8 },
    /// `same(ret.path)`, with the number of the keep of that path.
    SameRet { path: Vec<RetStep>, other: u8 },
}

/// A `where` clause: the permission of the kept pointer at a range of its source.
pub struct FpWhere {
    pub range: FpRange,
    pub perm: u8,
    pub id: usize,
}

/// The phases of `kani::internal::footprint_item` (see there).
pub const PHASE_SIM: u8 = 0;
pub const PHASE_PLACE: u8 = 1;
pub const PHASE_EVENT: u8 = 2;

/// The units of `kani::internal::footprint_item`.
const UNIT_WHOLE: u8 = 0;
const UNIT_ELEMS: u8 = 1;
const UNIT_BYTES: u8 = 2;
const UNIT_ALLOCATION: u8 = 3;
const UNIT_FREE: u8 = 4;

/// The kinds of keep (`kani::internal::footprint_kept`).
const KIND_MUT: u8 = 0;
const KIND_SHR: u8 = 1;
const KIND_SAME_SRC: u8 = 2;
const KIND_SAME_RET: u8 = 3;

/// No `as` permission: that of a new borrow of the kept pointer's type.
const PERM_LAZY: u8 = 255;

/// At most this many keeps per footprint (the aliasing checks' `FP_MAX_KEEPS`).
const MAX_KEEPS: usize = 8;

/// The flag of a source that names a field of an argument (`s.r`): Rust reaches the field through
/// the argument's own fields, but also through a reference, a `Box` or a `Deref` call, so the
/// pointer there may be no part of the argument's value, which is all that the function's entry
/// retag protects.
const FLAG_FIELD: u8 = 64;

/// The mark of `kani::internal::footprint_mark` that starts a stub, before anything its clauses
/// do (`expand_replace` keeps it first).
pub const MARK_START: u8 = 3;
/// The marks of `kani::internal::footprint_mark` that end a stub's footprint (the gate): one the
/// ungated mode may lift (`MARK_GATE`), and one it may not, `MARK_GATE_EXCLUDED` with the reasons
/// of the ungated mode's exclusion list in its low bits (`Footprint::ungated_exclusions`); and the
/// start of a stub's keeps.
pub const MARK_GATE: u8 = 5;
pub const MARK_TAIL: u8 = 7;
/// The end of a stub's keeps.
pub const MARK_KEEPS_END: u8 = 13;
/// The start of the proof's computation of the kept pointers' addresses, after the body (the
/// keeps' end checks, mark 8, end it): the aliasing checks walk that code for effects.
pub const MARK_KEPT: u8 = 9;
pub const MARK_GATE_EXCLUDED: u8 = 0x80;

/// The ungated mode's exclusion list: the footprints whose stubs keep the gate in the ungated mode,
/// because the stub soundness proof does not cover them. Each reason is a bit of
/// `MARK_GATE_EXCLUDED`'s mark, which the aliasing checks name in the gate's message
/// (`check_aliasing.rs`, `FP_EXCLUSIONS`, which lists them in this order).
///
/// The bits are the kinds of a footprint's items, and each of three classes is
/// covered alone: static sources (the proof's top-level call gives every writable static every byte
/// pattern, and the static items' sites are pinned); `frees` items (the proof covers the
/// deallocation at a caller's call, a `frees` stub inside the proof of another footprint fails
/// closed, and the code that replays the item is pinned); and keeps of any kind (the proof covers
/// keeps at a caller's call, two or more new borrows below one reference the body created only
/// where the driver's record finds no execution with them, and the code around the keeps is
/// pinned). `check_item_kind_sites.py` pins those sites. Of the footprints that combine two
/// classes or more, an allowlist leaves the list: the pairs a theorem covers, keeps other than
/// `same(ret...)` with a static source (`theorem_stub_sound_k_r`) and `frees` with a static source
/// (`theorem_stub_sound_d_r`). Every other combination stays on it, named by all the kinds the
/// footprint has (`ungated_exclusions`):
/// - a static source (`static PATH`);
pub const EXCLUDE_STATIC: u8 = 1;
/// - a `frees` item;
pub const EXCLUDE_FREES: u8 = 2;
/// - any keep (`returns`, `stores`);
pub const EXCLUDE_KEEP: u8 = 4;
// - 8 no longer a kind: two or more new borrows kept below one reference the body created are
//   the driver's record's to check (the proof's below-one cover must be unsatisfiable or
//   unreachable);
/// - a `same(src)` keep;
pub const EXCLUDE_SAME_SRC: u8 = 16;
/// - a `same(ret.path)` keep.
pub const EXCLUDE_SAME_RET: u8 = 32;
// - Bit 64 is the aliasing checks' own reason, which no footprint item sets: a function that
//   may call itself, whose stub is the induction's hypothesis inside its own proof and is
//   covered at no other call (`FP_EXCLUDE_RECURSIVE` of `check_aliasing.rs`).

// Not on the list because footprints cannot declare them yet: declared nodes (keep groups, and
// `Cell` keeps as members of a node, which act through it). The proof covers a `Cell` keep that
// is no member of a node (the source's tag); the end check fails closed where one is below a
// reference the body created (no run of the stub watches that reference). A new kind of item or
// keep has to choose its reasons here: `ungated_exclusions` matches every kind without a wildcard.

fn perm_of(name: &Ident) -> syn::Result<u8> {
    Ok(match name.to_string().as_str() {
        "Reserved" => 0,
        "ReservedIM" => 1,
        "Active" => 2,
        "Frozen" => 3,
        "Disabled" => 4,
        _ => {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "expected a permission (`Reserved`, `ReservedIM`, `Active`, `Frozen` or \
                     `Disabled`), found `{name}`"
                ),
            ));
        }
    })
}

/// A `modifies` target that is the place of an argument that a `frees` item of the footprint
/// frees (`&b`, `&mut b`, `&raw const b`, `addr_of!(b)`): the stub's value havoc would put another
/// value there, while the footprint frees what the caller passed (a stub could then free the
/// havocked `Box`, not the caller's). The two attributes see each other in whichever expands
/// first: this is checked for a footprint against the `modifies` attributes after it, and for a
/// `modifies` attribute against the footprints after it.
pub fn frees_place_conflict(
    footprints: &[TokenStream2],
    modifies: &[TokenStream2],
) -> Option<syn::Error> {
    let freed: Vec<String> = footprints
        .iter()
        .filter_map(|tokens| syn::parse2::<Footprint>(tokens.clone()).ok())
        .flat_map(|footprint| footprint.freed_args())
        .collect();
    if freed.is_empty() {
        return None;
    }
    for tokens in modifies {
        let Ok(targets) = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(tokens.clone())
        else {
            continue;
        };
        for target in targets {
            if let Some(name) = place_of_arg(&target)
                && freed.contains(&name)
            {
                return Some(syn::Error::new_spanned(
                    target,
                    format!(
                        "a `modifies` target cannot be the place of `{name}`, which a `frees` item \
                         of the footprint frees: the stub's value havoc would replace the value \
                         that the caller passed"
                    ),
                ));
            }
        }
    }
    None
}

/// The argument whose own place `expr` takes the address of, if any: `&b`, `&mut b`,
/// `&raw const b`, `addr_of!(b)` and `addr_of_mut!(b)`, through parentheses and casts.
fn place_of_arg(expr: &Expr) -> Option<String> {
    fn bare(expr: &Expr) -> Option<String> {
        match expr {
            Expr::Paren(inner) => bare(&inner.expr),
            Expr::Group(inner) => bare(&inner.expr),
            Expr::Path(path) if path.qself.is_none() && path.path.segments.len() == 1 => {
                Some(path.path.segments[0].ident.to_string())
            }
            _ => None,
        }
    }
    match expr {
        Expr::Reference(reference) => bare(&reference.expr),
        Expr::RawAddr(raw) => bare(&raw.expr),
        Expr::Paren(inner) => place_of_arg(&inner.expr),
        Expr::Group(inner) => place_of_arg(&inner.expr),
        Expr::Cast(cast) => place_of_arg(&cast.expr),
        Expr::Macro(mac)
            if mac.mac.path.segments.last().is_some_and(|segment| {
                segment.ident == "addr_of" || segment.ident == "addr_of_mut"
            }) =>
        {
            syn::parse2::<Expr>(mac.mac.tokens.clone()).ok().as_ref().and_then(bare)
        }
        _ => None,
    }
}

impl Parse for Footprint {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let items = parse_items(input)?;
        let mut footprint = Footprint { items, keeps: 0, statics: vec![] };
        let mut next = 0;
        number(&mut footprint.items, &mut next);
        let mut keeps = 0;
        number_keeps(&mut footprint.items, &mut keeps);
        if keeps > MAX_KEEPS {
            return Err(input.error(format!(
                "a footprint has at most {MAX_KEEPS} `returns` and `stores` items"
            )));
        }
        footprint.keeps = keeps;
        let mut statics = vec![];
        number_statics(&mut footprint.items, &mut statics);
        footprint.statics = statics;
        let mut sources = vec![];
        number_sources(&mut footprint.items, &mut sources);
        if sources.len() > 255 {
            return Err(input.error("a footprint has at most 255 distinct sources"));
        }
        let mut rets = vec![];
        collect_rets(&footprint.items, &mut rets);
        resolve_same_rets(&mut footprint.items, &rets)?;
        Ok(footprint)
    }
}

fn parse_items(input: ParseStream) -> syn::Result<Vec<FpItem>> {
    let list: Punctuated<FpItem, Token![,]> = Punctuated::parse_terminated(input)?;
    Ok(list.into_iter().collect())
}

/// The range in `[lo..hi]`.
fn parse_range(input: ParseStream) -> syn::Result<(Box<Expr>, Box<Expr>)> {
    let content;
    bracketed!(content in input);
    let range: Expr = content.parse()?;
    match range {
        Expr::Range(syn::ExprRange {
            start: Some(lo),
            limits: RangeLimits::HalfOpen(_),
            end: Some(hi),
            ..
        }) => Ok((lo, hi)),
        other => {
            Err(syn::Error::new_spanned(other, "a footprint range is `[lo..hi]`, with both bounds"))
        }
    }
}

/// A source, then its range if `with_range` (`src`, `src[lo..hi]`, `src.bytes[lo..hi]`).
fn parse_src(input: ParseStream, with_range: bool) -> syn::Result<(FpSrc, FpRange)> {
    let mut range = FpRange::Whole;
    if input.peek(Token![static]) {
        input.parse::<Token![static]>()?;
        let path: syn::Path = input.call(syn::Path::parse_mod_style)?;
        let span = path.segments.last().map_or(Span::call_site(), |segment| segment.ident.span());
        if with_range {
            range = parse_src_range(input)?;
        }
        return Ok((
            FpSrc { root: SrcRoot::Static(path, 0), fields: vec![], span, holder: 0 },
            range,
        ));
    }
    let root: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    let span = root.span();
    let mut fields = vec![];
    while input.peek(Token![.]) {
        let fork = input.fork();
        fork.parse::<Token![.]>()?;
        let field: Ident = fork.call(syn::ext::IdentExt::parse_any)?;
        if field == "bytes" && fork.peek(syn::token::Bracket) {
            if !with_range {
                break;
            }
            input.parse::<Token![.]>()?;
            let _: Ident = input.call(syn::ext::IdentExt::parse_any)?;
            let (lo, hi) = parse_range(input)?;
            range = FpRange::Bytes(lo, hi);
            return Ok((FpSrc { root: SrcRoot::Arg(root), fields, span, holder: 0 }, range));
        }
        input.parse::<Token![.]>()?;
        let field: Ident = input.call(syn::ext::IdentExt::parse_any)?;
        fields.push(field);
    }
    if with_range && input.peek(syn::token::Bracket) {
        let (lo, hi) = parse_range(input)?;
        range = FpRange::Elems(lo, hi);
    }
    Ok((FpSrc { root: SrcRoot::Arg(root), fields, span, holder: 0 }, range))
}

/// The range after a static source: `[lo..hi]` or `.bytes[lo..hi]`, if any.
fn parse_src_range(input: ParseStream) -> syn::Result<FpRange> {
    if input.peek(Token![.]) {
        input.parse::<Token![.]>()?;
        let bytes: Ident = input.call(syn::ext::IdentExt::parse_any)?;
        if bytes != "bytes" {
            return Err(syn::Error::new(bytes.span(), "a static source has no fields"));
        }
        let (lo, hi) = parse_range(input)?;
        return Ok(FpRange::Bytes(lo, hi));
    }
    if input.peek(syn::token::Bracket) {
        let (lo, hi) = parse_range(input)?;
        return Ok(FpRange::Elems(lo, hi));
    }
    Ok(FpRange::Whole)
}

/// The members after a `.`: a field name, a tuple index, or two tuple indices that the lexer
/// reads as one float (`x.0.1`).
fn parse_members(input: ParseStream) -> syn::Result<Vec<Member>> {
    if input.peek(syn::LitFloat) {
        let lit: syn::LitFloat = input.parse()?;
        let text = lit.to_string();
        let parts: Vec<&str> = text.split('.').collect();
        if parts.len() == 2 && parts.iter().all(|part| part.chars().all(|c| c.is_ascii_digit())) {
            return Ok(parts
                .iter()
                .map(|part| {
                    Member::Unnamed(syn::Index { index: part.parse().unwrap(), span: lit.span() })
                })
                .collect());
        }
        return Err(syn::Error::new(lit.span(), "expected a field"));
    }
    if input.peek(syn::LitInt) {
        let lit: syn::LitInt = input.parse()?;
        return Ok(vec![Member::Unnamed(syn::Index {
            index: lit.base10_parse()?,
            span: lit.span(),
        })]);
    }
    let ident: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    Ok(vec![Member::Named(ident)])
}

/// A path into the result: `ret` followed by fields and enum variants.
fn parse_retpath(input: ParseStream) -> syn::Result<Vec<RetStep>> {
    let ret: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    if ret != "ret" {
        return Err(syn::Error::new(ret.span(), "a path into the result starts with `ret`"));
    }
    let mut steps = vec![];
    while input.peek(Token![.]) {
        input.parse::<Token![.]>()?;
        // A variant named with its enum: `Enum::Variant`, `module::Enum::Variant`.
        if input.peek(<Ident as syn::ext::IdentExt>::peek_any) && input.peek2(Token![::]) {
            steps.push(RetStep::Qualified(input.call(syn::Path::parse_mod_style)?));
            continue;
        }
        for member in parse_members(input)? {
            steps.push(match member {
                Member::Named(ident)
                    if ident.to_string().chars().next().is_some_and(|c| c.is_uppercase()) =>
                {
                    RetStep::Variant(ident)
                }
                member => RetStep::Field(member),
            });
        }
    }
    Ok(steps)
}

fn peek_ret(input: ParseStream) -> bool {
    let fork = input.fork();
    fork.call(syn::ext::IdentExt::parse_any).is_ok_and(|ident: Ident| ident == "ret")
}

/// What a keep keeps: `keep_mut(src) [as P] (where src range as P)*`, `keep_shr(...)`,
/// `same(src)`, `same(ret.path)`.
fn parse_kept(input: ParseStream) -> syn::Result<Kept> {
    let name: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    let content;
    parenthesized!(content in input);
    match name.to_string().as_str() {
        "same" => {
            if peek_ret(&content) {
                let path = parse_retpath(&content)?;
                if !content.is_empty() {
                    return Err(content.error("unexpected tokens in `same`"));
                }
                return Ok(Kept::SameRet { path, other: 0 });
            }
            let (src, _) = parse_src(&content, false)?;
            if !content.is_empty() {
                return Err(content.error("unexpected tokens in `same`"));
            }
            Ok(Kept::SameSrc { src, source: 0 })
        }
        "keep_mut" | "keep_shr" => {
            let shared = name == "keep_shr";
            let (src, _) = parse_src(&content, false)?;
            if !content.is_empty() {
                return Err(content.error("a kept pointer's source has no range"));
            }
            let mut perm = None;
            if input.peek(Token![as]) {
                input.parse::<Token![as]>()?;
                perm = Some(perm_of(&input.call(syn::ext::IdentExt::parse_any)?)?);
            }
            let mut wheres = vec![];
            while input.peek(Token![where]) {
                let token: Token![where] = input.parse()?;
                let (where_src, range) = parse_src(input, true)?;
                if src_key(&where_src) != src_key(&src) {
                    return Err(syn::Error::new(
                        token.span,
                        "a `where` clause names the bytes of the kept pointer's own source",
                    ));
                }
                input.parse::<Token![as]>()?;
                let perm = perm_of(&input.call(syn::ext::IdentExt::parse_any)?)?;
                wheres.push(FpWhere { range, perm, id: 0 });
            }
            Ok(Kept::New { shared, src, perm, wheres, source: 0 })
        }
        _ => Err(syn::Error::new(
            name.span(),
            format!("expected `keep_mut`, `keep_shr` or `same`, found `{name}`"),
        )),
    }
}

impl Parse for FpItem {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        if input.peek(Token![if]) {
            input.parse::<Token![if]>()?;
            let cond = Expr::parse_without_eager_brace(input)?;
            let content;
            braced!(content in input);
            let then = parse_items(&content)?;
            let els = if input.peek(Token![else]) {
                input.parse::<Token![else]>()?;
                if input.peek(Token![if]) {
                    vec![input.parse::<FpItem>()?]
                } else {
                    let content;
                    braced!(content in input);
                    parse_items(&content)?
                }
            } else {
                vec![]
            };
            return Ok(FpItem::Cond { cond: Box::new(cond), then, els, id: 0 });
        }
        let name: Ident = input.call(syn::ext::IdentExt::parse_any)?;
        let span = name.span();
        let content;
        parenthesized!(content in input);
        let write = match name.to_string().as_str() {
            "rd" => false,
            "wr" => true,
            "frees" => {
                let (src, _) = parse_src(&content, false)?;
                if !content.is_empty() {
                    return Err(content.error("`frees` takes a `Box` argument"));
                }
                if matches!(src.root, SrcRoot::Static(..)) || !src.fields.is_empty() {
                    return Err(syn::Error::new(
                        src.span,
                        "`frees` takes a `Box` argument of the function (frees of other pointers \
                         are not supported yet)",
                    ));
                }
                return Ok(FpItem::Free { src, id: 0, source: 0 });
            }
            "returns" => {
                let target = if peek_ret(&content) {
                    let path = parse_retpath(&content)?;
                    content.parse::<Token![=]>()?;
                    path
                } else {
                    vec![]
                };
                let kept = parse_kept(&content)?;
                if !content.is_empty() {
                    return Err(content.error("unexpected tokens in `returns`"));
                }
                return Ok(FpItem::Keep {
                    target: KeepTarget::Ret(target),
                    kept,
                    id: 0,
                    keep: 0,
                    span,
                });
            }
            "stores" => {
                // `(*arg).fields`.
                let place;
                parenthesized!(place in content);
                place.parse::<Token![*]>()?;
                let arg: Ident = place.call(syn::ext::IdentExt::parse_any)?;
                if !place.is_empty() {
                    return Err(place.error("a stored place is `(*arg).field`"));
                }
                let mut fields = vec![];
                while content.peek(Token![.]) {
                    content.parse::<Token![.]>()?;
                    fields.extend(parse_members(&content)?);
                }
                content.parse::<Token![=]>()?;
                let kept = parse_kept(&content)?;
                if matches!(kept, Kept::SameRet { .. }) {
                    return Err(syn::Error::new(
                        span,
                        "`same(ret...)` names a pointer of the result: use it in `returns`",
                    ));
                }
                if !content.is_empty() {
                    return Err(content.error("unexpected tokens in `stores`"));
                }
                return Ok(FpItem::Keep {
                    target: KeepTarget::Store { arg, fields },
                    kept,
                    id: 0,
                    keep: 0,
                    span,
                });
            }
            _ => {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "expected `rd`, `wr`, `frees`, `returns`, `stores` or `if` in \
                         `#[kani::footprint]`, found `{name}`"
                    ),
                ));
            }
        };
        let (src, range) = parse_src(&content, true)?;
        if !content.is_empty() {
            return Err(content.error("unexpected tokens in a footprint access"));
        }
        Ok(FpItem::Access { write, src, range, id: 0, source: 0 })
    }
}

/// Give each item and `where` clause its own number, for the locals of its condition, range or
/// place.
fn number(items: &mut [FpItem], next: &mut usize) {
    fn fresh(next: &mut usize) -> usize {
        let id = *next;
        *next += 1;
        id
    }
    for item in items {
        match item {
            FpItem::Access { id, .. } | FpItem::Free { id, .. } => *id = fresh(next),
            FpItem::Keep { id, kept, .. } => {
                *id = fresh(next);
                if let Kept::New { wheres, .. } = kept {
                    for clause in wheres {
                        clause.id = fresh(next);
                    }
                }
            }
            FpItem::Cond { then, els, id, .. } => {
                *id = fresh(next);
                number(then, next);
                number(els, next);
            }
        }
    }
}

/// Number the keeps, in order.
fn number_keeps(items: &mut [FpItem], next: &mut usize) {
    for item in items {
        match item {
            FpItem::Keep { keep, .. } => {
                *keep = (*next).min(255) as u8;
                *next += 1;
            }
            FpItem::Cond { then, els, .. } => {
                number_keeps(then, next);
                number_keeps(els, next);
            }
            FpItem::Access { .. } | FpItem::Free { .. } => {}
        }
    }
}

/// The text of a source's path, which identifies it.
fn src_key(src: &FpSrc) -> String {
    match &src.root {
        SrcRoot::Static(path, _) => format!("static {}", path.to_token_stream()),
        SrcRoot::Arg(root) => std::iter::once(root.to_string())
            .chain(src.fields.iter().map(|field| field.to_string()))
            .collect::<Vec<_>>()
            .join("."),
    }
}

/// The sources of an item (mutably).
fn item_srcs(item: &mut FpItem) -> Vec<(&mut FpSrc, Option<&mut u8>)> {
    match item {
        FpItem::Access { src, source, .. } | FpItem::Free { src, source, .. } => {
            vec![(src, Some(source))]
        }
        FpItem::Keep { kept: Kept::New { src, source, .. }, .. }
        | FpItem::Keep { kept: Kept::SameSrc { src, source }, .. } => vec![(src, Some(source))],
        // A `same(ret...)` keep has no source of its own; the callers walk a condition's items.
        FpItem::Keep { kept: Kept::SameRet { .. }, .. } | FpItem::Cond { .. } => vec![],
    }
}

/// Number the statics, by their path.
fn number_statics(items: &mut [FpItem], statics: &mut Vec<syn::Path>) {
    for item in items {
        if let FpItem::Cond { then, els, .. } = item {
            number_statics(then, statics);
            number_statics(els, statics);
            continue;
        }
        for (src, _) in item_srcs(item) {
            if let SrcRoot::Static(path, index) = &mut src.root {
                let text = path.to_token_stream().to_string();
                *index = statics
                    .iter()
                    .position(|known| known.to_token_stream().to_string() == text)
                    .unwrap_or_else(|| {
                        statics.push(path.clone());
                        statics.len() - 1
                    });
            }
        }
    }
}

/// Number the distinct sources (by their path) of the accesses, frees and keeps.
fn number_sources(items: &mut [FpItem], sources: &mut Vec<String>) {
    for item in items {
        if let FpItem::Cond { then, els, .. } = item {
            number_sources(then, sources);
            number_sources(els, sources);
            continue;
        }
        for (src, source) in item_srcs(item) {
            let path = src_key(src);
            let index = sources.iter().position(|known| *known == path).unwrap_or_else(|| {
                sources.push(path);
                sources.len() - 1
            });
            src.holder = index.min(255) as u8;
            if let Some(source) = source {
                *source = index.min(255) as u8;
            }
        }
    }
}

/// The paths of the `returns` items that keep a new borrow or a source's pointer, with their
/// keep numbers.
fn collect_rets(items: &[FpItem], out: &mut Vec<(Vec<RetStep>, u8)>) {
    for item in items {
        match item {
            FpItem::Keep { target: KeepTarget::Ret(path), kept, keep, .. }
                if !matches!(kept, Kept::SameRet { .. }) =>
            {
                out.push((path.clone(), *keep))
            }
            FpItem::Cond { then, els, .. } => {
                collect_rets(then, out);
                collect_rets(els, out);
            }
            FpItem::Keep { .. } | FpItem::Access { .. } | FpItem::Free { .. } => {}
        }
    }
}

/// Give each `same(ret.path)` the number of the first keep of that path.
fn resolve_same_rets(items: &mut [FpItem], rets: &[(Vec<RetStep>, u8)]) -> syn::Result<()> {
    for item in items {
        match item {
            FpItem::Keep { kept: Kept::SameRet { path, other }, span, .. } => {
                match rets.iter().find(|(known, _)| known == path) {
                    Some((_, keep)) => *other = *keep,
                    None => {
                        return Err(syn::Error::new(
                            *span,
                            "`same(ret...)` names no pointer of the result that another \
                             `returns` item keeps with `keep_mut`, `keep_shr` or `same(src)`",
                        ));
                    }
                }
            }
            FpItem::Cond { then, els, .. } => {
                resolve_same_rets(then, rets)?;
                resolve_same_rets(els, rets)?;
            }
            FpItem::Keep { .. } | FpItem::Access { .. } | FpItem::Free { .. } => {}
        }
    }
    Ok(())
}

// Every name that the footprint's code binds (conditions, ranges, stored places, kept pointers,
// statics' pointers, variants' fields) has mixed-site hygiene (`clause_ident`): the footprint's
// expressions and the function's code cannot name them.
fn cond_ident(id: usize) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_cond_{id}"))
}

fn range_ident(id: usize) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_range_{id}"))
}

fn freed_ident(arg: &str) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_freed_{arg}"))
}

fn store_ident(id: usize) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_store_{id}"))
}

fn kept_ident(id: usize) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_kept_{id}"))
}

fn static_ident(index: usize) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_static_{index}"))
}

/// The raw pointer to the place that holds a source's pointer, and the flags of
/// `kani::internal::footprint_item` (bit 0: a static). A field source's holder is its holder
/// local, computed in the prepass; an argument's is its own place.
fn src_holder(src: &FpSrc) -> (TokenStream2, u8) {
    let FpSrc { root, span, .. } = src;
    match root {
        SrcRoot::Arg(_) if is_field_source(src) => {
            let holder = holder_ident(src.holder);
            (quote_spanned!(*span=> #holder), FLAG_FIELD)
        }
        SrcRoot::Arg(root) => (quote_spanned!(*span=> &raw const #root), 0),
        SrcRoot::Static(_, index) => {
            let ident = static_ident(*index);
            (quote_spanned!(*span=> &raw const #ident), 1)
        }
    }
}

/// Whether a source names a field of an argument (`w.r`).
fn is_field_source(src: &FpSrc) -> bool {
    matches!(src.root, SrcRoot::Arg(_)) && !src.fields.is_empty()
}

/// The local that holds the holder of the field source numbered `holder` (`FpSrc::holder`): the
/// address of the place that holds its pointer.
fn holder_ident(holder: u8) -> Ident {
    super::helpers::clause_ident(&format!("__kani_fp_holder_{holder}"))
}

/// The holder of a field source (`w.r`), computed once in the prepass, in specification mode:
/// Rust may reach the field through a reference, a `Box` or a `Deref` call, and that
/// call's code, run inside the stub's checks or keeps, could run another footprint stub, which
/// would change their state, and in the proof it would make events of the harness.
fn holder_value(src: &FpSrc) -> TokenStream2 {
    let SrcRoot::Arg(root) = &src.root else {
        unreachable!("a field source starts at an argument")
    };
    let fields = &src.fields;
    let holder = super::helpers::clause_ident("__kani_fp_holder");
    bracket_clause_expr(quote_spanned!(src.span=> {
        #[allow(unused_unsafe)]
        let #holder = unsafe { &raw const #root #(. #fields)* };
        #holder
    }))
}

/// The assignment of a field source's holder local, in the prepass (nothing for another source).
fn holder_assign(src: &FpSrc) -> TokenStream2 {
    if !is_field_source(src) {
        return TokenStream2::new();
    }
    let holder = holder_ident(src.holder);
    let value = holder_value(src);
    quote!(#holder = #value;)
}

/// The literals `lo`, `hi` and `unit` of a range.
fn range_args(range: &FpRange, id: usize) -> (TokenStream2, TokenStream2, u8) {
    match range {
        FpRange::Whole => (quote!(0usize), quote!(0usize), UNIT_WHOLE),
        FpRange::Elems(..) | FpRange::Bytes(..) => {
            let ident = range_ident(id);
            let unit = if matches!(range, FpRange::Elems(..)) { UNIT_ELEMS } else { UNIT_BYTES };
            (quote!(#ident.0), quote!(#ident.1), unit)
        }
    }
}

/// The address of the pointer at `steps` in the value that `base` (an expression of type `&T`)
/// refers to, as a `*const` raw pointer, or null if an enum on the way has another variant.
/// `depth` names the bindings of the variants.
fn ret_address(base: TokenStream2, steps: &[RetStep], keep: u8, depth: usize) -> TokenStream2 {
    match steps.split_first() {
        None => quote!(::core::ptr::from_ref(#base)),
        Some((RetStep::Field(member), rest)) => {
            ret_address(quote!(&(*#base).#member), rest, keep, depth)
        }
        Some((step @ (RetStep::Variant(_) | RetStep::Qualified(_)), rest)) => {
            // `resolve_variants` qualifies every variant; an unqualified one is written as it is.
            let variant = match step {
                RetStep::Qualified(path) => quote!(#path),
                RetStep::Variant(ident) => quote!(#ident),
                RetStep::Field(_) => unreachable!(),
            };
            let binding =
                super::helpers::clause_ident(&format!("__kani_fp_variant_{keep}_{depth}"));
            let (pattern, rest) = match rest.split_first() {
                Some((RetStep::Field(Member::Unnamed(index)), rest)) => {
                    let skipped = (0..index.index).map(|_| quote!(_));
                    (quote!(#variant(#(#skipped,)* #binding, ..)), rest)
                }
                Some((RetStep::Field(Member::Named(field)), rest)) => {
                    (quote!(#variant { #field: #binding, .. }), rest)
                }
                _ => (quote!(#variant(#binding)), rest),
            };
            let inner = ret_address(quote!(#binding), rest, keep, depth + 1);
            quote!(match #base {
                #pattern => #inner,
                #[allow(unreachable_patterns)]
                _ => ::core::ptr::null(),
            })
        }
    }
}

/// The (kind, `as` permission, `other`) literals of a keep.
fn keep_kind(kept: &Kept) -> (u8, u8, u8) {
    match kept {
        Kept::New { shared, perm, .. } => {
            (if *shared { KIND_SHR } else { KIND_MUT }, perm.unwrap_or(PERM_LAZY), 0)
        }
        Kept::SameSrc { .. } => (KIND_SAME_SRC, PERM_LAZY, 0),
        Kept::SameRet { other, .. } => (KIND_SAME_RET, PERM_LAZY, *other),
    }
}

/// The source of a keep, if it has one.
fn keep_src(kept: &Kept) -> Option<(&FpSrc, u8)> {
    match kept {
        Kept::New { src, source, .. } | Kept::SameSrc { src, source } => Some((src, *source)),
        Kept::SameRet { .. } => None,
    }
}

impl Footprint {
    /// The footprint's expressions, which the stub and the proof evaluate in their checks: its
    /// conditions and the bounds of its ranges, also those of the keeps' `where` clauses. Its
    /// sources, keep targets and statics are names, fields, dereferences and paths, which hold no
    /// control flow.
    pub fn clause_exprs(&self) -> Vec<&Expr> {
        fn range<'a>(range: &'a FpRange, out: &mut Vec<&'a Expr>) {
            if let FpRange::Elems(lo, hi) | FpRange::Bytes(lo, hi) = range {
                out.push(lo);
                out.push(hi);
            }
        }
        fn walk<'a>(items: &'a [FpItem], out: &mut Vec<&'a Expr>) {
            for item in items {
                match item {
                    FpItem::Access { range: r, .. } => range(r, out),
                    FpItem::Free { .. } => {}
                    FpItem::Cond { cond, then, els, .. } => {
                        out.push(cond);
                        walk(then, out);
                        walk(els, out);
                    }
                    FpItem::Keep { kept, .. } => {
                        if let Kept::New { wheres, .. } = kept {
                            for clause in wheres {
                                range(&clause.range, out);
                            }
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        walk(&self.items, &mut out);
        out
    }

    /// The reasons the footprint is on the ungated mode's exclusion list (`EXCLUDE_STATIC` and
    /// the others), 0 if none: its stubs stay gated in the ungated mode, whose stub soundness proof
    /// does not cover them.
    pub fn ungated_exclusions(&self) -> u8 {
        // The kinds of the footprint's items, by their bits: an exhaustive match over the kinds of
        // items and keeps, so that a new kind has to choose its bits here.
        fn walk(items: &[FpItem]) -> u8 {
            items.iter().fold(0, |kinds, item| {
                kinds
                    | match item {
                        FpItem::Access { .. } => 0,
                        FpItem::Free { .. } => EXCLUDE_FREES,
                        FpItem::Cond { then, els, .. } => walk(then) | walk(els),
                        FpItem::Keep { kept, .. } => {
                            EXCLUDE_KEEP
                                | match kept {
                                    Kept::New { .. } => 0,
                                    Kept::SameSrc { .. } => EXCLUDE_SAME_SRC,
                                    Kept::SameRet { .. } => EXCLUDE_SAME_RET,
                                }
                        }
                    }
            })
        }
        let kinds = walk(&self.items) | if self.statics.is_empty() { 0 } else { EXCLUDE_STATIC };
        // Each class alone is covered: static sources, `frees` items and keeps (every
        // keep sets `EXCLUDE_KEEP`, whatever its kind). Of the combinations, an allowlist: the two
        // pairs a theorem covers, a static source with keeps none of which is `same(ret...)`
        // (`theorem_stub_sound_k_r`, for new borrows, `Cell` and `same(src)` keeps) or with `frees`
        // items (`theorem_stub_sound_d_r`). Every other footprint with items of two classes or
        // more keeps its stub on the list, named by every kind it has: keeps with `frees`, a
        // `same(ret...)` keep with a static source or `frees`, and the three classes together.
        let classes = [EXCLUDE_STATIC, EXCLUDE_FREES, EXCLUDE_KEEP];
        let count = classes.iter().filter(|class| kinds & **class != 0).count();
        let covered_pair =
            count == 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0;
        if count < 2 || covered_pair { 0 } else { kinds }
    }

    /// The mark that ends the footprint of a stub (the gate): `MARK_GATE`, or, for a footprint on
    /// the ungated mode's exclusion list, `MARK_GATE_EXCLUDED` with its reasons.
    pub fn gate_mark(&self) -> u8 {
        match self.ungated_exclusions() {
            0 => MARK_GATE,
            reasons => MARK_GATE_EXCLUDED | reasons,
        }
    }

    /// The values of the `frees` arguments, saved in the stub before its value havoc, in
    /// specification mode (a copy of each `Box`, which `stub_tail` frees): what the caller passed,
    /// whatever a `modifies` target puts in the argument's place afterwards.
    ///
    /// An owned receiver is still `self` here: the stub moves it to its own local after its
    /// clauses (`recv_move`), so `owned_receiver` names no local of its own.
    pub fn frees_saves(&self, args: &[Ident], owned_receiver: bool) -> TokenStream2 {
        let freed = self.freed_args();
        let mut out = TokenStream2::new();
        let names = args.iter().map(|arg| (arg.to_string(), arg.clone()));
        let receiver =
            owned_receiver.then(|| ("self".to_string(), Ident::new("self", Span::call_site())));
        for (name, arg) in names.chain(receiver) {
            if freed.contains(&name) {
                let saved = freed_ident(&name);
                let read =
                    bracket_clause_expr(quote!(unsafe { ::core::ptr::read(&raw const #arg) }));
                out.extend(quote!(let #saved = #read;));
            }
        }
        out
    }

    /// The arguments that `frees` items name.
    pub fn freed_args(&self) -> Vec<String> {
        fn walk(items: &[FpItem], out: &mut Vec<String>) {
            for item in items {
                match item {
                    FpItem::Free { src, .. } => match &src.root {
                        SrcRoot::Arg(root) => out.push(root.to_string()),
                        SrcRoot::Static(..) => unreachable!("`frees` takes an argument"),
                    },
                    FpItem::Cond { then, els, .. } => {
                        walk(then, out);
                        walk(els, out);
                    }
                    FpItem::Access { .. } | FpItem::Keep { .. } => {}
                }
            }
        }
        let mut out = vec![];
        walk(&self.items, &mut out);
        out
    }

    /// Whether some item keeps a pointer of the result.
    /// Name the enum of every variant in the paths into the result (`RetStep::Variant` becomes
    /// `RetStep::Qualified`), from the result type `output`: through tuples (`ret.1`) and the
    /// payloads of `Option` (`Some`) and `Result` (`Ok`, `Err`), the enum is the path of the type
    /// there without its generic arguments (`Option::Some`, `crate::R::Hit`, `Self::Hit`, an
    /// alias's path). Elsewhere (after a named field, or in a variant of another enum) the macro
    /// cannot see the type, and the path must name the enum (`Enum::Variant`). The compiler
    /// checks the patterns this writes: the names only choose the syntax.
    pub fn resolve_variants(&mut self, output: &syn::ReturnType) -> syn::Result<()> {
        fn walk(items: &mut [FpItem], ret_ty: &syn::Type) -> syn::Result<()> {
            for item in items {
                match item {
                    FpItem::Keep { target: KeepTarget::Ret(steps), .. } => {
                        resolve_path(steps, ret_ty)?
                    }
                    FpItem::Cond { then, els, .. } => {
                        walk(then, ret_ty)?;
                        walk(els, ret_ty)?;
                    }
                    FpItem::Keep { .. } | FpItem::Access { .. } | FpItem::Free { .. } => {}
                }
            }
            Ok(())
        }
        match output {
            syn::ReturnType::Type(_, ret_ty) => walk(&mut self.items, ret_ty),
            syn::ReturnType::Default => Ok(()),
        }
    }

    pub fn keeps_result(&self) -> bool {
        fn walk(items: &[FpItem]) -> bool {
            items.iter().any(|item| match item {
                FpItem::Keep { target: KeepTarget::Ret(_), .. } => true,
                FpItem::Cond { then, els, .. } => walk(then) || walk(els),
                FpItem::Keep { .. } | FpItem::Access { .. } | FpItem::Free { .. } => false,
            })
        }
        walk(&self.items)
    }

    /// The stored places, as `arg.fields` texts, with the span of their item.
    pub fn stored_places(&self) -> Vec<(Vec<String>, Span)> {
        fn walk(items: &[FpItem], out: &mut Vec<(Vec<String>, Span)>) {
            for item in items {
                match item {
                    FpItem::Keep { target: KeepTarget::Store { arg, fields }, span, .. } => {
                        let path = std::iter::once(arg.to_string())
                            .chain(fields.iter().map(member_text))
                            .collect();
                        out.push((path, *span))
                    }
                    FpItem::Cond { then, els, .. } => {
                        walk(then, out);
                        walk(els, out);
                    }
                    FpItem::Keep { .. } | FpItem::Access { .. } | FpItem::Free { .. } => {}
                }
            }
        }
        let mut out = vec![];
        walk(&self.items, &mut out);
        out
    }

    /// Check that every source and stored place is one of the function's arguments, `args`.
    pub fn check_sources(&self, args: &[String]) -> Result<(), syn::Error> {
        fn check_name(name: &Ident, args: &[String], what: &str) -> Result<(), syn::Error> {
            if args.contains(&name.to_string()) {
                Ok(())
            } else {
                Err(syn::Error::new(
                    name.span(),
                    format!(
                        "the {what} `{name}` of a footprint is not an argument of the function"
                    ),
                ))
            }
        }
        fn check(items: &[FpItem], args: &[String]) -> Result<(), syn::Error> {
            for item in items {
                match item {
                    FpItem::Access { src, .. } | FpItem::Free { src, .. } => {
                        if let SrcRoot::Arg(root) = &src.root {
                            check_name(root, args, "source")?;
                        }
                    }
                    FpItem::Keep { target, kept, .. } => {
                        if let KeepTarget::Store { arg, .. } = target {
                            check_name(arg, args, "stored place's argument")?;
                        }
                        if let Some((FpSrc { root: SrcRoot::Arg(root), .. }, _)) = keep_src(kept) {
                            check_name(root, args, "source")?;
                        }
                    }
                    FpItem::Cond { then, els, .. } => {
                        check(then, args)?;
                        check(els, args)?;
                    }
                }
            }
            Ok(())
        }
        check(&self.items, args)
    }

    /// The statics' pointers, in locals that hold them for the footprint's items (not in
    /// specification mode: their tags, the root's, are recorded there).
    pub fn statics(&self) -> TokenStream2 {
        let decls = self.statics.iter().enumerate().map(|(index, path)| {
            let ident = static_ident(index);
            quote!(
                #[allow(unused_unsafe)]
                let #ident = unsafe { &raw const #path };
            )
        });
        quote!(#(#decls)*)
    }

    /// The conditions, ranges and stored places, evaluated once as specifications, before any
    /// access: one local per condition, range and stored place, assigned on the branches whose
    /// conditions hold.
    ///
    /// The holder of each field source (`holder_value`) is computed there too, which the items, the
    /// `where` clauses and the keeps then use: no user code runs outside specification mode while
    /// the stub's checks or keeps run.
    pub fn prepass(&self) -> TokenStream2 {
        fn range_decl(id: usize, out: &mut TokenStream2) {
            let ident = range_ident(id);
            out.extend(quote!(
                #[allow(unused_assignments, unused_mut)]
                let mut #ident: (usize, usize) = (0, 0);
            ));
        }
        fn decls(items: &[FpItem], out: &mut TokenStream2) {
            for item in items {
                match item {
                    FpItem::Access { range: FpRange::Whole, .. } | FpItem::Free { .. } => {}
                    FpItem::Access { id, .. } => range_decl(*id, out),
                    FpItem::Keep { target, kept, id, .. } => {
                        if let Kept::New { wheres, .. } = kept {
                            for clause in wheres {
                                if !matches!(clause.range, FpRange::Whole) {
                                    range_decl(clause.id, out);
                                }
                            }
                        }
                        if let KeepTarget::Store { arg, fields } = target {
                            // Every stored place, whatever the conditions: computing its address
                            // reads nothing.
                            let ident = store_ident(*id);
                            let address = bracket_clause_expr(quote!(
                                ::core::ptr::addr_of!((*#arg) #(. #fields)*)
                            ));
                            out.extend(quote!(let #ident = #address;));
                        }
                    }
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        out.extend(quote!(
                            #[allow(unused_assignments, unused_mut)]
                            let mut #ident: bool = false;
                        ));
                        decls(then, out);
                        decls(els, out);
                    }
                }
            }
        }
        fn range_assign(range: &FpRange, id: usize, out: &mut TokenStream2) {
            if let FpRange::Elems(lo, hi) | FpRange::Bytes(lo, hi) = range {
                let ident = range_ident(id);
                // Each bound in a closure of its own, as a precondition (`in_own_closure`).
                let lo = in_own_closure(&syn::parse_quote!((#lo) as usize));
                let hi = in_own_closure(&syn::parse_quote!((#hi) as usize));
                let value = bracket_clause_expr(quote!((#lo, #hi)));
                out.extend(quote!(#ident = #value;));
            }
        }
        fn assigns(items: &[FpItem]) -> TokenStream2 {
            let mut out = TokenStream2::new();
            for item in items {
                match item {
                    FpItem::Access { src, range, id, .. } => {
                        range_assign(range, *id, &mut out);
                        out.extend(holder_assign(src));
                    }
                    FpItem::Free { src, .. } => out.extend(holder_assign(src)),
                    FpItem::Keep { kept, .. } => {
                        if let Kept::New { wheres, .. } = kept {
                            for clause in wheres {
                                range_assign(&clause.range, clause.id, &mut out);
                            }
                        }
                        if let Some((src, _)) = keep_src(kept) {
                            out.extend(holder_assign(src));
                        }
                    }
                    FpItem::Cond { cond, then, els, id } => {
                        let ident = cond_ident(*id);
                        let value = bracket_clause_expr(in_own_closure(cond));
                        let then = assigns(then);
                        let els = assigns(els);
                        out.extend(quote!(
                            #ident = #value;
                            if #ident { #then } else { #els }
                        ));
                    }
                }
            }
            out
        }
        fn field_holders(items: &[FpItem], out: &mut std::collections::BTreeSet<u8>) {
            for item in items {
                match item {
                    FpItem::Access { src, .. } | FpItem::Free { src, .. } => {
                        if is_field_source(src) {
                            out.insert(src.holder);
                        }
                    }
                    FpItem::Keep { kept, .. } => {
                        if let Some((src, _)) = keep_src(kept)
                            && is_field_source(src)
                        {
                            out.insert(src.holder);
                        }
                    }
                    FpItem::Cond { then, els, .. } => {
                        field_holders(then, out);
                        field_holders(els, out);
                    }
                }
            }
        }
        let mut out = TokenStream2::new();
        // The holders of the field sources: null until a branch whose items name the source
        // computes it.
        let mut holders = std::collections::BTreeSet::new();
        field_holders(&self.items, &mut holders);
        for holder in holders {
            let ident = holder_ident(holder);
            out.extend(quote!(
                #[allow(unused_assignments, unused_mut)]
                let mut #ident = ::core::ptr::null();
            ));
        }
        decls(&self.items, &mut out);
        out.extend(assigns(&self.items));
        out
    }

    /// The accesses and deallocations, in order, as calls of `kani::internal::footprint_item`
    /// for `phase`. For the placement check of a stub (`PHASE_PLACE`), also the presence of each
    /// source with a keep in its allocation.
    pub fn accesses(&self, phase: u8) -> TokenStream2 {
        #[allow(clippy::too_many_arguments)]
        fn item(
            holder: TokenStream2,
            span: Span,
            lo: TokenStream2,
            hi: TokenStream2,
            phase: u8,
            unit: u8,
            write: bool,
            source: u8,
            flags: u8,
        ) -> TokenStream2 {
            let phase = Literal::u8_suffixed(phase);
            let unit = Literal::u8_suffixed(unit);
            let source = Literal::u8_suffixed(source);
            let flags = Literal::u8_suffixed(flags);
            quote_spanned!(span=>
                kani::internal::footprint_item(
                    #holder, #lo, #hi, #phase, #unit, #write, #source, #flags,
                );
            )
        }
        fn emit(items: &[FpItem], phase: u8) -> TokenStream2 {
            let mut out = TokenStream2::new();
            for fp_item in items {
                match fp_item {
                    FpItem::Access { write, src, range, id, source } => {
                        let (holder, flags) = src_holder(src);
                        let (lo, hi, unit) = range_args(range, *id);
                        out.extend(item(
                            holder, src.span, lo, hi, phase, unit, *write, *source, flags,
                        ));
                    }
                    FpItem::Free { src, source, .. } => {
                        let (holder, flags) = src_holder(src);
                        out.extend(item(
                            holder,
                            src.span,
                            quote!(0usize),
                            quote!(0usize),
                            phase,
                            UNIT_FREE,
                            true,
                            *source,
                            flags,
                        ));
                    }
                    FpItem::Keep { kept, .. } if phase == PHASE_PLACE => {
                        if let Some((src, source)) = keep_src(kept) {
                            let (holder, flags) = src_holder(src);
                            out.extend(item(
                                holder,
                                src.span,
                                quote!(0usize),
                                quote!(0usize),
                                phase,
                                UNIT_ALLOCATION,
                                false,
                                source,
                                flags,
                            ));
                        }
                    }
                    FpItem::Keep { .. } => {}
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        let then = emit(then, phase);
                        let els = emit(els, phase);
                        out.extend(quote!(if #ident { #then } else { #els }));
                    }
                }
            }
            out
        }
        emit(&self.items, phase)
    }

    /// The `where` clauses of a keep, as calls of `kani::internal::footprint_keep_where`.
    fn wheres(kept: &Kept, keep: u8, stub: bool) -> TokenStream2 {
        let Kept::New { src, wheres, .. } = kept else { return TokenStream2::new() };
        let (holder, _) = src_holder(src);
        let keep = Literal::u8_suffixed(keep);
        let calls = wheres.iter().map(|clause| {
            let (lo, hi, unit) = range_args(&clause.range, clause.id);
            let unit = Literal::u8_suffixed(unit);
            let perm = Literal::u8_suffixed(clause.perm);
            quote!(kani::internal::footprint_keep_where(
                #holder, #lo, #hi, #unit, #perm, #keep, #stub,
            );)
        });
        quote!(#(#calls)*)
    }

    /// The address of the pointer a keep is about, as a local `__kani_fp_kept_<id>`: in the
    /// result, or at the stored place computed in the prepass.
    fn kept_address(target: &KeepTarget, id: usize, keep: u8) -> TokenStream2 {
        let ident = kept_ident(id);
        let address = match target {
            KeepTarget::Ret(path) => {
                let result = Ident::new(INTERNAL_RESULT_IDENT, Span::call_site());
                bracket_clause_expr(ret_address(quote!(&#result), path, keep, 0))
            }
            KeepTarget::Store { .. } => {
                let store = store_ident(id);
                quote!(#store)
            }
        };
        quote!(let #ident = #address;)
    }

    /// The proof's records of the keeps' sources, at the snapshot: their tags, and their
    /// `where` clauses.
    pub fn keep_sources(&self) -> TokenStream2 {
        fn emit(items: &[FpItem]) -> TokenStream2 {
            let mut out = TokenStream2::new();
            for item in items {
                match item {
                    FpItem::Keep { kept, keep, .. } => {
                        if let Some((src, _)) = keep_src(kept) {
                            let (holder, _) = src_holder(src);
                            let literal = Literal::u8_suffixed(*keep);
                            out.extend(quote!(
                                kani::internal::footprint_keep_source(#holder, #literal);
                            ));
                        }
                        out.extend(Footprint::wheres(kept, *keep, false));
                    }
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        let then = emit(then);
                        let els = emit(els);
                        out.extend(quote!(if #ident { #then } else { #els }));
                    }
                    FpItem::Access { .. } | FpItem::Free { .. } => {}
                }
            }
            out
        }
        emit(&self.items)
    }

    /// The proof's records of the kept pointers, at the end of the body, before the end check.
    pub fn kept(&self) -> TokenStream2 {
        fn emit(items: &[FpItem]) -> TokenStream2 {
            let mut out = TokenStream2::new();
            for item in items {
                match item {
                    FpItem::Keep { target, kept, id, keep, .. } => {
                        let ident = kept_ident(*id);
                        let address = Footprint::kept_address(target, *id, *keep);
                        let (kind, perm, other) = keep_kind(kept);
                        let [keep, kind, perm, other] =
                            [*keep, kind, perm, other].map(Literal::u8_suffixed);
                        out.extend(quote!({
                            #address
                            if !#ident.is_null() {
                                kani::internal::footprint_kept(#ident, #keep, #kind, #perm, #other);
                            }
                        }));
                    }
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        let then = emit(then);
                        let els = emit(els);
                        out.extend(quote!(if #ident { #then } else { #els }));
                    }
                    FpItem::Access { .. } | FpItem::Free { .. } => {}
                }
            }
            out
        }
        emit(&self.items)
    }

    /// The stub's end, after the postconditions (a block that every later contract clause keeps
    /// last, see `replace.rs`): the keeps, `same(ret...)` last, then the by-value arguments in
    /// `args` forgotten, but those of `frees` items dropped, in specification mode (the
    /// footprint's events are the function's whole effect on the borrow state).
    pub fn stub_tail(&self, args: &[Ident], receiver: Option<Ident>) -> TokenStream2 {
        fn emit(items: &[FpItem], same_rets: bool) -> TokenStream2 {
            let mut out = TokenStream2::new();
            for item in items {
                match item {
                    FpItem::Keep { target, kept, id, keep, .. }
                        if matches!(kept, Kept::SameRet { .. }) == same_rets =>
                    {
                        let ident = kept_ident(*id);
                        let address = Footprint::kept_address(target, *id, *keep);
                        let wheres = Footprint::wheres(kept, *keep, true);
                        let (kind, perm, other) = keep_kind(kept);
                        let src = match keep_src(kept) {
                            Some((src, _)) => src_holder(src).0,
                            None => quote!(#ident),
                        };
                        let [keep, kind, perm, other] =
                            [*keep, kind, perm, other].map(Literal::u8_suffixed);
                        out.extend(quote!({
                            #wheres
                            #address
                            if !#ident.is_null() {
                                kani::internal::footprint_keep_stub(
                                    #ident, #src, #keep, #kind, #perm, #other,
                                );
                            }
                        }));
                    }
                    FpItem::Keep { .. } => {}
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        let then = emit(then, same_rets);
                        let els = emit(els, same_rets);
                        out.extend(quote!(if #ident { #then } else { #els }));
                    }
                    FpItem::Access { .. } | FpItem::Free { .. } => {}
                }
            }
            out
        }
        // A `frees` argument is freed through the value the stub saved before its value havoc
        // (`frees_saves`), the caller's: the havoc may have put another `Box` in the argument's
        // place, which is forgotten with the others, not freed in place of the caller's.
        let freed = self.freed_args();
        let forgets = args.iter().map(|arg| {
            if freed.contains(&arg.to_string()) {
                let saved = freed_ident(&arg.to_string());
                quote!(::core::mem::drop(#saved); ::core::mem::forget(#arg);)
            } else {
                quote!(::core::mem::forget(#arg);)
            }
        });
        // The receiver is `self` for the footprint (`frees(self)` of a `self: Box<Self>`).
        let receiver = receiver.map(|recv| {
            if freed.iter().any(|arg| arg == "self") {
                let saved = freed_ident("self");
                quote!(::core::mem::drop(#saved); ::core::mem::forget(#recv);)
            } else {
                quote!(::core::mem::forget(#recv);)
            }
        });
        // The deallocations of `frees` are the function's effects, not a clause's.
        let release = bracket_spec_stmt(quote!(#(#forgets)* #receiver));
        let keeps_begin = mark(MARK_TAIL);
        let keeps = emit(&self.items, false);
        let same_rets = emit(&self.items, true);
        let keeps_end = mark(MARK_KEEPS_END);
        quote!({
            #keeps_begin
            #keeps
            #same_rets
            #keeps_end
            #release
        })
    }
}

/// Check that a function whose footprint keeps a pointer of its result returns a value whose
/// pointers a contract stub can produce: Kani's stubs return any value of the result type
/// (`kani::any_modifies`), which exists for raw pointers but not for references.
pub fn check_result_type(output: &syn::ReturnType) -> syn::Result<()> {
    struct References(bool);
    impl<'ast> syn::visit::Visit<'ast> for References {
        fn visit_type_reference(&mut self, _: &'ast syn::TypeReference) {
            self.0 = true;
        }
    }
    match output {
        syn::ReturnType::Default => Err(syn::Error::new(
            Span::call_site(),
            "a footprint keeps a pointer of the result (`returns`) of a function that returns \
             nothing",
        )),
        syn::ReturnType::Type(_, ty) => {
            let mut references = References(false);
            syn::visit::Visit::visit_type(&mut references, ty);
            if references.0 {
                Err(syn::Error::new_spanned(
                    ty,
                    "a footprint cannot keep a pointer of a result that holds references \
                     (`returns`): the contract's stub cannot create references; return raw \
                     pointers instead",
                ))
            } else {
                Ok(())
            }
        }
    }
}

/// `ty` without its parentheses and invisible groups.
fn peel(ty: &syn::Type) -> &syn::Type {
    match ty {
        syn::Type::Paren(paren) => peel(&paren.elem),
        syn::Type::Group(group) => peel(&group.elem),
        ty => ty,
    }
}

/// `Footprint::resolve_variants` for one path into the result, of type `ret_ty`.
fn resolve_path(steps: &mut [RetStep], ret_ty: &syn::Type) -> syn::Result<()> {
    // The type at the current step, where the macro can tell it, and the payload types of the
    // variant of the previous step, if that step was a variant.
    let mut ty: Option<syn::Type> = Some(ret_ty.clone());
    let mut payload: Option<Vec<syn::Type>> = None;
    for step in steps.iter_mut() {
        // A variant right after a variant is in its only field.
        if matches!(step, RetStep::Variant(_) | RetStep::Qualified(_))
            && let Some(types) = payload.take()
        {
            ty = types.into_iter().next();
        }
        let next = match step {
            RetStep::Field(Member::Unnamed(index)) => {
                let field = match (payload.take(), ty.as_ref().map(peel)) {
                    (Some(types), _) => types.into_iter().nth(index.index as usize),
                    (None, Some(syn::Type::Tuple(tuple))) => {
                        tuple.elems.iter().nth(index.index as usize).cloned()
                    }
                    _ => None,
                };
                (field, None)
            }
            RetStep::Field(Member::Named(_)) => (None, None),
            RetStep::Qualified(_) => (None, None),
            RetStep::Variant(variant) => {
                let enum_path = match ty.as_ref().map(peel) {
                    Some(syn::Type::Path(type_path)) if type_path.qself.is_none() => {
                        type_path.path.clone()
                    }
                    _ => {
                        return Err(syn::Error::new(
                            variant.span(),
                            format!(
                                "Kani cannot tell the enum of the variant `{variant}` from the \
                                 function's result type here: name it with its enum, as in \
                                 `Enum::{variant}`"
                            ),
                        ));
                    }
                };
                let types = payload_types(&enum_path, variant);
                let mut path = enum_path;
                for segment in path.segments.iter_mut() {
                    segment.arguments = syn::PathArguments::None;
                }
                path.segments.push(syn::PathSegment::from(variant.clone()));
                *step = RetStep::Qualified(path);
                (None, types)
            }
        };
        (ty, payload) = next;
    }
    Ok(())
}

/// The payload types of `variant` of the enum type `ty` (a path with its generic arguments) where
/// the macro knows them: `Option<T>`'s `Some` holds `T`, `Result<T, E>`'s `Ok` and `Err` hold `T`
/// and `E`.
fn payload_types(ty: &syn::Path, variant: &Ident) -> Option<Vec<syn::Type>> {
    let last = ty.segments.last()?;
    let syn::PathArguments::AngleBracketed(args) = &last.arguments else { return None };
    let types: Vec<&syn::Type> = args
        .args
        .iter()
        .filter_map(|arg| match arg {
            syn::GenericArgument::Type(ty) => Some(ty),
            _ => None,
        })
        .collect();
    let field = match (last.ident.to_string().as_str(), variant.to_string().as_str()) {
        ("Option", "Some") | ("Result", "Ok") => types.first()?,
        ("Result", "Err") => types.get(1)?,
        _ => return None,
    };
    Some(vec![(*field).clone()])
}

/// The text of a field or tuple index.
fn member_text(member: &Member) -> String {
    match member {
        Member::Named(ident) => ident.to_string(),
        Member::Unnamed(index) => index.index.to_string(),
    }
}

/// A call of `kani::internal::footprint_mark` for `phase`.
pub fn mark(phase: u8) -> TokenStream2 {
    let phase = Literal::u8_suffixed(phase);
    quote!(kani::internal::footprint_mark(#phase);)
}

/// Whether `stmt` is the stub's start (`mark(MARK_START)`).
pub fn is_stub_start(stmt: &syn::Stmt) -> bool {
    let start: syn::Stmt = syn::parse2(mark(MARK_START)).unwrap();
    quote!(#stmt).to_string() == quote!(#start).to_string()
}

/// Whether `stmt` is the stub's tail (`Footprint::stub_tail`).
pub fn is_stub_tail(stmt: &syn::Stmt) -> bool {
    let syn::Stmt::Expr(Expr::Block(block), _) = stmt else { return false };
    block.block.stmts.first().is_some_and(|first| {
        quote!(#first).to_string() == {
            let tail = mark(MARK_TAIL);
            let parsed: syn::Stmt = syn::parse2(tail).unwrap();
            quote!(#parsed).to_string()
        }
    })
}

/// The canonical text of a place expression (`arg.f.g`, with dereferences, borrows, raw borrows
/// and parentheses removed), if it is one.
pub fn place_text(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Paren(inner) => place_text(&inner.expr),
        Expr::Group(inner) => place_text(&inner.expr),
        Expr::Reference(inner) => place_text(&inner.expr),
        Expr::RawAddr(inner) => place_text(&inner.expr),
        Expr::Cast(inner) => place_text(&inner.expr),
        Expr::Unary(syn::ExprUnary { op: syn::UnOp::Deref(_), expr, .. }) => place_text(expr),
        Expr::Field(field) => {
            let mut base = place_text(&field.base)?;
            base.push(member_text(&field.member));
            Some(base)
        }
        Expr::Path(path) if path.qself.is_none() && path.path.segments.len() == 1 => {
            Some(vec![path.path.segments[0].ident.to_string()])
        }
        Expr::Macro(mac) => {
            let last = mac.mac.path.segments.last()?.ident.to_string();
            if last == "addr_of" || last == "addr_of_mut" {
                place_text(&mac.mac.parse_body::<Expr>().ok()?)
            } else {
                None
            }
        }
        _ => None,
    }
}
