// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
//! Which bytes of a value are inside an `UnsafeCell`, as Miri's Tree Borrows finds them when it
//! retags a shared reference (`visit_freeze_sensitive` in Miri's `helpers.rs`): a value whose type
//! is `Freeze` has none; an `UnsafeCell`, a union or an enum with several variants that is not
//! `Freeze` is one cell as large as its value (Miri does not read memory to find a variant; an
//! unsized `UnsafeCell` ends where its slice's last element ends, rounded up to its alignment);
//! any other value is the union of its fields' (structs, tuples, closures, an enum with one
//! variant, in memory order) or elements' (arrays, and slices up to their length); and the value
//! behind a trait object is that of the type its vtable names. Every other byte is frozen, padding
//! among them: the bytes between fields, and those after an unsized value's last field (Miri: "the
//! part between the end_ptr and the end of the place is also frozen"). The
//! aliasing checks use it for the references whose cells a mask over the first 64 bytes cannot
//! describe (`check_aliasing`'s `Cells`), and the code generator for the vtables it builds
//! (`AliasingDynCellsHook`).

use rustc_abi::{FieldsShape, Variants};
use rustc_middle::ty::layout::{LayoutCx, TyAndLayout};
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};

/// The most ranges a layout may have (counting each run's inner ranges): past it, the checks keep
/// treating the referent's cells as unknown. The instrumentation compares the tracked byte's
/// index with each range's bounds at every retag of such a referent.
const MAX_CELL_RANGES: usize = 64;

/// `count` copies of a pattern `stride` bytes long, from offset `start` on, whose bytes in `inner`
/// (sorted, disjoint and non-adjacent `[lo, hi)` ranges inside `[0, stride)`) are inside an
/// `UnsafeCell`. A run with no `count` is the slice at the tail of an unsized value: one copy per
/// element of the slice, whose length is the metadata of the pointer to the value. The value's
/// bytes after it are its trailing padding, which is frozen.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CellRun {
    pub start: u64,
    pub stride: u64,
    pub count: Option<u64>,
    pub inner: Vec<(u64, u64)>,
}

impl CellRun {
    /// The run of the single range `[lo, hi)`.
    fn range(lo: u64, hi: u64) -> CellRun {
        CellRun { start: lo, stride: hi - lo, count: Some(1), inner: vec![(0, hi - lo)] }
    }

    /// The range this run is, if it is one: one copy, or copies that are cells throughout.
    pub fn as_range(&self) -> Option<(u64, u64)> {
        let whole = self.inner.as_slice() == [(0, self.stride)];
        match self.count {
            Some(1) if self.inner.len() == 1 => {
                Some((self.start + self.inner[0].0, self.start + self.inner[0].1))
            }
            Some(count) if whole => Some((self.start, self.start + self.stride * count)),
            _ => None,
        }
    }
}

/// Where a value's `UnsafeCell` bytes are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CellLayout {
    /// Nowhere.
    Freeze,
    /// In these runs, sorted by `start` and disjoint, of at most `MAX_CELL_RANGES` ranges in all.
    Runs(Vec<CellRun>),
    /// The value is a trait object: its vtable names the type whose cells they are.
    Dyn,
    /// The checks cannot describe them.
    Unknown,
}

/// The `UnsafeCell` bytes of a value of type `ty` (monomorphic).
pub fn cell_layout<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> CellLayout {
    let typing_env = TypingEnv::fully_monomorphized();
    if ty.is_freeze(tcx, typing_env) {
        return CellLayout::Freeze;
    }
    if ends_in_dyn_at_zero(tcx, ty) {
        return CellLayout::Dyn;
    }
    let Ok(layout) = tcx.layout_of(typing_env.as_query_input(ty)) else {
        return CellLayout::Unknown;
    };
    let mut walk = Walk { tcx, cx: LayoutCx::new(tcx, typing_env), runs: vec![] };
    if !walk.value(layout, 0) {
        return CellLayout::Unknown;
    }
    match normalize(walk.runs) {
        Some(runs) if runs.is_empty() => CellLayout::Freeze,
        Some(runs) => CellLayout::Runs(runs),
        None => CellLayout::Unknown,
    }
}

/// Whether `ty` is a trait object, or a struct whose fields before its last are zero-sized and whose
/// last field is such a type: the value behind the trait object then starts at offset 0, whatever
/// its alignment, and its cells are the value's. Not through an `UnsafeCell`: the whole value
/// behind the trait object is then a cell, which the vtable of its type does not say.
fn ends_in_dyn_at_zero<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let typing_env = TypingEnv::fully_monomorphized();
    match ty.kind() {
        ty::Dynamic(..) => true,
        ty::Adt(def, args) if def.is_struct() && !def.is_unsafe_cell() => {
            let fields = &def.non_enum_variant().fields;
            let Some((last, rest)) = fields.raw.split_last() else { return false };
            let tail = tcx.normalize_erasing_regions(typing_env, last.ty(tcx, *args));
            !tail.is_sized(tcx, typing_env)
                && rest.iter().all(|field| {
                    let field_ty = tcx.normalize_erasing_regions(typing_env, field.ty(tcx, *args));
                    tcx.layout_of(typing_env.as_query_input(field_ty))
                        .is_ok_and(|layout| layout.is_zst())
                })
                && ends_in_dyn_at_zero(tcx, tail)
        }
        _ => false,
    }
}

struct Walk<'tcx> {
    tcx: TyCtxt<'tcx>,
    cx: LayoutCx<'tcx>,
    runs: Vec<CellRun>,
}

impl<'tcx> Walk<'tcx> {
    /// Add the cells of the value `layout` at offset `base`; false if they cannot be described.
    fn value(&mut self, layout: TyAndLayout<'tcx>, base: u64) -> bool {
        let tcx = self.tcx;
        let ty = layout.ty;
        let typing_env = TypingEnv::fully_monomorphized();
        // An unsized value whose tail is not a slice: a trait object (or a foreign type) inside
        // another value, or in an `UnsafeCell`, where it starts and how far it reaches depend on
        // the alignment and size of the type its vtable names (a trait object at offset 0 outside
        // of cells is `ends_in_dyn_at_zero`'s). Before the `UnsafeCell` case, which covers its
        // whole value.
        if layout.is_unsized()
            && !matches!(
                tcx.struct_tail_for_codegen(ty, typing_env).kind(),
                ty::Slice(..) | ty::Str
            )
        {
            return false;
        }
        let is_unsafe_cell = matches!(ty.kind(), ty::Adt(def, _) if def.is_unsafe_cell());
        if is_unsafe_cell {
            return self.whole(layout, base);
        }
        if ty.is_freeze(tcx, typing_env) {
            return true;
        }
        if matches!(layout.fields, FieldsShape::Union(..))
            || matches!(layout.variants, Variants::Multiple { .. })
        {
            return self.whole(layout, base);
        }
        match &layout.fields {
            FieldsShape::Primitive => true,
            FieldsShape::Union(..) => unreachable!("handled above"),
            FieldsShape::Arbitrary { offsets, in_memory_order } => {
                in_memory_order.iter().all(|index| {
                    let field = layout.field(&self.cx, index.as_usize());
                    self.value(field, base + offsets[*index].bytes())
                })
            }
            FieldsShape::Array { stride, count } => {
                let elem = layout.field(&self.cx, 0);
                if elem.ty.is_freeze(tcx, typing_env) {
                    return true;
                }
                // The element's cells, as ranges inside one element.
                let mut inner_walk = Walk { tcx, cx: self.cx, runs: vec![] };
                if !inner_walk.value(elem, 0) {
                    return false;
                }
                let Some(inner) = normalize(inner_walk.runs).and_then(|runs| flatten(&runs)) else {
                    return false;
                };
                if inner.is_empty() {
                    return true;
                }
                let stride = stride.bytes();
                if stride == 0 {
                    return true;
                }
                // A slice (`count` 0 in an unsized layout): as many elements as its length.
                let count = if layout.is_unsized() { None } else { Some(*count) };
                if count == Some(0) {
                    return true;
                }
                self.runs.push(CellRun { start: base, stride, count, inner });
                true
            }
        }
    }

    /// The whole value `layout` at `base` is one `UnsafeCell`, as far as its size reaches. An
    /// unsized one (an `UnsafeCell`: unions and enums are sized) has a slice at its tail (`value`)
    /// and ends where the slice's last element ends, rounded up to the value's alignment: the
    /// bytes before the slice and a run of its elements, where the rounding adds no byte whatever
    /// the slice's length. Otherwise its size depends on the length in a way the runs do not
    /// describe.
    fn whole(&mut self, layout: TyAndLayout<'tcx>, base: u64) -> bool {
        if layout.is_unsized() {
            let Some((offset, stride)) = self.tail_slice(layout) else { return false };
            let align = layout.align.bytes();
            if offset % align != 0 || stride % align != 0 {
                return false;
            }
            if offset > 0 {
                self.runs.push(CellRun::range(base, base + offset));
            }
            if stride > 0 {
                self.runs.push(CellRun {
                    start: base + offset,
                    stride,
                    count: None,
                    inner: vec![(0, stride)],
                });
            }
            return true;
        }
        let size = layout.size.bytes();
        if size > 0 {
            self.runs.push(CellRun::range(base, base + size));
        }
        true
    }

    /// The offset of the slice at the tail of the unsized value `layout`, whose tail is a slice,
    /// and the slice's stride.
    fn tail_slice(&self, layout: TyAndLayout<'tcx>) -> Option<(u64, u64)> {
        let mut layout = layout;
        let mut offset = 0;
        loop {
            match &layout.fields {
                FieldsShape::Array { stride, .. } => return Some((offset, stride.bytes())),
                FieldsShape::Arbitrary { .. } => {
                    let index = (0..layout.fields.count())
                        .find(|index| layout.field(&self.cx, *index).is_unsized())?;
                    offset += layout.fields.offset(index).bytes();
                    layout = layout.field(&self.cx, index);
                }
                FieldsShape::Primitive | FieldsShape::Union(..) => return None,
            }
        }
    }
}

/// The runs sorted, with adjacent ranges merged, or `None` if they overlap or hold more than
/// `MAX_CELL_RANGES` ranges.
fn normalize(mut runs: Vec<CellRun>) -> Option<Vec<CellRun>> {
    runs.sort_by_key(|run| run.start);
    let mut out: Vec<CellRun> = vec![];
    for run in runs {
        if let (Some(last), Some((lo, hi))) = (out.last_mut(), run.as_range())
            && let Some((last_lo, last_hi)) = last.as_range()
        {
            if lo < last_hi {
                return None;
            }
            if lo == last_hi {
                *last = CellRun::range(last_lo, hi);
                continue;
            }
        }
        if let Some(last) = out.last() {
            let last_end = last.start + last.stride * last.count?;
            if run.start < last_end {
                return None;
            }
        }
        out.push(run.as_range().map_or(run, |(lo, hi)| CellRun::range(lo, hi)));
    }
    let ranges: usize = out.iter().map(|run| run.inner.len()).sum();
    (ranges <= MAX_CELL_RANGES).then_some(out)
}

/// The runs (normalized) as plain ranges, or `None` if a run repeats without end or they would
/// need more than `MAX_CELL_RANGES` ranges.
fn flatten(runs: &[CellRun]) -> Option<Vec<(u64, u64)>> {
    let mut ranges: Vec<(u64, u64)> = vec![];
    for run in runs {
        if let Some(range) = run.as_range() {
            ranges.push(range);
        } else {
            let count = run.count?;
            if count as usize * run.inner.len() > MAX_CELL_RANGES {
                return None;
            }
            for copy in 0..count {
                for (lo, hi) in &run.inner {
                    ranges.push((
                        run.start + copy * run.stride + lo,
                        run.start + copy * run.stride + hi,
                    ));
                }
            }
        }
        if ranges.len() > MAX_CELL_RANGES {
            return None;
        }
    }
    // Merge the adjacent ones (the runs are sorted and disjoint, so the ranges are too).
    let mut merged: Vec<(u64, u64)> = vec![];
    for (lo, hi) in ranges {
        match merged.last_mut() {
            Some((_, last_hi)) if *last_hi == lo => *last_hi = hi,
            _ => merged.push((lo, hi)),
        }
    }
    Some(merged)
}
