// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// The transition core of the watched-tag monitor of the aliasing checks (`-Z aliasing-checks`
// with `KANI_ALIASING_MONITOR=watched`).
//
// The tag-table monitor (`kani_aliasing_monitor!`) keeps, at the tracked byte, the permission of
// every tag and its ancestors. Tree Borrows checks each tag on its own: a tag's reaction to an
// access depends on its own permission and on whether the access comes from below it. So a run
// breaks the rules exactly when it breaks them for some tag, and a monitor that follows that tag
// reports it. This monitor follows four tags, its *slots*, chosen non-deterministically:
//
// - `W`, any tag: the only slot whose violations are reported;
// - `T`, a protected tag: the end of a protector is an access whose kind (read, write or none)
//   depends on the protected tag's own permission, so its effect on `W` is only known in the
//   run that also follows that tag;
// - `E1`, `E2`, tags that will be exposed: an access through a pointer created from an integer
//   depends on the permissions of every exposed tag, so the run must follow all of them (the
//   root of the allocation is followed without a slot: it is always Active).
//
// `T`, `E1` and `E2` are helpers: their state is updated like `W`'s, but a violation of their
// tag is reported by the run that follows that tag in `W`. A violation of a helper's tag changes
// nothing that run reports before it. The end of an exposure slot's protector is skipped like
// that of a tag no slot follows (the run that holds the tag in `T` applies it), so that nothing
// `W`'s checks depend on reads the exposure slots unless something is exposed.
//
// The code is written for symbolic execution: the state is symbolic as soon as a slot may be
// filled, so the functions avoid branches that would merge it (`watched_apply`,
// `watched_slot_fill`, `watched_end_protector` compute every field once), and test the flags that
// stay concrete (`exposed_values`, `tree_count == 0`) first.
//
// A slot is filled when its tag is created (a latch: once filled, it never changes), by a choice
// the wrapper passes in. A pointer carries, instead of a tag number, its *tag* below: the set of
// slots that are its ancestors (or itself), and what it is. There is no tag table, no bound on
// the number of tags, and no number to lose when tags go out of scope.
//
// The state of a slot is the tag-table monitor's state of a tag, as booleans. The functions are
// pure: the wrappers in `kani_aliasing_watched!` (`aliasing_watched.rs`) keep the state, make the
// choices, and stop the runs whose choices turn out inconsistent (`watched_expose`).
//
// Tags (`u8`), for pointers into the tracked allocation:
//
// - bits 0-3: `below`, the slots that are ancestors of the pointer or the pointer itself (bit 0
//   `W`, 1 `T`, 2 `E1`, 3 `E2`);
// - bits 4-7: `hi`. If `below` is not empty: 0 the pointer is no slot, `1 + k` it is slot `k`'s
//   own reference, `5 + k` it is a shared reference to the bytes of an `UnsafeCell` reborrowed
//   from slot `k` through such references only (Miri's `Cell` permission: accesses through it
//   act through slot `k`). Exposing such a `Cell` exposes the `Cell`, a tag of its own in Miri,
//   younger than slot `k`. With no wildcard tree created after slot `k`, it is older than a tree
//   exactly when slot `k` is, and its exposure exposes slot `k` (which counts as a candidate only
//   while its own permission allows the access, so this can only report more, never less).
//   Otherwise no slot of this monitor follows its age: it sets `many_exposed`, so that the
//   wildcard decisions that depend on it fail closed (the `k`-slot monitors follow it in an
//   exposure slot instead). If `below` is empty: 0 the root of
//   the allocation, `1 + i` a pointer of tree `i` that is no slot (tree 0 is the allocation's own
//   tree, the others the wildcard trees of references created from pointers with exposed
//   provenance). The tree of a pointer whose `below` is not empty is that of its slots.
// - `WATCHED_UNKNOWN_TAG` and `WATCHED_EXPOSED_TAG`, the tags of a pointer of unknown provenance
//   and of a pointer created from an integer, are the tag-table monitor's `UNKNOWN_TAG` and
//   `EXPOSED_TAG`, and `WATCHED_ROOT_TAG` its `ROOT_TAG`: the instrumentation passes the same
//   constants to both monitors. `WATCHED_OTHER_TAG` is the tag of the references into other
//   allocations (no access through them reaches the tracked byte). No other tag is above
//   `0xE0`.
//
// Invariants the functions rely on (they hold from `watched_initialize` on):
//
// - a slot that is not `chosen` has every field false or 0, and no tag has its bit;
// - `tree_count <= WATCHED_MAX_TREES`, and every slot's `tree <= tree_count` (so `tree == 0`
//   for every slot while `tree_count == 0`);
// - slot `k`'s `anc` contains `k`, only chosen slots, and only slots of its own tree; the tag of
//   slot `k`'s own reference has `below == anc` and `hi == 1 + k`;
// - the slots in the `below` of any tag are chosen and in one tree.
//
// The instrumentation guarantees, for the reduction to the tag-table monitor: the read that a
// retag performs comes before the retag; the protector ends of one return come one after the
// other, with no access between them, immediately before the return.
//
// Every function is exported as `__VERIFIER_kani_watched_*`, like the tag-table monitor's (see
// there): CBMC's contract instrumentation does not instrument them.

#[macro_export]
macro_rules! kani_aliasing_watched_monitor {
    () => {
        /// The slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_W: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_T: u8 = 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E1: u8 = 2;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E2: u8 = 3;
        /// The number of wildcard trees the monitor tells apart.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_MAX_TREES: u8 = 13;
        /// Every slot, as a mask.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ALL_SLOTS: u8 = 15;

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_TAG: u8 = 0;
        /// The tag of a `Cell` reborrowed from the root that no slot holds: the root's here (see
        /// `watched_expose`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_CELL_TAG: u8 = WATCHED_ROOT_TAG;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_TAG: u8 = u8::MAX;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_EXPOSED_TAG: u8 = u8::MAX - 1;
        /// The tag of a reference into an allocation other than the tracked one.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OTHER_TAG: u8 = 0xF0;

        /// Results of an access: the tag-table monitor's `ACCESS_*` codes, and one more.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OK: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_INVALIDATED: u8 = 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_WRITE_FROZEN: u8 = 2;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_PROTECTOR: u8 = 3;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_NOT_EXPOSED: u8 = 4;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN: u8 = 5;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_EXPOSED: u8 = 6;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_WILDCARD: u8 = 7;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_PROTECTED_DEALLOC: u8 = 8;
        /// More tags of the tracked allocation were exposed than the slots follow: accesses
        /// through pointers created from integers cannot be decided.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_MANY_EXPOSED: u8 = 9;

        /// The state of one watched tag at the tracked byte: the tag-table monitor's fields for
        /// one tag, as booleans.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct WatchedSlot {
            /// The slot is filled.
            pub chosen: bool,
            /// The slots that are ancestors of this one, itself included (bit `k`: slot `k`).
            pub anc: u8,
            /// Its tree: 0 for the allocation's own tree, `i` for the `i`-th wildcard tree.
            pub tree: u8,
            /// Tree Borrows' permission, as the tag-table monitor encodes it: not valid is
            /// Disabled; valid and frozen is Frozen; valid, active and not frozen is Active;
            /// otherwise Reserved, conflicted or interior-mutable per its fields.
            pub valid: bool,
            pub active: bool,
            pub frozen: bool,
            pub conflicted: bool,
            pub interior: bool,
            /// Protected (a reference or `Box` argument of a running function), strongly (a
            /// reference); its permission at the tracked byte is initialized (Miri's
            /// "accessed").
            pub protected: bool,
            pub strong: bool,
            pub initialized: bool,
            pub exposed: bool,
            /// The end of a protector that this run does not follow may have disabled it (see
            /// `watched_end_protector`).
            pub maybe_disabled: bool,
            /// No write to the tracked byte from the allocation's own tree since it was filled.
            pub since_write: bool,
            /// It was filled after some write to the tracked byte.
            pub after_write: bool,
        }

        /// The state of the slots at the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct WatchedState {
            pub tracked_object_id: usize,
            pub tracked_offset: usize,
            pub w: WatchedSlot,
            pub t: WatchedSlot,
            pub e1: WatchedSlot,
            pub e2: WatchedSlot,
            /// A write to the tracked byte happened.
            pub any_write: bool,
            /// The root of the tracked allocation was exposed.
            pub root_exposed: bool,
            /// A pointer into the tracked allocation whose tag is unknown was exposed.
            pub unknown_exposed: bool,
            /// A pointer created from an integer may exist.
            pub exposed_values: bool,
            /// A tag of the tracked allocation that no slot follows was exposed while `E1` and
            /// `E2` hold exposed tags, or a `Cell` whose age no slot follows was (see
            /// `watched_expose`).
            pub many_exposed: bool,
            /// The wildcard trees created so far, and for each the slots filled before its root
            /// was created: the slots older than every tag of the tree.
            pub tree_count: u8,
            pub tree_older: [u8; 14],
        }

        /// A slot that is not filled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == slot_empty_fn(),))]
        pub const fn watched_slot_empty() -> WatchedSlot {
            WatchedSlot {
                chosen: false,
                anc: 0,
                tree: 0,
                valid: false,
                active: false,
                frozen: false,
                conflicted: false,
                interior: false,
                protected: false,
                strong: false,
                initialized: false,
                exposed: false,
                maybe_disabled: false,
                since_write: false,
                after_write: false,
            }
        }

        /// The state before the harness chooses the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const fn watched_new() -> WatchedState {
            WatchedState {
                tracked_object_id: 0,
                tracked_offset: 0,
                w: watched_slot_empty(),
                t: watched_slot_empty(),
                e1: watched_slot_empty(),
                e2: watched_slot_empty(),
                any_write: false,
                root_exposed: false,
                unknown_exposed: false,
                exposed_values: false,
                many_exposed: false,
                tree_count: 0,
                tree_older: [0; 14],
            }
        }

        /// Track the byte at `offset` of object `obj`, with no slot filled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_initialize")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures winit_rel(*final(s), obj, offset),))]
        pub fn watched_initialize(s: &mut WatchedState, obj: usize, offset: usize) {
            s.tracked_object_id = obj;
            s.tracked_offset = offset;
            s.w = watched_slot_empty();
            s.t = watched_slot_empty();
            s.e1 = watched_slot_empty();
            s.e2 = watched_slot_empty();
            s.any_write = false;
            s.root_exposed = false;
            s.unknown_exposed = false;
            s.exposed_values = false;
            s.many_exposed = false;
            s.tree_count = 0;
            s.tree_older = [0; 14];
        }

        /// Whether the `size` bytes at `offset` of object `obj` contain the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_covers"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == wcovers_fn(*s, obj, offset, size),))]
        pub fn watched_covers(s: &WatchedState, obj: usize, offset: usize, size: usize) -> bool {
            s.tracked_object_id == obj
                && s.tracked_offset >= offset
                && s.tracked_offset - offset < size
        }

        /// The mask of the slots for which `w`, `t`, `e1`, `e2` hold.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_mask"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mask_fn(w, t, e1, e2),))]
        pub fn watched_mask(w: bool, t: bool, e1: bool, e2: bool) -> u8 {
            #[cfg(verus_keep_ghost)]
            proof! { lemma_mask_casts(w as u8, t as u8, e1 as u8, e2 as u8); }
            (w as u8) | ((t as u8) << 1) | ((e1 as u8) << 2) | ((e2 as u8) << 3)
        }

        /// The filled slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_chosen"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == chosen_fn(*s),))]
        pub fn watched_chosen(s: &WatchedState) -> u8 {
            watched_mask(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen)
        }

        /// The exposed slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_exposed"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == exposed_fn(*s),))]
        pub fn watched_exposed(s: &WatchedState) -> u8 {
            watched_mask(s.w.exposed, s.t.exposed, s.e1.exposed, s.e2.exposed)
        }

        /// The slots a skipped protector end may have disabled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_maybe_disabled")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == maybe_disabled_fn(*s),))]
        pub fn watched_maybe_disabled(s: &WatchedState) -> u8 {
            watched_mask(
                s.w.maybe_disabled,
                s.t.maybe_disabled,
                s.e1.maybe_disabled,
                s.e2.maybe_disabled,
            )
        }

        /// The slots in tree `i`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_tree_slots")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == tree_slots_fn(*s, i),))]
        pub fn watched_tree_slots(s: &WatchedState, i: u8) -> u8 {
            watched_mask(
                s.w.chosen & (s.w.tree == i),
                s.t.chosen & (s.t.tree == i),
                s.e1.chosen & (s.e1.tree == i),
                s.e2.chosen & (s.e2.tree == i),
            )
        }

        /// The slots whose ancestors meet `b`: with `b` a slot, its descendants and itself.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_holders"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == holders_fn(*s, b),))]
        pub fn watched_holders(s: &WatchedState, b: u8) -> u8 {
            watched_mask(
                s.w.chosen & (s.w.anc & b != 0),
                s.t.chosen & (s.t.anc & b != 0),
                s.e1.chosen & (s.e1.anc & b != 0),
                s.e2.chosen & (s.e2.anc & b != 0),
            )
        }

        /// The intersection of the ancestors of the slots in `c` (all slots if `c` is empty).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_paths_all")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == paths_all_fn(*s, c),))]
        pub fn watched_paths_all(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.w.anc } else { 15u8 })
                & (if c & 2 != 0 { s.t.anc } else { 15u8 })
                & (if c & 4 != 0 { s.e1.anc } else { 15u8 })
                & (if c & 8 != 0 { s.e2.anc } else { 15u8 })
        }

        /// The union of the ancestors of the slots in `c`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_paths_any")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == paths_any_fn(*s, c),))]
        pub fn watched_paths_any(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.w.anc } else { 0u8 })
                | (if c & 2 != 0 { s.t.anc } else { 0u8 })
                | (if c & 4 != 0 { s.e1.anc } else { 0u8 })
                | (if c & 8 != 0 { s.e2.anc } else { 0u8 })
        }

        /// The tree of the slots in `below` (not empty): they are all in one tree.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_tree")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == slot_tree_fn(*s, below),))]
        pub fn watched_slot_tree(s: &WatchedState, below: u8) -> u8 {
            if below & 1 != 0 {
                s.w.tree
            } else if below & 2 != 0 {
                s.t.tree
            } else if below & 4 != 0 {
                s.e1.tree
            } else {
                s.e2.tree
            }
        }

        /// The tree of the pointer tagged `tag` (a tag of the tracked allocation, at most
        /// `0xE0`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_tree_of"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == tree_of_fn(*s, tag),))]
        pub fn watched_tree_of(s: &WatchedState, tag: u8) -> u8 {
            if tag & 15 != 0 {
                watched_slot_tree(s, tag & 15)
            } else if tag >> 4 == 0 {
                0
            } else {
                (tag >> 4) - 1
            }
        }

        /// Whether the access breaks a rule for the slot `x`, which sees a local access if
        /// `local`, a foreign one if `foreign`: Tree Borrows' `local_step` and `foreign_step`
        /// failing, tested in the order of `monitor_apply`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_check")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == check_fn(*x, local, foreign, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_slot_check(
            x: &WatchedSlot,
            local: bool,
            foreign: bool,
            is_write: bool,
        ) -> u8 {
            // A foreign access does not change a Disabled tag.
            let foreign = foreign & x.valid;
            // A local access through a Disabled tag.
            let invalidated = local & !x.valid;
            let write_frozen = is_write & local & x.frozen;
            // A local write to a protected Reserved that saw a foreign read; a foreign write that
            // disables a protected initialized tag (protected tags are never interior-mutable);
            // a foreign read that disables a protected Active tag.
            let protector = (is_write & local & x.protected & x.conflicted)
                | (is_write & foreign & !(x.interior & !x.active) & x.protected & x.initialized)
                | (!is_write & foreign & x.protected & x.active & !x.frozen);
            if invalidated {
                WATCHED_INVALIDATED
            } else if write_frozen {
                WATCHED_WRITE_FROZEN
            } else if protector {
                WATCHED_PROTECTOR
            } else {
                WATCHED_OK
            }
        }

        /// The transition of the slot `x` for an access that is local to it if `local`, foreign
        /// if `foreign`, as `monitor_apply` computes it for one tag (when the access breaks no
        /// rule for it).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_step")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(x) == step_fn(*old(x), local, foreign, is_write),))]
        pub fn watched_slot_step(x: &mut WatchedSlot, local: bool, foreign: bool, is_write: bool) {
            let foreign = foreign & x.valid;
            // A foreign write disables everything but an interior-mutable Reserved.
            let disabled = is_write & foreign & !(x.interior & !x.active);
            // A foreign read makes a protected Reserved conflicted, and an Active Frozen.
            let conflicted = !is_write & foreign & x.protected & !x.active & !x.frozen;
            let frozen = !is_write & foreign & x.active;
            x.valid = x.valid & !disabled;
            x.active = x.active | (is_write & local);
            x.conflicted = x.conflicted | conflicted;
            x.frozen = x.frozen | frozen;
            x.initialized = x.initialized | local;
            // A slot accessed locally was not Disabled, or the run already broke a rule.
            x.maybe_disabled = x.maybe_disabled & !disabled & !local;
        }

        /// One access to the tracked byte: the slots in `local` see a local access, those in
        /// `foreign` a foreign one, the others none. Only `W`'s violations are reported; a failing
        /// access changes nothing.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_apply"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == apply_fn(*old(s), local, foreign, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_apply(s: &mut WatchedState, local: u8, foreign: u8, is_write: bool) -> u8 {
            let local_w = s.w.chosen & (local & 1 != 0);
            let foreign_w = s.w.chosen & (foreign & 1 != 0);
            let local_t = s.t.chosen & (local & 2 != 0);
            let foreign_t = s.t.chosen & (foreign & 2 != 0);
            let local_e1 = s.e1.chosen & (local & 4 != 0);
            let foreign_e1 = s.e1.chosen & (foreign & 4 != 0);
            let local_e2 = s.e2.chosen & (local & 8 != 0);
            let foreign_e2 = s.e2.chosen & (foreign & 8 != 0);
            let code = watched_slot_check(&s.w, local_w, foreign_w, is_write);
            // Written without a branch, so that symbolic execution does not merge the state:
            // a failing access changes nothing.
            let ok = code == WATCHED_OK;
            watched_slot_step(&mut s.w, local_w & ok, foreign_w & ok, is_write);
            watched_slot_step(&mut s.t, local_t & ok, foreign_t & ok, is_write);
            watched_slot_step(&mut s.e1, local_e1 & ok, foreign_e1 & ok, is_write);
            watched_slot_step(&mut s.e2, local_e2 & ok, foreign_e2 & ok, is_write);
            s.any_write = s.any_write | (is_write & ok);
            code
        }

        /// Whether the exposed slot `x` allows an access through a pointer created from an
        /// integer (Miri's `strongest_allowed_local_access`): any permission but Disabled for a
        /// read; neither Frozen nor a protected conflicted Reserved for a write.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_candidate")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == cand_fn(*x, is_write),))]
        pub fn watched_slot_candidate(x: &WatchedSlot, is_write: bool) -> bool {
            x.chosen & x.exposed & x.valid & !(is_write & (x.frozen | (x.protected & x.conflicted)))
        }

        /// The candidate slots of an access through a pointer created from an integer.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_candidates")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == cands_fn(*s, is_write),))]
        pub fn watched_candidates(s: &WatchedState, is_write: bool) -> u8 {
            watched_mask(
                watched_slot_candidate(&s.w, is_write),
                watched_slot_candidate(&s.t, is_write),
                watched_slot_candidate(&s.e1, is_write),
                watched_slot_candidate(&s.e2, is_write),
            )
        }

        /// A wildcard access to every tree but `own` (the slots of the source's tree), as
        /// `monitor_wildcard_masks` computes it on the slots, then the access itself: `local0`
        /// and `foreign0` are the source tree's own local and foreign slots. `older`, if
        /// `has_older`: the slots filled before the root of the source tree was created; without
        /// it, the access is through a pointer created from an integer. The root of the
        /// allocation, if exposed, is a candidate for every access (it is always Active), in the
        /// allocation's tree, older than every other tag, and below no slot.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_wildcard"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == wild_fn(*old(s), is_write, own, older, has_older, local0, foreign0), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_wildcard(
            s: &mut WatchedState,
            is_write: bool,
            own: u8,
            older: u8,
            has_older: bool,
            local0: u8,
            foreign0: u8,
        ) -> u8 {
            if s.many_exposed {
                return WATCHED_UNKNOWN_MANY_EXPOSED;
            }
            // An exposed slot may have been disabled by a protector end this run does not
            // follow: whether it is a candidate is unknown.
            if watched_maybe_disabled(s) & watched_exposed(s) & !own != 0 {
                return WATCHED_UNKNOWN_WILDCARD;
            }
            let chosen = watched_chosen(s);
            let cands = watched_candidates(s, is_write) & !own;
            let main = watched_tree_slots(s, 0);
            let main_cands = cands & main;
            let root = s.root_exposed;
            if main_cands == 0 && !root {
                return WATCHED_NOT_EXPOSED;
            }
            // From a wildcard tree, the access must be able to come from a candidate of the
            // allocation's tree older than the tree's root.
            if has_older && !root && main_cands & older == 0 {
                return WATCHED_NOT_EXPOSED;
            }
            let main_all = watched_paths_all(s, main_cands);
            let any = watched_paths_any(s, cands);
            // With the root a candidate, no slot is above every candidate.
            let main_local = if root { 0 } else { main_all & main & !own };
            // The slots younger than the source tree's root, which cannot be its ancestors.
            let above = if has_older { !older & 15 } else { 0 };
            if main_local & above != 0 {
                return WATCHED_NOT_EXPOSED;
            }
            let wild_local = main_local;
            let wild_foreign = chosen & !own & !main_local & (!any | above);
            let before_read = watched_candidates(s, false);
            let before_write = watched_candidates(s, true);
            let code = watched_apply(s, local0 | wild_local, foreign0 | wild_foreign, is_write);
            // Give up when the candidates outside the source tree changed (see
            // `monitor_wildcard_settle`).
            if code == WATCHED_OK
                && ((watched_candidates(s, false) ^ before_read)
                    | (watched_candidates(s, true) ^ before_write))
                    & !own
                    != 0
            {
                return WATCHED_UNKNOWN_WILDCARD;
            }
            code
        }

        /// If `wrote`, a write disabled every slot off its path: no protector end can disable
        /// the slots filled before it anymore.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_wrote"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(s) == wrote_fn(*old(s), wrote),))]
        pub fn watched_wrote(s: &mut WatchedState, wrote: bool) {
            watched_slot_wrote(&mut s.w, wrote);
            watched_slot_wrote(&mut s.t, wrote);
            watched_slot_wrote(&mut s.e1, wrote);
            watched_slot_wrote(&mut s.e2, wrote);
        }

        /// `watched_wrote` for one slot.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            ensures *final(x) == (WatchedSlot { since_write: old(x).since_write && !wrote, ..*old(x) }),
        ))]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_wrote")
        )]
        pub fn watched_slot_wrote(x: &mut WatchedSlot, wrote: bool) {
            x.since_write = x.since_write & !wrote;
        }

        /// An access to the tracked byte through the pointer tagged `tag`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_access"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == access_fn(*old(s), tag, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access(s: &mut WatchedState, tag: u8, is_write: bool) -> u8 {
            // `exposed_values` first: concrete for symbolic execution, it keeps this test
            // concrete in programs without pointers created from integers.
            if s.exposed_values & (tag == WATCHED_EXPOSED_TAG) {
                if s.unknown_exposed {
                    return WATCHED_UNKNOWN_EXPOSED;
                }
                return watched_wildcard(s, is_write, 0, 0, false, 0, 0);
            }
            // The unknown tag, a pointer created from an integer while none can exist, or a
            // reference into another allocation (which never reaches the tracked byte): no slot
            // sees the access. Written without a branch on the tag, which is symbolic as soon
            // as a slot may be filled.
            let known = tag <= 0xE0;
            let mask = if known { 15u8 } else { 0u8 };
            let below = tag & mask;
            // Testing `tree_count` first keeps the test concrete for symbolic execution when
            // no wildcard tree exists (the tag is symbolic as soon as a slot may be filled).
            if s.tree_count == 0 || !known || watched_tree_of(s, tag) == 0 {
                // Every slot not above the pointer sees a foreign access, those of the wildcard
                // trees included.
                let code = watched_apply(s, below, watched_chosen(s) & !below & mask, is_write);
                // The write disabled every slot off its path (but interior-mutable Reserved
                // ones): the end of a protector cannot disable them anymore.
                watched_wrote(s, known & (code == WATCHED_OK) & is_write);
                return if known { code } else { WATCHED_UNKNOWN };
            }
            if s.unknown_exposed {
                return WATCHED_UNKNOWN_EXPOSED;
            }
            let tree = watched_tree_of(s, tag);
            let own = watched_tree_slots(s, tree);
            let older = if tree < 14 { s.tree_older[tree as usize] } else { 0 };
            watched_wildcard(s, is_write, own, older, true, below, own & !below)
        }

        /// The tag of a shared reference to the bytes of an `UnsafeCell` reborrowed from the
        /// pointer tagged `parent`: accesses through it act through the slots of `parent`, and
        /// exposing it exposes what exposing `parent` exposes.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_cell_tag"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == cell_tag_fn(parent),))]
        pub fn watched_cell_tag(parent: u8) -> u8 {
            if parent & 15 != 0 && parent >> 4 >= 1 && parent >> 4 <= 4 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(parent >> 4u8 <= 4u8 ==> parent <= 0x4Fu8) by (bit_vector); }
                parent + 0x40
            } else {
                parent
            }
        }

        /// Fill the slot `x` with a new tag if `pick`, with the permission Miri's
        /// `NewPermission` gives it at the tracked byte (`retag_node`): `anc` its ancestors
        /// among the slots, itself included; `after_write` a write to the tracked byte happened
        /// before. Written without branches on `pick`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_fill")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(x) == fill_fn(*old(x), pick, anc, tree, covers, interior, is_shared, is_protected, is_strong, after_write),))]
        pub fn watched_slot_fill(
            x: &mut WatchedSlot,
            pick: bool,
            anc: u8,
            tree: u8,
            covers: bool,
            interior: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            after_write: bool,
        ) {
            #[cfg(verus_keep_ghost)]
            proof! { reveal(fill_fn); }
            *x = WatchedSlot {
                chosen: x.chosen | pick,
                anc: if pick { anc } else { x.anc },
                tree: if pick { tree } else { x.tree },
                valid: x.valid | pick,
                active: x.active & !pick,
                frozen: (pick & is_shared) | (!pick & x.frozen),
                conflicted: x.conflicted & !pick,
                interior: (pick & interior) | (!pick & x.interior),
                protected: (pick & is_protected) | (!pick & x.protected),
                strong: (pick & is_protected & is_strong) | (!pick & x.strong),
                initialized: (pick & covers) | (!pick & x.initialized),
                exposed: x.exposed & !pick,
                maybe_disabled: x.maybe_disabled & !pick,
                since_write: x.since_write | pick,
                after_write: (pick & after_write) | (!pick & x.after_write),
            };
        }

        /// If `grow`, a new wildcard tree, whose root is younger than the slots filled so far.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            requires !grow || old(s).tree_count < WATCHED_MAX_TREES,
            ensures newtree_rel(*old(s), *final(s), grow),
        ))]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_new_tree"))]
        pub fn watched_new_tree(s: &mut WatchedState, grow: bool) {
            if grow {
                s.tree_count = s.tree_count + 1;
                let older = watched_chosen(s);
                s.tree_older[(s.tree_count % 14) as usize] = older;
            }
        }

        /// `watched_slot_fill` on the four slots, slot `k` if `picks[k]`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            ensures fills_rel(*old(s), *final(s), pick_w, pick_t, pick_e1, pick_e2, anc, tree,
                covers, interior, is_shared, is_protected, is_strong, after_write),
        ))]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_fill_slots"))]
        pub fn watched_fill_slots(
            s: &mut WatchedState,
            pick_w: bool,
            pick_t: bool,
            pick_e1: bool,
            pick_e2: bool,
            anc: u8,
            tree: u8,
            covers: bool,
            interior: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            after_write: bool,
        ) {
            watched_slot_fill(&mut s.w, pick_w, anc, tree, covers, interior, is_shared, is_protected, is_strong, after_write);
            watched_slot_fill(&mut s.t, pick_t, anc, tree, covers, interior, is_shared, is_protected, is_strong, after_write);
            watched_slot_fill(&mut s.e1, pick_e1, anc, tree, covers, interior, is_shared, is_protected, is_strong, after_write);
            watched_slot_fill(&mut s.e2, pick_e2, anc, tree, covers, interior, is_shared, is_protected, is_strong, after_write);
        }

        /// Create a reference from a pointer tagged `parent` and return its tag, as
        /// `monitor_new_borrow` does (same parameters). `in_object`: the reference points into
        /// the tracked allocation. `choice`: the slot that the new tag fills if it is free (and,
        /// for `T`, the reference protected; for `E2`, `E1` filled): any other value fills none.
        ///
        /// The read access that creating a reference performs is checked separately, before.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_new_borrow")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures nb_rel(*old(s), *final(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, r),))]
        #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
        pub fn watched_new_borrow(
            s: &mut WatchedState,
            parent: u8,
            in_object: bool,
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            choice: u8,
        ) -> u8 {
            let wild = parent == WATCHED_EXPOSED_TAG;
            // A reference into another allocation: no access through it reaches the tracked
            // byte, and the end of its protector, if any, does not either.
            let other = (parent == WATCHED_OTHER_TAG) | !in_object;
            let unknown = ((parent > 0xE0) & !wild) | (wild & !s.exposed_values);
            // The byte is in the part of the referent whose permission is that of a type with
            // interior mutability.
            let cellish = if covers { in_cell } else { !freeze };
            // The `Cell` permission: no tag of its own (not modeled in a wildcard tree, as in
            // the tag-table monitor).
            let is_cell = is_shared & cellish;
            // `exposed_values` first: it is concrete for symbolic execution, and so then stays
            // `tree_count`, which every access tests.
            let new_tree = s.exposed_values & wild;
            let tree_full = new_tree & (s.tree_count >= WATCHED_MAX_TREES);
            let fresh = !other & !unknown & !is_cell & !tree_full;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost s0 = *s; }
            // A new wildcard tree.
            watched_new_tree(s, new_tree & fresh);
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost s_mid = *s; }
            let below = if new_tree { 0 } else { parent & 15 };
            // Without wildcard trees, every tag is in the allocation's own tree (a concrete
            // test for symbolic execution).
            let tree = if s.tree_count == 0 {
                0
            } else if new_tree {
                s.tree_count
            } else {
                watched_tree_of(s, parent)
            };
            let pick_w = fresh & (choice == WATCHED_W) & !s.w.chosen;
            let pick_t = fresh & (choice == WATCHED_T) & !s.t.chosen & is_protected;
            let pick_e1 = fresh & (choice == WATCHED_E1) & !s.e1.chosen;
            let pick_e2 = fresh & (choice == WATCHED_E2) & !s.e2.chosen & s.e1.chosen;
            let anc = below | watched_mask(pick_w, pick_t, pick_e1, pick_e2);
            // Miri gives a protected mutable reference the Reserved of a type without interior
            // mutability, so that `noalias` holds.
            let interior = !is_shared & cellish & !is_protected;
            let after = s.any_write;
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared,
                    is_protected, choice);
                assert(s.w == s0.w && s.t == s0.t && s.e1 == s0.e1 && s.e2 == s0.e2);
                assert(new_tree == p.new_tree && fresh == p.fresh && below == p.below);
                assert(tree == p.tree);
                assert(pick_w == p.pick_w && pick_t == p.pick_t && pick_e1 == p.pick_e1
                    && pick_e2 == p.pick_e2);
                assert(anc == p.anc && interior == p.interior && after == s0.any_write);
            }
            watched_fill_slots(
                s,
                pick_w,
                pick_t,
                pick_e1,
                pick_e2,
                anc,
                tree,
                covers,
                interior,
                is_shared,
                is_protected,
                is_strong,
                after,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_nb_state(s0, s_mid, *s, parent, in_object, covers, in_cell, freeze,
                    is_shared, is_protected, is_strong, choice, pick_w, pick_t, pick_e1, pick_e2,
                    anc, tree, interior, after);
            }
            if other {
                WATCHED_OTHER_TAG
            } else if unknown | (is_cell & wild) | tree_full {
                WATCHED_UNKNOWN_TAG
            } else if is_cell {
                watched_cell_tag(parent)
            } else if pick_w {
                0x10 | anc
            } else if pick_t {
                0x20 | anc
            } else if pick_e1 {
                0x30 | anc
            } else if pick_e2 {
                0x40 | anc
            } else if below != 0 {
                below
            } else {
                ((tree % 14) + 1) << 4
            }
        }

        /// Deallocating memory that contains the tracked byte through `tag`: a write access,
        /// then undefined behavior if `W` is strongly protected and initialized there.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_dealloc"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == dealloc_fn(*old(s), tag),))]
        pub fn watched_dealloc(s: &mut WatchedState, tag: u8) -> u8 {
            let code = watched_access(s, tag, true);
            if code != WATCHED_OK {
                return code;
            }
            if s.w.protected && s.w.strong && s.w.initialized {
                return WATCHED_PROTECTED_DEALLOC;
            }
            WATCHED_OK
        }

        /// A pointer created from an integer now exists.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_note_exposed")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(s) == (WatchedState { exposed_values: true, ..*old(s) }),))]
        pub fn watched_note_exposed(s: &mut WatchedState) {
            s.exposed_values = true;
        }

        /// Record that the pointer tagged `tag` was exposed; `in_tracked`: it points into the
        /// tracked allocation. Returns false if the choices of this run cannot follow every
        /// exposed tag although another run's can: the exposed tag is no slot while `E1` or `E2`
        /// is free or holds a tag not exposed yet. The run that put this tag in that slot
        /// instead makes the same choices otherwise, so the caller stops this one.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_expose"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == expose_fn(*old(s), tag, in_tracked),))]
        #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
        pub fn watched_expose(s: &mut WatchedState, tag: u8, in_tracked: bool) -> bool {
            if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
                true
            } else if tag > 0xE0 {
                if in_tracked {
                    s.unknown_exposed = true;
                }
                true
            } else {
                let below = tag & 15;
                let hi = tag >> 4;
                if below == 0 && hi == 0 {
                    // The root, or a `Cell` reborrowed from it, which has the root's tag here. A
                    // `Cell` is younger than the wildcard trees created before it: if one exists,
                    // the exposed tag may not be older than them, which the decisions of
                    // accesses from those trees depend on (Miri's `max_local_tag`), so they fail
                    // closed. Exposed with no wildcard tree yet, it is older than every tree.
                    if in_tracked {
                        if !s.root_exposed && s.tree_count != 0 {
                            s.many_exposed = true;
                        }
                        s.root_exposed = true;
                    }
                    true
                } else if below != 0 && hi >= 1 && hi <= 8 {
                    // Slot `k`'s own reference, or a `Cell` reborrowed from it, a tag of its own
                    // that is younger than the slot (see the tag layout above).
                    let k = if hi <= 4 { hi - 1 } else { hi - 5 };
                    let older = if s.tree_count == 0 {
                        0
                    } else {
                        s.tree_older[(s.tree_count % 14) as usize]
                    };
                    // The own reference, or a `Cell` with no wildcard tree created after slot `k`:
                    // slot `k` is exposed.
                    if (hi <= 4) | (older & (1u8 << k) == 0) {
                        watched_slot_expose(&mut s.w, k == WATCHED_W);
                        watched_slot_expose(&mut s.t, k == WATCHED_T);
                        watched_slot_expose(&mut s.e1, k == WATCHED_E1);
                        watched_slot_expose(&mut s.e2, k == WATCHED_E2);
                    } else if in_tracked {
                        s.many_exposed = true;
                    }
                    true
                } else if !in_tracked {
                    true
                } else if !(s.e1.chosen && s.e1.exposed) || !(s.e2.chosen && s.e2.exposed) {
                    false
                } else {
                    s.many_exposed = true;
                    true
                }
            }
        }

        /// Slot `x` is exposed if `yes`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            ensures *final(x) == (WatchedSlot { exposed: old(x).exposed || yes, ..*old(x) }),
        ))]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_expose")
        )]
        pub fn watched_slot_expose(x: &mut WatchedSlot, yes: bool) {
            x.exposed = x.exposed | yes;
        }

        /// If `skipped`, a protector end that this run does not follow may be a write, foreign
        /// to the slots that are not above the protected pointer (`above`): record the slot `x`
        /// as maybe disabled if such a write would disable it and no earlier write did. A slot of
        /// a wildcard tree is recorded whenever the end may change it (valid, not an
        /// interior-mutable Reserved): the facts that bound the change hold in the allocation's
        /// tree only.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_skip_end")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(x) == skip_end_fn(*old(x), skipped, above),))]
        pub fn watched_slot_skip_end(x: &mut WatchedSlot, skipped: bool, above: bool) {
            x.maybe_disabled = x.maybe_disabled
                | (skipped
                    & x.chosen
                    & x.since_write
                    & x.after_write
                    & x.valid
                    & !x.initialized
                    & !(x.interior & !x.active)
                    & !above)
                | (skipped & x.chosen & (x.tree != 0) & x.valid & !(x.interior & !x.active));
        }

        /// The skipped-end bookkeeping of `watched_end_protector` on the four slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            ensures *final(s) == skips_fn(*old(s), skipped, below),
        ))]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_end_skips"))]
        pub fn watched_end_skips(s: &mut WatchedState, skipped: bool, below: u8) {
            watched_slot_skip_end(&mut s.w, skipped, below & 1 != 0);
            watched_slot_skip_end(&mut s.t, skipped, below & 2 != 0);
            watched_slot_skip_end(&mut s.e1, skipped, below & 4 != 0);
            watched_slot_skip_end(&mut s.e2, skipped, below & 8 != 0);
        }

        /// The slots whose protector ends stop being protected.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            ensures *final(s) == unprotects_fn(*old(s), is_w, is_t, is_e1, is_e2),
        ))]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_end_unprotect")
        )]
        pub fn watched_end_unprotect(s: &mut WatchedState, is_w: bool, is_t: bool, is_e1: bool, is_e2: bool) {
            watched_slot_unprotect(&mut s.w, is_w);
            watched_slot_unprotect(&mut s.t, is_t);
            watched_slot_unprotect(&mut s.e1, is_e1);
            watched_slot_unprotect(&mut s.e2, is_e2);
        }

        /// The end of the slot `x`'s protector if `end`: it stops being protected (and so
        /// conflicted).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_unprotect")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(x) == unprotect_fn(*old(x), end),))]
        pub fn watched_slot_unprotect(x: &mut WatchedSlot, end: bool) {
            x.protected = x.protected & !end;
            x.strong = x.strong & !end;
            x.conflicted = x.conflicted & !end;
        }

        /// The wildcard-tree slots that the end of a protector whose subtree has the exposed
        /// slots `mine` skips: the trees whose root is younger than the oldest of them, which
        /// may hang below it (Miri's `min_exposed_child`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_skipped"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == skipped_fn(*s, mine),))]
        pub fn watched_skipped(s: &WatchedState, mine: u8) -> u8 {
            watched_mask(
                s.w.chosen && s.w.tree != 0 && s.tree_older[(s.w.tree % 14) as usize] & mine != 0,
                s.t.chosen && s.t.tree != 0 && s.tree_older[(s.t.tree % 14) as usize] & mine != 0,
                s.e1.chosen
                    && s.e1.tree != 0
                    && s.tree_older[(s.e1.tree % 14) as usize] & mine != 0,
                s.e2.chosen
                    && s.e2.tree != 0
                    && s.tree_older[(s.e2.tree % 14) as usize] & mine != 0,
            )
        }

        /// `watched_access`, `watched_new_borrow` and `watched_dealloc` with the compiler's hint
        /// that the tag may be `EXPOSED_TAG` (see `kani_aliasing_watched!`), which this version
        /// does not use.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_access_hint"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access_hint(s: &mut WatchedState, tag: u8, is_write: bool, _may_wild: bool) -> u8 {
            watched_access(s, tag, is_write)
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_new_borrow_hint")
        )]
        pub fn watched_new_borrow_hint(
            s: &mut WatchedState,
            parent: u8,
            in_object: bool,
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            choice: u8,
            _may_wild: bool,
        ) -> u8 {
            watched_new_borrow(
                s,
                parent,
                in_object,
                covers,
                in_cell,
                freeze,
                is_shared,
                is_protected,
                is_strong,
                choice,
            )
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_dealloc_hint"))]
        pub fn watched_dealloc_hint(s: &mut WatchedState, tag: u8, _may_wild: bool) -> u8 {
            watched_dealloc(s, tag)
        }

        /// A copy of the slot `x`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_slot_copy"))]
        pub fn watched_slot_copy(x: &WatchedSlot) -> WatchedSlot {
            WatchedSlot {
                chosen: x.chosen,
                anc: x.anc,
                tree: x.tree,
                valid: x.valid,
                active: x.active,
                frozen: x.frozen,
                conflicted: x.conflicted,
                interior: x.interior,
                protected: x.protected,
                strong: x.strong,
                initialized: x.initialized,
                exposed: x.exposed,
                maybe_disabled: x.maybe_disabled,
                since_write: x.since_write,
                after_write: x.after_write,
            }
        }

        /// A copy of the state `s`: the state where a loop with a contract starts, which the
        /// loop head and the check where each iteration ends compare with.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_copy"))]
        pub fn watched_copy(s: &WatchedState) -> WatchedState {
            WatchedState {
                tracked_object_id: s.tracked_object_id,
                tracked_offset: s.tracked_offset,
                w: watched_slot_copy(&s.w),
                t: watched_slot_copy(&s.t),
                e1: watched_slot_copy(&s.e1),
                e2: watched_slot_copy(&s.e2),
                any_write: s.any_write,
                root_exposed: s.root_exposed,
                unknown_exposed: s.unknown_exposed,
                exposed_values: s.exposed_values,
                many_exposed: s.many_exposed,
                tree_count: s.tree_count,
                tree_older: s.tree_older,
            }
        }

        /// The slot `x` at the head of a loop with a contract, where CBMC starts an arbitrary
        /// iteration, from `e`, the slot where the loop started: the tag-table monitor's
        /// `monitor_loop_head` for one tag.
        ///
        /// A slot filled where the loop started keeps its tag, its ancestors, its tree and its
        /// protector (a protected slot belongs to a frame that outlives the loop), and gets a
        /// permission that later transitions can reach from its permission in `e`: valid only
        /// goes away, Reserved becomes Active, Active becomes Frozen, a protected Reserved
        /// becomes conflicted, and the permission becomes initialized. `local`: every access of
        /// the loop is local to the slot, so it stays valid, Frozen only if it was, conflicted
        /// only if it was. `writer`: every write of the loop is local to it, so it stays valid.
        /// `may_activate`: a write of the loop may be local to it; otherwise it does not become
        /// Active, and if it is a Reserved slot with interior mutability it stays valid too (no
        /// foreign access changes it). The `v_*` are the nondeterministic choices. Returns whether
        /// they give a permission of the tag-table monitor's form, which the caller assumes.
        ///
        /// A slot that was not filled where the loop started is not filled at the head either,
        /// even if an earlier iteration filled it: a tag an iteration creates is unreachable at
        /// the next head (the tags of the pointers the loop writes are unknown there, and the
        /// tags stored in memory are forgotten), and unprotected (the protectors an iteration
        /// creates end in it). Such a slot never fails again, and the run that leaves it free
        /// until a later iteration is one of the runs. See `watched_loop_head`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_loop_head")
        )]
        pub fn watched_slot_loop_head(
            x: &mut WatchedSlot,
            e: &WatchedSlot,
            local: bool,
            writer: bool,
            may_activate: bool,
            init_ok: bool,
            v_valid: bool,
            v_active: bool,
            v_frozen: bool,
            v_conflicted: bool,
            v_initialized: bool,
        ) -> bool {
            let keep = e.chosen;
            // A Reserved slot with interior mutability that no write of the loop is local to
            // (`rim`, read from `e` only) stays valid: a foreign write leaves it as it is, and only
            // a local write, which makes it Active, lets a later foreign write disable it.
            // `watched_slot_loop_latch` fails an iteration that disables it.
            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let valid = keep & e.valid & (v_valid | writer | local | rim);
            let active = keep & (e.active | (v_active & may_activate));
            let frozen = keep & (e.frozen | (v_frozen & !local));
            let conflicted = keep & (e.conflicted | (v_conflicted & e.protected & !local));
            let initialized = keep & (e.initialized | (v_initialized & (init_ok | !e.protected)));
            *x = WatchedSlot {
                chosen: e.chosen,
                anc: e.anc,
                tree: e.tree,
                valid,
                active,
                frozen,
                conflicted,
                interior: e.interior,
                protected: e.protected,
                strong: e.strong,
                initialized,
                exposed: e.exposed,
                maybe_disabled: e.maybe_disabled,
                since_write: e.since_write,
                after_write: e.after_write,
            };
            // A tag becomes Frozen only from Active, an interior-mutable Reserved never does, a
            // conflicted tag is Reserved, and an Active one is initialized (`monitor_loop_head`).
            !(frozen & !e.frozen & !active)
                & !(frozen & e.interior & !active)
                & !(conflicted & (active | frozen))
                & !(active & !initialized)
        }

        /// The state at the head of a loop with a contract, from `e`, the state where the loop
        /// started: every slot as `watched_slot_loop_head` gives it (bit `k` of `common`,
        /// `writers`, `may_activate` and of each `v_*` mask is slot `k`). Returns whether the
        /// choices are consistent, which the caller assumes.
        ///
        /// The other fields are those of `e`, but `unknown_exposed`, which may have become true:
        /// an earlier iteration may have exposed tags that the slots do not hold at the head
        /// (a slot's `exposed` and `root_exposed` are those of `e`), so the state at the head
        /// may not know every exposed tag. Every access through a pointer created from an
        /// integer then has a run in which it fails as undecided, as in the tag-table monitor.
        /// `exposed_values`, `tree_count` and `tree_older` are those of `e`: a pointer created
        /// from an integer, or a reference into a wildcard tree, that an earlier iteration
        /// created is unknown at the head, and the iteration that creates one first records it.
        /// The bookkeeping of skipped protector ends (`any_write`, `maybe_disabled`,
        /// `since_write`, `after_write`) only decides when an access through a pointer created
        /// from an integer fails as undecided; such an access already has a run that does.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_loop_head"))]
        pub fn watched_loop_head(
            s: &mut WatchedState,
            e: &WatchedState,
            common: u8,
            writers: u8,
            may_activate: u8,
            inits: u8,
            v_valid: u8,
            v_active: u8,
            v_frozen: u8,
            v_conflicted: u8,
            v_initialized: u8,
            v_unknown_exposed: bool,
        ) -> bool {
            let ok_w = watched_slot_loop_head(
                &mut s.w,
                &e.w,
                common & 1 != 0,
                writers & 1 != 0,
                may_activate & 1 != 0,
                inits & 1 != 0,
                v_valid & 1 != 0,
                v_active & 1 != 0,
                v_frozen & 1 != 0,
                v_conflicted & 1 != 0,
                v_initialized & 1 != 0,
            );
            let ok_t = watched_slot_loop_head(
                &mut s.t,
                &e.t,
                common & 2 != 0,
                writers & 2 != 0,
                may_activate & 2 != 0,
                inits & 2 != 0,
                v_valid & 2 != 0,
                v_active & 2 != 0,
                v_frozen & 2 != 0,
                v_conflicted & 2 != 0,
                v_initialized & 2 != 0,
            );
            let ok_e1 = watched_slot_loop_head(
                &mut s.e1,
                &e.e1,
                common & 4 != 0,
                writers & 4 != 0,
                may_activate & 4 != 0,
                inits & 4 != 0,
                v_valid & 4 != 0,
                v_active & 4 != 0,
                v_frozen & 4 != 0,
                v_conflicted & 4 != 0,
                v_initialized & 4 != 0,
            );
            let ok_e2 = watched_slot_loop_head(
                &mut s.e2,
                &e.e2,
                common & 8 != 0,
                writers & 8 != 0,
                may_activate & 8 != 0,
                inits & 8 != 0,
                v_valid & 8 != 0,
                v_active & 8 != 0,
                v_frozen & 8 != 0,
                v_conflicted & 8 != 0,
                v_initialized & 8 != 0,
            );
            s.tracked_object_id = e.tracked_object_id;
            s.tracked_offset = e.tracked_offset;
            s.any_write = e.any_write;
            s.root_exposed = e.root_exposed;
            s.unknown_exposed = e.unknown_exposed | v_unknown_exposed;
            s.exposed_values = e.exposed_values;
            s.many_exposed = e.many_exposed;
            s.tree_count = e.tree_count;
            s.tree_older = e.tree_older;
            ok_w & ok_t & ok_e1 & ok_e2
        }

        /// Where an iteration of a loop with a contract ends: whether the slot `x`, which was `e`
        /// where the loop started, kept what `watched_slot_loop_head` assumed of it (the tag-table
        /// monitor's `monitor_loop_latch`, `monitor_loop_valid` and `monitor_loop_reserved` for
        /// one tag): if `local`, its permission in `e`, or Active from a Reserved that was not
        /// conflicted; if `writer`, or a Reserved slot with interior mutability that is not
        /// `may_activate`, valid if it was; if not `may_activate`, Reserved or Disabled if it was
        /// Reserved. A slot not filled in `e` is not checked.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_slot_loop_latch")
        )]
        pub fn watched_slot_loop_latch(
            x: &WatchedSlot,
            e: &WatchedSlot,
            local: bool,
            writer: bool,
            may_activate: bool,
            init_ok: bool,
        ) -> bool {
            let x_active = x.valid & !x.frozen & x.active;
            let x_same_reserved = x.valid
                & !x.frozen
                & !x.active
                & (x.conflicted == e.conflicted)
                & (x.interior == e.interior);
            let keep = (!e.valid & !x.valid)
                | (e.valid & e.frozen & x.valid & x.frozen)
                | (e.valid & !e.frozen & e.active & x_active)
                | (e.valid & !e.frozen & !e.active & (x_same_reserved | (!e.conflicted & x_active)));
            // The head kept valid the writers and the Reserved slots with interior mutability that no
            // write of the loop is local to (`rim`, from `e` only, as `watched_slot_loop_head`).
            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let lost = (writer | rim) & e.valid & !x.valid;
            let activated =
                !may_activate & e.valid & !e.frozen & !e.active & x.valid & (x.frozen | x.active);
            // A protected slot no access of the loop at the tracked byte is local to does not
            // become initialized (`watched_slot_loop_head`).
            let inited = !init_ok & e.protected & !e.initialized & x.initialized;
            !e.chosen | ((!local | keep) & !lost & !activated & !inited)
        }

        /// Where an iteration of a loop with a contract ends: whether every slot kept what
        /// `watched_loop_head` assumed of it, from `e`, the state where the loop started.
        /// `watched_loop_head` covers every state that iterations reach only if this holds at
        /// the end of every iteration; the caller fails as undecided when it does not.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_loop_latch"))]
        pub fn watched_loop_latch(
            s: &WatchedState,
            e: &WatchedState,
            common: u8,
            writers: u8,
            may_activate: u8,
            inits: u8,
        ) -> bool {
            watched_slot_loop_latch(
                &s.w,
                &e.w,
                common & 1 != 0,
                writers & 1 != 0,
                may_activate & 1 != 0,
                inits & 1 != 0,
            ) & watched_slot_loop_latch(
                &s.t,
                &e.t,
                common & 2 != 0,
                writers & 2 != 0,
                may_activate & 2 != 0,
                inits & 2 != 0,
            ) & watched_slot_loop_latch(
                &s.e1,
                &e.e1,
                common & 4 != 0,
                writers & 4 != 0,
                may_activate & 4 != 0,
                inits & 4 != 0,
            ) & watched_slot_loop_latch(
                &s.e2,
                &e.e2,
                common & 8 != 0,
                writers & 8 != 0,
                may_activate & 8 != 0,
                inits & 8 != 0,
            )
        }

        /// The `usable` clause of a loop with a contract for the pointer tagged `tag`, a pointer
        /// of the tracked allocation that the loop does not reassign and that code after the
        /// loop accesses (a write if `is_write`): `WATCHED_OK` if the access is allowed in `s`
        /// or was not in `e`, the state where the loop started; otherwise the result the access
        /// would have in `s`. Only `W` is checked, as for every access. The permissions that make
        /// the access fail (Disabled, Frozen, a protected conflicted Reserved, whose protector
        /// outlives the loop) never come back, so once the clause fails in an iteration, the
        /// access after the loop fails too.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watched_loop_usable"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_loop_usable(s: &WatchedState, e: &WatchedState, tag: u8, is_write: bool) -> u8 {
            // A pointer of the allocation's own tree (concrete tests first, as in
            // `watched_access`).
            let main = if s.tree_count == 0 {
                tag <= 0xE0
            } else {
                tag <= 0xE0 && watched_tree_of(s, tag) == 0
            };
            let in_w = main & (tag & 1 != 0) & e.w.chosen;
            let was = watched_slot_check(&e.w, true, false, is_write);
            let now = watched_slot_check(&s.w, true, false, is_write);
            if in_w & (was == WATCHED_OK) { now } else { WATCHED_OK }
        }

        /// The slots that the loop's accesses through the pointer tagged `tag` do not let keep
        /// their permission, as `aliasing_loop_root_tag` computes them for the tag-table
        /// monitor: `None` if the tag is no tag of the allocation's own tree (a pointer created
        /// from an integer, or a reference of a wildcard tree: its accesses may be foreign to any
        /// slot), else `below`, the slots its accesses are local to.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_loop_root_below")
        )]
        pub fn watched_loop_root_below(s: &WatchedState, tag: u8) -> u8 {
            // 16 for "any slot": not a mask of the four slots.
            if tag > 0xE0 {
                16
            } else if s.tree_count != 0 && watched_tree_of(s, tag) != 0 {
                16
            } else {
                tag & 15
            }
        }

        /// The protector of the argument tagged `tag` ends, as `monitor_end_protector` computes
        /// it on the slots, and the argument stops being protected. Only the end of a slot's
        /// protector is applied: the kind of the access (a write if the protected tag is
        /// Active, a read if it is otherwise initialized, none) is unknown for another tag, and
        /// the run that follows that tag in `T` applies it.
        ///
        /// Skipping that access only leaves the slots more permissive, except in one way that
        /// matters for exposed slots: a write can disable a slot that is not initialized and
        /// was filled after the protected tag was written (a write disables every slot off its
        /// path). Such slots are recorded in `maybe_disabled`; an access through a pointer
        /// created from an integer then gives up if one of them is exposed. (A read end also
        /// makes a protected Reserved sibling conflicted, but that sibling's own end follows
        /// with no access in between, and unprotects it.)
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watched_end_protector")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == end_fn(*old(s), tag),))]
        #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
        pub fn watched_end_protector(s: &mut WatchedState, tag: u8) -> u8 {
            // The unknown tag, a pointer created from an integer, or a reference into another
            // allocation: nothing (without a branch on the tag, which is symbolic).
            let known = tag <= 0xE0;
            let below = if known { tag & 15 } else { 0 };
            let hi = if known { tag >> 4 } else { 0 };
            // Slot `hi - 1`'s own reference.
            let is_slot = (below != 0) & (hi >= 1) & (hi <= 4);
            // No slot, or an exposure slot: the end is skipped. The run that follows the tag in
            // `T` applies it (`T` may hold an exposed tag), and skipping it keeps the exposure
            // slots out of `W`'s checks when nothing is exposed. (The root and `Cell`s are not
            // protected.)
            let skipped =
                ((below != 0) & (hi == 0)) | ((below == 0) & (hi != 0)) | (is_slot & (hi >= 3));
            watched_end_skips(s, skipped, below);
            let is_w = is_slot & (hi == 1);
            let is_t = is_slot & (hi == 2);
            let is_e1 = is_slot & (hi == 3);
            let is_e2 = is_slot & (hi == 4);
            let bit = watched_mask(is_w, is_t, false, false);
            // The protector-end access happens if the slot is protected and its permission at
            // the tracked byte initialized; it is a write if the slot is Active.
            let applies = (is_w & s.w.protected & s.w.initialized & s.w.valid)
                | (is_t & s.t.protected & s.t.initialized & s.t.valid);
            let is_write = (is_w & s.w.active & !s.w.frozen) | (is_t & s.t.active & !s.t.frozen);
            let anc = if is_w {
                s.w.anc
            } else if is_t {
                s.t.anc
            } else {
                0
            };
            let chosen = watched_chosen(s);
            // Tests on `tree_count` first: they are concrete for symbolic execution while no
            // wildcard tree exists.
            let wild_slots = if s.tree_count == 0 { 0 } else { chosen & !watched_tree_slots(s, 0) };
            // A protected tag of a wildcard tree: as in the tag-table monitor, the access would
            // be a wildcard access to the other trees.
            let in_wild_tree = applies & (bit & wild_slots != 0);
            // An exposed tag no slot follows may be in the subtree, which decides the skipped
            // wildcard trees.
            let many = applies & !in_wild_tree & s.many_exposed & (wild_slots != 0);
            let descendants = watched_holders(s, bit) & !bit;
            let mine = (descendants | bit) & watched_exposed(s);
            let skip = if (wild_slots != 0) & (mine != 0) { watched_skipped(s, mine) } else { 0 };
            let go = applies & !in_wild_tree & !many;
            let local = if go { anc } else { 0 };
            let foreign = if go { chosen & !anc & !descendants & !skip } else { 0 };
            let code = watched_apply(s, local, foreign, go & is_write);
            // The function returns: the argument stops being protected (and so conflicted).
            watched_end_unprotect(s, is_w, is_t, is_e1, is_e2);
            if in_wild_tree {
                WATCHED_UNKNOWN_WILDCARD
            } else if many {
                WATCHED_UNKNOWN_MANY_EXPOSED
            } else {
                code
            }
        }
    };
}
