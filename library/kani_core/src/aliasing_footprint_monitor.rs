// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// Pure functions of the watched-tag monitor that footprint contracts need (`#[kani::footprint]`,
// `kani_aliasing_footprint!`): the state of the most general caller, the tags of its pointer
// arguments, the order between two states that the proof of a footprint checks, and the test for
// wildcard accesses. They are expanded in the module of the mask monitor
// (`kani_aliasing_watched_monitor_m!`), whose `WatchedState` they read, and are deterministic: the
// nondeterministic values are parameters, as for the monitor's own transitions.
//
// Permissions of a slot, from its bits (as in `watched_apply`): Disabled is `!valid`; Frozen is
// `valid & frozen` (an Active slot that a foreign read froze keeps its `active` bit); Active is
// `valid & !frozen & active`; otherwise Reserved, interior-mutable if `interior`, conflicted if
// `conflicted`.

#[macro_export]
macro_rules! kani_aliasing_footprint_monitor {
    () => {
        /// Whether, for every slot in `m`, the node of `new` is at or below the node of `old` in
        /// the order of the UB-dominance relation (`dom` in the Verus proof): every sequence of
        /// events that is undefined behavior from `old` is undefined behavior from `new`, so a
        /// state whose slots are all at or below another's reports every violation the other one
        /// reports. It is
        /// Verus' `loop_le` on the permission fields (the permission is the same or lower, a
        /// conflicted Reserved only becomes Disabled, a newly Frozen node is initialized, an
        /// initialized protected node stays initialized, the protector is the same), plus two
        /// conditions for protected nodes: a node that is not Frozen does not become Frozen, and
        /// an initialized node that is not Disabled does not become Disabled (both changes are
        /// undefined behavior under a protector). Checked exhaustively on the node states of a
        /// Tree Borrows model.
        ///
        /// The initialized bit of an unprotected node is not compared: the monitor's transitions
        /// read it only under a protector (a foreign access to a protected initialized node, the
        /// deallocation under a strong protector, the implicit access of a protector's end; the
        /// head of a loop with a contract also requires an Active node to be initialized, which
        /// every state the monitor reaches meets), and in the bookkeeping of a skipped protector
        /// end (`watched_end_protector`), where a slot without the bit may become
        /// `maybe_disabled`, a bit that only makes a wildcard access through an exposed slot
        /// undecided (`watched_wildcard`). So a node without the bit, the footprint's here, can
        /// only make more wildcard accesses fail as undecided than the body's node (and after a
        /// footprint stub or inside a proof, every wildcard access fails as undecided anyway). An
        /// unprotected slot never becomes protected with its bit: only the new borrow that fills a
        /// free slot sets a protector, and it sets the slot's initialized bit anew from the
        /// borrow's range (`watched_new_borrow`; the most general caller at a proof's start,
        /// `watched_fp_havoc`, sets every bit anew); a filled slot stays filled, and a protector's
        /// end only clears the protector. Every violation that the body's node leads to, the
        /// footprint's node leads to as well (or to an undecided result). The head of a loop with
        /// a contract lets an unprotected slot become initialized whatever the loop accesses
        /// (`watched_loop_head`), which would otherwise fail the proof of a footprint around any
        /// such loop.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_dom"))]
        pub fn watched_dom_slots(new: &WatchedState, old: &WatchedState, m: u8) -> bool {
            let a_d = !new.valid;
            let a_f = new.valid & new.frozen;
            let a_a = new.valid & !new.frozen & new.active;
            let a_r = new.valid & !new.frozen & !new.active;
            let a_rim = a_r & new.interior;
            let a_r1 = a_r & !new.interior & new.conflicted;
            let a_r0 = a_r & !new.interior & !new.conflicted;
            let b_d = !old.valid;
            let b_f = old.valid & old.frozen;
            let b_a = old.valid & !old.frozen & old.active;
            let b_r = old.valid & !old.frozen & !old.active;
            let b_rim = b_r & old.interior;
            let b_r1 = b_r & !old.interior & old.conflicted;
            let b_r0 = b_r & !old.interior & !old.conflicted;
            // `perm_le(new, old)`: the old permission is exactly one of the six.
            let le = (b_d & a_d)
                | (b_f & (a_f | a_d))
                | (b_a & (a_a | a_f | a_d))
                | (b_rim & (a_rim | a_a | a_f | a_d))
                | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d))
                | (b_r1 & (a_r1 | a_a | a_f | a_d));
            // A conflicted Reserved only stays so or becomes Disabled.
            let conflicted = !b_r1 | a_r1 | a_d;
            // A newly Frozen node is initialized, an initialized protected node stays initialized
            // (an unprotected node's initialized bit has no effect, see above).
            let frozen_init = !(a_f & !b_f) | new.initialized;
            let init = !(old.protected & old.initialized) | new.initialized;
            // The same protector.
            let protector = !(new.protected ^ old.protected) & !(new.strong ^ old.strong);
            // Under a protector: Frozen only from Frozen, and an initialized node that is not
            // Disabled is not Disabled.
            let protected_frozen = !(old.protected & a_f & !b_f);
            let protected_disabled = !(old.protected & old.initialized & !b_d & a_d);
            let ok = le
                & conflicted
                & frozen_init
                & init
                & protector
                & protected_frozen
                & protected_disabled;
            ok & m == m
        }

        /// Whether the slots in `m` have the same permission, initialization and protector in
        /// `a` and `b`: the footprint's events leave them exactly where the body does.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_same"))]
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fsame_fn(*a, *b, m),))]
        pub fn watched_same_slots(a: &WatchedState, b: &WatchedState, m: u8) -> bool {
            let a_f = a.valid & a.frozen;
            let b_f = b.valid & b.frozen;
            let a_a = a.valid & !a.frozen & a.active;
            let b_a = b.valid & !b.frozen & b.active;
            let a_r = a.valid & !a.frozen & !a.active;
            let b_r = b.valid & !b.frozen & !b.active;
            let differ = (a.valid ^ b.valid)
                | (a_f ^ b_f)
                | (a_a ^ b_a)
                | ((a_r & a.interior) ^ (b_r & b.interior))
                | ((a_r & a.conflicted) ^ (b_r & b.conflicted))
                | (a.initialized ^ b.initialized)
                | (a.protected ^ b.protected)
                | (a.strong ^ b.strong);
            differ & m == 0
        }

        /// The state of the most general caller of a function whose footprint is proved, from the
        /// nondeterministic values
        /// given. Returns whether they describe a state the monitor can reach without an earlier
        /// violation (`fhavoc_ok` in the Verus proof), which the caller assumes.
        ///
        /// The slots `W` and `T` are each filled by the caller (with any node and either one
        /// above the other, or unrelated) or free; the exposure slots are free. That loses no
        /// caller: the exposure slots only change the results of accesses through pointers
        /// created from integers and of exposures, which fail as undecided in the proof and
        /// after any footprint stub, and no transition of `W` or `T` reads them otherwise. Every
        /// slot is in the allocation's own tree and nothing is exposed (wildcard accesses fail as
        /// undecided); the bookkeeping of skipped protector ends is cleared, since it only
        /// decides wildcard accesses. The tracked byte and the number of exposure slots are
        /// kept.
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_havoc"))]
        pub fn watched_fp_havoc(
            s: &mut WatchedState,
            pick: u8,
            valid: u8,
            active: u8,
            frozen: u8,
            conflicted: u8,
            interior: u8,
            protected: u8,
            strong: u8,
            initialized: u8,
            rel: u8,
        ) -> bool {
            let chosen = pick & 3;
            let obj = s.tracked_object_id;
            let offset = s.tracked_offset;
            let k = s.expose_slots;
            *s = watched_new();
            s.tracked_object_id = obj;
            s.tracked_offset = offset;
            s.expose_slots = k;
            s.chosen = chosen;
            s.valid = valid & chosen;
            s.active = active & chosen;
            s.frozen = frozen & chosen;
            s.conflicted = conflicted & chosen;
            s.interior = interior & chosen;
            s.protected = protected & chosen;
            s.strong = strong & chosen;
            s.initialized = initialized & chosen;
            // `W` above `T`, `T` above `W`, or unrelated (also when only one is filled).
            let both = chosen == 3;
            let w_above_t = both & (rel & 3 == 1);
            let t_above_w = both & (rel & 3 == 2);
            s.anc_w = (chosen & 1) | (if t_above_w { 2 } else { 0 });
            s.anc_t = (chosen & 2) | (if w_above_t { 1 } else { 0 });
            // Exactly the nodes the monitor reaches without an earlier violation (38 of the 256
            // encodings): the `active` bit only if initialized (only a write sets it); conflicted
            // only while protected, and never with `active` or `frozen` (a conflicted node is
            // Reserved, or disabled from Reserved); an interior-mutable Reserved only
            // unprotected, Frozen only from Active, and never disabled from Reserved (a foreign
            // write leaves it); a protected initialized node is not Disabled, nor Frozen from
            // Active; strong only if protected.
            (s.active & !s.initialized)
                | (s.conflicted & !s.protected)
                | (s.conflicted & (s.active | s.frozen))
                | (s.interior & s.protected)
                | (s.interior & s.frozen & !s.active)
                | (s.interior & !s.valid & !s.active)
                | (s.protected & s.initialized & !s.valid)
                | (s.protected & s.valid & s.frozen & s.active)
                | (s.strong & !s.protected)
                == 0
        }

        /// The tag of a pointer argument of the most general caller, from the nondeterministic
        /// `raw`: the slots above it are any
        /// set of filled slots that contains the ancestors of each of its slots, and it is no
        /// slot's own reference (that identity only matters to exposure, which the proof does
        /// not allow, and to protector ends, and the body only ends the protectors of its own
        /// retags). With no slot above it, it is the root of the allocation, whose accesses are
        /// those of every other pointer with no slot above it. Returns the tag and whether `raw`
        /// gives a consistent one, which the caller assumes.
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_havoc_tag_m")
        )]
        pub fn watched_fp_havoc_tag(s: &WatchedState, raw: u8) -> (u8, bool) {
            let below = raw & s.chosen;
            let closed = ((below & 1 == 0) | (s.anc_w & !below == 0))
                & ((below & 2 == 0) | (s.anc_t & !below == 0))
                & ((below & 4 == 0) | (s.anc_e1 & !below == 0))
                & ((below & 8 == 0) | (s.anc_e2 & !below == 0))
                & ((below & 16 == 0) | (s.anc_e3 & !below == 0))
                & ((below & 32 == 0) | (s.anc_e4 & !below == 0));
            (below, closed)
        }

        /// Whether the access through `tag` of the allocation's own tree (a write if `is_write`)
        /// violates the rules for some filled slot, not only `W` (whose violations alone the
        /// monitor reports): the condition of `watched_apply`'s check, on every slot. The proof of
        /// a footprint assumes that the footprint's accesses violate nothing: a violation for any
        /// watched tag is undefined behavior that the stub reports in the instance that holds that
        /// tag in `W`. Tags of other trees, and unknown ones, give `false` (their accesses are
        /// undecided).
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_violation")
        )]
        pub fn watched_fp_violation(s: &WatchedState, tag: u8, is_write: bool) -> bool {
            let main = (tag <= 0xE0) & ((s.tree_count == 0) | (watched_tree_of(s, tag) == 0));
            let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0 };
            let local = below & s.chosen;
            let foreign = !below & s.chosen & s.valid;
            let wm: u8 = if is_write { 0xFF } else { 0 };
            let bad = (local & !s.valid)
                | (wm & local & s.frozen)
                | (wm & local & s.protected & s.conflicted)
                | (wm & foreign & !(s.interior & !s.active) & s.protected & s.initialized)
                | (!wm & foreign & s.protected & s.active & !s.frozen);
            main & (bad != 0)
        }

        /// The permissions a footprint declares for a pointer it keeps (`#[kani::footprint]`'s
        /// `returns` and `stores` items, with `as` and `where`), and `WATCHED_FP_PERM_LAZY`, the
        /// permission of a new borrow of the kept pointer's type (`watched_fp_retag_perm`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_RESERVED: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_RESERVED_IM: u8 = 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_ACTIVE: u8 = 2;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_FROZEN: u8 = 3;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_DISABLED: u8 = 4;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_FP_PERM_LAZY: u8 = 0xFF;

        /// The permission a new unprotected borrow gets at the tracked byte, as
        /// `watched_new_borrow` gives it to the slot it fills: Frozen for a shared one, Reserved
        /// with interior mutability where the byte is interior-mutable (`watched_cellish`),
        /// Reserved otherwise. A shared borrow at an interior-mutable byte is a `Cell`
        /// (`watched_is_cell`) and has no permission of its own.
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_retag_perm")
        )]
        pub fn watched_fp_retag_perm(
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
        ) -> u8 {
            if is_shared {
                WATCHED_FP_PERM_FROZEN
            } else if watched_cellish(covers, in_cell, freeze) {
                WATCHED_FP_PERM_RESERVED_IM
            } else {
                WATCHED_FP_PERM_RESERVED
            }
        }

        /// Set `W`'s node to the declared permission `perm` (one of `WATCHED_FP_PERM_*` but the
        /// lazy one), unprotected and initialized: the keep of a footprint stub, after the new
        /// borrow that filled `W` (`watched_fp_keep_new`). Only the permission and protector bits
        /// change, which is all the order `watched_dom_slots` reads. The initialized bit has no
        /// effect on an unprotected node, and setting it keeps the node comparable with any body
        /// node. An interior-mutable bit only for Reserved: the monitor reaches Frozen and Disabled
        /// nodes with that bit only from Active, where it changes nothing.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_lower"))]
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(s) == flower_fn(*old(s), perm),))]
        pub fn watched_lower(s: &mut WatchedState, perm: u8) {
            let keep: u8 = !1;
            s.valid = (s.valid & keep) | ((perm != WATCHED_FP_PERM_DISABLED) as u8);
            s.active = (s.active & keep) | ((perm == WATCHED_FP_PERM_ACTIVE) as u8);
            s.frozen = (s.frozen & keep) | ((perm == WATCHED_FP_PERM_FROZEN) as u8);
            s.conflicted = s.conflicted & keep;
            s.interior = (s.interior & keep) | ((perm == WATCHED_FP_PERM_RESERVED_IM) as u8);
            s.protected = s.protected & keep;
            s.strong = s.strong & keep;
            s.initialized = s.initialized | 1;
        }

        /// The new borrow of a footprint stub's keep (`keep_mut`, `keep_shr`; `fp_keep_new`)
        /// from its source's tag `src`, for a kept pointer that is in the tracked object or not
        /// (`in_object`), whose pointee covers the byte or not (`covers`), at an `UnsafeCell` of
        /// it or not (`in_cell`), of a `Freeze` type or not, shared or not, with the declared
        /// permission `node` (`WATCHED_FP_PERM_*`) and the pick `pick` (`any_raw`). The result is
        /// the kept pointer's tag:
        /// - unknown from an unknown source, one created from an integer or of a wildcard tree,
        ///   and another allocation's from another allocation's;
        /// - otherwise `watched_new_borrow_hint` from the source, without its read (the
        ///   footprint lists it), unprotected, whose choice is `W` where the pick is 0 and none
        ///   otherwise (not `T`: it is unprotected; not the exposure slots: wildcard accesses fail
        ///   as undecided after a stub). A `Cell` gets no tag of its own and fills no slot.
        /// If the new borrow filled `W` (it returns `W`'s own tag), `W`'s node becomes the declared
        /// one (`watched_lower`). This is the model's keep (`watched_stub_kkeep.rs`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures fkeep_rel(*old(s), *final(s), src, in_object, covers, in_cell, freeze, is_shared, node, pick, r),))]
        pub fn watched_fp_keep_new(
            s: &mut WatchedState,
            src: u8,
            in_object: bool,
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
            node: u8,
            pick: u8,
        ) -> u8 {
            let wild = (src <= 0xE0) & (s.tree_count != 0) && (watched_tree_of(s, src) != 0);
            if (src == WATCHED_UNKNOWN_TAG) | (src == WATCHED_EXPOSED_TAG) | wild {
                return WATCHED_UNKNOWN_TAG;
            }
            if src == WATCHED_OTHER_TAG {
                return WATCHED_OTHER_TAG;
            }
            let choice = if pick == 0 { WATCHED_W } else { u8::MAX };
            let tag = watched_new_borrow_hint(
                s, src, in_object, covers, in_cell, freeze, is_shared, false, false, choice, false,
            );
            // The keep filled `W` exactly when it returns `W`'s own tag.
            if (tag & 0xC0 == WATCHED_OWN_TAG) & (tag & 1 != 0) {
                watched_lower(s, node);
            }
            tag
        }

        /// Whether the declared node `perm` (unprotected, initialized, as `watched_lower` sets
        /// it) is at or below `W`'s node in `s` (`watched_dom_slots` on `W`): the part of the end
        /// check of a footprint proof for a pointer the footprint keeps below a tag the body
        /// created.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_dom_w"))]
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fdom_fn(flower_fn(*s, perm), *s, 1u8),))]
        pub fn watched_fp_dom_w(perm: u8, s: &WatchedState) -> bool {
            let mut declared = watched_copy(s);
            watched_lower(&mut declared, perm);
            watched_dom_slots(&declared, s, 1)
        }

        /// The end check of a pointer that the proof's footprint keeps as a new borrow (`keep_mut`,
        /// `keep_shr`; `watched_fp_keep_check`), from the slots filled at the snapshot `m1`, the
        /// kept pointer's tag `tag` at the return, its source's tag `src` at the snapshot, whether
        /// the keep is a `Cell` at the byte, and its declared permission `node`, in the state `s`
        /// at the return. The result: whether the check passes (the kept pointer has its source's
        /// bit for every slot filled at the snapshot, and below a `W` the body filled, the declared
        /// node is at or below `W`'s), whether the keep is a `Cell` below a `W` the body filled
        /// (undecided: a `Cell` has no node to compare), and whether the kept pointer is below a
        /// `W` the body filled (`watched_fp_keeps_end` counts them).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fverdict_fn(*s, m1, tag, src, cell, node),))]
        pub fn watched_fp_keep_verdict(
            s: &WatchedState,
            m1: u8,
            tag: u8,
            src: u8,
            cell: bool,
            node: u8,
        ) -> (bool, bool, bool) {
            let below = watched_below(tag);
            let same = (below ^ watched_below(src)) & m1 == 0;
            let w_body = (s.chosen & 1 != 0) & (m1 & 1 == 0) & (below & 1 != 0);
            let case_c = !w_body || watched_fp_dom_w(node, s);
            (same & case_c, w_body & cell, w_body)
        }

        /// Whether `W`'s node in `s` is Reserved with interior mutability (`watched_fp_keeps_end`).
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_w_reserved_im")
        )]
        pub fn watched_fp_w_reserved_im(s: &WatchedState) -> bool {
            s.valid & !s.frozen & !s.active & s.interior & 1 != 0
        }

        /// Whether `tag` is a tag of the allocation's own tree (tree 0): not unknown, not of a
        /// pointer created from an integer, not of a wildcard tree.
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_own_tag")
        )]
        pub fn watched_fp_own_tag(s: &WatchedState, tag: u8) -> bool {
            if tag < WATCHED_TREE_TAG {
                (s.tree_count == 0) | (watched_tree_of(s, tag) == 0)
            } else {
                tag == WATCHED_TREE_TAG
            }
        }

        /// Whether the slots in `below` contain the ancestors of each of their slots, with `anc_w`
        /// as `W`'s ancestors.
        fn watched_fp_closed_w(s: &WatchedState, below: u8, anc_w: u8) -> bool {
            ((below & 1 == 0) | (anc_w & !below == 0))
                & ((below & 2 == 0) | (s.anc_t & !below == 0))
                & ((below & 4 == 0) | (s.anc_e1 & !below == 0))
                & ((below & 8 == 0) | (s.anc_e2 & !below == 0))
                & ((below & 16 == 0) | (s.anc_e3 & !below == 0))
                & ((below & 32 == 0) | (s.anc_e4 & !below == 0))
        }

        /// The slots of the allocation's own tree.
        fn watched_fp_main_slots(s: &WatchedState) -> u8 {
            if s.tree_count == 0 { s.chosen } else { watched_tree_slots(s, 0) }
        }

        /// Loops: whether the head of a loop that carries pointers fills `W`, free where
        /// the loop started (`e`), with a node that an earlier iteration created (`fill`), and its
        /// ancestors: itself and the slots of `raw` among those of the allocation's own tree
        /// filled at `e`, which must be closed under their ancestors. Returns whether `W` is
        /// filled, its ancestors and whether the choice is consistent, which the caller assumes.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_w"))]
        pub fn watched_fp_loop_w(e: &WatchedState, fill: bool, raw: u8) -> (bool, u8, bool) {
            let fill = fill & (e.chosen & 1 == 0);
            let anc = raw & watched_fp_main_slots(e) & !1;
            let ok = !fill | watched_fp_closed_w(e, anc, e.anc_w);
            (fill, if fill { anc | 1 } else { 0 }, ok)
        }

        /// Loops: the tag of a carried pointer into the tracked object at the head, from
        /// the nondeterministic `raw`: the slots above it (`raw`'s low bits) are slots of the
        /// allocation's own tree filled where the loop started (`e`), or the `W` an earlier
        /// iteration filled (`fill`, with ancestors `anc`), closed under their ancestors; its
        /// kind (`raw`'s high bits) a plain pointer, a slot's own reference or that reference's
        /// `Cell` mark (only for slots above it that are some filled slot's ancestors), or a
        /// reference with no slot above it (`WATCHED_TREE_TAG`). Returns the tag and whether
        /// `raw` gives a consistent one, which the caller assumes.
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_tag")
        )]
        pub fn watched_fp_loop_tag(e: &WatchedState, fill: bool, anc: u8, raw: u8) -> (u8, bool) {
            let slots = watched_fp_main_slots(e) | (fill as u8);
            let below = raw & WATCHED_ALL_SLOTS & slots;
            let anc_w = if fill { anc } else { e.anc_w };
            let closed = watched_fp_closed_w(e, below, anc_w);
            let own_of = ((slots & 1 != 0) & (anc_w == below))
                | ((slots & 2 != 0) & (e.anc_t == below))
                | ((slots & 4 != 0) & (e.anc_e1 == below))
                | ((slots & 8 != 0) & (e.anc_e2 == below))
                | ((slots & 16 != 0) & (e.anc_e3 == below))
                | ((slots & 32 != 0) & (e.anc_e4 == below));
            let marked = closed & own_of & (below != 0);
            match raw >> 6 {
                0 => (below, closed),
                1 => (WATCHED_OWN_TAG | below, marked),
                2 => (WATCHED_CELL_TAG | below, marked),
                _ => (WATCHED_TREE_TAG, true),
            }
        }

        /// Loops: give `W` a node that an earlier iteration created, with ancestors `anc`
        /// (itself included), from the nondeterministic bits given: any unprotected node of the
        /// allocation's own tree that the monitor reaches without a violation (as
        /// `watched_fp_havoc` gives them, unprotected), not exposed. The bookkeeping of skipped
        /// protector ends only decides wildcard accesses, which fail as undecided after such a
        /// head. Returns whether the bits describe such a node, which the caller assumes.
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_fill_w"))]
        pub fn watched_fp_loop_fill(
            s: &mut WatchedState,
            anc: u8,
            valid: u8,
            active: u8,
            frozen: u8,
            interior: u8,
            initialized: u8,
        ) -> bool {
            let (v, a, f, i, n) =
                (valid & 1, active & 1, frozen & 1, interior & 1, initialized & 1);
            let keep: u8 = !1;
            s.chosen = s.chosen | 1;
            s.valid = (s.valid & keep) | v;
            s.active = (s.active & keep) | a;
            s.frozen = (s.frozen & keep) | f;
            s.conflicted = s.conflicted & keep;
            s.interior = (s.interior & keep) | i;
            s.protected = s.protected & keep;
            s.strong = s.strong & keep;
            s.initialized = (s.initialized & keep) | n;
            s.exposed = s.exposed & keep;
            s.maybe_disabled = s.maybe_disabled & keep;
            s.since_write = s.since_write | 1;
            s.after_write = (s.after_write & keep) | (s.any_write as u8);
            s.anc_w = anc;
            s.tree_w = 0;
            // The `active` bit only if initialized; an interior-mutable Reserved is Frozen only
            // from Active, and never disabled from Reserved.
            (a & !n) | (i & f & !a) | (i & !v & !a) == 0
        }

        /// Loops (`usable`): whether every filled slot `W` or `T` above the pointer tagged `tag`
        /// allows a local access (a write if `is_write`): not Disabled, and for a write not Frozen
        /// and not protected and conflicted. Tags outside the allocation's own tree have no slot
        /// above them that the checks know: true. Like every clause of a loop, it reads only `W`
        /// and `T`, not the exposure slots, which the proof's model of a loop does not have: the
        /// head assumes no more than the latches check.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_usable"))]
        pub fn watched_fp_usable(s: &WatchedState, tag: u8, is_write: bool) -> bool {
            let below = watched_below(tag) & s.chosen & 3;
            let wm: u8 = if is_write { 0xFF } else { 0 };
            let bad = (below & !s.valid)
                | (wm & below & s.valid & s.frozen)
                | (wm & below & s.protected & s.conflicted);
            !watched_fp_own_tag(s, tag) | (bad == 0)
        }

        /// `kani::alias::on_path` (`fp_alias_value`): whether every filled slot `W` or `T` that is
        /// not Disabled is above the pointer tagged `tag`. Like the other clauses of a loop it
        /// reads only `W` and `T`, not the exposure slots (`watched_fp_usable`).
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_on_path")
        )]
        pub fn watched_fp_on_path(s: &WatchedState, tag: u8) -> bool {
            s.chosen & s.valid & !watched_below(tag) & 3 == 0
        }

        /// `kani::alias::above` (`fp_alias_value`): whether every filled slot `W` or `T` above the
        /// pointer tagged `a` is above the pointer tagged `b`, a tag of the same tree. Like the
        /// other clauses of a loop it reads only `W` and `T` (`watched_fp_usable`).
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_above"))]
        pub fn watched_fp_above(s: &WatchedState, a: u8, b: u8) -> bool {
            watched_below(a) & s.chosen & !watched_below(b) & 3 == 0
        }

        /// Loops: the key of a pointer that the relations between a loop's pointers compare
        /// (`fp_loop_rel`), for a pointer tagged `tag` in the state `s` (`in_tracked`: it points
        /// into the tracked object): the slots above it if it points into the tracked object with
        /// a tag of the allocation's own tree, `WATCHED_FP_KEY_NONE` otherwise.
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_key_m")
        )]
        pub fn watched_fp_loop_key(s: &WatchedState, tag: u8, in_tracked: bool) -> u8 {
            if in_tracked & watched_fp_own_tag(s, tag) {
                watched_below(tag)
            } else {
                WATCHED_FP_KEY_NONE
            }
        }

        /// The key of a pointer outside the tracked object, or whose tag is outside the
        /// allocation's own tree (`watched_fp_loop_key`): it is in every relation.
        pub const WATCHED_FP_KEY_NONE: u8 = 0x40;

        /// Loops: whether the relation between two pointers of a loop with keys `a` and `b` holds:
        /// the slots `W` and `T` above `a` among those filled where the loop started (`e`), and
        /// `W` if `with_w`, are above `b` (only `W` and `T`, as `watched_fp_usable`). A pointer
        /// outside the tracked object, or whose tag is outside the allocation's own tree, is in
        /// every relation.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_rel"))]
        pub fn fp_loop_rel(e: &WatchedState, a: u8, b: u8, with_w: bool) -> bool {
            let m = (e.chosen & 3) | (with_w as u8);
            (a >= WATCHED_FP_KEY_NONE) | (b >= WATCHED_FP_KEY_NONE) | (a & !b & m == 0)
        }

        /// Loops: whether a carried root of a loop, tagged `tag` in the state `s`, makes only
        /// accesses that the roots recorded where the loop started (`common`, `writers`,
        /// `actives`, with the state `e` there) allow, at the slots `W` and `T` (only those, as
        /// `watched_fp_usable`): its tag is below every such slot filled there that only the
        /// loop's own accesses reach, and if the loop may write through it (`is_write`), below
        /// every such slot that only sees local writes, and its writes are local only to slots
        /// the roots let become active (every slot for the root tag, as
        /// `watched_aliasing_loop_root_tag` has it), among the holders of `W` and `T`, or, for a
        /// root whose every use is exact (`exact`, the same flag the roots get), only the slots
        /// above it, as the roots narrow it too. The unknown tag stops an execution and
        /// `WATCHED_OTHER_TAG` never reaches the tracked byte; a tag outside the allocation's own
        /// tree fails.
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedfp_consistent")
        )]
        pub fn fp_loop_consistent(
            s: &WatchedState,
            e: &WatchedState,
            common: u64,
            writers: u64,
            actives: u64,
            tag: u8,
            is_write: bool,
            exact: bool,
        ) -> bool {
            if (tag == WATCHED_UNKNOWN_TAG) | (tag == WATCHED_OTHER_TAG) {
                return true;
            }
            if !watched_fp_own_tag(s, tag) {
                return false;
            }
            let below = watched_below(tag);
            let filled = e.chosen & 3;
            let act = if exact {
                below & 3
            } else if tag == WATCHED_ROOT_TAG {
                WATCHED_ALL_SLOTS
            } else {
                watched_holders(e, below & 3)
            };
            ((common as u8) & !below & filled == 0)
                & (!is_write
                    | (((writers as u8) & !below & filled == 0)
                        & (act & !(actives as u8) & filled == 0)))
        }

        /// Whether an access through `tag` is a wildcard access: through a pointer created from
        /// an integer (as far as the hint `may_wild` allows, see `watched_access_hint`), or
        /// through a pointer of a wildcard tree.
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedfp_wild"))]
        pub fn watched_fp_wild(s: &WatchedState, tag: u8, may_wild: bool) -> bool {
            let from_int = may_wild & s.exposed_values & (tag == WATCHED_EXPOSED_TAG);
            // Concrete while no wildcard tree exists.
            if s.tree_count == 0 {
                from_int
            } else {
                from_int | ((tag <= 0xE0) & (watched_tree_of(s, tag) != 0))
            }
        }

        /// Whether `a` and `b` agree on the slots `W` and `T`: which are filled, their nodes
        /// (`watched_same_slots`), and how they are related. In a footprint proof, whether the
        /// havoc of the top-level call chose the harness's own state there (`fp_real_choice`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fsame_wt_fn(*a, *b),))]
        pub fn watched_fp_same_wt(a: &WatchedState, b: &WatchedState) -> bool {
            (((a.chosen ^ b.chosen) & 3) == 0)
                & watched_same_slots(a, b, a.chosen & 3)
                & (((a.anc_w ^ b.anc_w) & 3) == 0)
                & (((a.anc_t ^ b.anc_t) & 3) == 0)
        }

        /// The slots `W` and `T` above the pointer tagged `tag`, a tag of the allocation's own tree
        /// (at most `WATCHED_TREE_TAG`), as the tags of `watched_fp_havoc_tag` give them. In a
        /// footprint proof, whether the havoc chose an argument's own tag (for `fp_real_choice`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ftag_wt_fn(tag),))]
        pub fn watched_fp_tag_wt(tag: u8) -> u8 {
            if tag < WATCHED_TREE_TAG { tag & 3 } else { 0 }
        }

        /// A footprint proof's harness after the proof's top-level call: what the checks know
        /// of the tracked byte across that call (`kani_aliasing_footprint!`'s `FootprintState`
        /// holds it, and only the functions below read or change it). `touched`: an event that may
        /// change a permission at the byte happened inside the call (an access, a retag's read, a
        /// deallocation, a wildcard access, a footprint stub's access or deallocation, a loop with a
        /// contract; a protector end accesses only where one of them did, and a retag without a
        /// read fills only a free slot, with a node no access reached). `post`: after the return of
        /// a call that touched the byte or allocated its object, the harness's state there is not
        /// known (the proof ran from a havoc): every later event that may access the byte fails as
        /// undecided, and every later reference into the tracked object gets an unknown tag.
        /// `saved_post`: `post` when the current top-level call started. `allocated`: the tracked
        /// object was allocated inside the call (it may be freed there without a `frees` item).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct FpAfterCall {
            pub touched: bool,
            pub post: bool,
            pub saved_post: bool,
            pub allocated: bool,
        }

        /// The flags of a harness before any call of the proof's target.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == after_call_new_fn(),))]
        pub fn watched_fp_after_call_new() -> FpAfterCall {
            FpAfterCall { touched: false, post: false, saved_post: false, allocated: false }
        }

        /// The start of the proof's top-level call: the earlier calls' post mode is saved and
        /// returned (the harness's state is then none the havoc can choose), and the call starts
        /// with nothing touched or allocated.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == old(w).post, *final(w) == after_call_enter_fn(*old(w)),))]
        pub fn watched_fp_after_call_enter(w: &mut FpAfterCall) -> bool {
            let earlier = w.post;
            w.saved_post = earlier;
            w.post = false;
            w.touched = false;
            w.allocated = false;
            earlier
        }

        /// An event that may change a permission at the tracked byte, before it reaches the
        /// monitor: inside a call of the proof's target (`depth` not 0) it touches the byte; the
        /// result is whether it fails as undecided (`FP_UNKNOWN_POST`): post mode.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == old(w).post, *final(w) == after_call_event_fn(*old(w), depth),))]
        pub fn watched_fp_after_call_event(w: &mut FpAfterCall, depth: u8) -> bool {
            w.touched = w.touched | (depth != 0);
            w.post
        }

        /// A loop with a contract inside a call of the proof's target touches the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(w) == after_call_event_fn(*old(w), depth),))]
        pub fn watched_fp_after_call_touch(w: &mut FpAfterCall, depth: u8) {
            w.touched = w.touched | (depth != 0);
        }

        /// Whether the end of the protector of `tag` fails as undecided: post mode, and a tag of
        /// the tracked allocation's trees (at most `0xE0`; a larger one is unknown, another
        /// allocation's or created from an integer, and its protector end accesses nothing there).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (w.post && tag <= 0xE0),))]
        pub fn watched_fp_after_call_end(w: &FpAfterCall, tag: u8) -> bool {
            (tag <= 0xE0) & w.post
        }

        /// Whether a new reference into the tracked object (`in_object`) gets an unknown tag: post
        /// mode.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (w.post && in_object),))]
        pub fn watched_fp_after_call_borrow(w: &FpAfterCall, in_object: bool) -> bool {
            in_object & w.post
        }

        /// The tracked object is allocated inside the call of the proof's target.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(w) == after_call_alloc_fn(*old(w)),))]
        pub fn watched_fp_after_call_alloc(w: &mut FpAfterCall) {
            w.allocated = true;
        }

        /// Whether the tracked object was allocated inside the current top-level call.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == w.allocated,))]
        pub fn watched_fp_after_call_allocated(w: &FpAfterCall) -> bool {
            w.allocated
        }

        /// The return of the proof's top-level call. The result is whether the harness's state
        /// from before the call is restored: where nothing the call did touched the byte and the
        /// call did not allocate its object, the call left the harness's state there as it was.
        /// Elsewhere the harness is in post mode from here on (as it stays after an earlier call
        /// that touched the byte).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == after_call_restore_fn(*old(w)), *final(w) == after_call_leave_fn(*old(w)),))]
        pub fn watched_fp_after_call_leave(w: &mut FpAfterCall) -> bool {
            let effect = w.touched | w.allocated;
            w.post = w.saved_post | effect;
            !effect
        }

        /// The tag store's epochs (`kani_aliasing!`), on which the forgetting of stored tags at the
        /// entry and return of the proof's call rests (`theorem_forget`). An object's epoch: its
        /// own epoch plus the generation, saturated at `u8::MAX`, where an object keeps no tags.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fepoch_sum_fn(obj, generation),))]
        pub fn watched_epoch_sum(obj: u8, generation: u8) -> u8 {
            let epoch = obj as u16 + generation as u16;
            if epoch >= u8::MAX as u16 { u8::MAX } else { epoch as u8 }
        }

        /// The next epoch of an object, or the next generation, saturated (`aliasing_forget_tags`,
        /// `aliasing_forget_all`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fepoch_next_fn(e),))]
        pub fn watched_epoch_next(e: u8) -> u8 {
            if e < u8::MAX { e + 1 } else { e }
        }

        /// Whether the store records `tag` at `epoch` (not an unknown tag, not a saturated
        /// epoch), and the value of its tag field (`aliasing_store_tag`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ftag_record_fn(tag, epoch),))]
        pub fn watched_tag_record(tag: u8, epoch: u8) -> (bool, u8) {
            // `tag + 1`, written without `u8::wrapping_add`: the model calls no function that
            // CBMC's contract instrumentation instruments (it would get no write set there).
            let stored = if tag == u8::MAX { 0 } else { tag + 1 };
            ((tag != WATCHED_UNKNOWN_TAG) & (epoch != u8::MAX), stored)
        }

        /// The tag a load finds (`aliasing_load_tag`), from the stored word's fields and the
        /// object's epoch now: the stored tag where the fields agree with their complements and
        /// the epoch is the one it was stored at, the unknown tag otherwise.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ftag_accept_fn(stored, stored_inv, epoch_at, epoch_at_inv, now),))]
        pub fn watched_tag_accept(stored: u8, stored_inv: u8, epoch_at: u8, epoch_at_inv: u8, now: u8)
            -> u8 {
            if (stored == 0) | (stored != !stored_inv) {
                return WATCHED_UNKNOWN_TAG;
            }
            if (epoch_at != !epoch_at_inv) | (epoch_at != now) {
                return WATCHED_UNKNOWN_TAG;
            }
            // `stored` is not 0 here, so no `u8::wrapping_sub` (see `watched_tag_record`).
            stored - 1
        }
    };
}
