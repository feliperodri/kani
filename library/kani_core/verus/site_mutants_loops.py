"""The mutants of the sites of loops and `kani::alias` predicates (`check_loop_sites.py`), for `site_mutants.py`, which runs
them as its own: each is one textual edit of the source that would break a premise of the loop
theorems or of the `kani::alias` predicates; each must fail a site check. Their names give the
rule they test."""

CA = 'kani-compiler/src/kani_middle/transform/check_aliasing.rs'
FP = 'library/kani_core/src/aliasing_footprint.rs'
FM = 'library/kani_core/src/aliasing_footprint_monitor.rs'
CK = 'library/kani_macros/src/sysroot/contracts/check.rs'
AS = 'library/kani_macros/src/sysroot/contracts/assert.rs'
WA = 'library/kani_core/src/aliasing_watched.rs'
WM = 'library/kani_core/src/aliasing_watched_monitor.rs'
WK = 'library/kani_core/src/aliasing_watched_monitor_k.rs'
WMM = 'library/kani_core/src/aliasing_watched_monitor_m.rs'
HK = 'kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs'

MUTANTS_LOOPS = [
    # Kani's state outside the loop's havoc.
    ('301: the footprint state is public, so code outside the model can write it', FP,
     '''        static mut WATCHED_FP: FootprintState = FootprintState {''',
     '''        pub static mut WATCHED_FP: FootprintState = FootprintState {'''),
    ('301: a function of the model hands out a pointer to the footprint state', FP,
     '''        /// The tag of the carried pointer `ptr` at the head: if it points into the''',
     '''        fn fp_state_ptr() -> *mut FootprintState {
            &raw mut WATCHED_FP
        }

        /// The tag of the carried pointer `ptr` at the head: if it points into the'''),
    ('303: generic functions of the model lose the prefix, so DFCC inlines them', CA,
     '''        && (is_aliasing_model(instance) || is_size_model(instance))
        && !name.starts_with("__VERIFIER")''',
     '''        && (is_aliasing_model(instance) || is_size_model(instance))
        && instance.args().0.is_empty()
        && !name.starts_with("__VERIFIER")'''),
    ('303: only the model module\'s direct functions count, not the nested monitors', CA,
     '''            if is_aliasing_model_module(tcx, module) {
                return true;
            }
            parent = tcx.opt_parent(module);''',
     '''            return is_aliasing_model_module(tcx, module);'''),
    ('304: a footprint function calls Option::unwrap_or', FP,
     '''            if len > usize::MAX / P::ELEM { usize::MAX } else { len * P::ELEM }''',
     '''            len.checked_mul(P::ELEM).unwrap_or(usize::MAX)'''),
    ('304: a write of the footprint state moves into a function outside the model', FP,
     '''            f.lc_fill = fill;
            f.lc_anc = anc;''',
     '''            let _ = core::mem::replace(&mut f.lc_fill, fill);
            f.lc_anc = anc;'''),
    # The head keeps the snapshot.
    ('305: the loop head resets the proof\'s snapshot', FP,
     '''            f.lc_anc = anc;
            f.loop_havocked = true;''',
     '''            f.lc_anc = anc;
            f.m1 = watched_m::watched_copy(wfp_m!());
            f.loop_havocked = true;'''),
    ('305: the loop head clears the proof\'s begun mark', FP,
     '''            f.lc_anc = anc;
            f.loop_havocked = true;''',
     '''            f.lc_anc = anc;
            f.begun = false;
            f.loop_havocked = true;'''),
    ('305: the loop\'s touch of the post mode also leaves it', FM,
     '''        pub fn watched_fp_after_call_touch(w: &mut FpAfterCall, depth: u8) {
            w.touched = w.touched | (depth != 0);''',
     '''        pub fn watched_fp_after_call_touch(w: &mut FpAfterCall, depth: u8) {
            w.touched = w.touched | (depth != 0);
            w.post = false;'''),
    # The proof's marks are outside the body's loops.
    ('306: the kept pointers are recorded before the body', CK,
     '''                    #sim_end
                    #(#rest_of_body)*
                    #kept''',
     '''                    #sim_end
                    #kept
                    #(#rest_of_body)*'''),
    ('306: another contract closure emits a footprint mark', AS,
     '''                let cond = bracket_clause_expr(in_own_closure(attr));
                let return_expr = body_stmts.pop();''',
     '''                let cond = bracket_clause_expr(in_own_closure(attr));
                let _end = mark(2);
                let return_expr = body_stmts.pop();'''),
    # The same loop encoding in proofs.
    ('307: the latch skips its check in the unit of a footprint proof', CA,
     '''            Action::LoopLatch { snapshot, common } => {
                let model = self.model(KaniModel::AliasingLoopLatch, vec![]);''',
     '''            Action::LoopLatch { snapshot, common } => {
                if self.fp.proof_unit {
                    return;
                }
                let model = self.model(KaniModel::AliasingLoopLatch, vec![]);'''),
    ('307: the head no longer fails closed after a stub', FP,
     '''            if f.ungated & f.stubbed {
                super::unsupported(MSG_FP_LOOP_UNGATED);''',
     '''            if f.ungated & f.stubbed & false {
                super::unsupported(MSG_FP_LOOP_UNGATED);'''),
    ('307: a loop function reads the depth', FP,
     '''        fn watched_fp_loop_fill() {
            if wfp_calls!(spec) != 0 {''',
     '''        fn watched_fp_loop_fill() {
            if wfp_calls!(spec) != 0 || wfp!().depth > 1 {'''),
    # The clauses' purity (rule 17 of `check_count_sites.py`), which the loop lift relies on.
    ('308: the proof of a footprint skips the walk of the loop clauses\' effects', CA,
     '''        let loop_effects = loop_contract_effects(self.tcx, body);''',
     '''        let loop_effects = !self.fp.proof_unit && loop_contract_effects(self.tcx, body);'''),
    ('308: the proof of a footprint skips the loop contracts where a panic is no failure', CA,
     '''            self.pass.panic_not_failure.filter(|_| loop_contract_present(self.tcx, body));''',
     '''            self.pass.panic_not_failure.filter(|_| !self.fp.proof_unit && loop_contract_present(self.tcx, body));'''),
    ('308: a loop contract runs on where a panic is no failure', CA,
     '''            let msg = reason.loop_contract_message().to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);''',
     '''            let _ = reason.loop_contract_message();'''),
    ('308: a loop whose clauses have an effect runs on', CA,
     '''            let msg = MSG_LOOP_CONTRACT_EFFECT.to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);''',
     '''            let _ = MSG_LOOP_CONTRACT_EFFECT;'''),
    # The predicates' polarity.
    ('311: the head assumes an undecided clause false', FP,
     '''                super::assume(value != ALIAS_FALSE);''',
     '''                super::assume(value == 1);'''),
    ('311: a check passes an undecided clause', FP,
     '''                f.alias_undecided |= value == ALIAS_UNDECIDED;''', ''),
    ('311: the head assumes `known`', FP,
     '''            } else if ctx == ALIAS_CTX_ASSUME {
                if kind != ALIAS_KNOWN {
                    super::assume(value != ALIAS_FALSE);
                }''',
     '''            } else if ctx == ALIAS_CTX_ASSUME {
                if true {
                    super::assume(value != ALIAS_FALSE);
                }'''),
    ('311: an unknown context assumes the clause instead of failing closed', FP,
     '''            } else {
                // No other context assumes a clause.
                super::unsupported(MSG_ALIAS_CONTEXT);
            }''',
     '''            } else if kind != ALIAS_KNOWN {
                super::assume(value != ALIAS_FALSE);
            }'''),
    ('311: a nested evaluation at the head goes unnoticed', FP,
     '''        fn watched_fp_inv_head(state: u8) -> bool {
            let f = wfp!();
            if f.alias_busy {
                super::unsupported(MSG_ALIAS_NESTED);
            }''',
     '''        fn watched_fp_inv_head(state: u8) -> bool {
            let f = wfp!();'''),
    # Every latch checks.
    ('312: another back edge to the head goes unchecked', CA,
     '''                    if pred != bb
                        && in_loop.contains(&pred)''',
     '''                    if pred != bb
                        && pred == usize::MAX
                        && in_loop.contains(&pred)'''),
    ('312: the latch leaves the invariant\'s clauses unchecked', CA,
     '''                    before.push(Action::FpInvariantLatch { closure: *closure, state: *state });''',
     ''),
    # Where the predicates read their tags.
    ('313: a forgotten tag is decided as the snapshot\'s', FP,
     '''            if !own {
                return ALIAS_UNDECIDED;
            }
            // The slots are read by the monitor's functions alone, which read only `W` and `T`.''',
     '''            // The slots are read by the monitor's functions alone, which read only `W` and `T`.'''),
    ('313: the exemption of rule 17 takes every model of Kani as a predicate', CA,
     '''    matches!(
        KaniFunction::try_from(def),
        Ok(KaniFunction::Model(
            KaniModel::AliasUsableRd
                | KaniModel::AliasUsableWr
                | KaniModel::AliasOnPath
                | KaniModel::AliasAbove
                | KaniModel::AliasKnown
        ))
    )''',
     '''    matches!(KaniFunction::try_from(def), Ok(KaniFunction::Model(_)))'''),
    ('313: the exemption of rule 17 takes the invariant\'s own begin as a predicate', CA,
     '''                | KaniModel::AliasAbove
                | KaniModel::AliasKnown''',
     '''                | KaniModel::AliasAbove
                | KaniModel::WatchedFpInvBegin
                | KaniModel::AliasKnown'''),
    ('313: a predicate decides outside the tracked object', FP,
     '''            (tag, (obj != 0) & (obj == s.tracked_object_id) & in_range)''',
     '''            (tag, (obj != 0) & in_range)'''),
    ('307: the loops of the footprint target record nothing where they start', CA,
     '''        for (pred, snapshot, carried) in entry_snapshots {
            let mut actions = vec![Action::LoopEntry { snapshot }];''',
     '''        for (pred, snapshot, carried) in entry_snapshots {
            if self.fp.target {
                continue;
            }
            let mut actions = vec![Action::LoopEntry { snapshot }];'''),
    # The head's free choices, its assumptions and their order, the latch's order.
    ('333: the fill is emitted before LoopHead, which erases it', CA,
     '''            actions.push(Action::LoopHead {
                snapshot,
                common,
                outer: outer_loops.get(&head).copied(),
            });
            if let Some(carried) = carried {
                actions.push(Action::FpLoop { at: FpLoopAt::HeadAfter, snapshot, carried });
            }''',
     '''            if let Some(carried) = carried.clone() {
                actions.push(Action::FpLoop { at: FpLoopAt::HeadAfter, snapshot, carried });
            }
            actions.push(Action::LoopHead {
                snapshot,
                common,
                outer: outer_loops.get(&head).copied(),
            });'''),
    ('333: a carried tag is chosen before the begin chooses W', CA,
     '''            let begin = self.model(KaniModel::WatchedFpLoopBegin, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&begin, source, position, vec![snap()], ret);
            for (tag_local, place, _) in &lc.carried {
                let (ptr, pointee) = pointer(self, body, place, source);
                let model = self.model(KaniModel::WatchedFpLoopTag, vec![pointee]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![snap(), ptr],
                    Place::from(*tag_local),
                );
            }''',
     '''            for (tag_local, place, _) in &lc.carried {
                let (ptr, pointee) = pointer(self, body, place, source);
                let model = self.model(KaniModel::WatchedFpLoopTag, vec![pointee]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![snap(), ptr],
                    Place::from(*tag_local),
                );
            }
            let begin = self.model(KaniModel::WatchedFpLoopBegin, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&begin, source, position, vec![snap()], ret);'''),
    ('309: the head assumes one more thing, that W is not filled', FP,
     '''            super::assume(ok);
            f.lc_fill = fill;''',
     '''            super::assume(ok);
            super::assume(!fill);
            f.lc_fill = fill;'''),
    ('333: the invariant is assumed before the written pointers get their head tags', CA,
     '''            actions.extend(head_consistent);
            actions.push(Action::SetTags { assignments: resets });
            actions.extend(usable.into_iter().map(|(tag_local, is_write)| Action::LoopUsable {
                snapshot,
                tag_local,
                is_write,
                check: false,
            }));
            if let Some((closure, state, registers)) = invariants.get(&snapshot) {
                actions.extend(registers.clone());
                actions.push(Action::FpInvariantAssume { closure: *closure, state: *state });
            }''',
     '''            actions.extend(head_consistent);
            if let Some((closure, state, registers)) = invariants.get(&snapshot) {
                actions.extend(registers.clone());
                actions.push(Action::FpInvariantAssume { closure: *closure, state: *state });
            }
            actions.push(Action::SetTags { assignments: resets });
            actions.extend(usable.into_iter().map(|(tag_local, is_write)| Action::LoopUsable {
                snapshot,
                tag_local,
                is_write,
                check: false,
            }));'''),
    ('309: a carried clause is assumed where the latch should check it', FP,
     '''            if check {
                if !known {
                    1
                } else if !usable {
                    2
                } else {
                    0
                }
            } else {
                super::assume(known & usable);
                0
            }''',
     '''            super::assume(known & usable);
            let _ = check;
            0'''),
    ('309: an exposure into the tracked allocation in a proof goes on', FP,
     '''            if wfp!().depth != 0 {
                super::unsupported(
                    "Kani's aliasing checks cannot check this exposure in the proof of a \\
                     footprint: footprints do not describe which pointers a function exposes",
                );
            }''',
     ''''''),
    ('309: the exposures in the function the unit proves are not recorded', CA,
     '''                        if matches!(cast_kind, CastKind::PointerExposeAddress)
                            && operand.ty(body.locals()).unwrap().kind().is_raw_ptr()
                        {''',
     '''                        if matches!(cast_kind, CastKind::PointerExposeAddress)
                            && operand.ty(body.locals()).unwrap().kind().is_raw_ptr()
                            && !self.fp.target
                        {'''),
    ('312: the invariant\'s latch reads its registers before they are written', CA,
     '''                    before.extend(registers.clone());
                    let state = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);''',
     '''                    after.extend(registers.clone());
                    let state = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);'''),
    ('312: the carried pointers\' latch runs after the register call', CA,
     '''                if let Some(carried) = &carried {
                    before.push(Action::FpLoop {
                        at: FpLoopAt::Latch,''',
     '''                if let Some(carried) = &carried {
                    after.push(Action::FpLoop {
                        at: FpLoopAt::Latch,'''),
    ('334: the global-object hook assumes something of the write set DFCC does not pass', HK,
     '''        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(GLOBAL_OBJECT_FN, Stmt::block(stmts, loc));''',
     '''        stmts.push(Stmt::assume(obj.clone().eq(obj.clone()), loc));
        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(GLOBAL_OBJECT_FN, Stmt::block(stmts, loc));'''),
    # The loop clauses' premises (1) and (2): fixed pointers, and clause constants from the loop's start.
    ('335: a pointer the loop writes, inside a struct, counts as fixed', CA,
     '''            if written.contains(local) {
                let place = place?;''',
     '''            if written.contains(local) && path.is_empty() {
                let place = place?;'''),
    ('335: LoopUsable takes a pointer the loop reassigns', CA,
     '''                if !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                    || self.written.contains(&place.local)
                    || self.this.spec_locals.contains(&place.local)''',
     '''                if !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                    || self.this.spec_locals.contains(&place.local)'''),
    ('335: a fixed pointer\'s key is taken again at the head', CA,
     '''            if at != FpLoopAt::Entry && index >= lc.carried.len() {''',
     '''            if at == FpLoopAt::Latch && index >= lc.carried.len() {'''),
    ('336: the relations\' mask reads the slots filled at the head', FP,
     '''            let e = unsafe { &(*snapshot).m };
            let ok = !held | watched_m::fp_loop_rel(e, a, b, with_w);''',
     '''            let e = wfp_m!();
            let ok = !held | watched_m::fp_loop_rel(e, a, b, with_w);'''),
    ('336: FpLoopConsistent\'s holders come from the state at the head', FM,
     '''                watched_holders(e, below & 3)''',
     '''                watched_holders(s, below & 3)'''),
    ('336: the relations\' mask reads every slot, also those free where the loop started', FM,
     '''            let m = (e.chosen & 3) | (with_w as u8);''',
     '''            let m = WATCHED_ALL_SLOTS | (with_w as u8);'''),
    # The loop clauses' premise (3): the loop clauses read only `W` and `T` (rule 338).
    ('338: usable reads the exposure slots above the pointer too', FM,
     '''            let below = watched_below(tag) & s.chosen & 3;''',
     '''            let below = watched_below(tag) & s.chosen;'''),
    ('338: the relations\' mask reads the exposure slots filled at the start', FM,
     '''            let m = (e.chosen & 3) | (with_w as u8);''',
     '''            let m = e.chosen | (with_w as u8);'''),
    ('338: FpLoopConsistent reads the exposure slots filled at the start', FM,
     '''            let filled = e.chosen & 3;''',
     '''            let filled = e.chosen;'''),
    ('338: FpLoopConsistent\'s holders count the exposure slots\' ancestors', FM,
     '''                watched_holders(e, below & 3)''',
     '''                watched_holders(e, below)'''),
    # The loop clauses' premise (4): the first head meets FpLoopConsistent (rule 340).
    ('340: the entry records the masks before it evaluates the roots', CA,
     '''                actions.push(roots.clone());
                actions.push(Action::FpLoopMasks { common: *masks });''',
     '''                actions.push(Action::FpLoopMasks { common: *masks });
                actions.push(roots.clone());'''),
    ('340: the entry forgets the stored tags between the carried pointers\' clauses and the roots', CA,
     '''            if let Some((roots, masks, consistent)) = entry_roots.get(&snapshot) {
                actions.push(roots.clone());''',
     '''            if let Some((roots, masks, consistent)) = entry_roots.get(&snapshot) {
                actions.push(Action::ForgetAll);
                actions.push(roots.clone());'''),
    ('340: a carried root\'s clause takes the tag of a root the loop does not carry', CA,
     '''                            TagValue::Local(local) if carried_tags.contains(local) => {''',
     '''                            TagValue::Local(local) if !carried_tags.contains(local) => {'''),
    ('340: the root tag\'s writes activate only its holders', WA,
     '''                } else if tag == m::WATCHED_ROOT_TAG || tag == m::WATCHED_ROOT_CELL_TAG {''',
     '''                } else if tag == m::WATCHED_ROOT_CELL_TAG {'''),
    ('340: the masks the clause reads are not the fold\'s', FP,
     '''                wfp_calls!(loop_actives),
                wfp_calls!(loop_inits),''',
     '''                wfp_calls!(loop_actives) & 1,
                wfp_calls!(loop_inits),'''),
    ('340: the carried pointers\' clause at the entry writes the carried tag', CA,
     '''            body.insert_call(&model, source, position, args, Place::from(code));
            if check {
                for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {''',
     '''            body.insert_call(&model, source, position, args, Place::from(*tag_local));
            if check {
                for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {'''),
    ('340: the roots\' fold starts with no common slot', WA,
     '''            wcalls!(loop_common = if all { 0 } else { every });''',
     '''            wcalls!(loop_common = if all { 0 } else { 0 });'''),
    ('340: a tag of a wildcard tree counts as below its slots', 'library/kani_core/src/aliasing_watched_monitor_m.rs',
     '''            } else if s.tree_count != 0 && watched_tree_of(s, tag) != 0 {
                64''',
     '''            } else if s.tree_count != 0 && watched_tree_of(s, tag) != 0 {
                watched_below(tag)'''),
    ('340: the snapshot is taken after the roots are evaluated', CA,
     '''            let mut actions = vec![Action::LoopEntry { snapshot }];
            if let Some(saves) = loop_saves.get(&snapshot) {''',
     '''            let mut actions = vec![];
            if let Some(saves) = loop_saves.get(&snapshot) {'''),
    # The held fixes' report labels and pruning, at the loops (rules 305, 309).
    ('305: the loop head sets a report label that no assertion of the unit names', WA,
     '''            if unsafe { WATCHED_ALARM_LABEL } == 0 {
                unsafe { WATCHED_ALARM_LABEL = 1 };
            }''',
     '''            if unsafe { WATCHED_ALARM_LABEL } == 0 {
                unsafe { WATCHED_ALARM_LABEL = 9 };
            }'''),
    ('309: the latch masks LoopUsable in a run that reported nothing', WA,
     '''                let masked = poisoned & (poison || watched_is_ub(code));''',
     '''                let masked = poison || watched_is_ub(code);'''),
    # `on_path` and `above` through the monitor's functions, reading only `W` and `T` (rule 339).
    ('339: on_path reads the exposure slots too', FM,
     '''            s.chosen & s.valid & !watched_below(tag) & 3 == 0''',
     '''            s.chosen & s.valid & !watched_below(tag) == 0'''),
    ('339: above reads the exposure slots too', FM,
     '''            watched_below(a) & s.chosen & !watched_below(b) & 3 == 0''',
     '''            watched_below(a) & s.chosen & !watched_below(b) == 0'''),
    ('339: on_path is decided inline again, over every slot', FP,
     '''                ALIAS_ON_PATH => watched_m::watched_fp_on_path(s, tag),''',
     '''                ALIAS_ON_PATH => s.chosen & s.valid & !watched_m::watched_below(tag) == 0,'''),
    ('339: above is decided inline again, over every slot', FP,
     '''                    in_q & watched_m::watched_fp_above(s, tag, tag_q)''',
     '''                    in_q & (watched_m::watched_below(tag) & s.chosen & !watched_m::watched_below(tag_q) == 0)'''),
    ('339: above relates the pointers the other way round', FP,
     '''                    in_q & watched_m::watched_fp_above(s, tag, tag_q)''',
     '''                    in_q & watched_m::watched_fp_above(s, tag_q, tag)'''),
    ('339: on_path counts Disabled slots', FM,
     '''            s.chosen & s.valid & !watched_below(tag) & 3 == 0''',
     '''            s.chosen & !watched_below(tag) & 3 == 0'''),
    ('339: fp_alias_value reads a slot mask itself', FP,
     '''                ALIAS_ON_PATH => watched_m::watched_fp_on_path(s, tag),''',
     '''                ALIAS_ON_PATH => watched_m::watched_fp_on_path(wfp_m!(), tag) & (s.chosen != 0),'''),
    ('338: another glue function reads usable, which reads only W and T', FP,
     '''            let in_tracked = (obj != 0) & (obj == s.tracked_object_id);
            watched_m::watched_fp_loop_key(s, tag, in_tracked)''',
     '''            let in_tracked = (obj != 0) & (obj == s.tracked_object_id) & watched_m::watched_fp_usable(s, tag, false);
            watched_m::watched_fp_loop_key(s, tag, in_tracked)'''),
    ('336: FpLoopConsistent\'s filled slots are those of the head', FP,
     '''            let e = unsafe { &(*snapshot).m };
            let ok = !in_tracked
                | watched_m::fp_loop_consistent(''',
     '''            let e = wfp_m!();
            let ok = !in_tracked
                | watched_m::fp_loop_consistent('''),
    ('336: a key taken from a tag alone counts as outside the tracked object', FP,
     '''            watched_m::watched_fp_loop_key(wfp_m!(), tag, true)''',
     '''            watched_m::watched_fp_loop_key(wfp_m!(), tag, false)'''),
    ('336: the key outside every relation is a slot mask', FM,
     '''        pub const WATCHED_FP_KEY_NONE: u8 = 0x40;''',
     '''        pub const WATCHED_FP_KEY_NONE: u8 = 0x20;'''),
    ('336: a relation counts W between a carried and a fixed pointer', CA,
     '''            .map(|(a, b)| (a, b, a < c && b < c))''',
     '''            .map(|(a, b)| (a, b, a < c || b < c))'''),
    # Edits of the loop lift's sites that a reader of its code plausibly makes.
    # --- rule 307: depth reads hidden behind `!` (the call walk's lookbehind skips `!name(`) ---
    ('307, hidden depth read: in a proof the carried head never fills W with an earlier iteration\'s node', FP,
     '''            let (fill, anc, ok) = watched_m::watched_fp_loop_w(
                e,
                super::any_raw::<u8>() & 1 == 1,
                super::any_raw(),
            );''',
     '''            let (fill, anc, ok) = watched_m::watched_fp_loop_w(
                e,
                (super::any_raw::<u8>() & 1 == 1) & !fp_in_proof(),
                super::any_raw(),
            );'''),
    ('head view: the carried head never fills W (any mode)', FP,
     '''            let (fill, anc, ok) = watched_m::watched_fp_loop_w(
                e,
                super::any_raw::<u8>() & 1 == 1,
                super::any_raw(),
            );''',
     '''            let (fill, anc, ok) = watched_m::watched_fp_loop_w(
                e,
                false,
                super::any_raw(),
            );'''),
    ('head view: the carried tags are chosen as if W were never filled', FP,
     '''                watched_m::watched_fp_loop_tag(e, f.lc_fill, f.lc_anc, super::any_raw());''',
     '''                watched_m::watched_fp_loop_tag(e, false, f.lc_anc, super::any_raw());'''),
    ('307, hidden depth read: in a proof the head skips W\'s node after LoopHead', FP,
     '''            let f = wfp!();
            if f.lc_fill {
                let ok = watched_m::watched_fp_loop_fill(''',
     '''            let f = wfp!();
            if f.lc_fill & !fp_in_proof() {
                let ok = watched_m::watched_fp_loop_fill('''),
    ('305, hidden callee: fp_in_proof, which the head calls as `!fp_in_proof()`, writes begun', FP,
     '''            if fp_idle() {
                return false;
            }
            wfp!().depth != 0
        }''',
     '''            if fp_idle() {
                return false;
            }
            wfp!().begun = wfp!().depth != 0;
            wfp!().depth != 0
        }'''),
    ('307, hidden depth read: the plain head keeps the snapshot\'s slots in a proof (no havoc)', WA,
     '''            if wcalls!(spec) != 0 {
                return (0, 0, 0, 0);
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &*snapshot };
            let (common, writers, actives, inits) = (''',
     '''            if (wcalls!(spec) != 0) | !(!fp_in_proof()) {
                return (0, 0, 0, 0);
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &*snapshot };
            let (common, writers, actives, inits) = ('''),
    # --- widen the loop-head condition ---
    ('widened head condition: the begin returns before the fail-closed after a stub outside a proof', FP,
     '''        fn watched_fp_loop_begin(snapshot: *const WatchedStates) {
            if wfp_calls!(spec) != 0 {
                return;
            }''',
     '''        fn watched_fp_loop_begin(snapshot: *const WatchedStates) {
            if (wfp_calls!(spec) != 0) | (wfp!().stubbed & !wfp!().begun) {
                return;
            }'''),
    ('widened head condition: a stub no longer marks the run stubbed', FP,
     '''            f.stub_checks = true;
            f.stubbed = true;
''',
     '''            f.stub_checks = true;
'''),
    ('widened head condition: the gate no longer reads the past-loop-head mark', FP,
     '''            let fragment = fragment & !fp_past_loop_head();''',
     '''            let fragment = fragment;'''),
    # --- rule 307: footprint conditions the `bad` regex does not list, or arms it does not list ---
    ('307, `self.fp_status`: the latch drops its roots check in the footprint target', CA,
     '''                body.insert_check(check_type, source, position, Some(ok), MSG_LOOP_ROOTS);
            }
            Action::EndProtector { tag_local } => {''',
     '''                if self.fp_status.is_none() {
                    body.insert_check(check_type, source, position, Some(ok), MSG_LOOP_ROOTS);
                }
            }
            Action::EndProtector { tag_local } => {'''),
    ('307, arm not listed: ForgetAll is skipped in the footprint target', CA,
     '''            Action::ForgetAll | Action::ForgetContract => {
                let forget = self.model(KaniModel::AliasingForgetAll, vec![]);''',
     '''            Action::ForgetAll | Action::ForgetContract => {
                if self.fp.target {
                    return;
                }
                let forget = self.model(KaniModel::AliasingForgetAll, vec![]);'''),
    ('emission: loops in the footprint target get no head, latch or forget', CA,
     '''                && self.is_loop_contract_register(body, func)
            {
                // Kani puts the loop contract on the jump from this call to the loop head, which''',
     '''                && self.is_loop_contract_register(body, func)
                && !self.fp.target
            {
                // Kani puts the loop contract on the jump from this call to the loop head, which'''),
    ('emission: written pointers of the footprint target keep their tags at the head', CA,
     '''                        written.contains(local) && !carried_tags.contains(*tag)''',
     '''                        written.contains(local) && !carried_tags.contains(*tag) && !self.fp.target'''),
    ('head, any mode: pointers that a call in the loop assigns are not written', CA,
     '''                            .chain(match &block.terminator.kind {
                                TerminatorKind::Call { destination, .. } => Some(destination),
                                _ => None,
                            })
                            // A write through a pointer does not change the pointer.''',
     '''                            // A write through a pointer does not change the pointer.'''),
    ('emission: the carried pointers of the footprint target get no head choice', CA,
     '''                let carried =
                    self.loop_carried(body, &blocks, *head, &written, &entries, &pointed_to);''',
     '''                let carried = if self.fp.target {
                    None
                } else {
                    self.loop_carried(body, &blocks, *head, &written, &entries, &pointed_to)
                };'''),
    ('head: the loop entry no longer touches the post mode', WA,
     '''            // Footprints: a loop with a contract changes the state at the tracked byte.
            fp_after_call_touch();
''', ''),
    # --- the head's assumption of the predicates ---
    ('the head\'s assumption: the head assumes the clauses also where they were undecided at the entry', FP,
     '''            let assume = state & (INV_ENTRY_OK | INV_ITERATED) != 0;''',
     '''            let assume = state & (INV_ENTRY_OK | INV_ITERATED | INV_ENTRY_UNDECIDED) != 0;'''),
    ('the head\'s assumption: the entry counts an undecided clause as holding', FP,
     '''            let ok = holds & !f.alias_fail & !f.alias_undecided;''',
     '''            let ok = holds & !f.alias_fail;'''),
    ('the head\'s assumption: the head assumes the clauses on every path', FP,
     '''            let assume = state & (INV_ENTRY_OK | INV_ITERATED) != 0;''',
     '''            let assume = true | (state & (INV_ENTRY_OK | INV_ITERATED) != 0);'''),
    ('every latch checks: the first latch no longer reports the entry\'s failures', FP,
     '''                here | ((s & INV_ENTRY_FAIL != 0) as u8) * INV_CODE_ENTRY
                    | ((s & INV_ENTRY_UNDECIDED != 0) as u8) * INV_CODE_UNDECIDED''',
     '''                here'''),
    # --- the predicates' definitions (non-monotone in the view) ---
    ('the predicates\' definitions: on_path becomes existential (some valid filled slot above)', FM,
     '''            s.chosen & s.valid & !watched_below(tag) & 3 == 0''',
     '''            s.chosen & s.valid & watched_below(tag) & 3 != 0'''),
    ('the predicates\' definitions: usable_wr reads usable_rd', FP,
     '''                ALIAS_USABLE_WR => watched_m::watched_fp_usable(s, tag, true),''',
     '''                ALIAS_USABLE_WR => watched_m::watched_fp_usable(s, tag, false),'''),
    ('the predicates\' definitions: a reference is described at every byte of its object', FP,
     '''            let in_range = (range == usize::MAX)
                || ((s.tracked_offset >= start) && (s.tracked_offset - start < range));''',
     '''            let in_range = true;'''),
    ('the predicates\' definitions: above decides a q of another tree', FP,
     '''                    if in_q & !watched_m::watched_fp_own_tag(s, tag_q) {
                        return ALIAS_UNDECIDED;
                    }''', ''),
    # --- the clause walk and the loop detection: the marker of the register function ---
    ('308/17: the clause walks no longer find the loop contract register', CA,
     '''    crate::kani_middle::attributes::fn_marker(instance.def).as_deref()
        == Some("kani_register_loop_contract")''',
     '''    crate::kani_middle::attributes::fn_marker(instance.def).as_deref()
        == Some("kani_register_loop_contract_id")'''),
    ('head: the loop detection no longer finds the loop contract register', CA,
     '''            KaniAttributes::for_def_id(self.tcx, def.def_id()).fn_marker()
                == Some(Symbol::intern("kani_register_loop_contract"))''',
     '''            KaniAttributes::for_def_id(self.tcx, def.def_id()).fn_marker()
                == Some(Symbol::intern("kani_register_loop_contract_id"))'''),
    ('polarity: the head assumes known too (as written, for the code before fp_alias fails closed)',
     FP,
     '''            } else if ctx == ALIAS_CTX_ASSUME {
                if kind != ALIAS_KNOWN {
                    super::assume(value != ALIAS_FALSE);
                }
            } else {''',
     '''            } else if ctx == ALIAS_CTX_ASSUME {
                super::assume(value != ALIAS_FALSE);
            } else {'''),
    ('304: a loop function writes the state through a closure (no goto prefix)', FP,
     '''            f.lc_fill = fill;
            f.lc_anc = anc;
            f.loop_havocked = true;''',
     '''            let mut set = |a: bool, b: u8| {
                f.lc_fill = a;
                f.lc_anc = b;
            };
            set(fill, anc);
            f.loop_havocked = true;'''),
    ('polarity: the invariant\'s own evaluations at the entry run in the checking context too late (IGNORE leak at the head)', FP,
     '''            f.alias_busy = false;
            f.alias_ctx = ALIAS_CTX_OUTSIDE;
            super::assume(!assume | holds);''',
     '''            f.alias_busy = false;
            f.alias_ctx = ALIAS_CTX_IGNORE;
            super::assume(!assume | holds);'''),
    # Rule 340: the modifies wrapper's references to whole arguments, and the latch's check.
    ('343: a mutable borrow of a whole argument counts as a unique one', CA,
     '''            UpvarCapture::ByRef(BorrowKind::UniqueImmutable) => Some((field, true)),''',
     '''            UpvarCapture::ByRef(BorrowKind::UniqueImmutable | BorrowKind::Mutable) => Some((field, true)),'''),
    ('343: the captures trust the borrow\'s kind and drop no field the wrapper writes through', CA,
     '''    let written = capture_writes(body, &fields, &copies);''',
     '''    let written: HashSet<usize> = HashSet::new();'''),
    ('343: the captures no longer rule out a written environment', CA,
     '''    if env_written(body) {
        return ArgCaptures::default();
    }
    let copies = local_copies(''',
     '''    let copies = local_copies('''),
    ('343: a write of the argument counts only through a unique reference', CA,
     '''            if ptx.is_mutating()
                && let Some(field) = self.field(place, &[CapturePlace::Argument])
            {''',
     '''            if ptx.is_mutating()
                && let Some(field) = self.field(place, &[CapturePlace::Argument])
                && self.unique(field)
            {'''),
    ('343: an unread `&raw mut` of the argument counts as unread', CA,
     '''                    let unread = *kind == RawPtrKind::Const
                        && self.dest.is_some_and(|dest| self.mentions.get(&dest) == Some(&1));''',
     '''                    let unread = self.dest.is_some_and(|dest| self.mentions.get(&dest) == Some(&1));'''),
    ('343: a copy of a unique reference passed elsewhere is not a write', CA,
     '''                    if let Some(field) = self.field(place, &[CapturePlace::Reference])
                        && self.unique(field)
                        && !self.copy_stmt
                    {
                        self.written.insert(field);
                    }
                }
                _ => {}
            }
            self.super_operand(operand, location);''',
     '''                }
                _ => {}
            }
            self.super_operand(operand, location);'''),
    ('343: a field of the argument is no place of the argument', CA,
     '''            if below.iter().any(|e| matches!(e, ProjectionElem::Deref)) {''',
     '''            if !below.is_empty() {'''),
    ('343: an exact use through a local that loads the argument, whatever tag it got', CA,
     '''    if through_arg_capture(place, captures, &HashSet::new()).as_ref() != Some(loaded) {
        return None;
    }
''',
     ''''''),
    ('343: the latch no longer fails when the roots were too narrow', CA,
     '''                body.insert_check(check_type, source, position, Some(ok), MSG_LOOP_ROOTS);
            }
            Action::EndProtector { tag_local } => {''',
     '''            }
            Action::EndProtector { tag_local } => {'''),
    ('343: the latch checks no writer', CA,
     '''                        Operand::Copy(field(0)),
                        Operand::Copy(field(1)),''',
     '''                        Operand::Copy(field(0)),
                        Operand::Constant(ConstOperand {
                            span,
                            user_ty: None,
                            const_: MirConst::try_from_uint(0, UintTy::U64).unwrap(),
                        }),'''),
    ('343: the glue passes the monitor\'s latch no writer', WA,
     '''                watched_m::watched_loop_latch(
                    wm!(),
                    &e.m,
                    common as u8,
                    writers as u8,''',
     '''                watched_m::watched_loop_latch(
                    wm!(),
                    &e.m,
                    common as u8,
                    0,'''),
    # Rules 341 and 342: the loop head's precision for writing loops.
    ('341: the latch of monitor v1 no longer checks the interior-mutable Reserved slots the head kept', WM,
     '''            let lost = (writer | rim) & e.valid & !x.valid;''',
     '''            let lost = writer & e.valid & !x.valid;'''),
    ('341: monitor k keeps every interior-mutable Reserved slot valid, also those a write may activate', WK,
     '''            // `watched_slot_loop_latch` fails an iteration that disables it.
            let rim = e.interior & !e.active & !e.frozen & !may_activate;''',
     '''            // `watched_slot_loop_latch` fails an iteration that disables it.
            let rim = e.interior & !e.active & !e.frozen;'''),
    ('341: monitor m reads the kept slots from the head\'s state instead of the snapshot', WMM,
     '''            // (`rim_kept`, read from `e` only) stays valid, as in `watched_slot_loop_head`.
            let rim_kept = e.interior & !e.active & !e.frozen & !may_activate;''',
     '''            // (`rim_kept`, read from `e` only) stays valid, as in `watched_slot_loop_head`.
            let rim_kept = s.interior & !s.active & !s.frozen & !may_activate;'''),
    ('341: the latch of monitor m no longer checks the kept slots', WMM,
     '''            let lost = (writers | rim_kept) & e.valid & !s.valid;''',
     '''            let lost = writers & e.valid & !s.valid;'''),
    ('342: every written root activates only its path, exact or not', WA,
     '''                let actives = if exact {''',
     '''                let actives = if exact || is_write {'''),
    ('342: the roots narrow exact roots, the carried roots\' clause does not', FM,
     '''            let act = if exact {
                below & 3
            } else if tag == WATCHED_ROOT_TAG {
                WATCHED_ALL_SLOTS
            } else {''',
     '''            let act = if tag == WATCHED_ROOT_TAG {
                WATCHED_ALL_SLOTS
            } else {'''),
    ('342: every root call is told its root is exact', CA,
     '''                    let exact_operand = bool_operand(exact);''',
     '''                    let exact_operand = bool_operand(true);'''),
    ('342: a carried pointer\'s root may be exact', CA,
     '''                            None => tags.push((TagValue::Local(local), is_write, false, None)),''',
     '''                            None => tags.push((TagValue::Local(local), is_write, exact, None)),'''),
    ('342: the carried roots\' clause gets another flag than its element of the roots', CA,
     '''                            exact: *exact,''',
     '''                            exact: true,'''),
    ('342: the glue tells the clause its root is not exact', FP,
     '''                    tag,
                    is_write,
                    exact,
                );
            if !check {''',
     '''                    tag,
                    is_write,
                    false,
                );
            if !check {'''),
    ('343: the latch glue tells the monitor that every interior-mutable slot may become active', WA,
     '''            let e = unsafe { &*snapshot };
            let ok = wselect!(
                watched_v1::watched_loop_latch(''',
     '''            let e = unsafe { &*snapshot };
            let actives = actives | (e.m.interior as u64);
            let ok = wselect!(
                watched_v1::watched_loop_latch('''),
    ('341: the head of monitor m keeps the slots that only the loop\'s writers may activate', WMM,
     '''            let keep = e.chosen;
            // A Reserved slot with interior mutability that no write of the loop is local to''',
     '''            let keep = e.chosen;
            let may_activate = may_activate & writers;
            // A Reserved slot with interior mutability that no write of the loop is local to'''),
    ('341: the latch of monitor m fails only for the writers\' part of the lost slots', WMM,
     '''(e.chosen & ((common & !keep) | lost | activated | inited) == 0) & (e.lost | !s.lost)''',
     '''(e.chosen & ((common & !keep) | (lost & writers) | activated | inited) == 0) & (e.lost | !s.lost)'''),
    ('342: the root calls are told that a carried root is exact, its clause is not', CA,
     '''                    let exact_operand = bool_operand(exact);''',
     '''                    let exact = exact || whole;
                    let exact_operand = bool_operand(exact);'''),
    ('342: the pointer root tells the tag root that every written root is exact', WA,
     '''            let tracked = wrun!(m, s, { s.tracked_object_id });
            if obj == tracked {''',
     '''            let tracked = wrun!(m, s, { s.tracked_object_id });
            let exact = exact | is_write;
            if obj == tracked {'''),
    ('342: where the loop starts, the carried roots\' clauses are not checked', CA,
     '''                actions.push(Action::FpLoopMasks { common: *masks });
                actions.extend(consistent.iter().cloned());''',
     '''                actions.push(Action::FpLoopMasks { common: *masks });'''),
    ('342: where the loop starts, the carried roots\' clauses are assumed, not checked', CA,
     '''                entry_roots.insert(snapshot, (roots.clone(), masks, consistent(true)));''',
     '''                entry_roots.insert(snapshot, (roots.clone(), masks, consistent(false)));'''),
    ('342: the carried roots\' clauses are checked before the loop\'s masks are recorded', CA,
     '''                actions.push(roots.clone());
                actions.push(Action::FpLoopMasks { common: *masks });
                actions.extend(consistent.iter().cloned());''',
     '''                actions.extend(consistent.iter().cloned());
                actions.push(roots.clone());
                actions.push(Action::FpLoopMasks { common: *masks });'''),
    ('341: the latch of monitor v1 reads its own kept slots, wider than the head\'s', WM,
     '''            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let lost = (writer | rim) & e.valid & !x.valid;''',
     '''            let may_activate = may_activate & writer;
            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let lost = (writer | rim) & e.valid & !x.valid;'''),
    ('341: the latch of monitor k accepts an iteration that activates a slot no write may', WK,
     '''            !e.chosen | ((!local | keep) & !lost & !activated & !inited)''',
     '''            !e.chosen | ((!local | keep) & !lost & !inited)'''),
    ('342: the clause\'s check fails as nothing, so a broken step goes unreported', CA,
     '''                if check {
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        MSG_LOOP_CARRIED_ROOTS,
                    );
                }''',
     '''                if check && !exact {
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        MSG_LOOP_CARRIED_ROOTS,
                    );
                }'''),
    ('340: an exact written root activates nothing, not even the slots above it', WA,
     '''                let actives = if exact {
                    below
                } else if''',
     '''                let actives = if exact {
                    0
                } else if'''),
    ('342: the pointer range root binds the flag again', WA,
     '''            if covers {
                watched_aliasing_loop_root_tag(tag, is_write, exact);''',
     '''            let exact = true;
            if covers {
                watched_aliasing_loop_root_tag(tag, is_write, exact);'''),
    # The checks of a loop's clauses where the loop starts and where an iteration ends (rule 344), and
    # the tests of every loop check (rule 345). Each of the first seven gives a false VERIFIED on a
    # program with undefined behavior, or loses a report, that a test of `aliasing-contracts` or
    # `aliasing` catches by its effect.
    ('344: a carried reference counts only at its pointee where the loop starts', CA,
     '''                            let root = if !whole
                                && (ptr_ty.kind().is_ref() || (exact && ptr_ty.kind().is_raw_ptr()))
                            {''',
     '''                            let root = if ptr_ty.kind().is_ref()
                                || (exact && ptr_ty.kind().is_raw_ptr())
                            {'''),
    ('344: the carried pointers\' known is no longer checked', CA,
     '''for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {''',
     '''for (bad, msg) in [(2, MSG_LOOP_CARRIED_USABLE)] {'''),
    ('344: known and usable are checked where an iteration ends only, not where the loop starts', CA,
     '''            if check {
                for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {''',
     '''            if at == FpLoopAt::Latch {
                for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {'''),
    ('344: the relations clause is no longer checked', CA,
     '''            body.insert_call(&model, source, position, args, Place::from(ok));
            if check {
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(ok),
                    MSG_LOOP_CARRIED_RELATION,
                );
            }
''',
     '''            body.insert_call(&model, source, position, args, Place::from(ok));
'''),
    ('344: the carried roots\' clause is no longer checked', CA,
     '''                body.insert_call(&model, source, position, args, Place::from(ok));
                if check {
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        MSG_LOOP_CARRIED_ROOTS,
                    );
                }
''',
     '''                body.insert_call(&model, source, position, args, Place::from(ok));
'''),
    ('344: the head returns no slot as one only the loop\'s accesses reach, for the latch', WA,
     '''            (common, writers, actives, inits)
        }''',
     '''            (0, writers, actives, inits)
        }'''),
    ('344: the head returns every slot as one a write of the loop may activate, for the latch', WA,
     '''            (common, writers, actives, inits)
        }''',
     '''            (common, writers, u64::MAX, inits)
        }'''),
    ('343: the latch no longer checks the head\'s inits mask', WA,
     '''                    actives as u8,
                    inits as u8,
                )
            );''',
     '''                    actives as u8,
                    0xFF,
                )
            );'''),
    ('343: the latch no longer checks that the slots the loop writes through stay valid', WA,
     '''                watched_m::watched_loop_latch(
                    wm!(),
                    &e.m,
                    common as u8,
                    writers as u8,''',
     '''                watched_m::watched_loop_latch(
                    wm!(),
                    &e.m,
                    common as u8,
                    0,'''),
    ('345: the message of the known clause changes, which no test expects', CA,
     '''    contract: a pointer that it carries from one iteration to the next has a tag the checks do \\
    not know";''',
     '''    contract: a pointer that it carries from one iteration to the next has a tag that the checks \\
    do not know";'''),
]
