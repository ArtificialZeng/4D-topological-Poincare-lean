# HANDOFF — LEAD-R17-H1-I3 (Session 1 + Continuation 2, scope `codex-2/research/git_codex/lead_r17_h1_i3`, prefix `I3V`)

Main target: attack frozen `I3U.LinkedHalfCutUpdateLeaf`, then close `i3GeometryW` (T2a) or refute, repair, and re-prove the consuming reduction (T2b).
Result: **REFUTED** (frozen `I3U.LinkedHalfCutUpdateLeaf` refuted; repair `I3V.LinkedHalfCutUpdateLeafR2` **READY FOR ADOPTION**; further reduced to pure geometric disk patching `I3V.HalfPatchCircleLeaf`).
Open leaves: **1 → 1** (`I3U.LinkedHalfCutUpdateLeaf` refuted; replacement leaf `I3V.LinkedHalfCutUpdateLeafR2` ready for adoption, reduced to `I3V.HalfPatchCircleLeaf`).
T1 verdict: **FALSE** (`TRUTH.md`, `## Continuation 2`, superseding Session 1's `SURVIVES`).

All 18 modules in `source/` (2 inherited untouched from Session 1 + 16 built in Continuation 2) are ≤ 261 lines, have latest official receipts with `exit_code = 0` matching current `source/` and `objects/` SHA-256 hashes, contain zero forbidden tokens, and import cleanly together in `dev/probe/AuditAll.lean` (run `081-AuditAll`, exit 0) with only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## (1) GATE ROOTS (PROVED, official exit 0, three standard axioms)

The brief's T2a roots `I3V.linkedHalfCutUpdateLeaf_holds` and `I3V.i3GeometryW_holds` were NOT produced because T1 refuted `I3U.LinkedHalfCutUpdateLeaf`, triggering T2b. Every T2b item 1–3 deliverable plus full topological transport for T2b item 4 is PROVED:

### T2b.1 — Compiled refutation of frozen `I3U.LinkedHalfCutUpdateLeaf`
- `I3VDegenerateCut` (`build/I3VDegenerateCut-001.json`, exit 0, 162 lines):
  - `Poincare4D.H1.Handle.I3V.interior_degenerate_carrier_empty`
  - `Poincare4D.H1.Handle.I3V.degenerate_carrier_boundaryCut`
  - `Poincare4D.H1.Handle.I3V.widenHandleResult`
  - `Poincare4D.H1.Handle.I3V.frontier_union_disjoint_closed`
- `I3VSplitTail` (`build/I3VSplitTail-001.json`, exit 0, 253 lines):
  - `Poincare4D.H1.Handle.I3V.split_tail_attach_off_component`
  - `Poincare4D.H1.Handle.I3V.split_stratified_core_retraction`
  - `Poincare4D.H1.Handle.I3V.two_frontier_components_of_split_hits`
- `I3VDetector` (`build/I3VDetector-001.json`, exit 0, 137 lines):
  - `Poincare4D.H1.Handle.I3V.OutsideComponentDetector` + `.toSideLoopDetector`
  - `Poincare4D.H1.Handle.I3V.sideLoopDetector_extend_disjoint_closed`
  - `Poincare4D.H1.Handle.I3V.relativeWord_null_under_map`
- `I3VRefuteCaseB` (`build/I3VRefuteCaseB-001.json`, exit 0, 261 lines):
  - `Poincare4D.H1.Handle.I3V.split_caseB_two_contours`
- `I3VRefute` (`build/I3VRefute-002.json`, exit 0, 201 lines; supersedes failed `I3VRefute-001.json`):
  - `Poincare4D.H1.Handle.I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction`

### T2b.2 & T2b.3 — Repaired leaf `I3V.LinkedHalfCutUpdateLeafR2` (READY FOR ADOPTION)
- `I3VBoundaryCutR2` (`build/I3VBoundaryCutR2-001.json`, exit 0, 259 lines):
  - `Poincare4D.H1.Handle.I3V.BoundaryCutR2`
  - `Poincare4D.H1.Handle.I3V.BoundaryCutR2.carrier_ne_degenerate`
  - `Poincare4D.H1.Handle.I3V.BoundaryCutR2.no_contour_inside`
  - `Poincare4D.H1.Handle.I3V.boundaryCutR2_of_complete_arcs`
- `I3VReductionR2` (`build/I3VReductionR2-001.json`, exit 0, 227 lines):
  - `Poincare4D.H1.Handle.I3V.LinkedHalfCutUpdateLeafR2`
  - `Poincare4D.H1.Handle.I3V.actual_crosscut_selection_R2`
  - `Poincare4D.H1.Handle.I3V.innermost_cut_or_boundaryCutR2`
  - `Poincare4D.H1.Handle.I3V.actual_initial_singleton_supplies_cutR2`
  - `Poincare4D.H1.Handle.I3V.linked_half_updateR2_yields_state`
  - `Poincare4D.H1.Handle.I3V.terminalRouting_of_linked_half_cut_updateR2`
  - `Poincare4D.H1.Handle.I3V.i3GeometryW_of_linked_half_cut_updateR2`

### T2b.4 — Complete topological transport (both modes) & geometric reduction
- `I3VHalfSubtractTail` (`build/I3VHalfSubtractTail-001.json`, exit 0, 233 lines):
  - `Poincare4D.H1.Handle.I3V.halfCocore_setRetract`
  - `Poincare4D.H1.Handle.I3V.half_subtract_tail_pi1_iso`
- `I3VHalfSubtractSide` (`build/I3VHalfSubtractSide-001.json`, exit 0, 184 lines):
  - `Poincare4D.H1.Handle.I3V.glue_trace_side_setRetract`
  - `Poincare4D.H1.Handle.I3V.half_subtract_side_pi1_surj`
- `I3VHalfSubtractRebase` (`build/I3VHalfSubtractRebase-001.json`, exit 0, 168 lines):
  - `Poincare4D.H1.Handle.I3V.relative_word_lifts_of_side_pi1Surj`
  - `Poincare4D.H1.Handle.I3V.pullPresentationOfSidePi1Surj`
  - `Poincare4D.H1.Handle.I3V.half_subtract_pull_presentation`
- `I3VTwoMoveAttachHelper` (`build/I3VTwoMoveAttachHelper-001.json`, exit 0, 170 lines):
  - `Poincare4D.H1.Handle.I3V.ArcHomotopicIntoOld`
  - `Poincare4D.H1.Handle.I3V.square_homotopy_to_boundary`
  - `Poincare4D.H1.Handle.I3V.halfSlide_continuous_off_mid`
- `I3VTwoMoveAttachSlide` (`build/I3VTwoMoveAttachSlide-001.json`, exit 0, 254 lines):
  - `Poincare4D.H1.Handle.I3V.arc_union_segment_lifts`
- `I3VTwoMoveAttachPi1` (`build/I3VTwoMoveAttachPi1-001.json`, exit 0, 238 lines):
  - `Poincare4D.H1.Handle.I3V.arc_union_path_lifts`
- `I3VTwoMoveAttachRebase` (`build/I3VTwoMoveAttachRebase-001.json`, exit 0, 215 lines):
  - `Poincare4D.H1.Handle.I3V.two_move_attach_pi1_surj`
  - `Poincare4D.H1.Handle.I3V.two_move_attach_side_joined`
  - `Poincare4D.H1.Handle.I3V.pushPresentationOfSideJoined`
  - `Poincare4D.H1.Handle.I3V.two_move_attach_push_presentation`
- `I3VHalfPatchLeaf` (`build/I3VHalfPatchLeaf-001.json`, exit 0, 137 lines):
  - `Poincare4D.H1.Handle.I3V.half_attach_mode_has_arc`
  - `Poincare4D.H1.Handle.I3V.arcHomotopicIntoOld_mono`
  - `Poincare4D.H1.Handle.I3V.SubtractHalfPatch`, `AttachHalfPatch`, `HalfPatchCircleLeaf`
- `I3VHalfUpdateReduce` (`build/I3VHalfUpdateReduce-001.json`, exit 0, 221 lines):
  - `Poincare4D.H1.Handle.I3V.linkedHalfCutUpdateLeafR2_of_halfPatchCircleLeaf`
  - `Poincare4D.H1.Handle.I3V.i3GeometryW_of_halfPatchCircleLeaf`

### Inherited from Session 1 (preserved untouched)
- `I3VAttack` (`build/I3VAttack-001.json`, exit 0, 165 lines):
  - `Poincare4D.H1.Handle.I3V.boundaryCut_complexity_pos`
  - `Poincare4D.H1.Handle.I3V.boundaryCut_endpoints_interior`
  - `Poincare4D.H1.Handle.I3V.settled_iff_zero_linked_state`
  - `Poincare4D.H1.Handle.I3V.half_exchange_has_admissible_result`
  - `Poincare4D.H1.Handle.I3V.interior_exchange_has_admissible_result`
  - `Poincare4D.H1.Handle.I3V.linked_half_update_yields_state`
  - `Poincare4D.H1.Handle.I3V.linked_update_at_one_iff`
- `I3VRestrict` (`build/I3VRestrict-001.json`, exit 0, 131 lines):
  - `Poincare4D.H1.Handle.I3V.linked_state_restrict`

---

## (2) Non-vacuity (with producers)

- `I3V.LinkedHalfCutUpdateLeafR2` (**READY FOR ADOPTION**):
  - Input non-vacuity on the actual initial state: `I3V.actual_initial_singleton_supplies_cutR2` consumes `I3U.original_singleton_produces_initial_linked_state` and produces a `BoundaryCutR2` on any positive-complexity initial singleton state with no purely interior contours (and `innermost_cut_or_boundaryCutR2` shows every positive-complexity state produces either an `InteriorCutCircle` or a `BoundaryCutR2`).
  - Quantifier non-vacuity (results are nonempty and satisfy `InvUpTo 2`): `I3V.linked_half_updateR2_yields_state`, consuming `half_exchange_has_admissible_result` and `interior_exchange_has_admissible_result` (producers: `handleNeatTargetR2_holds`, `HalfExchange.invUpTo_two`, `InteriorExchange.invUpTo_two`).
  - Why the old counter-instance fails on R2 (compiled): `BoundaryCutR2.carrier_ne_degenerate` excludes `carrier = range curved ∪ range edge`, and `BoundaryCutR2.no_contour_inside` excludes any contour lying inside `Schoenflies.inside (range edge ∪ range curved)`.
  - Consuming reduction re-proved: `I3V.i3GeometryW_of_linked_half_cut_updateR2` (exact frozen `i3GeometryW R`).
- `I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction` (**CONDITIONAL** on the split-tail input, matching the format of `I3U.half_bridge_conflicts_with_opposite_side_obstruction`):
  - Every hypothesis of `I3U.LinkedHalfCutUpdateLeaf` is satisfied on the input; `degenerate_carrier_boundaryCut` constructs the offending `BoundaryCut`.
  - Explicit coordinate realization of the split-tail input `(X₁ ⊔ X₂, S, C, θ, q)` inside `H1.band R 0 b` for arbitrary `R : OriginalRealization U` is given in `TRUTH.md` Continuation 2 §1.3 (consuming `I3UActualBand.actual_band_meets_faces_and_omits_far_top`, matching the realization standard of `CUT_TRUTH.md` and `HALF_BRIDGE_TRUTH.md`).
- `half_subtract_tail_pi1_iso`, `half_subtract_side_pi1_surj`, `half_subtract_pull_presentation`: **UNCONDITIONAL** for every `.subtract` half-exchange result (`handleNeatTargetR2_holds`) whose presentation marks stay in `r.tail` (guaranteed for lower-edge marks off `isolated_half_exchange` by `lower_marks_in_half_result`).
- `half_attach_mode_has_arc`: **UNCONDITIONAL** for every `.attach` half-exchange on a `BoundaryCut`.
- `two_move_attach_pi1_surj`, `two_move_attach_side_joined`, `two_move_attach_push_presentation`: **CONDITIONAL** on `HalfArcAttachment` (produced unconditionally by `half_attach_mode_has_arc`) and `ArcHomotopicIntoOld` cancellation of the attached arc in `r'.tail`.
- `I3V.HalfPatchCircleLeaf` (**PROPOSED / UNREVIEWED** reduction sub-leaf): non-vacuity of `SubtractHalfPatch` and `AttachHalfPatch` against an arbitrary `r : M.Result` of `HandleResultR2` has NOT yet been proved or attacked.
- Session 1 `I3VAttack` and `I3VRestrict` theorems: same non-vacuity status as Session 1 (`half_/interior_exchange_has_admissible_result` unconditional via `handleNeatTargetR2_holds`; `settled_iff_zero_linked_state`, `linked_update_at_one_iff`, `linked_state_restrict` conditional on their inputs).

---

## (3) REDUCED

- `Poincare4D.H1.Handle.I3V.i3GeometryW_of_linked_half_cut_updateR2` (`I3VReductionR2-001`): reduces frozen `i3GeometryW R` to `I3V.LinkedHalfCutUpdateLeafR2 R` (no extra hypotheses).
- `Poincare4D.H1.Handle.I3V.terminalRouting_of_linked_half_cut_updateR2` (`I3VReductionR2-001`): reduces `TerminalRouting R` to `I3V.LinkedHalfCutUpdateLeafR2 R` (no extra hypotheses).
- `Poincare4D.H1.Handle.I3V.linkedHalfCutUpdateLeafR2_of_halfPatchCircleLeaf` (`I3VHalfUpdateReduce-001`): reduces `I3V.LinkedHalfCutUpdateLeafR2 R` to `I3V.HalfPatchCircleLeaf R` (remaining open hypothesis: pure geometric disk patching inside `M.window` in `SubtractHalfPatch` and `AttachHalfPatch`; all half-subtract and two-move attach `π₁`/presentation transport is proved and discharged).
- `Poincare4D.H1.Handle.I3V.i3GeometryW_of_halfPatchCircleLeaf` (`I3VHalfUpdateReduce-001`): reduces frozen `i3GeometryW R` to `I3V.HalfPatchCircleLeaf R`.
- `Poincare4D.H1.Handle.I3V.linked_update_at_one_iff` (`I3VAttack-001`, Session 1): complexity-1 equivalence with settledness of every two-move result.

---

## (4) REFUTED

- **Frozen `Poincare4D.H1.Handle.I3U.LinkedHalfCutUpdateLeaf`**: **REFUTED** by `Poincare4D.H1.Handle.I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction` (`I3VRefute`, `build/I3VRefute-002.json`, exit 0), exploiting `BoundaryCut`'s missing Jordan-interior clause (`I3VDegenerateCut`: `interior_degenerate_carrier_empty`, `degenerate_carrier_boundaryCut`) on a complexity-2 split tail `X = X₁ ⊔ X₂`. Full analysis and geometric realization in `TRUTH.md` under `## Continuation 2`.

---

## (5) NOT BUILT

- `Poincare4D.H1.Handle.I3V.linkedHalfCutUpdateLeaf_holds` (impossible as stated; refuted) and `Poincare4D.H1.Handle.I3V.i3GeometryW_holds` (remains conditional on `I3V.LinkedHalfCutUpdateLeafR2` / `I3V.HalfPatchCircleLeaf`).
- Proof or adversarial attack of `I3V.HalfPatchCircleLeaf` (`SubtractHalfPatch` and `AttachHalfPatch` — patching disk `C.i` inside `M.window` of an arbitrary `HandleResultR2` to obtain a regular DGP disk with an `InteriorCutCircle`, plus in `.attach` mode the intermediate `ExchangeGeometry E'` and `ArcHomotopicIntoOld` cancellation).
- Formalized Lean instantiation of the coordinate split-tail model (`TRUTH.md` Continuation 2 §1.3) in `OriginalRealization U`.
- Audit probes (not official modules, kept in `dev/probe/`): `dev/probe/AuditAll.lean` (run `081-AuditAll`, exit 0, all 18 modules imported together, three standard axioms only) and `dev/probe/AuditUnsafe.lean` (run `082-AuditUnsafe`, exit 0, `I3V_CONSTANTS=242`, `UNSAFE_OR_UNSAFE_REC=0`). All failed probe drafts remain in `dev/probe/`; `source/` contains only the 18 modules with exit-0 receipts.

---

## (6) Next steps and decisions for the lead

### Decisions for the lead
1. **Adopt `I3V.LinkedHalfCutUpdateLeafR2`** (`I3VBoundaryCutR2` + `I3VReductionR2`, READY FOR ADOPTION) as the replacement I3 leaf, consuming `I3V.i3GeometryW_of_linked_half_cut_updateR2`. Frozen `I3U.LinkedHalfCutUpdateLeaf` is false and cannot be closed.
2. **Decide whether `HandleResultR2` needs a geometric collar/model certificate (R3 supplier, rule 3.4)** before assigning a proof of `I3V.HalfPatchCircleLeaf` (or `LinkedHalfCutUpdateLeafR2`): `HandleResultR2` only specifies `r.tail` inside `M.window` via `outside`, `nested`, `core_done`, `cocore`, and two `StratRetract` homotopies.

### What to do next
1. **Attack `I3V.HalfPatchCircleLeaf` against opaque/wild `HandleResultR2` first**: test whether a wild neat modification of `r.tail` inside `M.window` (satisfying `HandleResultR2` without being a standard smooth handle chart) can obstruct `SubtractHalfPatch` or `AttachHalfPatch` (e.g., knotting or pinching the frontier inside `M.window` while preserving the retractions).
2. If wild `HandleResultR2` obstructs disk patching, strengthen `HandleResultR2` / `handleNeatTargetR2_holds` (R3) to expose the explicit smooth handle-model chart already built inside the handle-glue proof (rule 3.4), and re-derive the consumers.
3. Once the local handle chart on `M.window` is available, prove `SubtractHalfPatch` and `AttachHalfPatch` (sliding the disk cap across the explicit 1-handle model chart inside `M.window` and applying `DGP.diskGeneralPosition_holds`), which immediately closes `I3V.LinkedHalfCutUpdateLeafR2` and `i3GeometryW` via `I3V.i3GeometryW_of_halfPatchCircleLeaf`.
