# LEAD-CX-PLACEMENT-R2 (follow-up from the lead, 2026-11-12): revision 2 of the Theorem 5.1 placement contract

You wrote the placement contract `lead_placement_contract` (statements `PlacementGeometry`,
`ControlledSBPlacementTarget`, the proved `PlacementProjection`, `ROW8_STATE.md`). The independent review
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_collar/REVIEW.md` found one BLOCKER
(F1), two MAJOR findings (F2, F3) and three smaller ones (F4–F6). Read that review completely before anything else.
Your task is revision 2: statements, the re-proved projection, sanity lemmas and the decomposition of the proof of
Theorem 5.1 into frozen statements. Nothing of the geometric existence theorem is to be proved. After the freeze
you STOP; a separate session reviews revision 2 before anything consumes it.

State of the project you need: Theorem 8.1 for the ideal design is proved (`idealTheorem81_holds`, accepted today),
so row 8 (this contract and the proof of Theorem 5.1 behind it) is now the critical path of Casson standardness.
The original theorem `poincare_4d_topological` is INCOMPLETE.

## Boundaries (no sandbox; binding)
- Write ONLY inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2`
  (prepared and tested by the lead: `python3 dev/probe/run.py dev/probe/Imp.lean` passes and shows that
  `PlacementProjection`, `CollarEndpointTarget` and the threading contract import together). Revision 1 (the scope
  `lead_placement_contract`) stays unchanged and read-only; so does every other scope. No Git state changes, no
  installs, no config or environment edits, no sub-agents.
- New module names and a new namespace, so that nothing shadows revision 1: modules `PlacementGeometryR2`,
  `ControlledSBPlacementTargetR2`, `PlacementProjectionR2`, `PlacementSanityR2`, `Theorem51DecompositionR2`,
  `AuditPlacementContractR2`; namespace `Poincare4D.PlacementContractR2`. Definitions of revision 1 that the review
  passed unchanged may be reused by importing revision 1 (do not copy them); a definition that changes is restated
  in the new namespace.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there). Caps 240 s / 8 GiB: split modules,
  never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. An unproved statement is a `def … : Prop`, never an axiom and never a
  hypothesis hidden in a structure that a later theorem silently assumes inhabited.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module
  and write the last error and your diagnosis in `HANDOFF.md`.
- If a sentence of this brief is false or a decision below cannot be carried out as written, do not force it:
  record the exact reason in `HANDOFF.md`, choose the nearest correct formulation, mark it "DEVIATION FROM BRIEF",
  and continue. The review findings may not be ignored; the lead's formulations may be improved.

## Decisions of the lead (the direction; the exact Lean is yours)
### F1 (BLOCKER): no frontier in the ambient `N`
Every frontier and boundary statement of the record is stated INSIDE the given six-stage tower `Stage Q 5`, the space
Freedman's theorem is about (p. 393, F:1552–1558). The fields `frontier_eq` and `frontier_boundary` of revision 1 are
removed. Replace them by:
1. `boundary_meet`: `range intoTower ∩ physicalBoundary Q 5 = range (rootAttaching Q 5)` — the placed `K` meets the
   old tower boundary exactly in the full closed attaching solid torus, rim included.
2. `stage_frontier`: the frontier of `range intoTower`, computed in the topology of `Stage Q 5`, equals
   `intoTower '' defining.positiveFrontier`. (In the stage, which has the physical boundary, the open negative face is
   interior to the image; the rim is part of the positive frontier by its definition.)
3. In `PlacementSanityR2`, PROVE from the fields: (a) every point `intoTower (defining.openAttaching a)` is an
   interior point of `range intoTower` relative to `Stage Q 5` (the relative-open collar sanity lemma the review asks
   for); (b) the image of the retained collar is open in `Stage Q 5` if that follows, otherwise state exactly what is
   missing; (c) the reviewer's obstruction does not apply to revision 2: write the analogue of the reviewer's
   `root_in_ambient_frontier` attempt and show with `fail_if_success` or a proved negation that it no longer derives
   a contradiction from a relatively open frame.
4. One derived statement for an ambient `N`, PROVED, with explicit named hypotheses about how the tower sits in `N`
   (for example: `F.tower.e` is a closed embedding and `F.tower.e '' (physicalBoundary Q 5)ᶜ` is open in `N`): the
   frontier in `N` of `range (F.tower.e ∘ intoTower)` is contained in
   `F.tower.e '' (intoTower '' positiveFrontier ∪ physicalBoundary Q 5)`. State it only in a form you can prove; it
   is a convenience for a later consumer, not a field.
Record in `SPEC.md` which convention Freedman uses on p. 393 and p. 438 (quote F line numbers) and why the fields
above are that convention.

### F2 (MAJOR): the smooth category
- Define once a predicate for "smooth embedding in the chosen charted structures" that includes injectivity of the
  derivative at every point (`ContMDiff` ∞, `IsEmbedding`, and injective `mfderiv`), and use it for `tower_smooth`,
  `smooth_retained` and `smooth_regular`. The retained space has no corner (the normal rim is in the positive
  frontier), so the half-space model `𝓡∂ 4` is adequate there; say in `SPEC.md` where corners occur and that no
  full-rank smooth inclusion of an unrounded corner is demanded.
- Tie the chosen smooth structure of the tower to what is certified: read
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas` and the smooth-gap
  specification recorded in the integration tree (search `integration/research` and `integration/coord` for
  `CL-ACTUAL-MARKED-SMOOTH-COMPATIBILITY-SPEC`, `chartMap_overlap_transition`, `FinitePhysicalInteriorCover`) and
  add to `SmoothStage` the compatibility with the canonical interior charts that exist (a field saying that each
  canonical interior chart is a smooth chart of the chosen structure), with the exact names. Where no certified
  chart exists (boundary corner tori, seam corners), say so in `SPEC.md`; do not invent a compatibility field
  without a counterpart.
- Everything not certified stays an explicit obligation with an honest name ("smooth-map obligation in chosen
  atlases"), as the review asks.

### F3 (MAJOR): split the target
Freeze THREE statements instead of one:
- `sourceTheorem51Target`: Freedman's printed Theorem 5.1 for a geometric six-stage tower: tree (infinitely
  extendable), defining data, `K`, `intoTower`, embedding, `negative_eq`, `boundary_meet`, `stage_frontier`, the
  smoothness clauses, `four_spines`. No raw-model comparison, no prescribed collar.
- `rawModelComparisonTarget`: from an output of the source theorem, the comparison of the retained space with the
  candidate model (`SBRetainedGeometry.model` and its equations, `RootCoordinates`).
- `collarLiftTarget`: from an output of the source theorem and the closed collar of the input, the lifted collar
  with `collar_root`, `collar_frame`, `closedCollar_eq`, `collar_restrict`.
`ControlledSBPlacement` (revision 2) is then the record that bundles one output of each, and
`controlledSBPlacementTargetR2` follows from the three by a PROVED elementary theorem
(`controlledSBPlacement_of_three`). The projection to `ThreadingContract.OpenCassonPlacement` is re-proved for the
revision 2 record (`toPlacement`, the marked root equation, the non-substitution checks of revision 1).
State in `SPEC.md`, field by field, which of the three statements each field of revision 1 went to.

### F4–F6
- F4: keep strict relative-interior nesting as a field and say which statement must supply it; do not weaken it.
- F5, F6: no change to the collar endpoint scope (it is read-only and reviewed). Record in `SPEC.md` that the
  collar lift here is geometric admissibility and is not the row 10 normalization.

## Decomposition of the proof of Theorem 5.1 (module `Theorem51DecompositionR2` and `DECOMPOSITION.md`)
The review's table "Remaining Theorem 5.1 work, in dependency order (eight statements)" is the plan of row 8.
For each of its eight rows write in `DECOMPOSITION.md`: the statement in words, Freedman pages and F lines, the
existing declarations it would consume (exact names and files, from your `ROW8_STATE.md`), and its size class.
For every row whose signature can be written with existing types, freeze it as a `def … : Prop` in
`Theorem51DecompositionR2` (exact Lean, officially compiled). For a row whose signature needs a geometric model
that does not exist yet, write "DESIGN-OPEN" and list exactly which definitions are missing. Then PROVE, if the
frozen rows suffice, the conditional theorem "rows ⟹ `sourceTheorem51Target`"; if they do not suffice, name the
missing implication. Do not prove any of the eight rows.
Two of the rows are being started in parallel by other sessions; do not work on them, only freeze their
statements if you can: the parent–child full-torus calibration (`ZeroFramingCalibration.edgeFill`,
`edge_outer_eq`; task LEAD-CX-EDGE-CALIBRATION, scope `codex-2/research/git_codex/lead_edge_calibration`) and the
block mapping cylinder (`BlockSpine` for one nonzero-kink block; task LEAD-CX-BLOCK-SPINE, scope
`codex-4/research/git_codex/lead_block_spine`).

## Deliver, in this order
1. `SPEC.md` (decisions, field ledger old → new, Freedman line references, what is certified and what is not).
2. The statement modules, officially compiled; then `TARGET_FREEZE.sha256` over them. After the freeze the
   statement modules do not change.
3. `PlacementProjectionR2`, `PlacementSanityR2`, the conditional theorems; official builds.
4. `AuditPlacementContractR2`: THROWS unless every proved theorem of the scope is safe and on the three standard
   axioms, the frozen statement modules have the frozen hashes, and none of the unproved targets occurs as a
   hypothesis-free theorem (list the unproved `def`s it found).
5. `DECOMPOSITION.md`, `REPORT.md` (what is frozen, what is proved, receipts with exit codes, failures) and
   `HANDOFF.md` (status DONE / PARTIAL / BLOCKED, sha256 of every file, failed-build counts, "Leaf lemmas for a weak
   prover": Mathlib-level statements, each with exact Lean text and a proof plan of at most ten steps, that a much
   weaker model could prove in 20 minutes — or "none").
Continue until the audit passes and all five items exist; stop early only on three strikes.
Final message: status, exit codes, the path of `HANDOFF.md`.
