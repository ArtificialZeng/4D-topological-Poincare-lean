# LEAD-CX-EDGE-CALIBRATION (follow-up from the lead, 2026-11-12): one full parent–child calibration, or its obstruction

Your review of the placement contract (`lead_review_placement_collar/REVIEW.md`) is accepted. The lead adopted its
three follow-ups: (1) the repair of the contract is with its author (task LEAD-CX-PLACEMENT-R2, new scope
`codex-3/research/git_codex/lead_placement_contract_r2`); (3) the block mapping cylinder is with a new session
(LEAD-CX-BLOCK-SPINE, scope `codex-4/research/git_codex/lead_block_spine`). Follow-up (2) of your section (e) is
yours, now as an author: decide by proof whether the actual-edge calibration
`ZeroFramingCalibration.edgeFill` / `edge_outer_eq` of `PlacementGeometry.lean:95–125` is TRUE on the raw carrier,
in the smallest nontrivial case. Its outcome decides the carrier (raw or corrected) for all of row 8.
State of the project: Theorem 8.1 for the ideal design is proved (`idealTheorem81_holds`, accepted today). The
original theorem `poincare_4d_topological` is INCOMPLETE.

## The question, exactly
`EdgeFilled T d v = Quot (edgeFillRel T d v)` glues, for every kink `k` of the node `v`, the standard compact handle
`StandardCompactHandle (childCount T d ⟨v,k⟩)` to the actual parent block `Block (T.sign d v)` along
`attachMap (T.sign d v) (childCounts) k (markingTwist (childSign …) a) ~ (a.1, a.2)` for
`a : OuterTorus (childCount …)`. The calibration asks for a homeomorphism
`EdgeFilled T d v ≃ₜ StandardCompactHandle (T.kinkCount d v)` that sends the corrected outer mark of the parent to
the standard outer torus pointwise (`edge_outer_eq`).
Smallest nontrivial case: the parent has ONE kink (`n = 1`, sign `s : Fin 1 → Bool`), its child has ONE kink
(`count = fun _ => 1`, child sign `σ : Fin 1 → Bool`). Four sign cases `(s 0, σ 0)`.

## Deliver, in this order
1. `SPEC.md`: the question above written on the block-level objects, without a tree: source
   `Block s ⊕ StandardCompactHandle 1`, the generating relation with `attachMap s (fun _ => 1) 0` and
   `markingTwist σ`, the quotient, the target `StandardCompactHandle 1`, the outer-mark equation. Say which existing
   theorem is the nearest proved statement and exactly how it differs: `ArbitraryFinite.finitePair`,
   `finitePair_outer` (`integration/research/parallel_codex/casson_design_realization/arbitrary_finite/
   FiniteMarkedPair.lean:286,309,321`; its `Filled` uses the corrected explicit-tube presentation) and the proved
   diagnostic `CoreCassonTarget.raw_attachment_on_corrected_mark` (`CandidateTargets.lean:111–126`).
2. Module `EdgeCalibrationTarget` (frozen statement, officially compiled, then `TARGET_FREEZE.sha256`):
   `edgeCalibrationOneOneTarget : Prop` — for all `s σ : Fin 1 → Bool` there is a homeomorphism of that quotient onto
   `StandardCompactHandle 1` with the outer-mark equation. Also the lemma, PROVED, that an instance of
   `ZeroFramingCalibration T` restricted to a node with one kink whose child has one kink gives this statement (so
   the target is a necessary consequence of the contract field, not a new invention). If that lemma cannot be
   proved because the tree-level and block-level formulations differ, say exactly how and adjust the block-level
   statement until it is a literal specialization.
3. The decision. Exactly one of:
   - **(A) proof**: `edgeCalibrationOneOne_holds : edgeCalibrationOneOneTarget`. Route suggested by the lead: build
     the homeomorphism from the corrected explicit model, where `finitePair` is proved, by comparing the two
     attaching parametrizations of the child handle (raw `attachMap ∘ markingTwist` against the corrected explicit
     tube); the diagnostic `raw_attachment_on_corrected_mark` says the two agree on the corrected mark after the
     twist, so the comparison of the two glued spaces should be induced by the identity on the parent block and a
     homeomorphism of the standard child handle that realizes the twist. A twist of the solid torus `S¹ × D²` extends
     over the handle `D² × D²` exactly when it is trivial on the meridian direction; check precisely which twist
     `markingTwist σ` is, with its sign.
   - **(B) refutation**: a compiled proof of `¬ edgeCalibrationOneOneTarget`, or of the negation for a specific sign
     case, by an invariant (for example: the outer-mark equation forces a framing of the attaching circle that the
     glued space does not have; or the glued space is not a ball pair with that marking). Then propose in `SPEC.md`
     the corrected field (which parametrization of the child attachment makes the statement true), and, if you can,
     freeze and prove the corrected statement for the same four cases (`edgeCalibrationOneOneCorrected_holds`).
   - **(C) honest partial**: what is proved (for example the homeomorphism without the mark equation, or two of the
     four sign cases), the exact remaining goal as a Lean statement, and your assessment of (A) against (B) with
     reasons.
   A correct (B) is as valuable as (A): do not bend the argument toward (A).
4. `AuditEdgeCalibration`: THROWS unless every delivered theorem has exactly its frozen type, every constant of
   your modules is safe and on the three standard axioms; prints which of (A)/(B)/(C) was delivered.
5. `REPORT.md` (the decision and its consequence for the carrier choice of row 8, receipts with exit codes,
   failures) and `HANDOFF.md` (status, sha256 of every file, failed-build counts, "Leaf lemmas for a weak prover":
   exact Lean statements with proof plans of at most ten steps, or "none").

## Boundaries (no sandbox; binding)
- Write ONLY inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_edge_calibration`
  (prepared and tested by the lead: `python3 dev/probe/run.py dev/probe/Imp.lean` passes and shows
  `PlacementGeometry`, `EdgeFilled`, `markingTwist`, `attachMap`, `raw_attachment_on_corrected_mark` importable).
  Everything else is read-only, including your review scope and the placement contract. No Git state changes, no
  installs, no config or environment edits, no sub-agents. If a module you need (for example `FiniteMarkedPair`) is
  not importable in this environment, do NOT edit the environment: say so in `HANDOFF.md`, and work from the
  importable statements.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe). Caps 240 s / 8 GiB: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module
  and write the last error and your diagnosis in `HANDOFF.md`.
- Guidance may be weakened or corrected (say so); after the freeze the frozen target may not change. This task
  does not prove Theorem 5.1, a smooth statement, or anything about infinite towers.
Continue until one of (A), (B), (C) is delivered with its audit. Final message: which of (A)/(B)/(C), exit codes,
the path of `HANDOFF.md`.
