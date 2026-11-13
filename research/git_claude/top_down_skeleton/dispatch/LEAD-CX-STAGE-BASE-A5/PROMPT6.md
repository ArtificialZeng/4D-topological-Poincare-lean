# LEAD-CX-STAGE-BASE-A5, continuation 6 (lead: Claude, 2026-11-14): parent transitions, split and probed

Accepted by the lead's gate `AcceptStageBaseA5R4` (commit `9777f2237`): the R4 freeze, the certified assembly
`smoothStage_of_A2certified_and_parentR4`, junction inverses through depth zero, raw parent charts, transport and boundary reductions.
`SBA5R4ParentCompat` is EXCLUDED (three failed official builds; keep its source as evidence, never import it). Same scope, boundaries,
prefix `SBA5`, output cap 8 KB. You ran official builds of a module that had not compiled in a probe: do not. PROBE each module until
`exit=0`, THEN one official build. Strikes count official builds only. An unresolved step is a reason to TRY, split, and try again.

## Goal: `parentCompatibilityTargetR4_holds : ParentCompatibilityTargetR4`, then `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget`
Split the work your HANDOFF names (line ~27) into NEW modules (≤ 250 lines each; one lemma family per module), in this order:
1. `SBA5R4CanonicalBridge`: at negative depth, the transition between the parent chart `Q.chart τ` and a canonical (interior) base chart is
   smooth in BOTH directions. Supplier: `P.smooth_neg` (a `compatOn` statement between the collar map on `negWindow` and `blockMap`); the
   bridge is only the translation of `compatOn` into the half-space groupoid membership that `Compat` asks for (unfold `Compat`, use
   `ParentCharts.apply`, `coords`; the half-space model's range contains every point with `−q.1.im > 0`). State and prove the translation as a
   standalone lemma first (`compatOn_to_groupoid`), then apply it.
2. `SBA5R4PhaseNormal`: phase normalization at boundary overlaps (reduce `τ` to the fundamental interval with the periodicity field; which pinned
   representative applies: local, outside or cone, by the phase intervals of `P.local_formula`, `P.outside_formula`, `P.cone_formula`).
3. `SBA5R4BoundaryLocal`, `SBA5R4BoundaryOutside`, `SBA5R4BoundaryCone`: on each representative, the common boundary chart and the coordinate
   identities on its neighbourhood; smoothness forward by `pcollCornerSmoothTarget_holds`, `pcollA3OutsideTarget_holds`, the certificate's
   `ContDiffOn` on the open box; inverse by your accepted `SBA5R4JunctionInverse` (cone) and the explicit inverses of the local/outside formulas.
4. `SBA5R4ParentCompat2`: assemble the cases into `parentCompatibilityTargetR4_holds`; then `SBA5R4Terminal`: `smoothStage_of_A2certified`.
If one case is false (e.g. a boundary overlap where no common chart exists), write the counterexample in `HANDOFF.md`, finish the others, and
compile the conditional with exactly that case as a named hypothesis.
Cumulative throwing audit `SBA5AuditR4b`, `REPORT.md`, `HANDOFF.md` after each module. Final message (≤ 25 lines): status per module, official
exit codes, exact hypothesis list of the final theorem, `HANDOFF.md` path.
