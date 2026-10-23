# Bounded existing-atlas reuse check — 2026-10-23

Codex non-author source check, eight direct Lean files, no new compiler run. Root additionally read key definitions. This is a type/source comparison, not a proof of global absence.

Canonical root: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/`.

1. `FiniteAttachmentAtlas.lean:116–165` proves `FiniteKinkAttachmentAtlas.exists_compatible_chart`, boundary equality and `isManifold_zero` for the literal finite `FiniteKinkActualChildren.Next`. It includes all quotient points, seam corners and zero kinks. Correct the overstatement that every multi-block C0 physical-boundary atlas is missing.
2. `FiniteKinkMarkedAttachment.lean:18–19` uses raw `outerMark`; `FiniteKinkChildrenAttachment.lean:18–21,47–48` uses the old `FiniteKinkGeneratorTubes.tube` parent leg.
3. `FiniteCorrectedOuterMark.lean:32–54,61–65,81–117` has actual markingTwist, normal norm/boundary/range preservation. It does not certify the prescribed Kirby zero framing.
4. `Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.lean:84–94,216–233` has reparamHomeomorph, but its destination is raw child + `explicitAttachMap ∘ markingTwist⁻¹`, not the old Next.
5. New proof1ad4c5ef uses corrected child + `stageBlock ∘ explicitAttachMap`, and proves original whole-parameter successor adjunction homeomorphism, not charts/physical-boundary identification.

Exact residuals: compare/transport boundary-compatible open local coordinates for actual explicit parent legs; show these neighborhoods survive and cover in arbitrary prior Stage and identify its physical boundary. A closed embedding stageBlock alone is insufficient. C0 certification still does not supply smooth transitions, piecewise smooth MC boundary geometry or Kirby framing.

Reuse old chart/glue machinery. Do not count a port collar as a new full atlas; do not claim no multi-block library exists. No old theorem was disproved by this check.
