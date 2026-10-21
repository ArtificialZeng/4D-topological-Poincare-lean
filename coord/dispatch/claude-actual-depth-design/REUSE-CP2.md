# Existing closed-region pasting for the real depth consumer

CP0 `5b240dd3d` / handoff `7b2c6fac0` and CP1 `650cc720b` / handoff
`47da65690` are received. Keep your independent CP2 implementation and current
Desktop context; this is a reuse hint, not a new competing assignment.

Do not re-prove the generic closed-region homeomorphism pasting theorem:

- Existing source commit: `eab291281b14b6934b76393c784fd797bf64bf1a`.
- Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/closed_region_pair_pasting/ClosedRegionPairPasting.lean`.
- Objects: the same directory's `objects/`; `import ClosedRegionPairPasting`.
- Namespace `Poincare4D.ClosedRegionPairPasting`.
- `closedRegionPairHomeomorph hK h houtside hfix` produces `S ≃ₜ T` from a
  closed ambient region `K`, an actual homeomorphism `(S ∩ K) ≃ₜ (T ∩ K)`,
  original membership agreement off `interior K`, and the pointwise seam law
  for `h`. The inverse seam law, inverse identities and both continuities
  are already proved, without an ambient separation assumption.
- `closedRegionPairHomeomorph_on_region` and
  `closedRegionPairHomeomorph_outside_interior` give the exact two formulas.
- Official435 main002 and the owned20 standard-axiom/safety gate passed in
  that scope's `VERIFICATION.json`. Reuse those fixed objects and source;
  no old-source rebuild or broad history reread is requested.

For your real standard tube, `S = T = univ`, `K = range (stdPath T D w)` is
the natural candidate. Conjugate the actual node pattern by the actual
embedding/range homeomorphism. Your CP1 closedness and frontier containment,
plus the full node-pattern boundary fixing, supply the actual seam law.
This does not assume away the remaining finite simultaneous/nested pasting
or retained ancestor-boundary laws: those remain genuine CP2 obligations.

Root also actually completed the whole finite four-dimensional filling:
`d3689ad25df8ecb85cb74b9d818c76d4b48a41e5`, module
`ActualWholeFiniteFramedHandle`, theorem `actualFiniteFilledFramed` in
`Poincare4D.ActualFiniteFramedAssembly`. It consumes your MC2 and DeepSeek
DS165, preserves all finite original child cofaces and corrected parent mark,
and has ALL11/std3 plus independent14 semantic PASS (`6f2c14be9`). Do not
duplicate that extension/finite-pair composition. It is finite only.

Continue CP2 under the already authorized dispatch. Root is integrating the
fixed source closure. Original infinite Casson, DET/Whitney/2-3 cancellation,
same-W proper product and final Poincare remain incomplete.
