# ACK — CL-ACTUAL-DESIGN-OPEN-CHARTS (infinite Casson standardness lane, leaf S4d)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_design_open_charts/`.

**Consumer, frozen first.** This leaf discharges the row "3D charts as `OpenPartialHomeomorph (S¹ × ℂ)` on an open
neighbourhood, as `levelProd` needs" of the Step 1 consumer specification (`3ca06d928`). The model theorem is
`Whitehead.nearHomeomorphism_of_standardLevelStages`, and its 4D charts are `Whitehead.levelProd e h`.

**Leaf.**
- Every S4b child chart extends to an explicit global homeomorphism of `S¹ × ℂ`: a rotation of the angle by the
  clamped phase, followed by the affine map `a + c·z`.
- Every standard stage parametrization along the ORIGINAL tree is the restriction of an
  `OpenPartialHomeomorph (S¹ × ℂ) (S¹ × ℂ)` whose source contains the closed model torus. It is built from the gauge,
  the zero-framing twist, `tubeChart` (source `‖z‖ < 3`), the mirror and the child homeomorphisms.

There are two frozen targets in `source/DesignOpenChartsTarget.lean`. The guard is 240 s / 8 GiB / 8M. There is no
overlap with Codex's authors.

Not claimed: the 4D level charts, the decomposition map, `hvert`/`hslab`, Theorem 7.4 for the design, Casson
standardness, DET or Poincaré. The original theorem remains INCOMPLETE.
