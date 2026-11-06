# CL-ACTUAL-DESIGN-OPEN-CHARTS: author report (infinite Casson standardness lane, leaf S4d)

Claude proof engineer (LEAD-011), branch `agent/claude`, scope `research/git_claude/actual_design_open_charts/`.

The consumer was frozen first: the row "3D charts as `OpenPartialHomeomorph (S¹ × ℂ)` on an open neighbourhood, as
`levelProd` needs" of the Step 1 consumer specification (`3ca06d928`). The model theorem is
`Whitehead.nearHomeomorphism_of_standardLevelStages`, and its 4D charts are `Whitehead.levelProd e h`. There is no
overlap with Codex.

## Result

Both frozen targets in `source/DesignOpenChartsTarget.lean` (ACK and freeze `f86bd5f56`) are proved, std3.

- **`childOpenChartTarget`.** Every S4b child chart is the restriction of an explicit GLOBAL homeomorphism
  `childHomeo` of `S¹ × ℂ`. It rotates the angle by the clamped phase `innerPhaseExtension sign k` through
  `AddCircle.homeomorphCircle'`, then applies the affine map `a + c·z`. This affine form comes from
  `innerBase k z = blockCenter k + (7/32)·z`.
- **`openStageChartTarget`.** Along the ORIGINAL tree, every standard stage parametrization `stdPath T D w` is the
  restriction of an `OpenPartialHomeomorph (S¹ × ℂ) (S¹ × ℂ)`, namely `openStage`. Its source contains the closed
  model torus `{‖z‖ ≤ 2}`, and its image of that torus is exactly the stage tube.

`openStage` is built by `Nat.rec`; there is no `_unsafe_rec`. Each step is gauge, then the zero-framing twist, then
`tubeChart` (source `‖z‖ < 3`), then the mirror, then `childHomeo`.

**Proof.**
- The child chart is matched with `childHomeo` through `cofaceInv`: `arg (r · u) = arg u` for `r > 0`, and the base
  is affine. The clamp is the identity on the closed ball.
- The source and agreement are proved by induction along the tree, with `stdPattern_interior` keeping each image
  inside the next source.

## Receipts

All receipts come from official `build.py` under 240 s / 8 GiB / 8M. Each exits 0 on the first attempt, with zero
warnings.

| module | receipt | peak RSS |
|---|---|---|
| DesignOpenChartsTarget | `-001` | 3.64 GB |
| DesignOpenCharts | `-001` | 3.84 GB |
| AuditDesignOpenCharts | `-001` | 4.16 GB |

Nine probe runs are archived as `.lean.txt` in `dev/probe-runs/`. They are not evidence. Five failed:
- 003–005: a notation with field access, implicit `n`, a `childChart` ambiguity with
  `ActualSignedRamifiedDesignBridge.childChart`, an inverse-continuity elaboration, and a `ring_nf` after a closing
  `rw`;
- 007–008: the raw consumer's subset argument, and `levelProd` not being in the import closure. The audit now also
  imports `WhiteheadStages`, the module of `levelProd`.

## Audit (`AuditDesignOpenCharts-001`)

- **Origin of names.** The consumed originals come from their original modules: `tubeChart`, `mem_tubeChart_source`,
  `levelProd` (`WhiteheadStages`), `AddCircle.homeomorphCircle'` (Mathlib), S4b's `childChart` and
  `stdPattern_eq_chart`, and `stdPattern_interior`.
- **std3 and safety.** All 63 owned declarations pass std3 with no unsafe/partial/implementedBy. 28 of them are
  generated (structure fields).
- **Exact types.** Both proofs have exactly the frozen target types.
- **Direct consumption.** 8 pairs are checked.
- **Supplier modules.** The owned supplier frontier contains no shrinking, reembedding, nullity or standardness
  module. `BoxShrink` is reached only inside prior suppliers.
- **Raw consumer.** `exact_raw_levelProd_input` shows that for every level homeomorphism `h`, the 4D chart
  `Whitehead.levelProd e h` contains the 4D model set `{‖p.2.2‖ ≤ 2}` in its source.

## Not claimed; next

**Remaining consumer rows:**
- the 4D level charts with Cantor levels (Freedman's `X_n = ⋃ X^e_n × I_e`);
- the standard decomposition map `f`;
- `hvert` and `hslab`.

**Also not claimed:** Theorem 7.4 for the design, Casson standardness, DET and Poincaré. The original theorem
remains INCOMPLETE.
