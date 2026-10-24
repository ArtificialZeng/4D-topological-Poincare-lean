# CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY: report

## Header

- Contract: integration `9fec3c349`. ACK `5996638d0`. Freeze `206ee58a7`.
- Owner: Claude-Q alone. No additional model or overlapping author; only the contract's reading set; no push.

## Result

`Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget_holds : terminalNegativeBoundaryTarget` is
PROVED. The frozen raw consumer gives `terminalNegativeBoundary_exact`. The contract's derivative assertion is CORRECT
as stated, so there is no countercalculation to report.

The objects:
- `terminalSource T w r = Sum.inr ⟨(⟨t₁, _⟩, radialSource (kinkCount 2 w) true r), le_rfl⟩`, with `t₁ = 1/4`;
- `terminalBoundary T w r = truncC3Map T w (terminalSource T w r)`, the literal ORIGINAL truncated map.

### 1. Exact native readout at `t₁` (`terminal_readout`)

For EVERY `T`, `w` with parent sign `true` and EVERY `r ∈ Ioo (31/256) (33/256)`:
- **Membership, proved with no premise.**
  - `‖(negativePhysical (t₁, r)).1‖ = 3/32`.
  - `3/32 ≤ ‖(negativePhysical (t₁, r)).2‖ ≤ 101/1024`; the left branch gives `3/32` and the right branch `3/32 + (5/4)(r - 1/8)`.
  - Both are nonzero and `< normalRadius = 1/8`, so root's `leftPortOffSpineTarget_holds` gives
    `negativePhysical (t₁, r) + readoutShift T w ∈ fSrc … (readoutIndex T w hk)`.
- **Equality.** `terminalBoundary T w r = fMap … (readoutIndex T w hk) ⟨negativePhysical (t₁, r) + readoutShift T w, _⟩`.
  - My all-`t` `negativeCornerTarget_holds` is used at `t = t₁`.
  - Root's disk-chart pattern (`diskPoint`, `diskChart_diskPoint`) is redone at `t₁`.
  - `true` is converted to the sign by `hk` only on the `radialSource` argument.
- **Actual chart inverse.** `(lChartDiffeo (ieFamily T _) (readoutIndex T w hk)).toPartialEquiv.symm (terminalBoundary T w r) = negativePhysical (t₁, r) + readoutShift T w`. This comes from `lChartDiffeo_apply`, `lChartDiffeo_source` and `left_inv`.
- **The old readouts are NOT used, and the gate checks it.** The forbidden list:
  - `readout_explicit` and `negativeNativeTarget_holds`: in the environment, not in the closure;
  - `negativeSourceChartTarget_holds`: not even imported.
- **Disclosure.** `chart_reads_track` IS in the closure. It enters only through root's DEFINITION of `readoutIndex`, whose base-point witness is the old rectangle's centre `(1/8, 1/8)`. That is part of naming the chart, not a readout at `t₁`.

### 2. One-sided derivatives at `r = 1/8`, and non-differentiability

The physical curve is `F r = negativePhysical (t₁, r)`, with `ρ = (1 - t₁)/8 = 3/32` and `e^{i3π/2} = -i` (`exp_three_pi_div_two`).
- **Left derivative (`hasDerivWithinAt_left`).** On `Iic (1/8)`, `F = leftBranch = (ρ e^{i(3π/2 + r - 1/8)}, same)`, and
  `HasDerivWithinAt F (3/32, 3/32) (Iic (1/8)) (1/8)`.
- **Right derivative (`hasDerivWithinAt_right`).** On `Ici (1/8)`, `F = rightBranch = (ρ e^{i3π/2}, (ρ + (1 + t₁)(r - 1/8)) e^{i3π/2})`; the two branches agree at `1/8` (`eqOn_right`, case `r = 1/8`). So `HasDerivWithinAt F (0, -(5/4 : ℂ) * I) (Ici (1/8)) (1/8)`.
- **`¬ DifferentiableAt ℝ F (1/8)` (`not_differentiableAt`).** A derivative would equal both one-sided ones (`uniqueDiffWithinAt_Iic/Ici`, `UniqueDiffWithinAt.eq_deriv`), and then `3/32 = 0`.
- **The ORIGINAL native curve is not `MDifferentiableAt` (`boundary_not_mdifferentiableAt`).** For every `T`, `w` with sign `true`, `¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (terminalBoundary T w) (1/8)` under the ORIGINAL `lChartedSpace`.
  - Suppose it were. The ACTUAL chart `φ = lChartDiffeo … (readoutIndex T w hk)` has a smooth `invFun` on its open target (`contMDiffOn_invFun`), and the curve's value at `1/8` lies there.
  - So `φ.invFun ∘ terminalBoundary` would be `DifferentiableAt` (`mdifferentiableAt_iff_differentiableAt`).
  - On `Ioo (31/256) (33/256)` this composite is `F + readoutShift`, which contradicts the previous point.
  - This is the real chart inverse from 1, not a synthetic model assertion.

### 3. The original gluing identity forces this boundary

For every `T`, `w`:
- **Baseline.** There is a continuous `f` with `∀ x, f (originalDiskGluing T w x) = truncC3Map T w x`; it is root's `originalDiskSourceTarget_holds`.
- **Any `f` with that identity:**
  - `f (originalDiskGluing T w (terminalSource T w r)) = terminalBoundary T w r` for every `r` (`gluing_forces`);
  - with sign `true`, `r ↦ f (originalDiskGluing T w (terminalSource T w r))` is NOT `MDifferentiableAt` at `1/8`.

So a future replacement whose boundary is smooth there CANNOT satisfy the full original gluing identity. The baseline `f` and such a replacement are necessarily different maps.

## What this decides for the next specification

- **Diagnosis.** The ACTUAL boundary of the truncated original C3 has a corner at `terminalSource (1/8)`.
- **Required relaxation.** A controlled boundary replacement must therefore be ALLOWED to change the boundary values near that source point. It cannot keep `truncC3Map` pointwise fixed on the whole terminal boundary.
- **Obligations that remain.** The contract notes that `compactLocalTransverseTarget` does not require the whole boundary to stay pointwise fixed. A replacement must still:
  - preserve the marked retained germ;
  - reprove `OriginalSingleTorusIncidence` and the absence of new unwanted intersections (the obligations in `CompactLocalTarget17`/`OriginalDiskIncidenceMain`).
  Root's `variableGlobalTarget40`, which fixes the outer boundary, was not touched.
- **Hand remark, NOT proved in Lean.** The two one-sided tangents `(3/32, 3/32)` and `(0, -(5/4) i)` are real-linearly independent, so the corner is a genuine corner and not a cusp.
- **Scope of the derivative claim.** Only the point `r = 1/8` is analysed. Smoothness elsewhere on the window is not part of the target.

## Receipts

All receipts: Lean 4.35, environment `ec10e0296910…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| C3TerminalNegBoundaryTarget-001 (frozen) | 0 | 2184f8487505 | 1e6c48ec1054 | 4.06 GB |
| C3TerminalNegBoundary-001 | 0 | ca496c996609 | 29dba7fd8c03 | 4.12 GB |
| AuditC3TerminalNegBoundary-001 | 0 | 774d008c6211 | e6b040ade03f | 4.79 GB |

- **Gate.** ALL46 (17 + 28 + 1; 18 of them generated, 0 private), std3, owned and transitive safety, closure 83295. The target is SUPPLIED twice with the exact frozen type (producer and exact consumer).
- **USES (17 direct suppliers, all in the producer closure).**
  - Root: `leftPortOffSpineTarget_holds`, `negativePhysical`, `readoutIndex`, `readoutShift`, `originalDiskGluing`, `originalDiskSourceTarget_holds`.
  - Mine: `negativeCornerTarget_holds`, `norm_real_smul_circle`, `truncC3Map`.
  - Atlas: `diskChart_diskPoint`, `lChartDiffeo`, `lChartDiffeo_apply`, `lChartDiffeo_source`.
  - Mathlib: `uniqueDiffWithinAt_Iic`, `uniqueDiffWithinAt_Ici`, `UniqueDiffWithinAt.eq_deriv`, `mdifferentiableAt_iff_differentiableAt`.
- **Environment.**
  - My objects directory, then root's COMMITTED `actual_c3_rounding_native` LEAN_PATH verbatim (854 entries; `codex-desk` HEAD `8a9df3bec`).
  - `git status` shows no change under root's direct-supplier `objects/` directories.
  - No supplier hash census was repeated, per the user's instruction.
  - My three module names are unused elsewhere on the path.
- **Probes.** See `PROBE_PROVENANCE.md`: 6 runs, 2 of them failed on elaboration (an instance, two lemma names).

## Scope (NOT claimed)

- NOT claimed: that the original theorem is false, or that global smoothing is impossible. The corner is a property of the literal original parametrization of the truncated boundary. It does not obstruct a different, controlled boundary.
- Not done here: the controlled boundary replacement itself, its germ preservation and incidence re-proof, general smoothing, the whole-disk immersion, Whitney/DET. The original theorem remains OPEN.
