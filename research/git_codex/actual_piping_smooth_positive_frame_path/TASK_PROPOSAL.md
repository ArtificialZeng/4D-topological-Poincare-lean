# CX-ACTUAL-PIPING-SMOOTH-POSITIVE-FRAME-PATH-20261107

Author `/root/close_mixed_cell`. Exclusive scope `research/git_codex/actual_piping_smooth_positive_frame_path/`. Baseline integration `913ea512a` and exact same-axis transition blocks frozen at `90b9dc9e8`.

## Exact target

For a fixed real matrix `B : Matrix (Fin 3) (Fin 3) ℝ` with strictly positive determinant, produce `H : ℝ → Matrix (Fin 3) (Fin 3) ℝ`. Require `ContDiff ℝ ∞ H`, positive determinant at every real time, equality with the identity for all `t ≤ 0`, and equality with `B` for all `t ≥ 1`.

The raw target has no supplied path, factorization, or frame bridge. `PipingSmoothPositiveFramePathLiteral` expands the target with its exact pointwise plateau equations.

## Actual consumer

The existing same-axis transition scope obtains an invertible normal block `Bᵢ(t)` from the same actual endpoint chart and whole-arc tube. After the explicit reflection used when the endpoint signs differ, the chosen fixed normal blocks at the two freeze times have the same determinant sign. In the follow-on endpoint matching theorem, apply this leaf to `B₀⁻¹ * B₁` and multiply the path by `B₀` to connect those fixed values. This is an actual normal-coordinate bridge for the endpoint splice. It supplies neither the endpoint chart germs nor the full piping surgery.

## Proof outline

Use the pinned `Mathlib.LinearAlgebra.Matrix.Transvection` factorization `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`. Scale each coefficient of each transvection by the smooth plateau `Real.smoothTransition`. For the diagonal, interpolate from 1 to each positive absolute diagonal entry. If the positive product comes from two negative entries, append the coordinate-plane rotation through `π * Real.smoothTransition t` in the corresponding pair. Prove smoothness, determinant positivity and both exact plateau laws, then multiply the three paths.

## Build contract

Use official bounded builds for `PipingSmoothPositiveFramePathTarget`, `PipingSmoothPositiveFramePathLiteral`, `PipingSmoothPositiveFramePathCore`, and `AuditPipingSmoothPositiveFramePath`. Freeze raw and expanded literal before starting Core. The driver inherits the validated parent environment including the existing explicit alias, source-bound snapshots and monotone attempt counters. Bounds are 240 seconds, 8 GiB and 8M heartbeats. Final audit binds exact raw supplier, all owned declarations and actual dependency closure to successful original-source receipts and objects.
