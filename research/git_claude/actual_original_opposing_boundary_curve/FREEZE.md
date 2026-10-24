# Freeze: CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE

- **Build.** `source/OppBoundaryTarget.lean` is built as `build/OppBoundaryTarget-001.json`: exit 0, zero warnings, std3. It is byte-identical to probe run `001` and is committed BEFORE any proof.
- **Environment.** My objects directory, then my committed `actual_original_torus_compact_incidence` LEAN_PATH verbatim: its objects, then root's COMMITTED `actual_original_disk_foldback` path (844 entries). The module names `OppBoundary*` were checked unused. The target imports only my `OrigTorusIncTarget`, for `unitTorus` (the SAME whole torus as `6ba8eb8cb`).
- **Data (literal).** `boundaryRadius T w = (1 + t₁) * outerRadius (kinkCount 2 w)` and `boundaryCurve T w g t = g ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))`.
- **Target `opposingBoundaryCurveTarget`.** For all `T`, `hT`, `w` with the native instances:
  1. `OriginalExpandedDisk T w = closedBall 0 R`, `0 < R`, and `‖↑(originalDiskGluing T w (originalHit T w))‖ < R`.
  2. For every `g` with `ContMDiff IPlane JFour ∞ g`:
     - `ContMDiff 𝓘(ℝ, ℝ) JFour ∞ (boundaryCurve T w g)`;
     - `boundaryCurve T w g '' Icc 0 (2π) = g '' sphere 0 R`;
     - `IsCompact (g '' sphere 0 R)` and `IsClosed (g '' sphere 0 R)`;
     - the original full `OriginalSingleTorusIncidence` of `g` restricted to the disk, at the SAME angles and `originalHit`, implies `Disjoint (g '' sphere 0 R) (ieMarkedChart '' unitTorus)`.
- There is no image-equality, curve, cap or avoidance hypothesis. The literal raw consumer is `opposingBoundaryCurveExactRaw`.
