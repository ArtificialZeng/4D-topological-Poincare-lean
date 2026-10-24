# CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING: report

## Header

- Contract: integration `0be1105a8`. ACK `3add9c7f6`. Freeze `e237aa0d2`.
- Owner: Claude-Q alone; no additional model, no unrelated source edits.

## Result

`Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds : originalPlaneRoundingTarget` is PROVED. The raw consumer gives `originalPlaneRounding_exact`.

For EVERY original `T`, `w` with sign `true` and EVERY `x ∈ readoutRect`, with the ORIGINAL native instances, there are `e = planeChart` and `j = g ∘ e.symm`:
- `x ∈ e.source ⊆ readoutRect`, and `e y = originalSourceCollar (kinkCount 2 w) true y` on the source (by rfl).
- For `z ∈ e.target`, `j z = lChartDiffeo (ieFamily …) (readoutIndex T w hk) (creaseMap (smoothCrease (1/1024)) (e.symm z) + readoutShift T w)`. This uses the SAME scalar, source marking and ambient chart.
- At every `z ∈ e.target`, `j` is `ContMDiffAt 𝓘(ℝ, ℂ) JFour ∞` and `MDifferentiableAt`, with injective `mfderiv`.
- For `y` in the source, `j (originalSourceCollar m true y) = lChartDiffeo (…) (creaseMap … y + readoutShift)`.

`planeRounding_core` holds for EVERY `ε > 0`; the frozen target is its `ε = 1/1024` instance (Codex `4dc1b8274`).

## Proof

- **The chart.** `planeChart = (collarChart m true hx).restrOpen readoutRect`, using my genuine local smooth inverse (`ed67abec0`).
- **The germ.** `g` is root's `roundedNativeTarget_holds` map (`95c27c997`). Its smoothness, `MDifferentiableAt` and injective `mfderiv` on `readoutRect` are CONSUMED; rank and containment are not recomputed.
- **`e.symm` is smooth on `e.target`.** This is `contDiffAt_symm` with my `hasFDerivAt_equiv`.
- **`fderiv e.symm z` is injective.** `e ∘ e.symm = id` near `z` (`right_inv`), so `fderiv e (e.symm z) ∘ fderiv e.symm z = id`.
- **Chain rule.** `mfderiv j z = mfderiv g (e.symm z) ∘ fderiv e.symm z`, which is injective.
- **Collar identity.** `e.left_inv`.

There is no rank, containment or diffeomorphism assumption in the target.

## Receipts

All receipts: Lean 4.35, environment `d7b671f648e4…`, zero warnings, watchdog clear.

| receipt | exit | source | olean |
|---|---|---|---|
| PlaneRoundingTarget-001 (frozen) | 0 | 95c0c3ec4ef0 | 7b10c801ce43 |
| PlaneRounding-001 | 0 | 5ba77528f491 | b684dee6cf9e |
| AuditPlaneRounding-001 | 0 | 9c7a8e210246 | b009a0e31f3c |

- **Gate.** ALL14 (5 + 8 + 1, 3 of them generated); std3; owned and transitive safety; closure 83383. The target is SUPPLIED twice with the exact frozen type.
- **USES (14 direct suppliers).**
  - Root: `roundedNativeTarget_holds`, `readoutIndex`, `readoutShift`, `lChartDiffeo`.
  - Mine: `collarChart`, `collarChart_source`, `hasFDerivAt_equiv`, `originalSourceCollar_contDiff`, `creaseMap`, `smoothCrease`.
  - Mathlib: `contDiffAt_symm`, `restrOpen`, `mfderiv_comp`, `fderiv_comp`.
- **Pins.** All 7 direct supplier oleans equal their committed receipts (`SUPPLIER_PINS.json`).
- **Environment.** Own objects, then my smooth-inverse objects, then root's committed `actual_c3_rounding_native` LEAN_PATH. All 14390 shared modules resolve identically.
- **Probes.** Run `002` passed first time and is byte-identical to the official source.

## Scope (NOT claimed)

- This is only a LOCAL native rounded germ in the original plane.
- Not claimed: a whole-original-disk immersion or the seam. Root consumes this germ for the compactly modified map and owns the global continuous disk map.
