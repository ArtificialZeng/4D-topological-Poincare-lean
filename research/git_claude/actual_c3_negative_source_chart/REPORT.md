# CL-RESUME-C3-NEGATIVE-SOURCE: report

## Header

- Contract: integration `4a7d5f253`. ACK `4075540d7`. Freeze `dd94b9252`.
- Owner: Claude-Q alone; no extra model, no edits to root or previous scopes, no whole-project reread.
- Source: the original source-parameter gluing, in the finite-stage context of Freedman 1982, printed pp. 385 and 388.

## Result

`Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget_holds : negativeSourceChartTarget` is PROVED. The raw consumer gives `negativeSourceChart_exact`.

For every original `T`, `w` with sign `true`, on the SAME `OriginalExpandedDisk T w`, there are `f` and `ψ`:
- `f` is continuous, and `f (originalDiskGluing T w z) = truncC3Map T w z` for EVERY `z` in the WHOLE original `TruncatedC3Source`. This is root's `originalDiskSourceTarget_holds` map, and the gluing formula holds pointwise.
- `ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)` has `ψ.source = {0 < t < 1/4, 0 < r < 1/4}` (`radiusSource`), which contains `(1/8, 1/8)` and both radial sides of the negative corner.
- For every `x` in the source, `(ψ x : ℂ) = originalSourceCollar m true x`.
- For every `x` in the source, with `h0`/`h1` derived: `ψ x = originalDiskGluing (Sum.inr ⟨(t, radialSource m true r), _⟩)`. This is an actual source equality, not just a setwise image. Consequently `f (ψ x) = truncC3Map (Sum.inr ⟨…⟩)`, the SAME original map.

## Proof

- **Reused as is from root's positive source chart** (`SourceChartCore`, `fe95b2a77`): the sign-independent `cornerRadial`, `boxCoords`, `boxCoords_source` and `boxCoords_val`.
- **Adapted from sign `false` to `true`.** `radialInclNeg = radialSource m true` restricted to `(0, 1/4)` is an open embedding: the affine `halfTimeHomeo true` (my `ec1455a02`), then the open quotient map, then `circleCoordinate.symm`. Its injectivity uses `halfTime true ∈ [0, 1/2] ⊆ [0, 1)` on ALL of `0 < r < 1/4`, from my `radialLocalTime_mem_neg` (`93279dcb0`). This is NOT the old `r > 1/8`-only lemma. `trackInclNeg` and `sourceInclNeg` follow, and `negCornerChart = boxCoords.trans (sourceInclNeg as a partial homeomorphism)`.
- **Singleton fibers.** A chart point has time `t > 0`, so a disk point cannot glue to it (`diskGluing_cross`). The cylinder part of the gluing is injective (`diskGluing_inr_injective`). So every fiber over the chart target is a singleton in the WHOLE gluing domain.
- **Descent.** Root's `quotient_chart_of_singleton_fibers` with `diskGluing_quotient` gives `ψ` with `ψ x = originalDiskGluing (negCornerChart x)`. The quotient is not reproved.
- **Collar.** `originalSourceCollar m true x = (1 + t) • radialSource m true r` is literally the gluing value, by rfl.

## Receipts

All receipts: Lean 4.35, environment `04bd1368d83a…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| NegativeSourceTarget-001 (frozen) | 0 | 53a71205e511 | 4ef407eb49b1 | 4.03 GB |
| NegativeSource-001 | 0 | 243439dc66ae | 02e0c2330fc7 | 4.05 GB |
| AuditNegativeSource-001 | 0 | 983817680da1 | 43b906bdbc1a | 4.77 GB |

- **Gate.** ALL22 (4 + 17 + 1, 6 of them generated); std3; owned and transitive safety; closure 82132. The target is SUPPLIED twice with the exact frozen type.
- **USES (14 direct suppliers).**
  - Root's chart pieces: `boxCoords` and its two lemmas, `cornerRadial`.
  - Root's quotient tools: `quotient_chart_of_singleton_fibers`, `diskGluing_quotient`, `diskGluing_cross`, `diskGluing_inr_injective`, `originalDiskSourceTarget_holds`, `originalDiskGluing`.
  - Mine: `halfTimeHomeo`, `radialLocalTime_mem_neg`.
  - Original data: `radialSource`, `truncC3Map`.
- **Pins.** All 10 direct supplier oleans (root, Codex-3 and mine) equal their committed receipts (`SUPPLIER_PINS.json`).
- **Environment.** Own objects, then my `negative_corner_formula` objects, then root's committed `actual_c3_corner_source_chart` LEAN_PATH. All 14373 shared modules resolve to the identical files as in my negative-corner environment.
- **Probes.** Run `002` passed with one unused-simp-argument warning. Run `003` is clean and byte-identical to the official source.

## Scope (NOT claimed)

- This is a SOURCE chart only. It does NOT claim the negative original image is differentiable, smooth or immersed; the negative corner of the image remains (`93279dcb0`).
- Not claimed: a global smooth source atlas, time-zero seam smoothing, ambient isotopy, Whitney/DET, the final theorem.
- Not done here: the native rounding/rank assembly (root) and the differential rank (Codex-3).
