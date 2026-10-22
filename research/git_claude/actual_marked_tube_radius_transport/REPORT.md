# CL-ACTUAL-MARKED-TUBE-RADIUS-TRANSPORT — report (N4d.4a)

- **Lane.** Claude proof engineer, contract `c43c1c46e` (`coord/lead/tasks/CL-ACTUAL-MARKED-TUBE-RADIUS-TRANSPORT/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_marked_tube_radius_transport/`. Every earlier scope was only imported. All 8 earlier freeze files (N1–N4d.3) re-check OK.
- **Result.** All three frozen raw targets are **PROVED**, std3 only:
  - `radialTransportTarget_holds` (Euclidean);
  - `nativeRadiusTransportTarget_holds` (native);
  - `radiusTransportRawTarget_holds` (original-data consumer).

  The targets were frozen at `1ed5a6a72` (`RadiusTarget.lean`, sha256 `b221cfc6…`). The proof commit is `77458680c`. **GateRad-001 passes: ALL187, std3, zero warnings.**
- **Environment.** Own objects, then the EXACT N4d.3 path. There is no new supplier object, no bank rebuild and no whole-closure hash sweep. `SUPPLIER_PINS.json` pins only:
  - the directly consumed own objects, each matching its receipt;
  - the two DG suppliers used directly (`VectorParameterizedInverse` from the N4d.3 view, `IsotopyExtension` from the N4c view).

## What is proved

**Euclidean.** For EVERY real `0 < e < κ < r`, with `Rr = (κ + r)/2`, there is an actual radial family on the ACTUAL `E2` (`EuclideanSpace ℝ (Fin 2)`):

`Φ t z = μ(t, ‖z‖²) • z`, where `μ(t, u) = 1 − σ(t)(1 − e/κ)(1 − σ((u − κ²)/(Rr² − κ²)))` and `σ = Real.smoothTransition`.

It satisfies:
- jointly C∞, with jointly C∞ inverse;
- `Φ 0 = id`, and `Φ t 0 = 0` at all times;
- the identity, forward and inverse, at all times on `‖z‖ ≥ Rr`; the support lies in the compact `closedBall 0 Rr ⊆ ball 0 r`;
- at EVERY time a positive radial scaling `l • z` with `e/κ ≤ l ≤ 1`, and the inverse scaling with `1 ≤ l ≤ κ/e` (no reflection);
- `ball 0 r` is preserved;
- `Φ 1 z = (e/κ) • z` on the WHOLE closed `κ`-disk, `(Φ 1)⁻¹ w = (κ/e) • w` on the closed `e`-disk, and `Φ 1 (B̄κ) = B̄e`.

**Native.** For ANY genuine tube `T : NormalSphereProduct r ≃ₘ O` on a native 4-manifold with boundary (no global chart of `S²`, no boundarylessness), there is a lift `Ψ`:
- jointly C∞, with jointly C∞ inverse, and `Ψ 0 = id`;
- identity off the ONE compact `K = T(closed Rr-tube) ⊆ O`;
- at ALL times the exact formula `Ψ t (T(n, y)) = T(Φ t n, y)` and its inverse: it acts in the normal factor only, preserves `O` and the whole sphere factor, and fixes the ENTIRE zero sphere pointwise;
- `Ψ 1 (T(z, y)) = T((e/κ) z, y)` for EVERY `‖z‖ ≤ κ` and every `y`, the inverse on the closed `e`-tube, and the image of the WHOLE closed `κ`-tube is EXACTLY the closed `e`-tube.

**Raw consumer.** On the SAME N3/N4a witnesses (`C₂, C₃, H₂, R₃, B₃, L, Θ₂, Θ₃`, N4a `Ts`), all N4d.1 marks are retained:
- the `B₃` law, the full nonzero-normal `Θ₃` readout with its lower-set membership, the `Θ₂` belt reading, and `Os` avoiding the ends.

New derivations:
- **`κ₂ < r₂`**, from the crossing's own `RoundingData`: `Ratios` gives `ε = b/4` and `r² = b/4`; `big` gives `2(r² + 2ε + δ) ≤ R₀²`; `R₀ < R₁ < R₂ < handleRadius` by `boundI`.
- **The belt tube avoids both ends**: every belt point is an original interior chart point.

Then EACH tube is transported by its OWN call of the native producer, for every new radius `0 < e < κ`, with both ends fixed:
- **Attaching tube.** Every old closed `Θ₃` point satisfies `Ψ₃ 1 [H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩)] = Ts((e/κ₃) z, m)`. Conversely, every point `Ts(w, m)` with `‖w‖ ≤ e` is `Ψ₃ 1` of the old point at `Θ₃⁻¹(m, (κ₃/e) w)`.
- **Belt tube.** `Ψ₂ 1 [H₂(cellCopy(Θ₂⁻¹(n, y)))] = T₂((e/κ₂) n, y)` for every old closed `Θ₂` parameter, and the converse.
- `[·]` is the actual `FullLevel` lift with its level proof.

## Construction (`Radius.lean`)

1. **Profile lemmas.** `ν ≤ μ ≤ 1`, `μ(t, ·)` monotone, and `μ` is `1` at time `0`, `ν` on `u ≤ κ²` at time `1`, and `1` for `u ≥ Rr²`.
2. **Bijectivity of `z ↦ Φ t z`.** The radial profile `s ↦ μ(t, s²) s` is strictly increasing (elementary), which gives injectivity. Surjectivity is the intermediate value theorem on `[0, max Rr ‖y‖]`.
3. **Invertible vertical derivative.** `D_z = μ • id + c'.smulRight z`, where `c' z ≥ 0` because the right slopes of the monotone `ε ↦ μ(t, (1+ε)²‖z‖²)` are nonnegative. Hence `D_z` is injective, and so invertible in finite dimension.
4. **The family `Φ`.** DG `exists_contDiffOn_vector_inverse_of_bijective` gives the jointly C∞ inverse, assembled as in DG `SmallPerturbation`.
5. **Native lift.** `tubeFamily` is `(n, y) ↦ (Φ t n, y)` on `NormalSphereProduct r`. The codomain-subtype smoothness comes from `ContMDiffWithinAt.subtypeVal_comp_iff`. DG `exists_isotopy_extension_of_isCompact` then extends it through the chart `(O-inclusion)⁻¹ ∘ T⁻¹`, whose target is the whole domain, with the compact closed `Rr`-tube as support.

## Receipts

| receipt | result |
|---|---|
| `RadiusTarget-001` | exit 0 (freeze) |
| `Radius-001` | exit 0, zero warnings |
| **`GateRad-001`** | **exit 0, ALL187** (83 private or generated), std3, zero warnings |

GateRad-001 per-module counts:

| module | declarations |
|---|---|
| RadiusTarget | 16 |
| Radius | 43 |
| StraighteningTarget | 15 |
| Straightening | 34 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CutTubeTarget | 12 |
| CutTube | 45 |

## Probe provenance

All preserved logs below are ORIGINAL executions. None of them was reconstructed.

- `000` (API checks) and `000b` (the `κ₂ < r₂` and belt-end exploration, final passing version) are exploratory.
- `001`: the first radial-family attempt, 5 errors: an instance form after `simpa`, a norm-square `nlinarith`, a rewrite into `c 0`, a stale `set` rewrite, and the `ofBijective` coercion.
- `002`: the native lift, where the section variable `hball` was not auto-included in `symm_ball`.
- `003`: the raw lemmas placed before the section's `open`s.
- `004`: the gate opened an unimported namespace.

**Not preserved:** two intermediate failed runs were overwritten in scratch before they were copied. They are NOT reconstructed here:
- the second radial-family round: one `nlinarith`, plus deprecation warnings for `ContinuousLinearMap.add_apply`/`smul_apply`;
- the first Euclidean-laws round: one unsolved goal from rewriting both sides with `hlz`, plus a `push_neg` deprecation warning.

The earlier `κ₂`/belt exploration failures (`div_pow` name, no `toIndexTwo` radius lemma, instance order) were seen only in terminal output.

## Not claimed

- **No simultaneous transport.** The two tubes are transported by two INDEPENDENT ambient isotopies, and their supports may overlap near the meeting. Nothing is asserted about composing them or about the joint overlap after both; that is the annular/reinsertion leaf.
- **Other cells.** Each support lies in its own tube region, and in `Os` respectively `beltTubeOpen`, so the ends are fixed. Disjointness from other original cells is NOT proved.
- **Old radii are transported, not renamed.** The old closed `κ`-faces are mapped onto new `e`-tubes; nothing is claimed about fixing the old `κ`-boundary while shrinking.
- **Not addressed here:** N5 (global singleton), framing, collar reinsertion, marked cancellation, N6 and the original theorem.

| node | status |
|---|---|
| N4d.4b | Open. Simultaneous/annular handle comparison: compose both transports with the N4d.3 correction, preserving the joint overlap and all old marks. |
| N4d.4c | Open. Whole-`W` collar reinsertion, other-cell protection. |
| N5 | Open. Whitney/DET singleton producer. |
| N6 | Open. Marked cancellation, the proper product, the original theorem. |

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen bytes are unchanged.
