# CL-ACTUAL-INDEXTHREE-INCOMING-MARKING — report (N2)

- **Lane.** Claude proof engineer, contract `d59f79b22` (`coord/lead/tasks/CL-ACTUAL-INDEXTHREE-INCOMING-MARKING/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_index_three_incoming_marking/`. Every other scope was only imported.
- **Result.** The frozen raw target `indexThreeIncomingTarget` (`5bd5dc3ff`, sha256 `38aeda71…`, re-checked) is **PROVED**, std3 only: `Poincare4D.ActualIndexThreeIncomingMarking.indexThreeIncomingTarget_holds` (`fc48d59b0`).

## Source correspondence, verified before the freeze

The ORIGINAL incoming (attaching) face of the cell of `p` (`k(p) = 3`) is the attaching domain `onFace F c (.inl p) = {‖x‖ = 1} = ∂D³ × D²`. The actual attaching map is `allCellMap` on it (`CutFamily.attaching`), so no cell source is redefined.

| fact | actual source |
|---|---|
| `allCellMap = closedHandle D ∘ interiorParameters d`, with `D = F.interior.D p` | `AllStrataCells` |
| `= D.χ (recombine (√(2δ + (R s)²‖y‖²) • x) ((R s) • y))` for EVERY cell parameter | `original_parameters_boxCap` (time 0), `R_eq`, `E_eq` |
| `g = c − δ + (δ + (R s)²‖y‖²/2)(1 − ‖x‖²)` (normal-form half factor) | `interiorParameters_value`, `p.property` |
| `δ = b/4` | `cut_eq`, `δ_eq` |
| cell ∩ `{g ≤ c − b/4}` = incoming face, and the face sits AT `c − b/4 = C₃.lowerCut` | `cellMap_lower_iff` |
| `cellCopy q = lowerCopy (allCellMap q)` on the face | the generating relation of the adjunction quotient (`incoming_glue`) |

## Constants

| quantity | actual value | contract's guess |
|---|---|---|
| level of the incoming face | `c − b/4` = `CommonCrossing.lowerCut` | `c − b/4` (correct) |
| positive (disk) radius `κᵢₙ` | **`R·s` = `handleRadius(D) · (cut d).s`**, the ORIGINAL cut-cell radius | `√(3b/4)` — **wrong** |
| negative radius on the face | `√(κᵢₙ²‖y‖² + b/2)`, from `2δ = b/2` | same shape |
| `e` (cut extent) | `1` | — |

The rounding values `ε = r² = b/4`, the N1 radius `√(3b/4)` and the collar `b/16` do not enter N2.

## Flag: where the lower-cut law lives

The literal lower-cut law holds in the SOURCE of `C₃`: in the lower set, through the actual gluing trace. It does NOT hold after `homeo` on the closed incoming face.
- The corner `‖x‖ = ‖y‖ = 1` also lies on the cut free face.
- The actual crossing sends the cut free face to the UPPER cut, by `pasting_free_face_level` and `endpoint_level`.
- The target therefore PROVES `g (C₃.homeo (cellCopy q)) = C₃.upperCut` for incoming corners. So no target-side formula at `c − b/4` can hold on the whole closed face.

After `homeo`, the incoming face is given exactly by the literal composite `E (P (allCellMap q))` of the SAME `S` and `P`, as stated. A closed formula for `E ∘ P` there is NOT derived. `P` is the cut comparison (gauge map, then cone rounding), and `E` moves the in-band neighbourhood of the corner.

## What is proved (`indexThreeIncomingTarget_holds`)

From `A₀, F`, the regular endpoints, `c`, the adjacent gap `(c₂, c)`, `p` with `k = 3`, and ANY `η > 0`:

1. **One crossing.** ONE `C₃ : CommonCrossing F c η`, whose `homeo` is the composite `E ∘ P ∘ cut` of ONE actual suspension `S`.
   - `S` comes from `exists_actual_joint_upper_transport_fixing_deep`.
   - `ends` is re-derived for THIS `S`; `deep` holds; `ρ ≤ η` and `b ≤ η`.
   - No other crossing is asserted equal to it.
2. **Exact constants.** `cut.δ = (cut d).δ = b/4`, `(cut d).R = handleRadius D`, `(cut d).e = 1`, `R·s > 0`, and the SAME chart `(A.DI p).χ = D.χ`.
3. **Literal chart readout and level of the whole cell.** `cut_cell_point`, `cut_cell_level`.
4. **The incoming face.** It is EXACTLY the part of the cell in the lower set, and it sits at `C₃.lowerCut`.
5. **Gluing trace.** `cellCopy q = lowerCopy ⟨allCellMap q, _⟩`.
6. **SAME homeo through the lower representative.** `C₃.homeo (cellCopy q) = E (P ⟨allCellMap q, lower⟩)`.
7. **Corner flag.** Incoming corners go to `C₃.upperCut`.
8. **`IncomingParameter`.** `Θ = incomingParameter` is a genuine homeomorphism from the ENTIRE incoming face onto `S² × closedBall 0 κᵢₙ`, using index-three `Fin` transports `T₃, T₂` along `k = 3`.
   - Forward: `Θ(x, y) = (T₃x, κᵢₙ • T₂y)`.
   - Inverse: `Θ⁻¹(m, n) = (T₃⁻¹m, κᵢₙ⁻¹ • T₂⁻¹n)`.
   - Readout: `allCellMap q = D.χ (recombine three_le_five (√(‖n‖² + b/2) • m) n)`, with `(m, n) = Θ q`.
   - Inverse gluing: every such lower-set point's lower copy IS the cell copy at `Θ⁻¹(m, n)`.

## Receipts (official Lean 4.35, `environment/build.py`)

| receipt | result |
|---|---|
| `IncomingMarkingTarget-001` | exit 0, frozen target `38aeda71…` |
| `IncomingMarkingTarget-002` | exit 0, an extra rebuild of the UNCHANGED target (same source hash) to regenerate its object; kept |
| `IncomingMarking-001` | exit 0, zero warnings |
| **`GateIM-001`** | **exit 0, ALL83**, std3, zero warnings |

GateIM-001 audits all 83 declarations, 55 of them private or generated, and throws on any axiom outside std3, owned axiom, or unsafe/partial/implementedBy. Per-module counts:

| module | declarations |
|---|---|
| IncomingMarkingTarget | 14 |
| IncomingMarking | 28 |
| PointwiseCrossingTarget | 14 |
| PointwiseCrossing | 27 |

GateIM also contains the expanded ORIGINAL-data consumer. For EVERY `w = (m, n) ∈ S² × closedBall 0 κᵢₙ`, the literal original-chart point `χ(√(‖n‖² + b/2) • m, n)`:
- lies in the lower set, at exactly `C₃.lowerCut`;
- its lower copy IS `cellCopy (Θ⁻¹ w)`;
- `C₃.homeo` agrees on both.

**Failures.** No official build failed. Scratch probes, with the same lean and LEAN_PATH and no receipt, hit five errors, all fixed before the official builds:
- the target was missing the `ActualCommonLevelPair` namespace for `AdjacentGap`;
- a `Prod.fst` shape mismatch in `cut_cell_point`;
- a dependent-motive `rw [p.property]`, moved to after the chart point is eliminated;
- an unused section variable warning;
- missing parentheses in the gate consumer.

**Pins.** `environment.json` is the exact path of `actual_pointwise_marked_crossing` with this scope's objects prepended. `SUPPLIER_PINS.json` pins every consumed object and the foreign worktree heads.

## Precise remaining DAG (NOT claimed)

Notation: `p₂` is the index-2 point at `c₂` (N1, `actual_pointwise_marked_crossing`), `p₃` is this index-3 point at `c₃ = c`, and `s = c₂ + r(D₂)²/2 < c₃`.

**N1 — done.** The `C₂` outgoing belt tube at level `s`, in the coordinates of the N1 parameter homeomorphism.

**N2 — done (this contract).** The `C₃` incoming attaching tube, literally in `lower₃ = {g ≤ c₃ − b₃/4}`, at `C₃.lowerCut`, in coordinates `Θ₃`.
- The attaching 2-sphere is `w = (m, 0)`: the points `D₃.χ(√(b₃/2)·m, 0)`.
- The cell is glued along this tube by the actual trace.

**N3 — missing: two-critical composition.**
- **Width choice.** Choose `η₃` with `c₃ − b₃/4 > s` (any `η₃ < 4(c₃ − s)` works, since `b₃ ≤ ρ₃ ≤ η₃`). Then the target level `s` of `H₂` lies strictly inside `lower₃`.
- **One band.** ONE regular band transport `B` on a band containing `[s, C₃.lowerCut]` inside the gap `(c₂, c₃)` must carry `{g ≤ s}` onto `lower₃`. That band is regular, by `G`. Keep it apart from N1's `B₂`: either rebuild `B₂` on the larger band, or prove the composition of the two flows. Never assert two existential bands equal.
- **Composite homeomorphism.** `lower₂ ∪ cell₂ ∪ cell₃ ≃ₜ {g ≤ c₃ + b₃/4}`, built from `C₂`, `B` and `C₃`. Its two marked laws are N1 at level `s`, transported by `B`, and N2 at `C₃.lowerCut`.

**N4 — missing: meridian reparametrization.**
- The attaching sphere of N2 is transported DOWN by the inverse of `B` to level `s`. There it must meet N1's belt tube `{‖n‖ ≤ κ₂} × S²` in exactly a meridian disk `{‖n‖ ≤ κ₂} × {y₀}`, after a level isotopy fixed off a neighbourhood of the tube.
- This also matches the radii: the N2 positive radius is `κ₃ = R₃ s₃`, while the N1 radius is `κ₂ = √(3b₂/4)`.

**N5 — global input, not proved: Whitney/DET singleton incidence.** A geometric intersection of exactly one point between the belt sphere of `p₂` and the attaching sphere of `p₃`. It is not assumed anywhere.

**N6 — not claimed.** M3 cancellation and the original theorem.

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier freezes unchanged: N1 target `f9bcd779…`, and the FLI and tube targets.
- No crossing, homeomorphism, trace, marking, isotopy, flow or radial law is an input.
