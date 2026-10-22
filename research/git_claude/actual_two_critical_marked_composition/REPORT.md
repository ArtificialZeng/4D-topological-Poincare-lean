# CL-ACTUAL-TWO-CRITICAL-MARKED-COMPOSITION — report (N3)

- **Lane.** Claude proof engineer, contract `ff6bf3283` (`coord/lead/tasks/CL-ACTUAL-TWO-CRITICAL-MARKED-COMPOSITION/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_two_critical_marked_composition/`. Every other scope was only imported.
- **Result.** The frozen raw target `twoCriticalMarkedCompositionTarget` (`38e674107`, sha256 `814ac24b…`, re-checked) is **PROVED**, std3 only: `Poincare4D.ActualTwoCriticalComposition.twoCriticalMarkedCompositionTarget_holds` (`f63b51e00`).

## Inputs (all ORIGINAL; nothing hidden)

All on the SAME `W = CappedCylinder U`:
- `A₀`, `F` and the regular endpoints;
- `c₂, c₃ ∈ allCriticalValues F` with the actual gap `G : AdjacentGap U g f₀ f₁ c₂ c₃`;
- `p₂` with `k = 2`, and the true upstream placement `s := c₂ + r(D₂)²/2 < c₃`;
- `p₃` with `k = 3`;
- widths `η₂, η₃ > 0`.

There is no singleton, meridian, Whitney/DET or cancellation premise. The selected pair is NOT assumed to be the only cells: `C₂.adjunction` contains ALL cut cells at `c₂`, of every stratum, and the iterated adjunction glues ALL of `C₃.scales.cut.cells`.

## Construction (actual, in `Composition.lean`)

| step | object | source |
|---|---|---|
| 1 | `C₂, S₂, B₂, ψ₂, H₂ : C₂.adjunction ≃ₜ {g ≤ s}`, `Θ₂` | N1 `pointwiseMarkedCrossingTarget_holds` at `η₂` |
| 2 | `C₃, S₃, Θ₃` at width ceiling `min η₃ (c₃ − s)` | N2 `indexThreeIncomingTarget_holds` |
| 3 | `b₃ ≤ c₃ − s`, so `s < c₃ − b₃/4 = C₃.lowerCut` and `s ≤ c₃ − b₃` | `C₃.scales.small`, `C₃.small` |
| 4 | NEW band `B₃` on `[(c₂ + s)/2, c₃ − b₃/8] ⊆ (c₂, c₃)` | `radialBandTarget_holds`, used ONLY as the regular-band transport supplier of the SAME `g` (its radial law is discarded) |
| 5 | `ψ₃ = collarHomeo B₃ : {g ≤ s} ≃ₜ {g ≤ c₃ − δ₃}`, with `ε₃ = (s − c₂)/4` | generic `collarHomeo` |
| 6 | `L = H₂.trans ψ₃ : C₂.adjunction ≃ₜ C₃.lowerSet` | explicit composition |
| 7 | iterated adjunction `AdjunctionSpace C₃.inclusion (L.symm ∘ C₃.attaching)` | the ORIGINAL `C₃` cut family and attaching maps, transported by `L.symm` into `C₂`'s ORIGINAL attachment space |
| 8 | `Φ = (adjunctionHomeoOfLowerEquiv C₃.inclusion C₃.attaching L.symm).trans C₃.homeo` onto `{g ≤ C₃.upperCut}` | generic `DifferentialGeometry.Topology.adjunctionHomeoOfLowerEquiv`; its cell and lower values are definitional |

`B₂` (N1's band, on `[c₂ + b₂/8, (s + c₃)/2]`) and `B₃` are two separately chosen bands. They are composed as homeomorphisms (`ψ₃ ∘ H₂`) and never identified. Every regularity statement comes from `G`.

## Proved laws (the frozen target)

- **Widths.** `C₃.ρ ≤ η₃` and `b₃ ≤ c₃ − s`; `s < C₃.lowerCut`; `s ≤ c₃ − b₃`.
- **`C₂` and `C₃`.** Both are the SAME composites `E ∘ P ∘ cut` of their suspensions `S₂, S₃`.
  - `H₂` is the literal `B₂` flow of `C₂.homeo`.
  - `H₂` fixes `C₂`'s deep cut.
- **`L`.**
  - `L z = B₃.flow (H₂ z) (g − collarLift s ε₃ (c₃ − δ₃) g)`.
  - `H₂ (L⁻¹ y) = B₃.flow y (g − collarDrop …)`.
  - `L = H₂` below `s − ε₃`.
  - `L` fixes the deep cut.
  - The ends of `L` match the ends of `C₂.homeo`.
- **`Φ`.**
  - `Φ (cell b) = C₃.homeo (cellCopy b)` for EVERY `C₃` cell.
  - `Φ (lower z) = C₃.homeo (lowerCopy (L z))`.
  - `Φ` fixes `C₂`'s deep cut.
  - `Φ (lower z) = H₂ z` wherever `g (H₂ z) ≤ s − ε₃`: there `{g ≤ s}` lies in `C₃`'s deep cut.
- **`Θ₂, Θ₃`.** Full parameter homeomorphisms, with forward and inverse equations.
- **Marking 1 (N1, outgoing).** For EVERY `q ∈ cutFreeFace` and every belt parameter `w` with the coordinates of `Θ₂ q`:
  - `H₂ (cellCopy q) = beltTubeMap D₂ w`;
  - `L (cellCopy q) = B₃.flow (beltTubeMap D₂ w) (s − (c₃ − δ₃))`, at level `C₃.lowerCut`;
  - `Φ (lower (cellCopy q)) = C₃.homeo (lowerCopy (L (cellCopy q)))`.
- **Marking 2 (N2, incoming).** For EVERY `q ∈ incomingFace`:
  - `allCellMap q = D₃.χ(√(‖n‖² + b₃/2)·m, n)` with `(m, n) = Θ₃ q` and `κ₃ = R₃·s₃`, at `C₃.lowerCut`.
  - For its lower representative, the iterated cell copy IS `adjunctionLower (L⁻¹ ⟨allCellMap q, _⟩)`.
  - `H₂ (L⁻¹ ⟨…⟩) = B₃.flow (allCellMap q) ((c₃ − δ₃) − s)`: the attaching tube, transported DOWN to level `s`.
  - `Φ (cell) = C₃.homeo (lowerCopy …)`, and its value is `S₃.endpoint (P₃ (point))`.
- **Corner caution.** Incoming corners satisfy `g (Φ (cell q)) = C₃.upperCut`. No final lower-cut formula is imposed; the source gluing face and its final image stay distinct, exactly as in N2.

## Receipts (official Lean 4.35)

| receipt | result |
|---|---|
| `CompositionTarget-001` | exit 0, frozen `814ac24b…` |
| `Composition-001` | exit 0, zero warnings |
| **`GateTC2-001`** | **exit 0, ALL94**, std3, zero warnings |

GateTC2-001 audits 94 declarations, 63 of them private or generated, and throws on any axiom outside std3, owned axiom, or unsafe/partial/implementedBy. N2 and N1 are re-audited in this environment. Per-module counts:

| module | declarations |
|---|---|
| CompositionTarget | 9 |
| Composition | 2 |
| IncomingMarkingTarget | 14 |
| IncomingMarking | 28 |
| PointwiseCrossingTarget | 14 |
| PointwiseCrossing | 27 |

GateTC2 also contains the expanded ORIGINAL-data consumer. For every outgoing `(q, w)`, the final image of the `C₂` cell copy is `C₃.homeo` of the `C₃` lower copy of the explicit point `B₃.flow (beltTubeMap D₂ w)` at `C₃.lowerCut`. For EVERY incoming `w₃ = (m, n)`:
- the iterated cell copy at `Θ₃⁻¹ w₃` is the lower copy of `L⁻¹` of `D₃.χ(√(‖n‖² + b₃/2)·m, n)`;
- `H₂` of that copy is `B₃.flow (·) (C₃.lowerCut − s)`;
- both have the same final image.

**Failures, all preserved or described.**
- Scratch probes (same lean and LEAN_PATH, no receipt) hit four errors:
  - an ambiguous `three_le_five`: `ActualSmoothMorseNormalProducts` also defines it, so the target names N2's constant explicitly;
  - a missing `open` for `SublevelSpace` in the gate;
  - a gate pattern in which the clear-placeholder `-`, applied to dependent existentials, dropped later hypotheses — `build/probes/GateTC2-probe-trace-failure.{log,lean.txt}` preserves the trace; fixed by switching to the keep-placeholder `_`;
  - a dependent-motive `rw` in the gate.
- No official build failed.

**Pins.** `environment.json` is the exact N2 path with this scope's objects prepended. `SUPPLIER_PINS.json` pins every consumed object.

## Exact remaining gaps (NOT claimed)

Everything below lives at level `s`, in the coordinates proved here:
- the belt tube is `T₂ = {beltTubeMap D₂ (n, y) : ‖n‖ ≤ κ₂}`, with `κ₂ = √(3b₂/4)` and parameters `Θ₂`;
- the transported attaching tube is `A₃ = {B₃.flow (D₃.χ(√(‖n‖² + b₃/2)·m, n)) (C₃.lowerCut − s) : ‖m‖ = 1, ‖n‖ ≤ κ₃}`, with `κ₃ = R₃ s₃` and parameters `Θ₃`;
- the attaching sphere `Σ₃` is the slice `n = 0`.

**N5 — global input, not proved: Whitney/DET singleton incidence.**
- Statement: `Σ₃ ∩ ({0} × S²)` is ONE transverse point `y₀` in level `s`, where `{0} × S²` is the belt sphere of `p₂` (`w.1 = 0` in `T₂`).
- Nothing in N1–N3 implies it. It is the Freedman/Casson-handle input, and it is not assumed anywhere.

**N4 — missing: meridian reparametrization (depends on N5).**
- We need a level isotopy `K` of `FullLevel U g s`, fixed off a neighbourhood of `T₂` and preserving both physical ends.
- It must carry `A₃ ∩ T₂` onto the product square `{(n, y) : ‖n‖ ≤ κ₂, y ∈ D(y₀)}`, matched pointwise to `Θ₃` on a sub-disk of radius at most `κ₃`, with `Σ₃ ∩ T₂ ↦ {(n, y₀)}` (the meridian disk).
- The two radii live in different factors (`κ₂` normal to the belt sphere, `κ₃` normal to the attaching sphere). Their matching is part of N4.
- After `K`, the corrected trace must be reinserted through `Φ` with the `ConditionalCorrection` pattern of the tube correction, as for `J` in L2c-ii.

**N6 — not claimed.** M3, the cancellation of the `(p₂, p₃)` pair given N4 + N5: an identification of `{g ≤ C₃.upperCut}` with the iterated adjunction over the reference 2–3 pair model, hence with a trivial attachment. Then the original theorem.

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier freezes re-checked unchanged: N2 `38aeda71…` and N1 `f9bcd779…`.
- No crossing, band, homeomorphism, trace, marking, singleton, meridian, isotopy or DET datum is an input.
