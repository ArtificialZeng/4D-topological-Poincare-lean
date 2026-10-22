# CL-ACTUAL-REGULAR-COLLAR-ISOTOPY-EXTENSION — report (N4d.4c producer)

- **Lane.** Claude proof engineer, contract `def30e381` (`coord/lead/tasks/CL-ACTUAL-REGULAR-COLLAR-ISOTOPY-EXTENSION/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_regular_collar_isotopy_extension/`. Every earlier scope was only imported. All 9 earlier freeze files (N1–N4d.4a) re-check OK.
- **Result.** Both frozen raw targets are **PROVED**, std3 only:
  - `collarIsotopyExtensionTarget_holds` (generic collar extension);
  - `collarRawTarget_holds` (original-data consumer).

  The targets were frozen at `c16ceec84` (`CollarTarget.lean`, sha256 `8485cc2d…`). The proof commit is `09568a43c`. **GateCol-001 passes: ALL242, std3, zero warnings.**
- **Environment.** Own objects, then the EXACT N4d.4a path. There is no new supplier object, no bank rebuild and no whole-closure hash sweep. `SUPPLIER_PINS.json` pins only:
  - the directly consumed own objects, each matching its receipt;
  - the one DG supplier used directly: `IsotopyExtension`, from the N4c view. Its resolved object matches its receipt.
- **Not the height-changing `collarHomeo`.** Every original height is preserved; points move only WITHIN each regular level.

## What is proved

### Generic (`collarIsotopyExtensionTarget`)

**Hypotheses.**
- Any T2 manifold `W` (model `I`), and any genuine open product collar `F : (Ioo a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, I⟯ O` onto an open `O ⊆ W`.
- A central height `s ∈ Ioo a b` and a compact `K ⊆ X`.
- Any family `Ψ : ℝ → X ≃ₘ X` with:
  - `Ψ 0 = id`;
  - `(t, x) ↦ Ψ t x` and `(t, x) ↦ (Ψ t)⁻¹ x` jointly C∞;
  - identity, forward and inverse, off `K` at all times.

`F` is NOT assumed globally proper, and `X` may be empty.

**Output.** Explicit heights `a < s₋ < s < s₊ < b`, a C∞ cutoff `χ` and an actual `H : ℝ → W ≃ₘ W` with:
- **Cutoff.** `0 ≤ χ ≤ 1`, `χ = 0` off `(s₋, s₊)`, and `χ = 1` on `[ι₋, ι₊]` for explicit `s₋ < ι₋ < s < ι₊ < s₊`.
- **Isotopy.** `H 0 = id`, with `(t, y) ↦ H t y` and `(t, y) ↦ (H t)⁻¹ y` jointly C∞.
- **Formula.** For EVERY `t`, every `h ∈ Ioo a b` and every `x`:
  - `H t (F(h, x)) = F(h, Ψ_{t·χ(h)} x)`;
  - literally, `(H t)⁻¹ (F(h, x)) = F(h, (Ψ_{t·χ(h)})⁻¹ x)`;
  - on the central interval, `H t (F(h, x)) = F(h, Ψ_t x)`.
- **Support.** The support `F([s₋, s₊] × K)` is compact and lies in `O`. Off it, `H t` and `(H t)⁻¹` are the identity for every real `t`.
- **Heights.** The collar height is preserved, forward and inverse.
- **Protection.** Every set disjoint from the support is fixed pointwise, forward and inverse.

**Construction (`Collar.lean`, section Generic).**
1. **Cutoff.** With `d = min(s − a, b − s)`: `s₋ = s − d/2`, `ι₋ = s − d/4`, `ι₊ = s + d/4`, `s₊ = s + d/2`. The cutoff is `χ(h) = σ((h − s₋)/(ι₋ − s₋)) · σ((s₊ − h)/(s₊ − ι₊))`, where `σ = Real.smoothTransition`.
2. **Product family.** `collarFamily` is `(h, x) ↦ (h, Ψ_{t·χ(h)} x)` on `Ioo a b × X`. Its smoothness comes from `contMDiff_collarScale` and the joint smoothness of `Ψ`. It fixes everything off `Kp = [s₋, s₊] × K`.
3. **Compactness.** `Kp` is compact by `Subtype.isCompact_iff`: the closed subinterval lies inside the open `Ioo a b`, so no properness is needed.
4. **Extension.** DG `PartialDiffeomorph.exists_isotopy_extension_of_isCompact` (only `[T2Space W]`) extends the family through the chart `c = (O-inclusion)⁻¹ ∘ F⁻¹`, whose target is the whole collar domain. Its conjugation clauses give the formula and the inverse formula. Its fixed-off clause and the compact image `c⁻¹(Kp) = F(Kp)` give the support laws. Height preservation reads off the `.1` component.
5. **Empty `X`.** The refl isotopy is used; the support and `O` are empty.

### Original-data consumer (`collarRawTarget`)

**Same witnesses, marks retained.** On the SAME N3/N4a witnesses (`C₂, C₃, H₂, R₃, B₃, L, Θ₂, Θ₃`, N4a `Os, Ts`), all N4d.4a marks are retained: the `B₃` law, `κ₃ < r₃`, `κ₂ < r₂`, the full `Θ₃` readout, the `Θ₂` belt reading, and `Os` and the belt tube avoiding the ends.

**The collar is PRODUCED, not supplied.** `flowCollar` is built from the SAME `B₃` flow at the genuine middle level `s = c₂ + r₂²/2`, with `r₂ = handleRadius(indexTwoChart …)`:
- **Heights.** It uses the two-sided interval `(α, β) = (s − ε₃, c₃ − δ₃)`. N3's own facts give `lo₃ < s − ε₃ < s < c₃ − δ₃ < hi₃`, so both ends of the band are avoided.
- **Map.** `Fc(h, x) = flow x (s − h)`, with inverse `y ↦ (g y, flow y (g y − s))` onto `Ocol = g⁻¹(Ioo α β)`.
- **Laws.** `g(Fc(h, x)) = h`, and `y ∈ Ocol ↔ g y ∈ Ioo α β`.
- **Smoothness.** Both directions are jointly C∞ by:
  - the flow's own `smooth` law;
  - the flow group law (`flow_flow`);
  - the value law;
  - the level submanifold lemmas `actualFullLevel_native_inclusion_smooth` and `actualFullLevel_contMDiff_factor`;
  - `ContMDiffWithinAt.subtypeVal_comp_iff` for the Opens codomain.

**Each tube, separately.** For each new radius `0 < e < κ`, the N4d.4a native transport `Ψ` is extended by the generic theorem through `Fc`:
- `Ψ₃` on `Ts` for the attaching tube;
- `Ψ₂` on the belt tube `T₂`.

Each gives ONE ambient `Hc : ℝ → W ≃ₘ W` with:
- all generic collar laws (identity at time 0, joint smoothness and inverse, compact support, the formulas, and disjoint sets fixed);
- **the original `g` preserved globally:** `g(Hc t y) = g y` for all `t, y`, from the formula and `g(Fc(h, x)) = h` on `Ocol`, and from the fixed-off law outside `Ocol`;
- **both physical ends fixed**, forward and inverse, at all times. The support lies in `Fc([s₋, s₊] × K)`, and `K ⊆ Os` (respectively the belt tube) avoids the ends. Points off the support are fixed;
- **the middle level:** `Hc 1 x = Ψ 1 x` and `(Hc 1)⁻¹ x = (Ψ 1)⁻¹ x` on every point of the actual level `s`, using `Fc(s, x) = x` and `χ(s) = 1`;
- **attaching tube, in `W`:** `Hc 1 (H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩)) = Ts((e/κ₃) z, m)` for EVERY old closed `Θ₃` parameter. Conversely, `(Hc 1)⁻¹ (Ts(w, m)) = H₂(L⁻¹⟨…Θ₃⁻¹(m, (κ₃/e) w)⟩)` for `‖w‖ ≤ e`;
- **belt tube, in `W`:** `Hc 1 (H₂(cellCopy(Θ₂⁻¹(n, y)))) = T₂((e/κ₂) n, y)` for EVERY old closed `Θ₂` parameter, with the converse.

GateCol's final example expands this consumer. It derives, from the original data alone:
- the collar;
- for each tube and each `e`, an `Hc` starting at the identity, preserving `g`, fixing both ends, with the literal `W` equations.

## Receipts

| receipt | result |
|---|---|
| `CollarTarget-001` | exit 0 (freeze), source `8485cc2d…` |
| `Collar-001` | exit 0, zero warnings, source `e49dfade…` |
| **`GateCol-001`** | **exit 0, ALL242** (113 private or generated), std3, zero warnings, source `0a89bedb…` |

GateCol-001 per-module counts:

| module | declarations |
|---|---|
| CollarTarget | 17 |
| Collar | 38 |
| RadiusTarget | 16 |
| Radius | 43 |
| StraighteningTarget | 15 |
| Straightening | 34 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CutTubeTarget | 12 |
| CutTube | 45 |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for:
- `collarIsotopyExtensionTarget_holds`;
- `collarRawTarget_holds`;
- `flowCollar`;
- `PartialDiffeomorph.exists_isotopy_extension_of_isCompact`.

## Probe provenance

All preserved logs below are ORIGINAL executions. None of them was reconstructed.
- `000`: the first target freeze attempt, 4 instance-synthesis errors. `collarInterval a b × X ≃ₘ⟮…⟯ O` parsed as `A × (X ≃ₘ O)`; it was fixed with parentheses.
- `001`: the first generic round, 8 errors:
  - a `linarith` and a rewrite in `collarCutoff_out`, where `rw` hit the first `σ` factor;
  - the section variable `hχ` not auto-included in `contMDiff_collarScale`, with 5 cascading application mismatches.
- `002`: the raw consumer, 2 errors (one per tube). The `rw [flowCollar_height …]` pattern did not match `g ↑(Fc p)`; it was fixed with an explicit `hFcg`.

**Not preserved:** three intermediate failed generic rounds were overwritten in scratch before they were copied. They are NOT reconstructed here:
- the `collarFamily` argument order after the binders became explicit;
- the implicit `a b` not inferable in `let D`;
- a `local notation` with a named argument `(I := I)`, which is not allowed.

A `Set.mem_setOf_eq` deprecation warning, avoided by a direct `ext` proof, was seen only in terminal output. The small exploratory API checks (`api*.lean`) were not kept as evidence.

## Not claimed

- **No joint splice of the two tubes.** The attaching-tube `Hc` and the belt-tube `Hc` are two SEPARATE ambient isotopies with possibly overlapping supports near the meeting. Nothing is asserted about composing them or about the joint overlap; that is the N4d.4b annular comparison.
- **Other cells, conditionally only.** Other original cells are protected only through the exported clause "any set disjoint from `Fc([s₋, s₊] × K)` is fixed". The geometric producer showing that a given other cell IS disjoint from that support is NOT proved.
- **Locality.** The collar is local: `Ocol = g⁻¹(s − ε₃, c₃ − δ₃)` inside the `B₃` band. Nothing is claimed about a collar through other critical levels.
- **Not addressed here:** N5 (global singleton), framing, marked cancellation, N6 and the original theorem.

| node | status |
|---|---|
| N4d.4c (this) | **Producer proved.** The level isotopy extends to `W`, preserving `g` and fixing the ends, for each tube separately on its original marks. |
| N4d.4b | Open. Simultaneous/annular comparison: compose both transports with the N4d.3 correction, preserving the joint overlap and all old marks. |
| other-cell disjointness | Open. A geometric producer that other original cells avoid the collar support. Only the conditional fixing is exported here. |
| N5 | Open. Whitney/DET singleton producer. |
| N6 | Open. Marked cancellation, the proper product, the original theorem. |

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen bytes are unchanged.
- The original theorem remains incomplete.
