# CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE — report

**Result.** The frozen `Poincare4D.ActualMovedWholeThreeHandleNext.movedWholeThreeHandleTarget` (freeze `85a83d0aa`,
sha256 `d7974d58…`) is PROVED, exactly as frozen, as
`Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds`.
- Proof commit `e46436ec3`. Contract integration `2ce40302f`. ACK `cbf3c1db2`.
- The target is T1's frozen target extended LITERALLY (`spec/TARGET_DELTA.diff`). The gate's
  `retains_topological_pair_rebase` projects it back onto T1.

## Receipts (official bounded builder, environment `2e126a28…`)

| module | receipt | exit | warnings | peak RSS |
|---|---|---|---|---|
| `MovedWholeThreeHandleTarget` (frozen) | `build/MovedWholeThreeHandleTarget-003` | 0 | 0 | 4.6 GB |
| `MovedWholeThreeHandleRaw` (frozen) | `build/MovedWholeThreeHandleRaw-003` | 0 | 0 | 4.6 GB |
| `ThreeHandleSource` | `build/ThreeHandleSource-003` | 0 | 0 | 4.4 GB |
| `MovedUnion` | `build/MovedUnion-003` | 0 | 0 | 4.4 GB |
| `MovedWholeThreeHandleProof` | `build/MovedWholeThreeHandleProof-002` | 0 | 0 | 5.18 GB |
| `GateMovedWholeThreeHandle` | `build/GateMovedWholeThreeHandle-001` | 0 | 0 | 5.14 GB |

**Gate.**
- std3 on all 71 declarations of the 6 owned modules. None of them is an axiom or unsafe/partial/implementedBy.
- `@exactRaw movedWholeThreeHandleTarget_holds` compiles.
- `retains_topological_pair_rebase` proves T1 back from the new producer.
- The transitive closure of the producer (58 996 constants):
  - AVOIDS every original N5-discharging producer: `kappa_package`, `annularComparisonTarget_holds`,
    `originalFiveDPullbackTarget_holds`, `originalTwoHandleOverlapTarget_holds`,
    `originalTwoHandleClosedGluingTarget_holds`;
  - L0 and the T1 theorem are ABSENT from the import closure, so T1 is replayed, not called;
  - USES `moved_kappa_package`, `moved_overlap`, `originalThreeHandleData_of_laws`, `closed_union_of_adjunction`,
    the root `actualFlowCollarExtensionTarget_holds`, DG `adjunctionHomeoOfLowerEquiv`,
    `strongCompositionTarget_holds`, `exists_union_homeomorph`, `whole_cell_incidence` and
    `closedWholeCellFace_of_incidence`.

## What is proved — three separate layers

On the SAME original telescope as T1, at every transverse meeting, for EVERY admissible `ψ`, T1's whole conclusion
holds, plus the following.

**(A) The whole-cell/reference equivalence.** It uses no `Ψ`, `M` or `Φψ`. It depends on `ψ` only through T1's
ψ-dependent witnesses: `OriginalThreeHandleData` through `Fh`, `Ehκ`, `negative` and `Ec₃`, which are chosen after
`ψ`; the attaching square also through `Q` and `a₃ = Hc 1 ∘ ψ` of the face.
- `OriginalThreeHandleData`: `sourceEquiv : cellSpace F c₃ (.inl p₃) ≃ₜ StandardHandle 3 2`, on the WHOLE original
  cell. It is fixed by `source_formula`: the canonical index transport, then the SAME `Ehκ⁻¹`, then the measured
  reflection `signedClosedParameter negative` of the closed normal disk.
  - Literal norms: the core coordinate, so the centre and the attaching sphere; and the closed normal disk, so the
    core and the belt side.
  - `incoming_parameter`: EVERY original T1 face parameter `(m, w)`, i.e. the point
    `Θ₃⁻¹((Fh (m, κ₃ w)).1, κ₃ w)`, goes to `(m, ±w)`.
  - The whole `incomingFace` is EXACTLY the attaching region, and in the model it is `H3 ∩ (slab Base ∪ H2)`, as an
    iff and as an image.
  - The raw chart cell `allCellMap ⟨.inl p₃, ·⟩` of `W` is homeomorphic to `H3` by `φ3 ∘ Ec₃ ∘ sourceEquiv`.
- **The whole attaching square**: `φ3 (Ec₃ (sourceEquiv q)) = Q (a₃ (m, w))` at EVERY moved original attaching
  point. The SAME `Ehκ`, sign and `Ec₃` are used.

**(B) The actual adjunction/base square** of the ORIGINAL, unmoved data, through the SAME `C₃`, `L`, `H₂`, `B₃`, `Φ`.
- T1's original face point `H₂ (L⁻¹ (attaching q))` is the `B₃` collar transport of the literal attaching point
  `allCellMap ⟨.inl p₃, q⟩`.
- `Φ (cell q) = C₃.homeo (lowerCopy (attaching q))`.
- Retained telescope laws, exported as outputs: the `Θ₃` laws, the `ε₃` placement, the `H₂ ∘ L⁻¹` collar law and the
  `Φ` laws.

**(C) The actual moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`.** It is reported separately from
(A). The input is `Ψ 0 = refl`, `Ψ 1 = ψ`, joint forward and inverse continuity, and one compact carrier off the
ends. This is the later Whitney output; nothing here produces it.
- The theorem exports a single homeomorphism `M`. It exports no isotopy family for `M`, does not export `Gψ`, and
  says nothing about `Hc` beyond T1's laws. Proof-internally, the witness is `M = Hc 1 ∘ Gψ 1`, where `Gψ` is the ROOT
  same-`W` extension of `Ψ` through the SAME `B₃` collar and `Hc` is T1's extension of its comparison isotopy `A`,
  which is NOT `ψ`. Exported:
  - `M` preserves `g` and fixes the ends.
  - On the level, `M = Hc 1 ∘ ψ`, so `M` sends the original face to T1's moved face `a₃`.
  - `M` is LOCAL: the identity off one compact set lying strictly inside the band `s - ε₃ < g < c₃ - δ`.
- The changed lower identification `H₂⁻¹ ∘ M ∘ H₂`, and `Φψ = adjunctionHomeoOfLowerEquiv … ≫ Φ`. This is an actual
  homeomorphism from the adjunction of the ORIGINAL cells, along the moved attaching map, onto the SAME upper
  sublevel. Cells keep their `Φ` position; lower points go through `(H₂⁻¹ ∘ M ∘ H₂)⁻¹`. The original three-cell is
  attached exactly along T1's moved face.
- **The closed union `G`, in the actual `W`, onto `H2 ∪ H3`**, of the WHOLE original 2-cell and the WHOLE original
  3-cell AS PLACED BY `Φψ`. The values are `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv` and `φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv`. The
  fibre relation is T1's whole-cell incidence on the moved face.

**Two different "actual" 3-cells.**
- (A) uses the RAW chart cell `allCellMap`, inside the literal cut union.
- (C) uses the `Φ`-realized cell `C₃.homeo (cellCopy ·)` of the whole sublevel.

Both carry the SAME model value. There are likewise two different actual 2-cells:
- Dtwo's literal cell `H₂ (cellCopy ·)`, used by T1's `Q` and gluing;
- the `Φ`-placed copy `Φ (lower (cellCopy ·)) = C₃.homeo (lowerCopy (L (cellCopy ·)))`.

`G`'s 2-cell piece differs from the `Φ`-placed copy only at points whose `H₂ (cellCopy ·)` lies in `M`'s compact
carrier. Neither is claimed to equal Dtwo's literal cell.

## Proof structure

- `ThreeHandleSource.originalThreeHandleData_of_laws` (generic) mirrors the whole index-two producer `d461ec76e`. It
  needs the cone law `‖(Ehκ p).1‖ = ‖p.1‖` (`coneMap_norm`) and `Ec₃ '' AR = AR` (`wholeHandleCapLaws`).
- `MovedUnion.closed_union_of_adjunction` (generic): `exists_union_homeomorph` on the seam of agreeing actual
  points, with the adjunction fibre lemma `adjunctionCell_eq_lower_iff`.
- `MovedWholeThreeHandleProof`, generated by `spec/gen_proof.py`: ONE replay of the accepted T1 proof text
  (`15af2953e`, from git), with asserted edits. They name four retained composition fields and add the new branch
  `spec/three_handle_branch.lean.txt`. The types of the four new top-level `have`s (`hsq3`, `hbase`, `hmoved`,
  `hface`) are cut VERBATIM from the frozen target. The auxiliary `have`s are written by hand in the branch file. No T1
  mathematics is redone: `moved_overlap` and `moved_kappa_package` are called as proved lemmas.

## Interpretation boundaries (TASK)

- **Original data are preserved:** the original `F`, `p₃`, `C₃.scales.cut`, the full `cellSpace`, `incomingFace` and
  `Θ₃`. No model cell is substituted, and the result is about the whole cell, not only its interior or core.
- **`Hc`, `ψ` and `M` are kept apart.** `ψ` is never claimed isotopic to the identity. Only the GIVEN `Ψ` is
  extended.
- **The changed lower identification is explicit** (`Φψ` and its laws). `C₃`/`L`/`H₂` are never silently replaced.
- **(A) is reported separately from (C).** Nothing is called cancellation or product.
- **Core/side faces, the closed normal disk, the framing sign and the original source range are literal** (`core_norm`,
  `normal_norm`, `signedClosedParameter negative`, the whole `cellSpace`).

## Pre-freeze review

A read-only review with three lenses (mathematical truth, the contract, Lean meaning) found no blocker and no major
issue. Three minor fixes were adopted before freezing; see `FREEZE.md`:
- the precise wording for `G`;
- `M`'s locality;
- a contentful `Φ` base-square law.

## Not part of this result

- the existence of `Ψ`, i.e. the Whitney/DET output;
- the lower regular-neighbourhood block of the region `Z`, which must agree with `Dtwo` on `H2 ∩ slab Base` and with
  this 3-cell on `H3 ∩ slab Base`;
- the `cp3` transfer, support/remote protection, cancellation, the product and the original theorem.
