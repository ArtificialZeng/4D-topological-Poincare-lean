# Original reference pair: actual base square and next relative leaf

This packet **proves one concrete original-W adjunction producer** and freezes the next original-data geometric target. It does not prove the fixed-reference relative adjunction or 2/3 cancellation.

The direct starting point is Claude-Q's reference-cap transfer, proof `96d2cc560de1caa49975b85a525e8f620625b098`, report `6d5a9fc5d`. Its exact raw output already contains the original `C₂/C₃/H₂/L/Θ₂/Θ₃`, an actual ambient `Hc` preserving `g`, the source maps `Kb/Eb/Fh/Eh/Kcap₂/Kcap₃/Ecap₂/Ecap₃`, and the whole marked face incidence. N5 is the original explicit implication. The cap/source maps do not themselves act on W.

## Proved concrete consumer

`Poincare4D.ActualReferenceRelativeAdjunction.sameActualBaseAdjunction` at `source/ActualReferenceBaseAdjunction.lean:52` restricts the already-produced actual ambient map to the original sublevel and constructs

```
B = H₂⁻¹ ∘ (Hc 1)|{g ≤ s} ∘ H₂
```

on the **same** original `C₂.scales.cut.adjunction`. Both forward and inverse pointwise formulas are proved. Every point fixed by `Hc 1` is correspondingly fixed by B. No extra actual ambient extension is requested.

The existing actual adjunction universal property then gives a homeomorphism

```
Φ : AdjunctionSpace C₃.inclusion (B ∘ L⁻¹ ∘ C₃.attaching)
      ≃ₜ {x in the ORIGINAL W | g x ≤ C₃.upperCut}
```

with the literal formulas, for **every** original cell and **every** original base point:

```
Φ(cell b)  = C₃.homeo(C₃.cellCopy b)
Φ(lower z)= C₃.homeo(C₃.lowerCopy(L(B⁻¹ z))).
```

This is an actual change of attaching-base coordinates, retaining the original inclusion, all cell indices, all cells, original upper sublevel and original `C₃.homeo`. It is not an equivalence to the fixed reference model. In particular the displayed cell formula does not assert that `Ecap₃` has been installed on the entire original cell.

`originalBaseAdjunctionTarget_holds` at `source/OriginalReferenceBaseProducer.lean:33` is the noncircular raw producer. It takes only the original `A₀/F`, regular endpoints, adjacent critical values, the index-2/index-3 points, the gap bound and positive requested widths. It calls the already-proved reference-cap raw producer once, retains its same witnesses, keeps N5 explicit, and **internally** uses the same `Hc 1` to construct B and Φ. A successful ambient isotopy, relative adjunction, base map, reference pair or product is not a raw input. The complete measured-sign cap laws and original-W Θ₂/Θ₃ incidence are retained. The literal expanded raw consumer is at line 59.

The helper's supplied homeomorphism is only the pre-existing supplier output consumed inside this raw proof; it is not the proposed input to a new cancellation theorem. This distinction prevents a circular success specification.

## Exact next target for Claude-Q

`originalReferenceFaceUnionTarget` is frozen in `source/OriginalReferenceAdjunctionTarget.lean:138`. **It is compiled but OPEN, not proved.** Its raw input telescope is the same original-data telescope as the proved base producer, and N5 remains explicit at the same meeting. It asks for:

1. Actual continuous maps of the complete outgoing face `ClosedCell 2 × CellBoundary 3` and complete incoming face `CellBoundary 3 × ClosedCell 2` into the original W.
2. Their exact original coordinate formulas using the same Θ₂ at `(κ₂ N, Kb⁻¹ y)` and the same `Hc 1`, `H₂`, `L`, Θ₃ and `Fh(m,κ₃w)`. No smaller disk or only-core formula is accepted.
3. A homeomorphism from their **actual union** onto the fixed `referenceMarkedFaces` defined at line 36, with pointwise formulas on both entire faces using `Ecap₂`, `Ecap₃`, and the measured reflection `signedClosedParameter negative`.

The fixed codomain is defined from `ReferencePair.φ2/φ3` alone, before any actual-W witness. It is not defined to be the image of the map being sought. The two continuous actual maps, their topological gluing and the homeomorphism are outputs. The target cannot be discharged by giving an arbitrary successful relative extension as input.

This is the smallest currently useful intermediate marked gluing target: it upgrades the proved cross-face equality iff to a homeomorphism of the actual closed marked union. It is not the whole 5D handle union or a neighborhood of it.

Suggested direct proof route:

- Retain the original raw witnesses, including the whole-fibre law of `Fh`/`Eh` from `handleReparamLaws` even though the compact gate consumer did not expose that law.
- Construct the actual maps and prove continuity/injectivity from the same original cut-cell maps, Θ homeomorphisms, positive closed-radius scaling, and the already-proved ambient `Hc`. These source-domain checks are not supplied by a cross-incidence iff alone.
- Use seam parameter `(N,w) : ClosedCell 2 × ClosedCell 2`, with the two source seam maps `(N, ξ.symm(ell·signedParameter negative w))` and `((R.symm(e₂N)).val,w)`.
- The supplied original incidence and `signed_whole_reference_incidence` identify exactly the same cross fibres. Same-side fibres follow from injectivity of the actual and model face maps.
- The sum of the two compact faces maps continuously and surjectively to their union in Hausdorff W, hence is a quotient map. The existing `DifferentialGeometry.Topology.adjunctionHomeomorphOfFibers` then gives the actual and reference realizations of this same finite adjunction. Compose the two homeomorphisms and keep the literal cell/lower formulas.

Thus the needed universal property already exists; Claude-Q should prove the actual continuity/injectivity/quotient hypotheses and use it, rather than reprove abstract quotient topology or assume the desired union homeomorphism. See `TASK.md` for the bounded handoff.

## What the actual relative extension still requires

The later full transfer needs a **local collared reference footprint** in the original two-stage trace, not a homeomorphism from the arbitrary whole original lower sublevel to the model's Euclidean slab. The original lower sublevel may contain unrelated topology and other cells.

Three actual relative squares remain to be produced for that footprint:

- **Lower square:** the reference lower face must match the selected literal original lower inclusion pointwise. Physical `bottom/top` preservation by `Hc` is not the same claim as fixing this Morse lower face.
- **Vertical square:** the reference vertical collar/side must match the selected original collar along its whole side and corners, with the same boundary parameterization. Setwise preservation of a source handle's attaching region does not give this square.
- **Base/attachment square:** one actual map on the original base footprint must agree with the two complete handle maps on their whole attaching subsets. For the second stage this must use the real map `B ∘ L⁻¹ ∘ C₃.attaching`, including the part outside the outgoing Θ₂ face; for the first stage it must also respect the original C₂ lower attachment. Agreement of the two free/incoming faces alone does not control those remaining attaching points.

Only after constructing these actual maps and squares can `adjunctionHomeomorph` transfer the complete relative pair and the existing model `ReferencePair.cp3Target_holds` transfer its product. Its hypotheses are the precise commuting squares; a quotient universal property does not construct them.

Remote-cell protection is a separate leaf. This packet retains every cell index and pointwise cell formula, but does not prove that the support avoids other critical cells or that B fixes them. N5/Whitney/DET is also a separate upstream leaf. No M3/N6, cancellation, SAME-W product, infinite Casson or full 4D theorem is claimed.

## Evidence and write boundary

The bounded official Lean 4.35.0 builder is copied byte-for-byte from the cap supplier, with its exact existing import path preceded only by this packet's objects. No dependency source or object is rebuilt. The target is frozen before the raw producer compilation. `VERIFICATION.json` records final source/object/receipt/log hashes, accepted warnings, all-owned std3/safety results, and the deliberately unproved next target. The final gate is `AuditReferenceBaseAdjunction-001`, exit 0: ALL33 = 11 base declarations + 19 target declarations + 2 producer declarations + 1 persistent current-module declaration. Every private/generated declaration is checked; the expanded raw type equals the frozen target; the next target is explicitly not represented as proved. All four accepted builds have zero warnings.

The first base proof attempt failed on unfolding set membership before rewriting; its exact source and log are retained. The second base proof passed. Target attempt 001 had only unused-input-name lints; the final target names these proof inputs with underscore prefixes and compiles without those warnings. No input proposition was removed. Every attempt is preserved by the builder.

All authored writes are inside `CD/research/git_codex/actual_reference_relative_adjunction_next_spec/`. Root subsequently authorized an exclusive, initially empty index window for an exact-manifest local commit of this packet. No new model/agent/session, public push, foreign edit, full-bank compile or full-bank hash was used. Compiled target status does not imply its proof.
