# Closed marked faces: scoped review and first missing neighborhood

**PASS for Claude-Q's closed marked face union; the new open-neighborhood target is compiled but UNPROVED.** The reviewed proof is `3728f4860b140a0d0bba51c1e795014cbcbbb7e2`, report `6c05232c9`. No new mathematical completion percentage is assigned.

## Exact review scope

`ActualReferenceFaceUnionProof.originalReferenceFaceUnionTarget_holds` really proves the frozen original-data target. Its actual two faces keep the same `C₂/C₃/H₂/L/Θ₂/Θ₃/Hc/Fh`, measured reflection and cap maps. The outgoing domain is **all** `ClosedCell 2 × CellBoundary 3`; the incoming domain is **all** `CellBoundary 3 × ClosedCell 2`, with closed normal rims. `incomingFace` is the complete `onFace` of the selected original index-three cell, so the incoming result includes points outside the outgoing `Θ₂` face. It does not cover other critical-cell indices by this selected-cell mark.

The proof derives actual lower membership, uses injectivity of the old cell realization, and retains `(Fh q).2=q.2` from the same richer supplier branch. It does not infer same-side injection from cross incidence. The two compact face maps are quotient maps onto their actual union; their true same-side and cross fibres agree with those of the independently fixed reference faces. The two applications of `adjunctionHomeomorphOfFibers`, followed by `setCongr`, give a homeomorphism with both **whole-face pointwise** laws. The codomain is not defined to be an image of the desired map. N5 remains the explicit singleton implication at the original meeting.

| Interface | Verdict | Exact limit |
|---|---|---|
| Actual closed-face continuity, injections and full cross fibres | PASS | Original coordinates, full closed normal parameters |
| Marked homeomorphism of their compact union | PASS | A four-dimensional closed union; not whole five-dimensional handles |
| Entire selected `p₃` attaching face | PASS | Includes the `Θ₂`-exterior part; not other critical cells |
| Open neighborhood extension of that marked union | MISSING | The new target below; not supplied by the quotient universal property |
| Deep lower fixation in the same final witness API | MISSING API | Earlier producer has the needed facts, final existential drops them |
| Vertical / complete relative attaching-pair / remote-cell protection | MISSING | Not consequences of closed-face set equality |
| Original N5 singleton producer | UPSTREAM PREMISE | Whitney/DET work is not discharged here |

Evidence was checked narrowly: current `FaceUnion.lean` and `GateFaceUnion.lean` equal the immutable proof blobs and the successful source snapshots; their objects and logs match the receipt hashes. Both accepted builds have zero warnings. `GateFaceUnion-001` actually reports **ALL456**, including private/generated declarations, standard three axioms only, no owned axiom/unsafe/partial/implementedBy. This includes many previously proved suppliers: **39** declarations belong to the new `FaceUnion` module, not 456 new results. Four official builds passed; the author's separate development history retains 11 probes, five failed, including one watchdog termination. No supplier was rebuilt here.

Independence disclosure: this reviewer helped formulate the earlier reference-cap/relative-adjunction specifications and authored the imported `ActualReferenceBaseAdjunction` helper. The new `FaceUnion` implementation is another author's work. This is a scoped implementation/assembly review, not an independent re-certification of those earlier foundations.

## Rejecting a duplicate successor

Transporting the existing `Q` along `H₂` and naming the result a base footprint would be an immediate reformulation. It would not remove a missing relative-square hypothesis, so no such task is proposed.

There is also a dimension issue to avoid. `StandardPair.Pt = (E2 × E2) × ℝ` is **five-dimensional**, while the actual marked union lies in the original four-dimensional common level. It is incorrect to request an open `Pt` neighborhood homeomorphic to an open part of that level. The actual intermediate model boundary after attaching only the 2-handle is the relevant four-dimensional object.

The new minimal model set is therefore literal and independently defined:

```
referenceIntermediateFrontier =
  frontier (slab StandardPair.Base ∪ StandardPair.H2) ∩ {p | 0 ≤ p.2}.
```

This removes the bottom face of the slab and retains the true intermediate top boundary. Its local charts and the membership of the reference faces are **proof obligations**, not new axioms or assumed success. The reference cone/gauge contains norms: only **homeomorphisms** are requested, not unjustified smoothness of the reference charts.

## Frozen genuine next target

`source/OriginalCollaredFootprintTarget.lean:66` defines
`ActualReferenceRelativeAdjunction.originalReferenceCollaredFootprintTarget`.
Its complete original input telescope, N5 implication and old marked output clauses are retained from `originalReferenceFaceUnionTarget`. Inside the **same** existential `a₂/a₃/Q`, it additionally requires

```
Nonempty (ActualRelativeFaceFootprint.LevelFaceNeighborhood g s a₂ a₃ Q).
```

The record at line 42 contains OUTPUT data:

- proof that every point of the actual closed union is on the same level `g=s`;
- proof that every reference marked point lies in the literal intermediate frontier;
- an open set `Ω` in the original level containing the entire actual closed union;
- an open set `Ωstd` in that intermediate model frontier containing the entire reference closed union;
- a genuine homeomorphism `Ω ≃ₜ Ωstd` agreeing with **this same `Q` at every union point**.

Neither neighborhood, local-flatness certificate, collar, successful extension, base equivalence nor product is an input. Taking the closed union itself as `Ω` does not satisfy the target unless it is genuinely open in the original level; the exposed face rims are exactly why a neighborhood extension is new geometry.

Official Lean 4.35.0 `OriginalCollaredFootprintTarget-001` passed, exit 0, zero warnings, standard-three dependency set, peak RSS 4,154,703,872 bytes. There is **no proof** of the new target in this packet. `TARGET_FREEZE.json` binds the exact bytes and successful receipt. See `TASK.md` for the three geometric checkpoints; no extra model has been launched.

## Precise relative consumer and remaining work

The existing actual second-stage attaching map is literally
`a ↦ B (L.symm (C₃.scales.cut.attaching a))`, as in `ActualReferenceBaseAdjunction.lean:69–84`. `sameActualBaseAdjunction` already realizes this changed attachment in the original upper sublevel. It does not identify that whole base with a fixed model. The new open footprint is the missing local domain on which a model comparison can extend the already marked selected attaching face, including its part outside `Θ₂`.

It is a **prerequisite** for, not itself, the complete relative adjunction: one must next thicken it through the actual regular flow collar and a model topological collar, match the first attaching/lower footprint, and establish the vertical/support squares before applying `adjunctionHomeomorph`. Unselected critical components must be protected separately. No arbitrary whole original base-to-Euclidean-slab equivalence is requested.

Deep lower fixation has a short source route, but is not yet exposed for the final same witnesses. `CompositionTarget.lean:103` proves `H₂(lowerCopy x)=x` only for `g x≤c₂−b₂`; lines 108–109 put the later collar above `c₂`. The final annular `collarExtensionLaws` fixes everything outside its actual support. Keeping these fields through **that same construction** would fix `B` on the deep original lower copy via `sameActualBaseAdjunction`'s fixed-point law. Calling the earlier composition theorem separately could choose different witnesses and is invalid. Nor may this deep-cut assertion be strengthened to the entire `C₂.lowerSet`.

No full relative pair, M3/N6, product, cancellation, Whitney/DET, Casson standardness or full Poincaré completion is claimed.
