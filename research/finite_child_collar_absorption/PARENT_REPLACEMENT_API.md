# Parent replacement in the actual finite-child homotopy pushout

Read-only API audit by `cell_stretching`. No new Lean endpoint is claimed in this note. The four collar/absorption sources remain frozen and their author gate is PASS (4 entire sources / 47 public queries / 5014 actual header-source hashes / standard three axioms).

## Exact problem and the existing theorem that does not apply

Write

```lean
S i f := Poincare4D.DoubleCylinderHomotopyEquiv.Span i f
       = AdjunctionSpace (MappingCylinderHomotopy.freeEnd i) f
```

where `i : C(A,B)` is the actual sigma child marking, `B` is the disjoint union of children, and `f : C(A,P)` is the actual parent attaching map. The new `FiniteChildrenCylinderComparison.comparison` proves that the actual ordinary `Next` is homeomorphic to this actual `S i f`, with every parent point fixed and all child/free-end formulas explicit.

`DoubleCylinderHomotopyEquiv.childEquiv` has inputs

```lean
(i : C(A,B)) (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun)
```

and concludes `B ≃ₕ S i e.toFun`. The required equivalence is **from the common trace A to the parent X**, not from one parent model P to another parent model Q. Here A is a sigma of solid tori and is disconnected for multiple children; the actual parent is connected. Neither this theorem nor `FiniteActualTower.CollaredPushout.childEquiv` can be applied by substituting the parent equivalence. That would be a real H0 mismatch, not merely an elaboration issue.

## Correct arbitrary-parent target, currently missing as a Lean API

For actual maps and an independently proved parent equivalence, the correct reusable theorem would be

```lean
(i : C(A,B)) (f : C(A,P)) (e : P ≃ₕ Q) :
  S i f ≃ₕ S i (e.toFun.comp f)
```

with the forward map literally identity on `MappingCylinder i` and `e.toFun` on P. In particular it should preserve the original B-child points exactly. No hypothesis that `f` is a homotopy equivalence belongs in this statement. None of the searched `DoubleCylinder*`, `CollaredPushout*`, `MappingCylinder*`, or reference attachment modules currently supplies this theorem.

The forward map descends immediately from the exact seam `e(f a) = (e.comp f) a`. An inverse cannot be the identity on the entire child cylinder together with `e.invFun` on Q: its free-end equality would require `e.invFun(e(f a)) = f a` strictly. A padded cylinder using the actual inverse homotopy repairs the map, but naïvely gluing the two inverse homotopies still requires triangle coherence between `e ∘ H_left` and `H_right ∘ e`. Ordinary homotopy equivalence data does not make those homotopies equal. The existing rectangular strictification must be used/proved in the correct relative setting; ordinary HEP alone is not an automatic relative-inverse theorem.

## Shortest route for the actual finite parent: use its two actual SDRs

The current actual parent equivalence is stronger than a bare `P ≃ₕ Q`:

- `FiniteKinkRetraction.strongDeformationRetractActualCore sign` is an actual `StrongDeformationRetract (range (FiniteKinkCore.coreDisk sign))`.
- `FiniteKinkCoreGraph.strongDeformationRetractGraph sign` is an actual SDR of that actual core onto its real graph image.
- `FiniteKinkCoreGraph.intervalQuotientHomeomorph sign` identifies the last graph image with the actual finite pinched interval. Its inverse/quotient formulas are already proved.

Thus the immediate application need not solve arbitrary-parent triangle coherence first. Two new, precise proof lemmas suffice:

1. **Homotopic parent attaching maps.** Given an actual homotopy `H : f₀.Homotopy f₁`, construct `S i f₀ ≃ₕ S i f₁`, relative to the actual original B-child points and the unchanged parent P. This is not present as an API. A concrete proof uses `mappingCylinderDesc` and a two-piece product path: traverse the target child cylinder in the first half, then traverse `H.symm` in the parent in the second half. The inverse uses `H`. Composites add only an `H.trans H.symm` or `H.symm.trans H` retracing excursion. These have explicit endpoint-fixed cancellation (available path-homotopy primitives, or a joint fold/max formula), so this construction avoids the arbitrary-equivalence triangle mismatch. Joint continuity in the A parameter must be proved, rather than asserted pointwise.
2. **A seam-fixed parent SDR descends.** Let `D : StrongDeformationRetract G`, `j : C(G,P)` be the actual inclusion, and `g : C(A,G)`. Then `S i (j.comp g) ≃ₕ S i g`. The forward is identity on the child cylinder and `D.retraction` on P; the inverse is identity on that cylinder and j on G. One composite is strictly the identity using `D.retraction_eq`. For the other, use `D.homotopy` on the parent and keep the complete child cylinder fixed. Its seam is fixed for all times by `D.homotopy_fixed_on`; quotient-product descent is then direct. This is a small missing lemma, with genuine already-proved SDR data as input, not an assumed parent-replacement conclusion.

For the actual f, the homotopy `D.homotopy` postcomposed with f first changes f to `j ∘ D.retraction ∘ f`. Lemma 1 handles that attaching-map change, and lemma 2 then removes the parent collar complement. Apply this twice, then transport the final parent by the actual graph/pinched homeomorphism. The children are unchanged throughout. This is the narrowest next actual development and avoids adding any CW, freeness, generation, or desired-gluing field.

## If the full arbitrary-parent theorem is desired

There is also a concrete route that reuses nearly all existing rectangular work, but it has a specific unproved generalization:

- `MappingCylinderHomotopy.originalEquiv e.toFun` works for every continuous map, as do `contractionHomotopy` and its strict original-target fixedness.
- `MappingCylinderHomotopy.freeEndEquiv e`, `freeRetraction e`, and the ordinary return homotopy already work for arbitrary parent equivalences, without an embedding hypothesis.
- `MappingCylinderFreeEndHEP.prismRetract` and all its bottom/free-end fixedness formulas are defined for arbitrary attaching maps.
- **The current HEP theorem requires `hf : IsClosedEmbedding f`.** Inspection shows that hf is used to obtain `isClosedEmbedding_freeEnd f hf` for identifying the free-end subspace; the actual prism itself does not use hf.
- `MappingCylinderFreeEndStrong.exists_product_extension` and `relativeHomotopy e hf` inherit exactly that restriction. They cannot currently be instantiated with the noninjective actual collapse equivalence P→pinched interval.

The mathematically valid primitive to add is the general closed embedding of the mapping cylinder's free end for **any** continuous f. The free end has height one, away from the only identifications at height zero. A proof can explicitly identify the positive-height open subset with `A × (0,1]` using the quotient restricted to the actual open height-positive preimage. It must not reuse full-product injectivity, which genuinely fails for noninjective f at height zero. This needs no invented injectivity assumption and no claim that the whole cylinder is Hausdorff.

With that proved primitive, the current free-end HEP proof and rectangular correction can be generalized by removing hf; the same prism and boundary-pasting proof then yields a genuine SDR of `MappingCylinder e.toFun` onto its free end for every actual e. Its original-target SDR is already present. Together with the homotopic-attachment lemma and seam-fixed SDR descent above, factor parent replacement through `MappingCylinder e.toFun`:

```text
P (free end)  ⊂  MappingCylinder(e)  ⊃  Q (original target).
```

The two parent attaching maps in the middle, `freeEnd(e) ∘ f` and `mappingCylinderOriginal(e) ∘ e ∘ f`, are joined by the **already proved** `freeEndHomotopy e.toFun` precomposed with f. Each side SDR fixes its own marking, so no unproved triangle equality is inserted. This is a route to the arbitrary theorem, not an existing checked endpoint.

## Precisely reusable existing tools

- `DifferentialGeometry.Topology.mappingCylinderDesc`, `_original`, `_product`: real quotient descent with a strict zero-end seam.
- `continuous_adjunction_lift`, `isQuotientMap_adjunctionMk`, `.continuous_lift_prod_right`, and `Homeomorph.prodSumDistrib`: whole product/quotient continuity, already used in `DoubleCylinderHomotopyEquiv.continuous_returnFun`.
- `DoubleCylinderHomotopyEquiv.cell`, `lower`, `seam`, and `flipHomeomorph`: actual span coordinates and an exact leg-flip homeomorphism, with no equivalence assumption on either attaching leg.
- `MappingCylinderFreeEndHEP.exists_homotopy_extension i hi`: applicable to the actual child marking once its closed embedding is obtained (finite compact sigma source, actual T2 children, continuous/injective marking). It is ordinary HEP only.
- `MappingCylinderFreeEndStrong.exists_product_extension i hi`: the already proved interval-parametric HEP; it can support actual rectangular corrections. It does not assert that arbitrary extensions preserve both time endpoints.
- `StrongDeformationRetract.homotopy_fixed_on`, `retraction_eq`, and `toHomotopyEquiv`: actual fixed-subspace data for the narrow two-SDR route.

No uncertain generic endpoint has been written or frozen as Lean in this note. The next suggested proof task is the explicit **homotopic-attaching-map span equivalence**, followed by the small **seam-fixed parent SDR descent** and the two actual parent SDR consumers. The broad arbitrary-parent equivalence can be generalized afterward if still useful.
