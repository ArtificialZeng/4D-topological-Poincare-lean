# Actual finite-child collars and marked cylinder absorption

All four proof sources and `source-freeze.json` are frozen. No canonical or previously frozen source was edited. This batch supplies actual child-side geometry for finite branching; it does not change the parent tube coordinates.

## Exact geometric construction

For every finite kink count `n`, the actual outer radius is `R = 4*(n+1) ≥ 4`. The collar is the actual outside point

```text
((z,w),t) ↦ outsideInclusion (((1−t/R) • z),w),   0 ≤ t ≤ 1.
```

Its base norm is exactly `R−t`, so it lies in the actual retained outer band and avoids all hole ports. The entire normal disk coordinate remains unchanged. The product map is a closed embedding, derived from its proved continuous/injective formula and compactness. At time zero it is pointwise the actual original outer mark.

This is a genuine collar, not only a compact product embedding. Its initial strip `t<1` has image **exactly** the range of the canonical actual open outer-band map. The reverse inclusion constructs the explicit radial coordinates
`z=(R/‖base‖) • base`, `t=R−‖base‖`; the quotient outer-band map is already proved open from the actual off-trace quotient geometry. Therefore every outer-mark point is interior to the full collar image.

The existing proved `Collar.exists_attachment_homeomorph` is then applied to this actual collar, with `ε=δ=1` and `a=1/4`. It produces a real homeomorphism from the actual mapping cylinder of the outer map to the actual finite child. The complete cylinder-product formula is recorded; at its free end it is exactly the whole old outer mark, including all normal-disk parameters. There is no assumed absorption or homotopy-equivalence field.

For a whole finite index type `ι`, each child may independently have count `count i` and sign family `sign i`. `Homeomorph.sigmaProdDistrib` and the componentwise actual collars give the full product collar on `Trace count × I → Children sign`. Its initial strip is exactly the disjoint union of the actual child outer bands and is proved open using the sigma topology. The actual mapping cylinder of the **whole sigma child marking** therefore absorbs into the **whole disjoint union of children**. Empty index sets and zero-kink individual children require no extra nonemptiness premise.

Finally, exact marked transport of the child side gives a homeomorphism between attachment through this actual mapping cylinder's free end and the ordinary actual finite-child adjunction. The parent is fixed pointwise; the cylinder child side is transported by the actual absorption homeomorphism, and every complete free-end mark has its exact original value.

## Sources and APIs

1. **`FiniteChildOuterCollar.lean`** — 17 public declarations, namespace `Poincare4D.FiniteChildOuterCollar`:
   - `collarBase`, `norm_collarBase`, `collarBase_mem_outsideBase`.
   - `isClosedEmbedding_collar`, `collar_zero`.
   - `outerOpen_subset_range_collarOutside`, `image_initial_strip`, `isOpen_image_initial_strip`.
   - `outerMark_subset_interior_range_collar`, `collarHomeomorph`.
2. **`FiniteChildCollarAbsorption.lean`** — 6 public declarations, namespace `Poincare4D.FiniteChildCollarAbsorption`:
   - `outerMap sign : C(OuterTorus n,FiniteKinkPlumbing.Space sign)`.
   - `absorption sign : MappingCylinder (outerMap sign) ≃ₜ FiniteKinkPlumbing.Space sign`.
   - `absorption_product` at every product point, with inward time `(1/4)*(1−t)`.
   - `absorption_free_end`: exact original `FiniteKinkPlumbing.outerMark sign`.
3. **`FiniteChildrenCollarAbsorption.lean`** — 17 public declarations, namespace `Poincare4D.FiniteChildrenCollarAbsorption`:
   - `productCollar sign` and its closed embedding for `[Finite ι]`.
   - `image_initial_strip`, `isOpen_image_initial_strip` on the entire disjoint family.
   - `outerMap sign` is exactly the actual `FiniteKinkMarkedAttachment.childMark sign` as a continuous map.
   - `absorption sign : MappingCylinder (outerMap sign) ≃ₜ FiniteKinkMarkedAttachment.Children sign`.
   - `absorption_product`, `absorption_free_end` preserve all marked parameters.
4. **`FiniteChildrenCylinderComparison.lean`** — 7 public declarations, namespace `Poincare4D.FiniteChildrenCylinderComparison`:
   - `freeEnd sign`, `CylinderSpace sign f` with its literal quotient topology instance.
   - `comparison sign f : CylinderSpace sign f ≃ₜ FiniteKinkMarkedAttachment.Space sign f`.
   - `comparison_children`, `comparison_parent`, `comparison_free_end` are exact whole-domain formulas.

The last comparison is valid for arbitrary continuous parent attachment maps `f`; it does not assume either attachment leg is a homotopy equivalence. Its source and target are genuine ordinary adjunctions. Raising `synthInstance.maxSize` to 2048 in the last source only permits elaboration of the nested actual mapping-cylinder quotient topology, as in the earlier single-child comparison; it is not a new logical or geometric assumption.

## Reproduction and validation status

From the workspace root:

```sh
python3 research/finite_child_collar_absorption/verify.py
```

The script uses official Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` from `stable435/formal`, compiles each entire source in dependency order into fresh `evidence/objects`, places those newly compiled objects ahead of the actual Lake environment, and queries all **47 = 17+6+17+7** public declarations (including instances and leading-whitespace declaration lines). It checks forbidden proof tokens, exact frozen hashes, the complete actual import-header source closure, and recorded configurations before/after. Exact commands, environment, declaration list, all axiom queries, and logs are under `evidence/`; the terminal record is `evidence/verification.json`.

The final author gate is **PASS**: all four whole-source fresh-object checks have empty diagnostics; all 47 public axiom queries use only `{propext, Classical.choice, Quot.sound}`; the complete 5014-source import-header closure and recorded configurations are unchanged; forbidden proof tokens and unresolved imports are zero. This is an author gate; independent review is separately performed by the root agent. Canonical promotion should change imports only, preserve all mathematical proof-body bytes, and receive its own integration gate.

## Explicit scope limits

The disjoint union of several children is generally disconnected. This batch **does not** claim it is homotopy equivalent to the connected attached parent/`Next` space. It proves a homeomorphism from its own actual mapping cylinder, plus a homeomorphism between two equivalent ways of forming the same attachment. In particular, it does not apply the single-child double-cylinder equivalence to a disconnected sigma leg as if that leg were a homotopy equivalence to the parent.

No new whole finite-branch attachment homotopy type, preferred zero framing, attached-space manifold atlas, infinite Casson tree, relative Casson standardness, or final four-dimensional recognition is claimed. The explicit normal-coordinate preservation is a statement about the given concrete product mark, not a proof that this mark has the preferred framing required by later geometry.
