# Independent bounded review of the signed coface framing report

Reviewed Claude reports **6ae1904d / bde775b2**, the frozen CP2 contract, CP0/CP1 **e33e1bf1**, and the explicitly cited tube/spanning-map formulas. No Claude source, contract, account or session was changed. This review does not claim a kernel-checked negation of CP2 and does not concern the truth of the original four-dimensional topological Poincaré theorem.

## Verdict

The **absolute framing mismatch is a credible, mathematically coherent obstruction**, provided the remaining linking/chain steps below are established. The actual zero-linking argument does **not** need the core to be an unknot. The stage-2 addendum currently goes beyond the verified premises: the actual core being slice is insufficient to identify it with the unknot or identify its descendant pattern with D(U,0).

Retain the frozen original CP2 contract and its history. Do not mark `¬ SignedFramedWhiteheadCheckpoint` kernel-proved on the strength of numerical integration, a set-image boundary statement, or this review.

## 1. Actual coface: exactly what the product disks supply

For z₀=1 in the original transverse disk, the coface core and constant longitude are boundaries of the actual child product disks
`{base=0} × D²_normal` and `{base=(outerRadius 0/2)z₀} × D²_normal` under the **same original cap**. They are disjoint because cap is injective and the base coordinates differ.

`FramingLocalChecks.lean` proves directly from the accepted actual cap:

* `isClosedEmbedding_actualFiber`;
* `actualFibers_disjoint` for distinct base points;
* `actualFiber_boundary`, retaining the literal original circle parameter.

To turn this into lk=0 one still needs the following topological statements, not merely a disk map:

1. Each disk is **proper** in the parent B⁴: its circle is in S³ and its disk interior is in int B⁴. CP1 supplies the first part. The second follows from invariance of domain on the child interior; it must be stated/proved with the base point strictly inside the child base disk and |normal|<normalRadius.
2. Local flatness of these properly embedded disks, including their boundary collars. The proved open image of the unglued child supplies a local product chart, but the appropriate collar assertion must actually be connected.
3. The standard linking/intersection theorem for the boundaries of two proper locally flat disks in an oriented B⁴. Since the disks are disjoint, their intersection number and hence the boundary linking is zero. This works even for knotted slice disks.

The report's H₁ formulation can also work if the boundary-complement inclusion and meridian generator are explicitly tracked. A bare assertion that both groups are isomorphic to ℤ does not by itself identify the inclusion. No π₁ or unknot conclusion follows from that H₁ information.

## 2. Target: the two local signs check out, with an orientation correction

The source formulas are `TubeCharts.PolarData.toFun'`, WhiteheadTube `pHA_apply`, `pHB_apply`, `WI_of_le/ge`, `AI_of_le/ge`, and WhiteheadSpanningDisk `spanMap`.

For the actual source push-off ζ=1 let d=1/4+wtr>1/4. The two candidate intersections are:

* hook A at target angle θ=θA+wtε*d=1/8+1/8192, w=0; it lies on the first imaginary sheet, WI=i/4;
* hook B at θ=θB−wtε*d=−1/8−1/8192, w=0; its allowed unwrapped sheet is s=θ+2π, with WI=1/4.

In coordinates (θ,Re w,Im w), oriented by that order and with the spanning sheet oriented by (s,t), the normals and push-off tangents stated in the report yield

```
A: (0,−1/4,0) · (0,−κH*d,0) = κH*d/4 > 0
B: (0,0,1/4) · (0,0,κH*d)   = κH*d/4 > 0.
```

These scalar equalities and signs are kernel-proved in `stated_tip_products` / `stated_tip_signs`. They do **not** automatically prove that those are the actual derivatives, that there are no other intersections, or that a boundary cycle has degree +1.

**Signed correction:** the boundary orientation of the (s,t)-oriented domain along its top edge t=1 is **−∂s**. The original core on arc I has ΘI'=4>0. Thus the oriented spanning boundary follows the core with degree **−1**, if the natural once-around edge parametrization is used. With the report's sheet orientation, +2 local intersections correspond to framing **−2** in the positively oriented (θ,Re w,Im w) chart. The Gauss model embedding `((R+x)cosθ,(R+x)sinθ,y)` reverses that chart orientation (its Jacobian determinant is −(R+x)), so its numerical +2 can be consistent. Absolute framing 2 is unaffected. A chosen signed correction must include this boundary-degree and ambient-orientation accounting.

## 3. Global target obligations: paper checks versus existing Lean

The piecewise exclusion argument is plausible and can be made finite:

* On arc I, a positive offset in direction exp(i AI) cannot be a negative multiple of WI; hence it cannot move into its own radial sheet. Arc III has the corresponding reversed statement.
* In the overlap window the extra sheet is on the other real/imaginary axis; the push-off has the relevant coordinate of magnitude 1/4+wtr.
* An enlarged hook misses its own cap region: setting k=4d>1, the cap inequality would imply k² cos²φ≤1−k² sin²φ, hence k²≤1, a contradiction.
* The other sheet is met only at sinφ=0; in a hook's half-turn this is its tip. Near the tips WI is constant, so the displayed local sheet derivatives are justified on paper.

These are **source-level mathematical checks**, not newly formalized global intersection or linking theorems. The existing Lean source proves `spanMap_image_spanEdge` (set equality), `injOn_spanEdge`, the exact collision law and the tube formulas. The image equality alone does not give an oriented singular chain with boundary the core generator. To conclude |fr|=2 formally, produce the degree ±1 oriented boundary chain, exhaustive intersection classification, local orientation/derivative certificates, and the linking/intersection interpretation. Any already-proved capsule compactness/disk homeomorphism from other modules may be reused; it does not replace the oriented boundary-chain step.

The supplied Gauss runs use radii 1/16, 1/32, 1/64, while the literal chart uses wtr=1/256. Their values are useful diagnostics, not proof, including not proof of isotopy through all intermediate radii.

## 4. Constant gauges versus source Dehn twist

The frozen `parameterGauge` only reverses the original circle and/or conjugates the same constant transverse disk coordinate. For the ζ=1 longitude, transverse conjugation does nothing; circle reversal reorients both core and longitude. Absolute linking is unchanged. The signed ambient conjugation likewise preserves its absolute value.

The proposed correction `(u,z)↦(u,(u.toCircle)^2*z)` is a longitude-dependent **integer source Dehn twist**, not one of these constant gauges. This review kernel-proves a genuine homeomorphism `sourceDehnTwist2`, fixes the core pointwise, and proves `twist_not_constantGauge` for all four choices, using u=π/2,z=1. `range_after_sourceDehnTwist2` proves that precomposition preserves a whole one-stage image set. It makes **no** assertion about equality of nested iterative stages.

The correction exponent +2 is consistent with the above orientation accounting, but its zero-framing interpretation still requires the actual linking computation. Matching clasp chirality and the original plumbing sign remains a separate geometric obligation. Defining a target correction is a documented correction of an auxiliary model, not permission to change the original source cap, silently add a fibre twist to its gauge, or weaken the final theorem.

## 5. Stage-2 / nested-pair addendum: unsupported premise, not a contradiction to Freedman

**Reject the inference slice ⇒ unknot.** A concrete classical counterexample to that implication is the nontrivial slice knot 6₁ (Stevedore), documented in [Slice Knots: Knot Theory in the 4th Dimension, Example 1.7](https://www.maths.ed.ac.uk/~v1ranick/papers/sliceknots2.pdf), PDF p.3. Any nontrivial locally flat slice knot has a proper disk in B⁴; a product tubular neighborhood of that disk has exactly the type D²_transverse×D²_disk and boundary coface used in the proposed inference. Thus proper product disks and disjoint parallel copies do not establish an unknot. Extra actual cancellation/plumbing geometry may still prove the particular actual core unknotted; this review neither proves nor refutes that stronger fact.

The addendum also needs an independently established actual zero-framed Whitehead pattern identification and the prototype's standard pattern/first-core knot identification before calling stage 2 D(U,0) versus D(U,±2). Those cannot be borrowed from the CP2 identification currently under dispute. The labels 5₂/6₁ further depend on twist and clasp sign conventions. Conditional on the asserted knot identifications, differing knot types would obstruct an ambient nested-pair homeomorphism; those identifications are not supplied by the product-disk argument.

A framing obstruction for a **fully parametrized** torus is not automatically an invariant of an **unparametrized nested pair**. The second requires tracking the peripheral slopes and actual descendant embeddings, or proving the corresponding core knot types. Stage-2 quarantine may be prudent pending that work, but `nested pair not equivalent` is not an accepted consequence of the evidence inspected here.

## Minimal decisive next result

Keep CP0/CP1. First formalize the two concrete linking values (actual 0 and target absolute 2) with orientation and proper-disk hypotheses exposed, then derive the nonexistence of the frozen framed CP2. Alternatively give a direct peripheral-homology certificate that detects the same longitude/core framing. Neither route needs proving the actual core is an unknot. Preserve the original contract and proposed corrected definition separately until this certificate and sign conventions are settled.
