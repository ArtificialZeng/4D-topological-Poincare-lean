# A seam-fixed parent SDR descends through the actual span

New author source: `ParentSDRAttachment.lean`, namespace
`Poincare4D.ParentSDRAttachment`. Canonical308 and all older proof sources are
read-only. This batch addresses item 2 of
`research/finite_child_collar_absorption/PARENT_REPLACEMENT_API.md` only; it does
not duplicate the separate homotopic-parent-attaching-map construction.

## Exact input and output

For arbitrary topological spaces `A`, `B`, `P`, an actual subset `G : Set P`,
`D : StrongDeformationRetract G`, and continuous maps `i : C(A,B)`, `g : C(A,G)`,
`spanEquiv D i g` constructs

```
Span i ((inclusion G).comp g) ≃ₕ Span i g
```

`inclusion G : C(G,P)` is the actual subtype inclusion. `Span` is the existing
literal adjunction of `MappingCylinder i` to the parent at its free end. The
maps have the following exact behavior:

* `forward`: identity on the entire child mapping cylinder, `D.retraction` on P;
* `backward`: identity on that entire cylinder, subtype inclusion on G;
* `forward_comp_backward`: strict identity on the smaller-parent span;
* `returnHomotopy`: actual homotopy from the identity on the larger-parent span
  to `backward.comp forward`, fixed at every point represented by the entire
  child mapping cylinder, and equal on the parent to the actual `D.homotopy`.

Thus the large-side homotopy used in `spanEquiv.left_inv` is the reverse of
`returnHomotopy`; the small-side inverse is strict. The final equivalence has
explicit `spanEquiv_cell`/`spanEquiv_symm_cell`, parent formulas, and formulas
preserving every original B-child point. No attaching leg is required injective
or closed embedded, and no Hausdorff, compactness, CW or HEP premise is added.

## Proof and dependence

The forward seam uses the SDR's actual `retraction_eq` on `g a`. The backward
seam is the existing literal adjunction coherence. Both maps are constructed
with `Quot.lift` and `continuous_adjunction_lift`. The strict inverse equation
is checked on every actual quotient representative.

The homotopy is stationary on the whole child cylinder and follows
`D.homotopy(t,p)` on P. Its seam is proved for every time by
`D.homotopy_fixed_on t (g a).property`. Joint continuity is proved by the actual
time-product quotient map and `Homeomorph.prodSumDistrib`; separate continuity
is not substituted. Both endpoints are proved on all quotient representatives.
The continuity descent follows the existing canonical
`DoubleCylinderHomotopyEquiv.continuous_returnFun` pattern. The genuine SDR
structure and its two fixing lemmas are imported from the reference
`DifferentialGeometry/Topology/Homotopy/DeformationRetract.lean`.

The input D is legitimate already-proved strong deformation-retract data; the
source does not add the desired span equivalence, quotient homotopy, extension
property, or coherence as an input field. This theorem is ready for the two
actual parent SDRs but does not itself assert an actual new parent replacement
consumer, arbitrary-parent homotopy-equivalence invariance, children simply
connectedness, a framing, or final Casson-handle/Poincare recognition.

## Reproduction

`python3 research/parent_sdr_attachment/verify.py`

The author gate freshly compiles the entire source, checks all 25 public axiom
dependencies, parses the actual recursive import closure, tracks configurations
and all source hashes, and scans for forbidden proof tokens. Exact freeze,
commands, declaration inventory and logs are under `source-freeze.json` and
`evidence/verification.json`. Independent review is a separate root task and is
not claimed by this author record.
