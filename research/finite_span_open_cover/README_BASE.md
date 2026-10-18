# Actual height stars and retractions in the Span quotient

Frozen base batch: `AdjunctionAway.lean` (4 public declarations) and `SpanHeightCover.lean` (49), recorded in `source-freeze-base.json`. Official Lean 4.35.0 **author gate PASS**: two complete fresh compilations with empty diagnostics, all 53 public declarations standard-three axioms only, 4100 recursive import-header sources / 4136 tracked hashes unchanged. No forbidden token or unresolved import. Final machine evidence: `evidence_base/verification.json`; independent review is separate and required before integration.

The indexed-star continuation is a separate proof source and is not counted in this base gate.

## No unnecessary injectivity assumption

`SpanOpenCover.Away` proves that the child complement of the attaching trace has singleton quotient classes for **arbitrary** attaching maps. Its proof constructs a Prop-valued quotient indicator for every subset of that complement. This gives the complete representative-sum inverse image, injectivity, and an actual open embedding whenever the child trace is closed. The other attaching map need not be injective. This is proved from the actual quotient relation, not assumed as an off-trace model field.

## Exact generic Span geometry

For arbitrary topological A, B, P and continuous `i : C(A,B)`, `f : C(A,P)`, namespace `Poincare4D.SpanOpenCover` provides:

- `height i f : C(Span i f,I)`, equal to zero on every original B point, to the actual cylinder parameter on every trace representative, and to one on every original parent point.
- `childRegion i f := {x | height x < 2/3}` and `parentRegion i f := {x | 1/3 < height x}`, with genuine openness and union equal to the entire existing Span quotient.
- `lowHomeomorph i f`, an actual homeomorphism from the corresponding height-`<2/3` subset of `MappingCylinder i` onto `childRegion i f`. It is obtained from the proved off-trace open embedding. The full free-end range is exactly the mapping-cylinder height-one set and is closed; this does not require either i or f to be injective.
- `childRetraction : C(childRegion,B)`, `childOriginal : C(B,childRegion)`, the strict equality `childRetraction_original`, and the intrinsic `childHomotopy` from identity to original-after-retraction. These use the actual whole mapping-cylinder contraction and its height bounds.
- `childAmbientHomotopy`, from the actual subtype inclusion into Span to `childInclusion.comp childRetraction`. Its target uses the actual original B map. `childEquiv` also gives the genuine homotopy equivalence of the region with B.
- `height_flip`, the exact real formula `height(flip x)=1-height x`, checked on every nested quotient representative. The actual `parentFlip` homeomorphism identifies the parent region with the low child region of the flipped Span.
- `parentRetraction`, `parentOriginal`, their strict retraction identity, intrinsic `parentHomotopy`, ambient `parentAmbientHomotopy` ending at `lower.comp parentRetraction`, and `parentEquiv : parentRegion ≃ₕ P`.

The homotopies are jointly continuous in their time and region variables; no separately chosen pointwise homotopy is used. No connectivity, compactness, nonemptiness, embedding, or manifold hypothesis is added. Empty spaces are allowed by the generic statements.

## Scope and continuation

This base proves the whole parent and whole-child height regions. It does not claim that a disjoint union of children is connected. The separate indexed continuation must split the low region into actual leaf stars and prove their openness, disjointness, coverage and component path connectivity. The parent/leaf intersection coordinate proof is also separate. No fundamental-group generation, simple connectivity of a limit, required zero framing, standardness, or final Poincare statement is asserted by this batch.

Reproduce the author gate from the workspace root:

```sh
python3 research/finite_span_open_cover/verify_base.py
```

It uses only this batch's fresh `objects_base` followed by the stable canonical Lake environment. The evidence includes complete source logs, the exact 53-query list (including leading whitespace), actual recursive source/configuration hash manifests before and after, frozen SHA matching, and forbidden-token/unresolved-import checks. Existing canonical sources, frozen dependencies, previous evidence, and delivered ZIPs remain unchanged.
