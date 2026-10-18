# Actual cylinder homotopy gluing: completed kernel

Four new files were developed without changing the 126 previously frozen modules or any aggregate. They use the existing actual mapping-cylinder and adjunction quotients. The decisive new conclusion is a proved double-cylinder child homotopy equivalence, with the forward map exactly identified. The ordinary attachment is supplied separately by the already proved actual child-collar absorption comparison; no ordinary-pushout invariance is postulated.

| Module | Frozen SHA-256 | Build | All public axiom queries |
| --- | --- | --- | --- |
| `MappingCylinderHomotopy` | `223de03e0b85bd10dfe4ec81e7bd8d8f1efee17554f763895e7720e7aa7d7403` | 2508 jobs, 0 warnings | 26 |
| `DoubleCylinderRetraction` | `85274bfffc01bcc315566a4833ab2e37f1cec4c0689b31a377006b7396fd031c` | 2509 jobs, 0 warnings | 17 |
| `MappingCylinderFreeEndStrong` | `e64c0fc5b237462d4156ae6177f1f7af9bcb19d52a7a0b5b552103a7b8b31e4d` | 2549 jobs, 0 warnings | 26 |
| `DoubleCylinderHomotopyEquiv` | `22be444107382c04d4a993fd7d58e75884d32477cfcda84a523b595d3bf52f30` | 2550 jobs, 0 warnings | 30 |

Every complete source was also directly elaborated with Lean `4.35.0-rc3`, producing an empty diagnostic log. All 99 new public axiom queries passed with only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs. Each module's frozen source and its selected dependencies retained their before/after hashes. Evidence directories are the corresponding snake-case module names under `research/`.

## Explicit mapping-cylinder foundation

`MappingCylinderHomotopy` contracts the actual cylinder height by `(1−s)t`, fixes the original target branch pointwise, and proves joint continuity through the actual quotient multiplied by the compact interval. This yields `originalEquiv` for every continuous attaching map, without compactness of either attaching space. For a bundled equivalence `e : A ≃ₕ X`, the actual free end is then proved an equivalence. Its strict retraction is the inverse map on `X` and the actual homotopy `g f ≃ id_A` along the cylinder. The strict left inverse and an ordinary right inverse homotopy are both proved.

`DoubleCylinderRetraction` independently constructs a strict child retraction by traversing that actual left inverse homotopy backwards along the child's mapping cylinder. It deliberately states only the one-sided retraction and its embedding consequence. It is a useful intermediate, but not the source of the final homotopy equivalence.

## The actual seam-relative correction

`MappingCylinderFreeEndStrong` consumes the **proved** `MappingCylinderFreeEndHEP.exists_homotopy_extension`, with `IsClosedEmbedding e.toFun`. It first derives the interval-product extension by currying into `C(I,Y)` and evaluating. It does not assume that a generic extension preserves any extra path endpoint.

Write `R = freeEnd ∘ freeRetraction`, and choose the proved ordinary return homotopy `H : R ≃ id`. The folded base homotopy is `H.symm` followed by the loop `H(t,Rx)`. Its restriction to the free end is exactly `H(|2t−1|,a)`. The rectangle `H(max(|2t−1|,u),a)` contracts this loop while keeping both rectangle side edges fixed. Ordinary interval-product HEP extends this rectangle. Its endpoint slices may move away from the free end, and the proof explicitly retains the two side homotopies. Concatenating left side, final middle, and reversed right side compensates those moving endpoints and produces an actual `HomotopyRel` from `R` to identity on the whole free-end image.

This resolves the triangle/coherence issue rather than assuming it away. `relativeHomotopy_fixed` is the exact pointwise seam formula used in the final quotient descent.

The rectangular construction adapts the general argument in [the Apache-2.0 source `RelativeHomotopy.lean`, commit `895c0a0661501581c34d42fea3c553d4f0ee43b1`](https://github.com/deancureton/sphere-six-complex/blob/895c0a0661501581c34d42fea3c553d4f0ee43b1/SphereSixComplex/Topology/RelativeHomotopy.lean). Its exact original bytes, hash, license, commit, and adaptation scope are preserved in `research/mapping_cylinder_free_end_strong/provenance/`. No external project module is imported. In particular, the unrelated axioms and headline geometric claims of that project have no role in this proof.

## Final double-cylinder equivalence

In namespace `Poincare4D.DoubleCylinderHomotopyEquiv`,

```
Span i f := AdjunctionSpace (MappingCylinderHomotopy.freeEnd i) f

childEquiv (i : C(A,B)) (e : A ≃ₕ X)
    (hf : IsClosedEmbedding e.toFun) : B ≃ₕ Span i e.toFun

childEquiv_apply ... b :
  childEquiv i e hf b = cell i e.toFun (mappingCylinderOriginal i b)
```

The proof first places the mapping cylinder on `e.toFun`. Its seam-relative deformation descends through the actual outer adjunction; the entire other branch stays fixed. The strict retraction and this actual descended homotopy yield `lowerEquiv`. A separate explicit `flipHomeomorph` reverses the cylinder parameter and exchanges the two span legs, with both inverse identities proved by two quotient inductions. It transports `lowerEquiv` to the requested child-cylinder presentation, retaining the exact original-child forward formula.

The closed-embedding hypothesis on the equivalence leg is the scope of the available actual free-end HEP proof. It holds for the project's actual protected attaching map by an already proved theorem. The child leg `i` is any continuous map at this double-cylinder stage. Its actual collar enters only when replacing the double cylinder by the ordinary attachment through the independent absorption homeomorphism.

The root-owned `ActualAttachmentHomotopyType` consumer can combine this endpoint with that comparison and remove the collar-rescaling self-equivalence. This report does not claim that consumer's build before its separate verification. Nor does this homotopy gluing alone prove the glued space is a four-manifold, establish a framing, identify an infinite Casson-handle interior, or finish the Poincaré challenge.
