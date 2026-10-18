# Actual global plumbing strongly retracts onto its actual core

`formal435/Poincare4D/GlobalPlumbingRetraction.lean` constructs a strong deformation retraction of the actual compact Hausdorff `GlobalSelfPlumbing.Space negative` onto the image of `GlobalPlumbingCore.core negative`. It assumes no global retraction, framing, or manifold-recognition statement, and changes no earlier source.

## The actual two homotopies agree at both actual ports

On the outside product, `outsideHomotopy` preserves the base point and multiplies the normal coordinate by `1-t`. The normal disk bound is proved, giving a genuine continuous map into the original outside piece.

On the actual local plumbing quotient, `localHomotopy` conjugates the explicit closed-crossing strong deformation from `LocalPlumbingRetraction` through the actual `closedPlumbingHomeomorph`. It is therefore an actual continuous homotopy of that quotient. At time one its image lies on the physical axes, and it fixes both axes at all times.

The exact left and signed-right outer-port formulas from the local module prove `localHomotopy_port`. `outsideHomotopy_port` gives the same `portContraction` on the outside ports: base coordinate unchanged, normal coordinate multiplied by `1-t`. These equalities use the actual signed right chart, not an unsigned replacement.

Thus the sum of the two actual piecewise homotopies respects every generating gluing relation. `homotopyFun` is the actual quotient lift. Joint continuity on `I × Space` is proved through `continuous_lift_prod_right`, the actual product-sum distribution homeomorphism, and the continuous piece homotopies. It is not assumed merely from separate-time continuity.

## Actual endpoints and fixed core

The intermediate target is the literal union

```text
outsideInclusion '' {outside points with normal coordinate zero}
  ∪ localInclusion '' {local points whose physical realization lies on either axis}.
```

At time zero the quotient homotopy is exactly the identity, proved on both actual quotient summands. At time one the outside normal coordinate is zero and the local point is on an axis, so every value belongs to this union. The homotopy fixes every point of the union at every time. These facts construct `strongDeformationRetractCore` in the reference's actual `StrongDeformationRetract` interface.

The independently constructed actual global disk map has exactly this image, by `GlobalPlumbingCore.range_core`. Transport through that proved set equality gives `strongDeformationRetractActualCore`, with target **`range (GlobalPlumbingCore.core negative)`**. `homotopyFun_actualCore` states pointwise that every value of that actual disk map is fixed throughout. `homotopyEquivActualCore` is the resulting actual homotopy equivalence from the entire global plumbing quotient to its marked core image.

## Outer marking and precise scope

`homotopyFun_outerMark` additionally states the exact retained-coordinate formula

```text
H(t,outerMark(z,v)) = outerMark(z,(1-t)v).
```

The base coordinate is preserved and the normal disk undergoes its explicit contraction. This does not assert pointwise fixation of the whole outer solid torus. Nor does a normal-coordinate contraction establish a global zero-framing comparison.

The module proves a genuine global topological deformation retraction and its identification with the actual global disk image. It does not produce a seam atlas or rounded four-manifold structure, a framed attaching-pair comparison, or a four-dimensional Casson tower. The existing outer product collar is compatible background geometry, not a substitute for those missing assertions. No global circle homotopy type or handle standardness is inserted as an input here.

## Verification

Lean 4.35.0-rc3 built the full frozen module with 2523 jobs, no warnings and no errors. All 32 public declarations were queried for axioms; the output uses only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or extra axiom. The source SHA256 is `e22e159de8053dd1bae3ea10bae84d0246df24b165c17dc92b86891bb4f6d3ff`.

Commands, logs, checked declarations, and the unchanged hashes of this source, the local retraction, the actual global core, and the original global plumbing are in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log`. The local module has its separate full-public audit in `research/local_plumbing_retraction`; its zero-coordinate continuity and signed port formulas also received a fresh independent semantic and kernel review recorded in `research/local-plumbing-retraction-semantic-audit.md`.
