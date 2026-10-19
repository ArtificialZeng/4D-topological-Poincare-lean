# Actual open-chart transfer — exact target

Status at specification: implementation in this scope, not a claim of full
Lashof B or S2. Only these two new mathematical sources may be written;
prerequisite sources and all prior evidence remain frozen/read-only.

Given topological model E, ambient M, target Q, actual
`c : OpenPartialHomeomorph E M`, model core K, attaching X,
`K ⊆ c.source`, `X ⊆ c.source`, and the explicitly general-helper premise
`NeighborhoodLiftOn E Q K X`, construct

```lean
LashofOpenChartTransfer.of_openPartialHomeomorph :
  NeighborhoodLiftOn M Q (c '' K) (c '' X)
```

For original ambient front on any open V containing `c '' K` and original
old family on any open U, pull back on the actual opens
`c.source ∩ c ⁻¹' V` and `c.source ∩ c ⁻¹' U`. These are not assumed to be E.
The model lift accepts exactly this arbitrary front source. Restore its
output and its common open attaching witness by actual chart images. Total
regularity uses source-restricted open embeddings, not merely pointwise
continuity. No charts outside their actual source/target are used for inverse
identities. All parameter/front values remain the same original values.

For `[RegularSpace M]` and compact model K, construct the original ambient
`ProtectedAdjoiningOn (c '' K) (c '' X)` and
`ProtectedHornAdjoiningOn (c '' K) (c '' X)` using genuine compact image and
the already independently checked separation/union/horn consumer. Thus the
final original-M statement includes all of:

- compact core image contained in the new open N with closure N inside the
  selected original carrier T;
- original closed D contained in a genuine old open W, W ≤ old U;
- the whole original horn equation on the entire new union N union W;
- original g on every W point, hence a single common `AgreeNear D` witness;
- literal old-source membership for W and N union W outside T, and the
  exact original g value there for every parameter.

The exact existing `ProtectedHornAdjoiningOn` definition supplies the full
quantifiers, including `D ⊆ U`, `c '' X ⊆ D`, `(c '' K) ∩ D ⊆ c '' X`, and
`c '' K ⊆ T`. Its original front f lives on M, not on the whole model E.
Neither a desired local family, global filler nor overlap certificate is
an added terminal input.

Four actual `LashofOpenChartHandles.index_zero/one/two/three` and
`horn_index_zero/one/two/three` terminals will supply the general-helper lift
with the actual existing physical producers. They require only the literal
model core to lie in the chart source; attaching containment follows from
its true subset-of-core formula. The positive indices keep the existing
Hausdorff target hypothesis, index0 does not. M need not be a normed space;
there is no Euclidean/sup-norm identification in this scope.

Nonempty input calibration: the identity chart restricted to any actual
open neighborhood of a literal nonempty core is permitted, as is its actual
open inclusion into an ambient space. The source may be proper, so no
`source=univ` premise or false global inverse is available. This calibration
is not a claim to manufacture matching derived-cell charts or global front
families. Root/geometry supply those separate consumers.
