# An actual open last-child neighborhood in every finite plumbing stage

`LastChildOpen.lean` is frozen at SHA256
`8c3f23b7da28ce05ca78d852cd266375ec001d0fd33e68602edc487266e125ce`.
It imports the frozen canonical `FiniteActualPlumbingTower` and
`AdjunctionOffTrace`; no recursive stage, map, or topology is redefined.

The namespace is `Poincare4D.FiniteActualTower.OpenChild`.
For any signs `sign : ℕ → Bool` and any stage `n`:

* `Away sign n` is the actual subtype of `GlobalSelfPlumbing.Space (sign n)`
  complementary to the range of that block's original `outerMark`.
* `inclusion sign n` is literally `Linear.lastInclusion sign n ∘ Subtype.val`.
  `isOpenEmbedding_inclusion` proves it is an actual open embedding into
  `Linear.Stage sign n`.
* `mark sign n : C(OuterTorus, Away sign n)` is the original protected
  `BoundaryTubeMarking.attachMap`, now continuously codomain-restricted.
  `mark_val` and `inclusion_mark` are exact value equations;
  `inclusion_comp_mark` is equality of the entire original attaching map.
  `isClosedEmbedding_mark` is also proved.
* `range_attachingMap_subset_range_inclusion` and
  `attachingMap_open_neighborhood` place the **whole** next attaching map
  in this actual ambient open image, with no extra geometric hypothesis.

The base stage uses the ordinary open subtype inclusion, since its last
map is the identity. The successor proof uses the already proved full
ordinary-adjunction inverse-image calculation, injectivity of the actual
attaching map, and closedness of the child's actual outer mark. Thus the
conclusion is about the existing coinduced topology, not an atlas field.

`attachMap_mem_away` follows from the exact existing theorem
`BoundaryTubeMarking.attachMap_ne_outerMark` for every pair of marking
parameters. No pointwise avoidance hypothesis is supplied by the consumer.

The following stronger range and trace equations are available:

```
range_inclusion:
  range (inclusion sign n) =
    Linear.lastInclusion sign n '' (range (outerMark (sign n)))ᶜ

range_inclusion_eq_diff_trace:
  range (inclusion sign n) =
    range (Linear.lastInclusion sign n) \ outerTrace sign n

outerTrace_succ:
  outerTrace sign (n + 1) =
    range (Linear.step sign n ∘ Linear.attachingMap sign n)

range_inclusion_succ:
  range (inclusion sign (n + 1)) = (range (Linear.step sign n))ᶜ
```

The last equation removes the **entire** preceding stage image. Its reverse
inclusion is proved by actual quotient representatives and the genuine
attaching coherence, not assumed as a separation field.
`preimage_image_inclusion_succ` additionally gives the complete disjoint-sum
quotient preimage for **every subset** of `Away sign (n+1)`.

This module supplies the open last-child neighborhood needed by later
finite-stage chart induction. It does not assert an atlas, identify all
physical boundary points of a finite stage, prove a required framing, or
construct the infinite Casson-handle manifold.

Run `python3 research/finite_tower_open_child/verify.py` from the workspace
root. The official Lean **4.35.0** full-source check has empty diagnostics;
the complete source plus **24 public axiom queries** also passes with zero
warnings and only `propext`, `Classical.choice`, and `Quot.sound`.
The **3,340 actual recursively resolved source files**, plus the toolchain
and dependency manifest, have unchanged before/after hashes. The dependency
scanner reads only actual import headers, ignoring nested comments and
embedded widget imports. All source inputs remain unchanged.
Exact commands, environment, logs, source hashes, and results are in
`evidence/verification.json` and the neighboring evidence files.
