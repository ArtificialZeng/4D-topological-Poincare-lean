# Two actual disjoint core circles

`TwoKinkCoreCircles.lean` constructs actual closed embeddings

```lean
circleMap (sign : Bool → Bool) (k : Bool) :
  C(loopCircle, TwoKinkPlumbing.Space sign)
```

The source connector for `k=false` is the real segment `[-3/2,-1/2]` in the original radius-3 source disk; for `k=true` it is `[1/2,3/2]`. The map uses the actual `TwoKinkCore.coreDisk`, whose endpoints are identified by the corresponding actual kink. `circleMap_interval` gives its exact value at every interval parameter; `circleMap_zero` and `circleMap_one` identify the endpoints.

`injective_circleMap` is derived from the complete two-pair fiber theorem. An equality either comes from equal source points or from one of the two known double pairs. The explicit Cartesian segment formula excludes the other pair; the remaining exceptional parameters are precisely the circle's identified interval endpoints. Compactness of `loopCircle` and the actual target's Hausdorff instance give `isClosedEmbedding_circleMap`.

`disjoint_circle_images` proves that the entire two images are disjoint. The proof checks both alternatives in the complete fiber theorem, using the separation of the two source segments. `range_circle_subset_actualCore` places each entire circle in the actual core image.

The source hash is frozen at `0d981658b24c9c4835904a4bed44421b8b240c3fe8ee9f258e8493552b264aad`. Run `python3 research/two_kink_core_circles/verify.py` from the project root for official Lean 4.35.0 fresh source compilation, all 15 public axiom checks, full source-import resolution, configuration/provenance hashes, and forbidden-token checks. Machine evidence is in `evidence/verification.json`.

This proves two actual embedded core circles. It does not assert that they generate a free fundamental group, provide boundary lifts or tubular neighborhoods, establish the required zero framing, or prove a general finite-branching Casson-handle theorem.
