# Bounded check: regular disk→point fibration

Read only: current `germ_simplicial/{RestrictionFibration,RegularGermKan}.lean`, `handle_neighborhood_lifting/{LocalStandardFaceLifting,LocalGermRestrictionLifting}.lean`, and the two DiskPointCompression terminals. No full-library search or rebuild was performed.

No unconditional instance for the literal map

```lean
LashofRegularGermSSet.restriction
  (M := E) (Q := Q) (X := ({0} : Set E))
  (K := Metric.closedBall (0 : E) 1)
  LashofRegularDiskBoundary.origin_subset_disk
```

was found in these actual consumers. `RestrictionFibration.lean:47` converts an already proved `StandardFaceLifting` into a fibration; its four unconditional terminals concern the original index-0/1/2/3 handle attaching sets, not a singleton in a closed disk. `regular_kan` proves the individual complexes Kan, not every restriction map a fibration. The formal restriction fibration is a different map and cannot supply this regular instance.

The exact missing proposition, in existing vocabulary, is:

```lean
LashofLocalStandardFaces.StandardFaceLifting E Q
  (Metric.closedBall (0 : E) 1) ({0} : Set E)
  LashofRegularDiskBoundary.origin_subset_disk
```

Expanded: for every `m,i`, original compatible horn faces on the disk and original simplex germ `g` at zero whose face restrictions agree, produce an actual disk simplex germ with **every prescribed horn face** and **literal restriction `g`**. It does not suffice to fill the horn after forgetting `g`, or to produce a point homotopy to `g`.

If that geometric producer is established, the existing `restriction_fibration_of_standard_faces` supplies the desired regular fibration. Then the relative cylinder inclusion `(∂Δ × Δ[1]) ∪ (Δ × {endpoint}) → Δ × Δ[1]` offers the intended route to strictify our boundary homotopy over constant base `g`. The geometric-family homotopy must also be represented by the literal simplicial cylinder map with its endpoint equations. Neither conversion nor the missing geometric fibration is asserted proved by the present three-source package.
