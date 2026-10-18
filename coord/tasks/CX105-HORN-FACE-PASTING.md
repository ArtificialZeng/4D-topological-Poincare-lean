# Actual standard-face horn pasting

Author task, not a review or an acceptance of older prerequisites. Sole write scope is this directory; old source and evidence remain read-only. The theorem uses the unchanged flat `LashofHandleContract.RegularFamily` and the existing `LashofSimplexHornPair.horn`.

For `m : ℕ` and `i : Fin (m+2)`, let `Face m` be the actual coordinate simplex `coordinateSet ℝ (Fin (m+1))` and `DoubleFace m := coordinateSet ℝ (Fin m)`. In particular the double face at m=0 is empty, not an extra nonempty assumption. Put `δ j := coordinateMap j.succAbove`.

Public namespace: `LashofRegularHornFacePasting` (coordinates namespace `LashofHornFaceCoordinates`). Main intended signature:

```lean
theorem exists_regular_horn_of_double_faces
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (m : ℕ) (i : Fin (m+2))
    (f : ∀ j : Fin (m+2), j ≠ i → RegularFamily (Face m) M Q)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i)
      (u : DoubleFace m) (x : M),
      (f a ha).eval (coordinateMap b.succAbove u, x) =
      (f (a.succAbove b) hb).eval
        (coordinateMap (b.predAbove a).succAbove u, x)) :
    ∃ F : RegularFamily (horn m i) M Q,
      ∀ j hj z x, F.eval (faceInHorn j hj z,x) = (f j hj).eval (z,x)
```

No ambient horn family, fiberwise-to-total certificate, spatial shrink, target chart, source injectivity, Hausdorff target, or compactness of M is an input. The source is exactly the same M on every piece and on the output. The result preserves whole-face values for every spatial x, including lower-dimensional intersections. The dimensions m=0 and the full range of omitted vertices are retained.

Construction: standard coface maps are homeomorphisms onto their actual closed coordinate faces in the horn. Standard simplicial double-face identities imply equality on every whole overlap; the finite closed-parameter pasting producer then supplies a genuine total local homeomorphism `horn×M → horn×Q`. An intermediate face-subtype theorem is allowed, but the main consumer must accept standard simplices and the displayed double-face law.

Primary source: Lashof, Aarhus1970, printed p294 (local OCR file `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`, PDF page index12). The Kan argument first requires compatible face maps to define a regular h on A×M, where A is all but one simplex face. The OCR describes compatibility as defining h; the displayed Lean condition spells out the ordinary simplicial two-deletion identity. Native APIs: reference `SimplexHornFilling.stdSimplex_face_zero`, `_succAbove`, `_range_iff`; DifferentialGeometry simplex Coordinates; Mathlib `Fin.succAbove_succAbove_succAbove_predAbove`. Total regularity is supplied by the previously frozen finite closed pasting producer, not by continuous quotient descent alone.

Scope: raw face pasting only. No germ quotient representation, germ-compatible spatial restriction, horn filler, full Kan theorem, B/S2 or Poincaré theorem is claimed. Root owns the separate germ-quotient assembly. Current inherited acceptance/provenance must be reported exactly at final gate.
