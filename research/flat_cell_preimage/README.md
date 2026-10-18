# Actual inverse-image four-cell from a regular flat boundary

Source: `formal435/Poincare4D/FlatCellPreimage.lean`.

`exists_four_disk_preimage_of_regular_flat_boundary` assumes:

* a compact metric source `X` with an actual homeomorphism `eX : X ≃ₜ S⁴`;
* a continuous surjection `r : X → Z` to a Hausdorff base;
* an actual whole-space open embedding `φ : ℝ⁴ → Z`;
* the parameterized unit sphere `φ '' sphere 0 1` is disjoint from
  `closure (SingularValues r)`.

It constructs an actual `e : Disk 4 → X`, proves `IsClosedEmbedding e`, and
proves the exact equalities

```
range e = r ⁻¹' (φ '' closedBall 0 1)
e '' diskSphere 4 = r ⁻¹' (φ '' sphere 0 1).
```

No inverse-image-cell hypothesis, source collar, or cell-recognition axiom is
assumed.

## Proof

1. `dist_normalize_eq_abs_norm_sub_one` proves the radial distance formula
   `dist x (normalize x) = |‖x‖ - 1|` for nonzero vectors.
2. `exists_annulus_width_of_disjoint_sphere` proves a more general boundary
   margin: any closed obstacle disjoint from the image of the unit sphere
   misses the image of an entire closed annulus
   `1 - w ≤ ‖x‖ ≤ 1 + w`, for some `0 < w ≤ 1/2`.
   The inverse image of the closed obstacle is closed in chart coordinates;
   compactness of the unit sphere supplies a positive thickening in its
   complement. Normalization puts the entire selected annulus in that
   thickening. The proof does not require a metric on the base `Z`.
3. Apply that margin to the closed set `closure (SingularValues r)`. The
   actual narrow height-collar construction has its whole closed band equal
   to the selected annulus image, so that entire band is regular.
4. `RegularCollarPreimage` lifts the actual base collar through the regular
   inverse-image homeomorphism and applies generalized Schoenflies in the
   supplied sphere source. Its negative-side disk has exactly the two images
   required above.

The theorem explicitly uses a source already homeomorphic to `S⁴`; it does
not recognize an arbitrary four-manifold as a sphere. The base chart is an
actual whole-space open embedding, rather than an unspecified abstract cell.
Avoidance of the **closure** of the singular-value set, not merely the
singular values themselves, is the margin hypothesis.

## Verification

`lake build Poincare4D.FlatCellPreimage` succeeded on Lean 4.35.0-rc3,
3392 jobs, no warnings or errors. The three declarations were checked with
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
The source contains no `sorry`, `admit`, new axiom, `opaque`, or `unsafe`
declaration.

The exact command, version, and hashes of the source and its decisive local
and upstream dependencies are in `build.json`. Actual output and audit inputs
are in `build.log`, `AxiomAudit.lean`, `axioms.log`, and `axioms.json`.
The main aggregate was not modified by this worker.
