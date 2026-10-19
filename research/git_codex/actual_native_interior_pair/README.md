# Actual native interior Morse pair

Owner: Codex subagent `progress_claude` (a Codex proof engineer, not the external Claude model).

Consumer: finite closed-region pasting on the original capped five-dimensional
cobordism, followed by the already-proved actual joint upper transport.
This module supplies the previously missing **interior** local pair; it does
not assert a complete handle calculus, handle cancellation, proper product,
DET, Casson standardness, smoothing, or the original Poincaré theorem.

For the unchanged original `F`, actual `A : JointRoundings F c η`, and any
original interior critical point `p`, the principal construction is

```lean
nativeInteriorLiteralPairHomeomorph A p :
  (((nativeInteriorRegion A p ∩ {x | g x ≤ c-A.b/4}) ∪
    Set.range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U : Set P))) ≃ₜ
  (nativeInteriorRegion A p ∩
    {x | interiorInitialValue A p x ≤ c-A.b/4} : Set (CappedCylinder (U : Set P)))
```

Here `interiorInitialValue A p x` is **the actual original function**
`g x + interiorCorrection (D := A.DI p) (q := A.qI p) (x,0)`.
The region is the original chart image of the closed radius `R₂` model ball.
No desired pair, global ambient homeomorphism, nonexistence of critical
points, or whole-cobordism `BoundarylessManifold` premise is assumed.

The entire original cell is retained: the source is the literal existing
`A.cut.cellMap (.inl p)`, hence the original `closedHandle` composed with
`interiorParameters`. It is not replaced by the unrelated standard
`handleEmbedding` at the rounding radius.

## Proof and actual prerequisites

`ActualCutModelPair.actualCutHomeomorph` is already dimension independent.
Instantiate it in dimension five with the internally produced
`(selectedScales A).interior p`; restrict to its invariant artificial zero
face using `actualCutHomeomorph_end_iff`. At that face,
`parameters_zero_time_iff` gives exactly the complete original interior
cell, while `EndLocalRounding.endFamily_boundary` gives the actual model
initial sublevel. Finally transport through the **same original** Morse
chart; `A.sameI`, `A.cut.E_eq` and `A.cut.R_eq` prove the literal map equality.
The artificial coordinate is only a proved restriction of an existing
model comparison, not a new geometric dimension of the actual cobordism.

The actual chart formula is also proved on the closed outer seam: inside
`R₁` use the existing rounded-function formula, outside use its existing
unchanged formula. The principal target is therefore the original corrected
function's actual sublevel, not an unlabelled range of a model map.

Additional proved outputs:

* `nativeInteriorRegion_isCompact` and `_isClosed`;
* `nativeInteriorRegion_subset_originalMap` and
  `nativeInteriorRegions_pairwise_disjoint`;
* `nativeInteriorRegion_in_nativeInterior`, using the real
  `F.interior.interior` chart property;
* `interiorKernel_subset_interiorRegion`, with **strict** support containment;
* `whole_original_interior_cell_subset_interiorRegion`, with **strict**
  containment of the entire original cell, using the actual support-collar
  energy estimate;
* `nativeInteriorLiteralPair_outer_fixed`: pointwise identity outside the
  interior of the original region, the exact seam condition for finite
  closed-region pair pasting.

The finite pasting with all other interior points, unchanged values on the
original end cells, and subsequent pasting with the endpoint local pairs
remain separate consumers. The same original old-map separation already
provides their disjointness input.

Mathematical source: the usual Morse handle-attachment comparison (Milnor,
*Morse Theory*, Theorem 3.2), through the already-proved reference
`DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle` and the
project's actual original common-cut/bounded-comparison modules. No new
Freedman deep theorem is being imported as an axiom.

## Reproduction

`python3 compile.py InteriorModelFace NativeInteriorCharts NativeInteriorValues OriginalInteriorCell NativeInteriorPair InteriorPairGeometry Audit`

See `environment.json`, `verification.json`, and the exact successful build
receipts listed there. `Audit.lean` checks every declaration owned by all six
mathematical modules, including private/generated declarations, for
transitive standard axioms and absence of unsafe/partial/implementedBy/owned
axiomatic declarations. It also prints the exact principal types and
`#print axioms` results. This is an author gate, not independent milestone
acceptance.
