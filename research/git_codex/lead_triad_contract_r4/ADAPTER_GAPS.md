# Exact §10 adapter gaps

L2's missing-field alternative is selected. The target records the exact old
types and a necessary same-source carrier comparison. It supplies no
`toSection10Export` implementation or existence theorem.

## The actual consumer

`Section10CanonicalR3.lean` belongs to `codex-4/research/git_codex/lead_section10_skeleton/source`.
Its `CanonicalPresentationR3 U` has the four fields `triad`, `filtration`,
`homology` and `spheres`, with types `CompactTriad U`,
`RelativeFiltration triad`, `HandleHomology filtration` and
`RevisedSphereRecord filtration homology`. Its `PresentationExportR3 Q`
adds the legacy `Relative23` comparisons. `BlueprintR3.Bexport` and
`BlueprintR3.Xexport` require that exact indexed export.

`Section10AdapterTarget.lean` pins these types as `OldCanonicalExport` and
`OldSection10Export`. `SameSourceCarriers T C` specifies homeomorphisms
from the SAME R4 initial, middle and final spaces, handle-index equivalences,
and commuting equations for both inclusions, both feet and both cells.
It is a necessary portion of an adapter specification. The following
fields and comparisons remain obligations.

## Old fields beyond the R4 data

| Exact old location and fields | Reason R4 does not supply them |
|---|---|
| `CompactTriad.carrier`, `charts`, `manifold`, `inclusion_smooth`, `inclusion_tangent` for the final, initial and after-two stages | R4 is intrinsic and has no ambient `U`, map into `W U`, or provenance from `OriginalRealization U`. Only X has the R4 five-dimensional smooth structure. A and B have topologies and characteristic maps. Their regular-cut homeomorphisms provide no smooth ambient inclusions. |
| `CompactTriad.boundary_eq`, `face_normal_form`, `lower_face`, `upper_face`, `side_face` | The old model is `triadModel = (𝓡∂ 4).prod (𝓡∂ 1)`. R4's final model is `(𝓡 4).prod (𝓡∂ 1)`. R4 end collars use separate closed four-manifolds L and V. Converting these data into the old chart-at-point face normal forms and corner-model `CollaredFace` records requires additional constructions and compatibility proofs. |
| `CompactTriad.side`, `side_closed`, `side_product`, `side_lower`, `side_upper` | R4's boundary consists of lower and upper faces. An empty-side old realization needs an actual choice of compatible charts and face records. The empty side's topological product equations can then be discharged. R4 has no such old realization. |
| `RelativeLayer.inclusion`, `RelativeFiltration.initial`, `afterTwo` | Old stages are literal subsets of the same `W U` and their inclusion is set containment. R4 stages are independent types linked by closed embeddings. `SameSourceCarriers.initial_inclusion` and `middle_inclusion` record the missing characteristic-map comparison. Regular transports give different maps and cannot be substituted for it. |
| `RelativeLayer.handle_smooth` | The old layer chooses one smooth handle structure for every label. R4 chooses `twoSmooth j` and `threeSmooth j` per label. A common choice with the required chart compatibility is additional data. |
| `RelativeLayer.cells_smooth`, `cells_tangent`, for both layers | The old fields require smoothness and injective derivative at EVERY handle point, including `Foot ∩ FreeFace`. R4 requires these only off that locus. Changing the old codomain charts also requires a proved smooth comparison. The corner sanity model shows that off-corner injectivity alone does not imply corner injectivity. `old_export_requires_corner_tangent` checks the old three-layer requirement in Lean. |
| `RelativeLayer.lower_collar`, `side_collar` | These are exact `CollarsAgree` equations for the chosen stage inclusions. R4's end and regular-level collars, and its continuous lower-fixed transports, contain no such inter-stage collar equations. |
| `RelativeLayer.attach_interior` | It requires avoidance of the old side face. It follows after an honest empty-side ambient realization is supplied. R4 has no old side face or ambient-stage identification. |

The remaining topological layer fields have direct R4 analogues
`attach`, `attach_embedding`, `cells`, `cells_embedding`, `quotient`,
`old_eq`, `cell_eq`, `seam`, `lower_eq` and `upper_eq`. Transporting them
requires the same carrier homeomorphisms and commuting equations above.
`side_eq` additionally uses the chosen empty sides. The old initial product
and `lower_in_middle` must use these same maps. They cannot be supplied by
an unrelated product triad.

## Same-source algebra and marks that an eventual adapter must preserve

| Old fields or definitions | Required comparison with the given R4 term T |
|---|---|
| `RelativeFiltration.two`, `three`, and export `a`, `d` | Identify exactly `Fin T.filtration.two` and `Fin T.filtration.three`, with the explicit index equivalences also used for cells, feet, orientations and tubes. |
| `HandleHomology.orientationTwo`, `orientationThree` | Equal the R4 orientations after those same index equivalences. The standard handle-pair homology groups are already the same imported groups. |
| `HandleHomology.twoBasis`, `threeBasis`, `two_generator`, `three_generator` | Transport T's bases through the relative singular-homology maps induced by the same stage-pair homeomorphisms. Prove the generator equations with the very characteristic maps recorded in `SameSourceCarriers`. |
| `CompactTriadInterface.incidence`, `reindexedIncidenceR3`, export `incidence_eq` | Prove equality to T.boundary under the index equivalences, using naturality of the same connecting, old-stage inverse and absolute-to-relative maps. T.boundary is defined from T.homology. A separately chosen matrix does not supply this comparison. |
| `RevisedSphereRecord.relativeClasses.classes`, `square`, `faithful` | Transport T.classes.map through the final/lower pair homeomorphism and the induced identification of incidence kernels. The square and injectivity concern that same pair. The old export has no independent class-lift equality field, so an adapter must state this preservation separately. |
| `RevisedSphereRecord.marks.ascendingTube`, `descendingTube`, `ascending_emb`, `descending_emb`, `belt_eq`, `attaching_eq` | Transport T.marks.ascending and T.marks.descending through the same middle-face homeomorphism, preserving both literal belt/foot equations and the index equivalences. |
| `PresentationExportR3.carrier_eq`, `lower_eq`, `upper_eq`, `side_eq`, `middle_eq` | Compare the chosen legacy `RelTriad`/`Relative23` to those same ambient realizations, including the characteristic middle upper face. R4 has no legacy Q or ambient realization as an input. |
| `PresentationExportR3.ascending_eq`, `descending_eq`, `ascending_tube_eq`, `descending_tube_eq` | Use the same marked tubes just described and their zero sections. All four equations refer to actual maps in `W U`. |

These algebraic and marked comparisons are precise remaining transport
obligations. R4 retains the actual singular homology, canonical incidence,
class lifts and marks needed to formulate them. There is no assertion that
those retained data are inconsistent or that such transports are impossible.

## Four review obligations

The first review obligation is addressed here by the L2 field-gap inventory
and typed legacy anchors. A usable adapter remains open. The second and
third require actual original B/X chunks in the same `W U`, their Morse/tail
provenance, and a proved empty-side realization with relative gluing.
The fourth requires the B-class-to-tail basis and actual six-dimensional
exchanged-boundary/intersection comparisons. This packet proves none of
those geometric producers, H2, or the exchanged-boundary target.

The local corner model proves compatibility of the relaxed tangent
requirement with rank loss at a corner. It supplies no nonempty-handle
`OneTriad4` and no global nonexistence theorem for the old export.
The original `poincare_4d_topological` is INCOMPLETE.
