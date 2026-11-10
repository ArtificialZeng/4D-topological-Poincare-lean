# One compact triad: relative presentation design

This packet freezes data interfaces and proves a conditional projection. It
constructs no triad, relative Morse function, handles, middle system, or
homology comparison from `OriginalRealization U`. The original theorem is
INCOMPLETE. No statement here is an H1 or H2 producer.

## Resolution of lead note §3.4

The exhaustion `R.function = g` increases out both ends. Its sublevels, or a
band `g⁻¹[a,b]`, are not automatically the relative cobordism triads in
Freedman pp.443–447. Regularity of a,b for g does not identify the intended
incoming, outgoing and vertical faces, remove boundary critical points of the
physical-end functions, or put all relative handles at indices 2 and 3. One
must not declare the outgoing/incoming labeling simply by the sign of g.

The intended compact carriers are ONE of the blueprint's B_i or X_i (with the
specified attached/carved slabs and collar conventions), sitting in the
literal `W = CappedCylinder U`. They are built inside a shell of improved,
neatly collared tails, not necessarily one of R's original g-bands. Before
carving, the source writes z_i as the region between successive improved
tails. On odd shells ∂⁺z_i is the physical V portion, with the complementary
boundary designated ∂⁻z_i; on even shells ∂⁻z_i is the physical V' portion and
the complement is ∂⁺z_i (p.443). The collar/slab redrawing separates vertical
sides and assigns their interval factors. B_i inherits lower and upper faces;
X_i is the collared complement with the corresponding induced faces, NOT an
unqualified set difference. On a B or X triad:

- the lower face is the compact incoming four-manifold for THAT relative
  presentation, including the prescribed frontier/slab pieces;
- the upper face is the outgoing four-manifold in that presentation;
- the side is the specified product between their three-dimensional edges.

The lower and upper faces are disjoint after the collared convention. Each
meets the side along its boundary, and those are codimension-two corners.
A parity-inverted or otherwise modified relative function has values 0 and 1
on the respective faces and is the side interval coordinate. There is no
requirement that it equal g globally, or even that the boundary labels are
those of a g-slab. The record permits a continuous comparison to g restricted
to the same carrier, relative to an explicitly specified protected set. Such a
comparison is modest provenance data; it proves no allowed handle move or
proper global modification. The relative function's critical points, indices,
filtration sublevels and actual handle-center locations are separately tied.

There is no native family E/B/X producer among the inputs. This package thus
parameters ONE compact triad by its actual subset of W. Its being the chosen
B_i or X_i is an obligation of the future blueprint producer, not an asserted
identity between an unspecified shell and an arbitrary compact subset.

## What the existing R supplies

`OriginalRealization U` retains `data`, the actual smooth/proper Morse
exhaustion and physical-end functions, `inputs`, the actual finite buffered
all-stratum attachment tower, and `realization` of its colimit on the same W.
`R.point` identifies every finite stage's points with that realization;
`R.ends` and the finite stages' `ends` identify both physical boundary traces.
`R.exhaustion_eq` identifies the original compact sublevels. This is useful
same-point provenance for a compact carrier contained in a sufficiently large
stage. The new comparison uses an actual continuous map into that original
finite stage and an equation through R's original colimit inclusion and
realization. It is not an arbitrary homeomorphism of an abstract replacement W.

R does NOT supply improved tails, the compact blueprint triad, its corner
charts, intrinsic lower/upper/side faces, relative 2/3 normalization, the
relative Morse function, marked middle spheres, oriented handle homology
bases, or the class lift required below. Restricting the critical-point list
of g would not produce these missing data.

## Geometry frozen in CompactTriadGeometry

`CompactTriad U` has an actual compact carrier in W, smooth structure with
model `EuclideanHalfSpace 4 × EuclideanHalfSpace 1`, smooth inclusion with
injective differential, and closed lower/upper/side faces. Its intrinsic model
boundary is exactly their union. Its atlas distinguishes the side coordinate
from the horizontal coordinate: on each chart the two possible horizontal
labels are lower or upper, while side is the other vanishing coordinate.
This permits genuine corners and excludes arbitrary labeled interior subsets.
Each face is itself a smooth four-manifold with boundary, smoothly embedded,
and has an actual partial-homeomorphism collar smooth in both directions.
The side also has its specified edge-times-interval product.

`RelativeFiltration Z` is finite, grouped into two simultaneous attachment
layers. Stage zero is a marked collar of Z.lower; stage one is the triad after
the finite disjoint 2-handles; stage two is Z after the finite disjoint
3-handles. This is sufficient for one middle. It assumes neither infinite
scheduling nor individual critical-value ordering. Each `RelativeLayer` has:

- actual inclusions, embedded attaching feet into the intrinsic old upper
  face, and disjoint embedded disk-product handle maps;
- the literal full attaching adjunction and a homeomorphism to the successor,
  with equations on old copies, whole cells and seams;
- the new outgoing face equal to the old upper face with open feet removed,
  union the actual free handle faces;
- inherited lower/side faces and agreement of their chosen collar coordinates;
- standard smooth handle corner structures, fixed by smooth Euclidean
  coordinate inclusion with injective differential, and smooth immersed
  whole-handle maps into the successor triad.

These are concrete data and equations. They are not a Prop named
“is the desired relative presentation.” No witness for them is proved here.

## Exact intrinsic-face API gap

Sources inspected: `CommonRealizedStage.lean`, `CommonStageAttachment.lean`,
`CommonFiniteIteration.lean` in `actual_finite_common_critical_attachments`,
`AllStrataAdjunction.lean`, and `ActualCountableTower.lean`.

`CommonFiniteData.stages` really has complete attaching adjunctions;
`attachingAt_original_point`, `stage_seam`, `stages_succ_lower/cell` and
`homeomorph_ends` retain actual maps and both physical ends. The all-stratum
`face` is a cut's attaching subspace. Neither that name nor the two physical
trace sets is an intrinsic outgoing four-face of a relative compact triad.
The API handles all three original critical strata and arbitrary indices.

The EXACT missing sub-interface is `RelativeLayer`'s intrinsic face bridge:
identify a modified finite stage's genuine upper face; identify each standard
attaching tube with a map into that face's interior; identify the next
intrinsic upper face by the open-foot/free-face formula; compare its lower
and side collars; and prove the smooth standard-handle comparison on that
same carrier. No adapter from `CommonFiniteData` or R is asserted. The new
record spells out this required output using actual maps, rather than adding
a `relative_presentation_succeeds : Prop` parameter. The old finite cut
inclusion is not silently relabeled as the free-face map.

## Incidence and homology cannot be independently erased

The middle is the intrinsic upper face of `afterTwo`. `MarkedMiddle` ties its
ascending tubes to the actual free faces of the SAME 2-handle cell maps, and
its descending tubes to the SAME 3-handle attaching maps. Their restrictions
at zero normal coordinate are the revised sphere maps.

`HandleHomology` gives an orientation generator of each actual standard handle
pair and basis equivalences for H₂(afterTwo, initial) and H₃(Z, afterTwo).
Each handle basis vector MUST equal the induced actual cell-pair map of its
chosen orientation generator. Those equivalences are excision/attachment
comparison outputs, not merely a basis of an unrelated module.

`incidence H` is DEFINED as: the H₃ handle basis, then the canonical pair
connecting map to H₂(old middle image), then the literal inverse inclusion to
H₂(afterTwo), then the canonical quotient to H₂(afterTwo, initial), and finally
the inverse H₂ handle basis. All maps use the given filtration's actual
singular complexes. There is no mutable `boundary` field in the revised
sphere record. Replacing a record's unrelated linear map by zero is impossible:
to obtain zero one must prove that this very composite is zero. No zero-map
hypothesis is imposed here.

An H₃ class is assigned only to C₃ CYCLES, not all handle chains when the
boundary is nonzero. `RelativeClassLift` is an explicit linear map into
H₃(Z, lower), with a square under the canonical quotient to H₃(Z, afterTwo)
identifying each cycle with its SAME handle vector, and injectivity of that
quotient map. The equations force uniqueness of the lift. Producing the lift
and the injectivity proof from the finite attachment model remains an
obligation. No homology-basis theorem or chain-homotopy equivalence is claimed.

The geometric equality of this canonical cellular incidence with a signed
transverse intersection count is also not proved here. Orientations, actual
smooth intersections and the incidence comparison are later geometric work;
no integer matrix is advertised as an intersection number just by naming it.
There is no constraint equating the number of 2- and 3-handles.

## Conditional deliverable and limit

`triadSphereProjectionTarget` says an assumed
`ActualRelativePresentation R` yields its revised sphere record, with exactly
the same marked tubes and relative-class lift. The proof is a projection.
The revised record remains indexed by the same filtration and homology
comparisons. Its boundary and homology methods are derived, not independent
fields. A short uniqueness lemma additionally checks the class-lift equations.

This packet is one interface, approximately 350–430 Lean lines plus its audit.
No existence result, cancellation, homotopy-group improvement, H2 producer,
augmented X pairing, Casson standardness, or original conclusion is inferred
from that conditional projection. Another session owns the revised skeleton;
this packet does not import or modify it.
