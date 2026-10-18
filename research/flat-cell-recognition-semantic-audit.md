# Semantic audit: actual flat-cell inverse-image recognition

Reviewed the final source contracts and constructions in:

- `formal435/Poincare4D/FlatCellHeightCollar.lean`
- `formal435/Poincare4D/FlatCellNarrowCollar.lean`
- `formal435/Poincare4D/FlatCellPreimage.lean`
- the linking theorem in `formal435/Poincare4D/RegularCollarPreimage.lean`
- the strengthened regular-cell selection corollary in
  `formal435/Poincare4D/FlatCellSelection.lean`

No semantic scope error or circular recognition hypothesis was found in these
contracts. This is a source-level semantic audit; compiler and axiom evidence is
recorded by the corresponding module authors and the root integration audit.

## The entire collar band is proved regular

`exists_four_disk_preimage_of_regular_flat_boundary` requires the actual unit
boundary to miss **closure (SingularValues r)**. It does not assume merely that
the boundary misses `SingularValues r`.

The proof applies `exists_annulus_width_of_disjoint_sphere` to the closed set
`K = closure (SingularValues r)`. In the Euclidean chart, compactness of the
entire unit sphere yields a positive thickening contained in the complement of
the closed preimage of `K`. Radial normalization and the formula
`dist x (normalize x) = |norm x - 1|` then place the complete closed annulus of
width `0 < w <= 1/2` in that thickening. This establishes disjointness of the
whole annulus from `K`, hence from all singular values.

`exists_narrow_flatCell_height_collar` identifies its **entire** closed height
band with exactly this annulus. The passage to the regular-band hypothesis is
therefore justified. The code does not infer a regular band from regularity of
only the zero level.

## The height collar is constructed, with the same cell and boundary

The global radial height is continuous on the actual full Euclidean chart and
is extended by the constant value two. Its continuity at the chart complement
is justified by compact chart balls and pasting on two closed sets.

Narrowing divides that global height by the positive constant `2*w`. The actual
nonpositive side remains the given `phi '' closedBall 0 1`, and the actual zero
level remains `phi '' sphere 0 1`. The product collar uses the radius
`1 + w*s`; the restrictions on `w` keep this radius positive for the whole
suspension interval. Surjectivity onto the complete band and the height identity
are proved from the explicit annulus coordinates.

## The sphere-source premise is explicit

The automatic recognition theorem explicitly takes

`eX : X ≃ₜ sphere (0 : EuclideanSpace R (Fin 5)) 1`.

`RegularCollarPreimage` lifts the actual base collar through the regular
closed-band inverse-image homeomorphism, proves the lifted height identity, and
passes this **already supplied** sphere homeomorphism to
`BrownSchoenflies.exists_side_disks_of_height_collar`.

The conclusion constructs an actual closed embedding of `Disk 4` whose range is
the **whole** inverse image of the specified flat cell and whose boundary image
is the **whole** inverse image of the specified flat boundary. No inverse-image
cell or source collar is assumed. The result cannot be applied to the original
unknown manifold `M` unless an independent premise already identifies that
source with `S4`; it does not establish the benchmark by itself.

## Center regularity is not used as whole-cell regularity

The added `exists_flat_regular_cell_fiber_rectangle` requires the center to
avoid the closure of singular values and selects the entire actual cell in the
complement of that closure. It separately returns disjointness of the whole
closed cell from `SingularValues s`. The earlier theorem returning only a
fiber-controlled cell does not silently supply this stronger property.

## Remaining scope

These results apply to actual whole-space open charts and the stated closure
avoidance premises. They do not prove that arbitrary tame cells have such
charts, do not prove the required singular-set partition assumptions for a
complete admissible diagram, and do not assemble the finite or infinite
Freedman replacement process. They are valid geometric components toward that
construction, not a full four-dimensional Poincare proof.
