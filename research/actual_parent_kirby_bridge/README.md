# Actual parent co-core and cut-open quotient

Three frozen sources, 82 named public declarations (21 + 24 + 37), use verified canonical modules only. This batch is the one-kink prototype; it does not claim a finite-kink Kirby comparison.

`ParentCocore.lean` constructs the actual closed product `Cocore = Icc (-3) 3 × normalDisk` by `(y,w) ↦ outsideInclusion (i*y,w)`. It is a closed embedding into the actual one-kink parent quotient. Its complete quotient preimage is exactly the outside imaginary-axis slice, with no local-piece or port representatives. Every point of the entire source is in the actual physical boundary iff `y = -3`, `y = 3`, or `norm w = normalRadius`. The slice separates the outside piece; no statement says that it separates the whole parent.

`GeneratorCocore.lean` proves, for the whole transverse family, `Re(gamma(t,u)) = 0` iff `t = 1/2`. Both complete arcs of the actual circle family then give the unique circle time `3/4`, for every transverse value. At that time the actual cut coordinates are

- `y = (7/16)*cos(Re(w)/2) - Re(w)/4`;
- `normal = normalRadius * exp(i*(pi/2 + Im(w)))`.

This produces a closed embedded whole transverse disk in the co-core and an exact equality for the entire tube/co-core intersection. This disk lies in the `norm normal = normalRadius` part of the co-core boundary, not its three-dimensional interior. Actual derivative readings are `d y / d u = -1/4` at zero, outside arc `d Re(gamma(t,0))/dt = -3` at `1/2`, and **positive circle parameter** `d Re(gamma(2-2*theta,0))/dtheta = +6` at `3/4`. The last distinction is retained explicitly.

`CutParent.lean` splits the actual outside bundle into its two closed half-outsides before attaching the original local port maps. This actual adjunction is compact Hausdorff, and both branches are closed embedded. Its folding map to the original parent is a continuous surjective quotient map. The two actual co-core copies are closed embedded and disjoint. The full folding fiber theorem says that two points have the same image precisely when they are equal or are the two co-core copies of the same complete `(y,w)` parameter. In particular, local/outside seam coincidences are removed by the actual cut-port coherence, using the port's strictly nonzero real coordinate to recover the half label.

## Exact remaining geometric bridge

The source argument is Freedman printed pp.375–381, locally read including the pp.377–378 diagrams. Dotted Kirby components mean deleting tubular neighborhoods of independent standard slice disks. Arbitrary local homeomorphisms between two small solid tori do not identify that ambient reference.

The next construction must identify each half-outside with its actual inner-port torus times a radial collar, preserving every port `(angle,normal)` parameter. Absorbing these two collars into the actual local cross gives an extended cross. A genuine radial cross-to-four-ball map then identifies the cut-open parent with a four-ball. The two complete cut disks and the whole generator tube must be tracked through this map into an independent standard dotted-slice-complement/Kirby model, with the normal and orientation formulas checked. Those maps have not been proved here. No zero Kirby framing, preferred framing, ambient isotopy, or relative Casson standardness follows just from the present co-core and folding results.

Author evidence is in `evidence/verification.json`; independent review is a separate gate. Sources and canonical/reference/configuration files remain frozen during the fresh source/public-axiom/hash checks.
