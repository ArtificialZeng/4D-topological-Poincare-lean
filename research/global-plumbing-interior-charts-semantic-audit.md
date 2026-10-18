# Independent audit of the charts away from the plumbing seams

Frozen source: `formal435/Poincare4D/GlobalPlumbingInteriorCharts.lean`.
SHA256: `7fd8a7acbe4561421337ee73b7f675a2dcd6c34ea9faffdbe5a9b6413222f7fc`.
No source changes or new theoretical results were made by this audit.

No substantive semantic defect was found. Both chart maps are actual
open embeddings of explicit open subsets of `Ambient=ℂ×ℂ` into the
existing global quotient. Their image openness follows from complete
quotient preimage calculations; it is not inferred from injectivity.

The local source is the entire physical *open* cross, namely the union
of the two strict tubes at radii `r=1/8` and `R=1/4`. `localLift` is the
inverse of the proved compact local plumbing realization, applied to
the actual inclusion of this open cross into the closed cross.
`realization_localLift` recovers its physical coordinates exactly, and
`range_localLift` proves the precise local region represented. Every
actual outer port has a long coordinate of norm `R`, so none belongs
to this strict source; the proof also checks the swapped signed right
coordinates, rather than treating the two ports identically by label.

For any local subset avoiding the actual port images,
`preimage_localInclusion_image` calculates its entire quotient-map
preimage as `Sum.inl '' V`; the outside component is empty by the
actual adjunction collision criterion. On the open local region this
proves its image is open. Combining that open image with the actual
embedding of the local lift proves `isOpenEmbedding_localChart`.

The outside source has the strict inequalities

```text
norm(base)<3,
dist(base,+1)>R, dist(base,−1)>R,
norm(normal)<r.
```

It therefore avoids the outer base circle, both hole seams, and the
normal boundary. `outsideLift` places these actual coordinates in the
specified outside product, with membership proved from the same
inequalities. Its embedding proof uses the actual product subtype
coordinate inclusion, whose composite with the lift is the source
subtype inclusion. `range_outsideLift` identifies the whole intended
outside region exactly. Each actual gluing port has one of those
distances exactly `R`, so `outsidePorts_not_mem_outsideRegion` correctly
excludes every port.

`preimage_outsideInclusion_image` calculates the full preimage as
`Sum.inr '' V` for subsets avoiding the outside port images. This
proves image openness in the original quotient topology, and the
actual embedding of the coordinate lift then yields
`isOpenEmbedding_outsideChart`. The proof does not assume that the
whole outside inclusion is open at a seam.

These are the charts **away from** the two gluing seams. They do not
claim to cover all of the intrinsic open locus: seam points require
the separately constructed actual seam-crossing charts. The file
does not assign a global manifold instance, assert smooth compatibility,
round the compact boundary or identify a framed kinky-handle pair.

Independent direct-source checks and six selected meaningful endpoint
axiom checks are recorded in `global_plumbing_interior_charts_audit/`,
with exact exit codes and source hash in `verification.json`.
The direct source check returned exit 0 with an empty diagnostic log,
hence zero warnings. The six separate endpoint checks cover physical
local coordinate recovery, both full range-preimage calculations,
outside-port exclusion, and both actual open embeddings. They returned
exit 0 with only `propext`, `Classical.choice`, and `Quot.sound`, and
no `sorryAx`.
