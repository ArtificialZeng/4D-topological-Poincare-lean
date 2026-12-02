# Whitehead meridian disk cut

Status is author-verified conditional. The input disk is an arbitrary
`d : C(Disk, Parameters)` equipped with `BoundaryBicollar d`. The central
slice of that bicollar equals the given map pointwise, and the chart
maps the product of the disk boundary and the collar time into the
actual outer torus, with the reverse membership implication.

- `boundary_trace` identifies the exact disk intersection with the
  outer torus with the image of the embedded boundary circle.
- `complement_pathConnected` proves path connectedness of
  `(Set.range d)ᶜ` from a path joining its two boundary collar marks.
  The component of the first mark together with the collar is clopen
  in the connected parent. Local path connectedness of the cut follows
  from openness. An outer-boundary path in the same cut supplies the
  required joined marks.
- `side_joined`, `no_cross`, and `overlap_loop_null` verify the two
  overlap path components and their trivial vertex groups. Paths
  stay on the same constant-sign region of the bicollar, and loops
  there lift to the corresponding contractible product.
- `parentFreeProduct` computes the ambient vertex group as the free
  product of the exact complement vertex group and the infinite
  cyclic group. The maps read inclusion on one factor and a collar
  crossing followed by the inverse of the cut whisker on the other.
  `parentWinding` computes the same parent group as infinite cyclic.
  The two orders of a nonidentity left letter and the right generator
  have different first indices in the reduced word model.
- `complement_simplyConnected` and
  `signedCore_intersects_of_outerBoundary_pathConnected` finish the
  conditional result for both signs using the original region
  obstruction at `2710e0ed2a`.

The remaining input is `EssentialBoundaryNonseparation`: essentiality
of the embedded boundary circle must imply
`IsPathConnected (outerBoundary \ Set.range d)` in the original
radius-two boundary. The consumer
`signedCore_intersects_of_essentialBoundary` takes this implication
as an explicit argument. The essential-boundary-only disk intersection
theorem remains open in Lean.

Nine official source snapshots passed. The largest successful wall
time was 30.39 seconds and the peak RSS was 3.98 GiB. The audit checked six
exact types, 225 owned proof declarations and a transitive closure of
25,216 declarations. The only axioms are `propext`, `Classical.choice`
and `Quot.sound`. The manifest records source and object hashes and
the two directly bound repository suppliers. Independent acceptance
is pending.
