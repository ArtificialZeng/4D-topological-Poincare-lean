# Actual Whitehead meridian boundary topology

The two terminal declarations are in `source/WhiteheadBoundaryNonseparation.lean`.

- `essentialBoundaryNonseparation_holds : EssentialBoundaryNonseparation` proves
  the exact implication in the accepted `WhiteheadDiskCutBoundary` on the
  literal radius-two outer torus minus the range of the given disk.
- `signedCore_intersects_actual_essential_disk` applies
  `signedCore_intersects_of_essentialBoundary` to that proof and the given
  essentiality witness. Its conclusion supplies an actual parameter on the
  same signed core and an actual preimage in the supplied disk.

The boundary product bicollar gives two marked path components that exhaust
the cut, with equality exactly when the two marks join. For the topological
step, the disk-product chart lifts in the angular coordinate because its
domain is contractible. In the punctured-plane coordinates of this cylindrical
cover, the center circle is a Jordan curve. Its closed inside is simply
connected by the existing Jordan–Schönflies theorem. If the origin missed
that closed inside, projection would factor the original boundary map
through it and kill the essential loop. Thus the origin is inside.

All lifts of the center curve are the integer deck translates of that
embedded curve. The radial ray past a norm maximizer lies in the exterior.
The positive translate is disjoint and lies wholly in that exterior. The
original closed inside and the positive translated inside both contain
the origin, which puts the original closed inside strictly inside the
positive translate. This nesting transports to every successive pair.

The radial path from the norm maximizer to its positive translate has a
first exit from the translated inside. The open interval before that exit
and after the initial point avoids every translated curve. Near the two
ends it lies in opposite product sides of the two lifted collars.
Projection identifies the translated collar with the original collar,
so the interval joins the two sides in the exact outer cut.

The proof discharges the surface obligation of the accepted disk-cut
packet at `7a1767bb88`. Proof inputs are the given disk, its admitted
boundary-product bicollar, and the specified essentiality witness in
the outer torus. This packet is author-verified on the stated scope.

All ten official Lean 4.35.0 modules passed under the original guard.
The maximum wall time was 60.65 seconds and the maximum resident memory
was 4.05 GiB. The audit checked 186 owned declarations and a transitive
closure of 42,355 declarations. It verified the four exact types, the
direct terminal application of the public consumer, six supplier
origins, and the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`. The eight imported disk-cut source and object pairs
match the receipts accepted at `7a1767bb88`. Independent acceptance
of this new packet is pending.
