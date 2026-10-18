# Retained unused construction

OuterAnnulus.lean and ExtendedPage.lean were completely compiled with official
Lean 4.35.0, with empty diagnostics, using the frozen round-four page sources.
The terminal runs were 12857 and 20298, both exit 0. Source snapshots and exact
commands are in evidence/. No independent audit or all-declaration axiom gate
is claimed for these two new files.

Root then found the older, stronger GeneratorSeifertSurface and
GeneratorWholeCompressionDisk chain. It already constructs an outer radial
annulus, exact tube intersections, and the entire compressed disk on the same
original finite filling. The reuse audit is in
../older_compression_reuse_audit/REPORT.md. These two newer parameterized
annulus/adjunction constructions are therefore parked, not integrated and
not counted as a new closed critical-path gap. No further work on this second
disk pipeline is scheduled. They are retained to preserve work rather than
discarded or falsely reported as new geometric progress.

The current Casson target is the actual old finiteSpanningDisk's ambient
local flatness/product neighborhood and the whole retained solid torus pair.
That work is assigned to casson_relative round6; the older disk chain's
independent review is assigned to older_compression_peer_review.
