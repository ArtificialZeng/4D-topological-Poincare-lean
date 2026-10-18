# Actual contractible enclosing-core construction

This task owns only the core producer. DeepSeek retains downstream assembly of
an ambient homeomorphism engulfing a new finite 1-spine while fixing the core.
No expected homeomorphism or Newman certificate is a hypothesis here.

The geometric proof is source reuse from
DifferentialGeometry/Topology/Engulfing/CellEngulfing.lean:12–96,
exists_enclosing_core_with_connectivity. It takes the actual compact preimage
j⁻¹B, obtains a positive norm bound R, sets r=2R, e(x)=j(r x), and uses the
same actual image C=e''halfDisk. The proof of B⊂C, C⊂range j, compactness and
an actual point of range j outside C is unchanged. The auxiliary allCharts
instance contains the given open embedding as a chart while retaining old
chartAt; it does not change the metric or underlying topology.

The old ambient branch's homotopy equivalence to a sphere is replaced by
[ContractibleSpace M]. The helper contractible_half_disk_complement explicitly
constructs u:univ≃ₜM and uses u.contractibleSpace. It explicitly constructs
Cᶜ≃ₜuniv\\C, transports f through this homeomorphism, applies the existing
isChartDisk.nullhomotopic_sdiff_halfDisk_of_contractible (B:=univ), and
postcomposes with the inverse. The resulting composite is proved equal to f.
Thus nullhomotopy is in the literal actual complement, not only in M.
The inside branch reuses the original contractibility of range j and the
original nested-subtype homeomorphism without modification.

NewmanConnectivity ambient maps are spheres of dimension k≤p; inside maps
have k+1≤p. The hypothesis p+3≤n supplies k+2≤n in both uses of the punctured
cell theorem. For n4p1 the ambient requirements are S0 and S1, and the inside
requirement is S0. No p2/n4 claim is made.

The concrete fixture uses E4, j=id and the compact closed unit ball B. It
produces compact C containing B, NewmanConnectivity Cᶜ univ 1, 0∈C and an
actual point in Cᶜ. It witnesses consistency and nonemptiness for this core
producer. The downstream DS005 outside-small-cell edge calibration remains
DeepSeek's separate obligation; this fixture is not presented as that result.

An independent read-only semantic consultation confirmed these points and
found no semantic blocker. It performed no native kernel gate and is not the
independent formal acceptance of this source.

The first development source attempt used the wrong direction of
Homeomorph.contractibleSpace and failed only at that typeclass synthesis.
Both the full source and log are preserved. The corrected frozen150-line
source compiles with zero diagnostics and has native all-owned target7,
standard-three axioms and strict safety in development. Formal provenance
is separately rebuilt in the new independent prefix.
