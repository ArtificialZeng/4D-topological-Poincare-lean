# Actual contractible enclosing core — author formal PASS

The new 150-line source proves
`ContractibleEnclosingCore.exists_contractible_enclosing_core_with_connectivity`.
Inputs are only an original metric n-manifold M with ContractibleSpace M,
p+3≤n, an actual open embedding j:E_n→M, and compact B⊂range j. It produces
an actual compact C, B⊂C⊂range j, and the literal
NewmanConnectivity Cᶜ (Subtype.val⁻¹range j) p. There is no hconn, hnewman,
expected H, fitted core, or ambient homotopy-sphere equivalence input.

Source SHA-256:
`96e59a23f7cb22d458b60ae36493d8971d9a4aae4df4d015d106df7198034ae9`.
Root recorded its stable development source commit as
`1f63e1fbf5ddb0036ae29a4105313803bedc4ef3`; this worker performed no Git action.
The source has not changed since that development interface handoff.

## Mathematics and exact source credit

The core geometry is reused from the original reference
CellEngulfing.lean:12–96, exists_enclosing_core_with_connectivity. In particular,
this retains the actual compact preimage of B, positive R, r=2R, chart disk
`e x=j(r x)`, and C=e''halfDisk n. The same proof establishes compactness,
B⊂C, C⊂range j and an actual point of range j outside C. The local allCharts
instance retains old chartAt and changes neither the metric nor the topology.

The changed ambient step is a proved helper,
`contractible_half_disk_complement`. It constructs univ≃ₜM explicitly and
transports ContractibleSpace M to the univ subtype. It explicitly identifies
the actual C-complement with univ\\C, applies the existing
`isChartDisk.nullhomotopic_sdiff_halfDisk_of_contractible` with Bset=univ,
and postcomposes the nullhomotopy with the inverse homeomorphism. The composed
map is proved equal to the original f. It never weakens complement
nullhomotopy to mere ambient nullhomotopy. The inside branch uses the same
contractible range-j argument and nested-subtype homeomorphism as the source.

The exact NewmanConnectivity quantifiers are ambient k≤p and inside k+1≤p;
p+3≤n implies the reused k+2≤n bound in both cases. The fixture
`actual_e4_unit_ball_core` uses n4p1, M=E4, j=id and B=closedBall(0,1).
It produces compact C containing that nonempty ball, the actual connectivity
conclusion, 0∈C and Cᶜ.Nonempty. This is an actual nonvacuity fixture for the
core producer. In n4p1, ambient requires S0/S1 and inside requires S0.

An independently delegated read-only semantic consultation found no blocker;
its precise scope is recorded in SEMANTIC_CONSULTATION.md. Independent native
peer acceptance is a separate pending task, not asserted by this author gate.

## Fresh source and dependency provenance

Official Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
The target and exactly 74 newly reached reference/native modules were built
from complete, locked source to initially absent outputs: 66 DifferentialGeometry
references plus 8 Mathlib sources, then target1. The complete dependency-first
source order is evidence02/source-order.json. This is a fresh75 gate, not a
claim that the large historical library was rebuilt.

All 75 source compilations exit0. The target has zero diagnostics. Of the
74 unchanged reference/native runs, 73 have zero diagnostics and one emits
one existing deprecation warning: PiecewiseAffineLipschitz.lean:106 uses
AffineMap.linearMap_vsub, whose suggested replacement is
AffineMap.linear_apply_vsub. The unchanged reference was preserved.

The actual native all-owned audit covers 1,933 declarations:
1,154 in the66 fresh DG modules + 772 in the8 fresh Mathlib modules + 7 in
the target. It includes 678 internal declarations, of which 314 are private;
there are1,255 ordinary public declarations. Target7 consists of3 public
mathematical declarations and4 generated internal proof declarations.
Enumeration uses actual native module ownership, not name prefixes. Each
owned declaration rejects custom axioms, unsafe/partial definitions and
implemented_by substitution; its transitive collectAxioms is restricted to
propext, Classical.choice and Quot.sound. All checks pass.

The actual loader has6,252 modules: fresh75 + old6,177 exact source/main pairs.
The old pairs are strictly bound to the previously frozen accepted canonical
index and the prior frozen corridor peer's inherited bank. Their30,733 native
companions are bound to frozen hashes as well. All43,179 controls are identical
before and after. Old paths are explicit per-file aliases, so each fresh
output was absent and no earlier target/reference object can be a fallback.
The final formal path contains no DeepSeek or development physical objects.
A supplementary lexical-source/physical-loader check is in postcheck.json.

The DeepSeek mixed overlay was used only to discover and test the narrow
source closure in development, with read-only before/after physical hashes.
It lacked a complete original source/main lock. Accordingly, the formal gate
rebuilt every actual module not backed by the accepted banks directly from
the original DG/Mathlib sources. No shared or DeepSeek cache/source was edited.
No unverified DeepSeek object was admitted as final proof provenance.

Fresh target object SHA-256:
`ae4b60653a0cc2ec172d8c002ad26a1d9f2cf76811a3c9e34992d1160a626a06`.
Raw formal verification SHA-256:
`3d260390898bf7cbb73857cb11a4d0dcd2ea1280749022c165e0a7cc368d2dad`.
The source/main/native companions, aliases, all-owned declarations, commands,
logs and frozen old-source snapshots are preserved under evidence02/.

## Preserved attempts and remaining scope

The first development source attempt used the wrong direction of the
Homeomorph.contractibleSpace method. Its complete source and failure log are
retained; the corrected150-line source then compiled without diagnostics.
The first formal setup attempt failed before compiling because the canonical
source mapper did not yet cover Batteries.Lean.HashMap. Its script, log and
partial output namespace remain intact; the corrected gate is evidence02/.
No failed attempt or historical evidence was deleted or overwritten.

There is no remaining mathematical input beyond the advertised hypotheses
for this core producer. DeepSeek retains the separate DS005 task to construct
actual ambient H, preserve original compact B, contain a new charted finite
1-spine and retain compact moved closure, together with its outside-small-cell
edge fixture. The current j=id core fixture does not claim that downstream
fixture. Arbitrary compact4D engulfing, prescribed corridors, global rays,
normal tubes, full S2/Poincare and native opposite-owner acceptance remain
outside this result. No Git, shared source/cache modification or agent
CLI/GUI control was performed.
