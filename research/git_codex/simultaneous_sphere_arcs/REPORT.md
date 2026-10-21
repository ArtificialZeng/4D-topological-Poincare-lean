# Simultaneous sphere arcs — author completion report

Task: `CX-CODEX4-SIMULTANEOUS-SPHERE-ARCS`, reported authorization
`deb8b9a0d`. All new files are confined to this scope. No Git, model dispatch,
push, or edits to other authors' scopes were used.

## Actual results

**CP1 is proved.** `sphere_disjoint_network` constructs continuous injective
arcs on the actual `CleanSphereArcs.SphereTwo` for any finite index type and
any injective map of independently prescribed endpoints. Their entire ranges
are pairwise disjoint. `simultaneousSphereArcsTarget_holds` proves the frozen
target; `actualSphereNetworkConsumer` repeats its raw expanded statement.
There is no ambient homeomorphism, arc forest, freshness, or successful network
among the raw inputs.

The construction uses the existing generic ambient point-movement theorem
`DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_map_point_eqOn_compl`
on the complement of a finite set in the real plane. The actual rank inequality
is proved for `Plane = ℝ × ℝ`. An induction constructs finite point movement,
fixing protected finite points. Parallel horizontal segments are placed strictly
beyond all prescribed endpoint first coordinates, so their endpoints are fresh.
The constructed homeomorphism carries these segments to the required endpoints
and preserves disjointness of their whole ranges. A pole outside the finite
endpoint set and C3's actual punctured-sphere homeomorphism transport the network
back to the genuine unit sphere. No complement-connectivity claim for arbitrary
compact sets or closed loops is used.

**CP2 is proved.** `simultaneousSheetArcsTarget_holds` starts from the original
maps `f g : C(SphereTwo,V)`, their injectivity, finiteness of their actual common
image, and a fixed-point-free involution on that intersection. It chooses exactly
one representative per involution orbit and produces `CleanArcPair V` for each
representative. Every arc stays on its original sheet, has the prescribed original
endpoints, and has interior disjoint from the entire actual intersection. The
whole boundary unions are pairwise disjoint. `actualMatchedSheetsConsumer`
expands the original-sheet conclusion and the union-of-ranges disjointness.

The representative set is selected by a finite linear ordering. Its endpoint
map `R ⊕ R → actualIntersection` is proved bijective, ensuring that endpoints and
orbits are not duplicated. Endpoints are lifted through each original injective
map; CP1 gives one simultaneous network on each source sphere. In a disjoint
injective network, an enumerated endpoint can only occur on its own arc, at the
correct endpoint parameter. Since the endpoint enumeration covers the entire
actual intersection, this proves interior avoidance. Any cross-sheet equality
lies in that intersection, forcing the same arc index and the same endpoint
parameter. The four same-sheet/cross-sheet cases give disjoint whole boundary
unions. This does not independently repeat C3's one-pair construction.

## Compilation and safety receipts

Official Lean **4.35.0 Release**, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all twelve owned modules
through `environment/build.py`. The wrapper snapshots each source and environment,
records command and exit status, hashes source/log/object bytes, and monitors RSS
and time. No build was killed by the watchdog.

- `CP1.json`: actual sphere network, raw consumer, and **ALL12** gate.
- `CP2.json`: original-sheet Final, raw consumer, and **ALL19** final gate.
- `build/AuditSimultaneousSphereArcs-001.json` and `.log`: actual final audit.
- `verification.json`: machine-checked source, object, receipt, environment and
  dependency hashes and full attempt inventory.
- `MANIFEST.json`: delivered-file hashes.

The final gate enumerates all declarations from all ten mathematical/consumer
modules, including **2 generated helpers**, with **0 private declarations**.
It imports the first gate and checks current/imported gate modules as well;
both contain zero declarations. All 19 transitive axiom sets are contained in
`{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe or partial
declarations, and `implementedBy` are rejected. No `Boundaryless` hypothesis on
an ambient cobordism is introduced.

The target was frozen before proof compilation. Two syntax-only repairs handled
imported notation tokens and explicit coercions of the actual intersection into
a subtype; the successful frozen bytes are recorded in
`environment/target-freeze-003.json` and have not changed since.

All **6 failed attempts** are preserved: two target syntax attempts, two dependent
imports attempted before the target compiled, one row-coercion elaboration
failure, and one sum-constructor discrimination elaboration failure. Failed
snapshots printing `sorryAx` are failed elaborations, not delivered proof receipts;
the final source-bound gate rejects it. Two independent initial helper builds
overlapped despite the inherited sequential setting. They were rebuilt serially,
produced byte-identical objects, and remain fully recorded in
`environment/protocol-correction.json`. Final selected receipts use the serial
helper builds.

## Honest residual scope

Both assigned CP1/CP2 targets are discharged, with no temporary Core producer
left. The fixed-point-free involution is the task-permitted raw matching input;
this scope does not add an adapter from DS204's signed group-ring data.
It proves simultaneous continuous boundary arcs, not smooth or framed Whitney
disks, embedded or mutually disjoint disks, nullhomotopies, Whitney moves,
DET/Casson handles, geometric handle cancellation, a same-W product, or the
original Poincaré theorem. Compatibility with whisker/nullhomotopy choices is
separate downstream work.
