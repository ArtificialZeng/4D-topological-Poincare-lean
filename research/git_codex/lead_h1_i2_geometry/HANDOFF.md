# CURRENT FINAL — continuation 3, LEAD-CX-H1-I2 (2026-11-16)

Candidate for Claude's review: the explicitly allowed single-hypothesis routing
reduction is PROVED. Unconditional routing/I2/original theorem remain OPEN.
ArcSiteLeaf belongs to another worker and was not worked on.

## Exact proved consumers
All names below have prefix Poincare4D.H1.Handle.H1I2.
- netInjectiveRouting_of_disjointPaths R :
    DisjointPaths U -> NetInjectiveRouting R
- networkLeaf_holds' R : DisjointPaths U -> NetworkLeaf R
- i2GeometryW_of_arc_disjointPaths R :
    ArcSiteLeaf U -> DisjointPaths U -> i2GeometryW R
There are NO other open inputs to the first two theorems. The hypotheses are
explicit; no unconditional netInjectiveRouting_holds claim is made.

## Sole remaining OWN frozen leaf
DisjointPaths U in source/H1I2R3DisjointPaths.lean, officially compiled and
pinned in STATEMENT_FREEZE.sha256. H1I2R3SPEC.md gives its exact statement.
It normalizes a GIVEN finite family of continuous physical-side paths in an
open support into finitely many pairwise disjoint exterior ArcRequests,
preserving their given endpoint connections in each side. It includes finite
cutting at the neat frontier as part of relative general position.
It contains NO OriginalRealization, Inv1, branch selection, uniform margin,
NetworkLeaf, NetInjectiveRouting, or pi0-injectivity conclusion. It is not
asserted to hold. Open support separation AFTER disjoint paths is proved.

## Discharged in continuation 3
- Uniform d=1 via sideRetract/control; side projection precedes frontier cutting.
- A common finite upper b>=h for every chosen finite family, using compactness
  of the path-image union and the actual R.exhaustion.
- neat_all_joined: every two points of arbitrary neat Inv1 X containing an
  upper tail are Joined in X, by a proper Euclidean-top exterior kernel.
- Local path connectivity of the literal bottom/top old tails, using the
  strata-preserving clamp and actual split retractions.
- Finite SIDE Joined-class representatives, using proper preimages of compact
  Fr X and the generic finite-components/compact-frontier theorem.
- Selection and connection of the finite representative pairs in the protected
  band; reaching old points from both new side graphs; both new sides become
  path connected under the frozen normalization input.
- All support bookkeeping and composition to the ORIGINAL frozen routing target.

## Verification
15 NEW modules (14 H1I2R3 mathematical modules plus H1I2Audit3): every official
-001 exit 0, each preceded by an identical-source exit-0 probe. ZERO new
official failures; no watchdog kills; every module <=300 lines.
H1I2Audit3-001 exit 0: 14 exact-type checks, 153 owned roots, 61,670 closure
constants, exactly propext/Classical.choice/Quot.sound. Excluded old modules
H1I2Arc/H1I2Network/H1I2Transfer remain unchanged, unimported and without oleans.
All 56 receipt hashes and 47 successful source/olean pairs verified. All four
statement-freeze entries intact. H1I2ModuleManifest3.json / H1I2R3ProbeFirst.json
contain the exact receipt/probe/hash index.

## Lead entry points
- source/H1I2R3Routing.lean: requested single-input routing/network consumers.
- source/H1I2R3DisjointPaths.lean and H1I2R3SPEC.md: exact frozen open leaf.
- source/H1I2R3Connected.lean: unconditional old-X Joined strengthening.
- source/H1I2R3SideFinite.lean / H1I2R3Representatives.lean: SIDE finite branches.
- REPORT.md: complete route, why side projection is needed, and proof details.
- build/H1I2Audit3-001.json and .log: final throwing audit.

All work stayed inside the assigned scope. No network, subagents, Git state
changes, environment edits, installations or writes to other workers' scopes.
No new dispatch or leadership decision follows from this handoff.

---

# Preserved earlier handoffs and chronological log

# CURRENT FINAL — continuation 2, LEAD-CX-H1-I2 (2026-11-16)

Proved candidate for Claude's review. Original theorem and unconditional I2
remain INCOMPLETE. Work stopped at the precise routing blocker below.
ArcSiteLeaf belongs to another worker and was NOT worked on.

## Newly proved unconditionally
- graphReplacementLeaf_holds : GraphReplacementLeaf U.
- componentTransferLeaf_holds_unconditional : ComponentTransferLeaf U.
- neat_locallyPathConnected N for arbitrary X and NeatFrontier U X, from the
  ACCEPTED compact level flow via a clamped-time local retraction.
- Components of arbitrary neat X are clopen. Inv1 provides Joined escape from
  any compact set in the SAME component.
- Fr X lies in the actual finite band, and only finitely many components of
  X intersect that band meet Fr X.
- Both physical end maps are surjective on Joined classes, for arbitrary neat
  Inv1 tails containing an upper tail, using R.control and both deformations.
- Finite path augmentation preserves Inv1 and both surjectivity clauses.
- Finitely many disjoint compact paths have disjoint open supports inside
  any prescribed open band containing them.

## Exact remaining own leaf
NetInjectiveRouting R, defined in source/H1I2NetRouting.lean and pinned in
STATEMENT_FREEZE.sha256: finitely many controlled disjoint request paths whose
augmented graph makes BOTH end maps injective. Inv1 and both surjectivity
clauses are theorems, not remaining routing inputs.

networkLeaf_of_injectiveRouting proves the ORIGINAL frozen NetworkLeaf R
from this exact proposition. No original frozen statement was edited/weakened.
Current compiled I2 status (all names Poincare4D.H1.Handle.H1I2):
i2GeometryW_of_arc_and_injectiveRouting R :
  ArcSiteLeaf U → NetInjectiveRouting R → i2GeometryW R.
A status theorem with ONLY ArcSiteLeaf was not obtained.

## Why routing is still open
Probe-only H1I2NetRoutingAttempt (064) could not construct the finite routing
family from the proved local/finite-component/surjectivity data and R.control.
Missing: finite controlled component connections, relative general position
and finite cutting at rho=c, followed by simultaneous two-end injectivity.
The existing 4D open-manifold finite-disjoint-arc source was inspected; it does
not directly supply that finite-cutting/routing conclusion. Disjoint supports
after disjoint paths are proved, and are no longer a missing supplier.
No further geometry attempt or dispatch is made from this handoff.

## Verification
17 NEW modules: all official -001 exit 0, all preceded by IDENTICAL-SOURCE
exit-0 probes. ZERO official failures in continuation 2.
H1I2Audit2-001: exit 0; 10 exact-type checks; 121 owned roots; 61,469 closure
constants; exactly propext/Classical.choice/Quot.sound. Explicitly rejects
imports of H1I2Arc/H1I2Network/H1I2Transfer; their sources remain unchanged
and their absent oleans remain absent. No watchdog kills.
All 41 historical/current receipt hashes and 32 successful source/olean pairs
verified; all three statement-freeze entries intact. New Local/Net modules
<=89 lines (bound 300); Audit2 140 lines.

## Lead entry points
- source/H1I2NetGraph.lean: CLOSED graph replacement and full transfer leaf.
- source/H1I2NetRouting.lean: exact open routing input and current I2 consumer.
- source/H1I2LocalNeat.lean: CLOSED arbitrary-neat-tail local path connectivity.
- source/H1I2NetSurjective.lean: CLOSED automatic two-end surjectivity.
- REPORT.md: mathematical proof outline, remaining geometric supplier, two
  standalone 40–70-line Mathlib tasks with exact statements and hints.
- H1I2ModuleManifest2.json / H1I2ProbeFirst2.json: receipt/probe/hash index.
- build/H1I2Audit2-001.json and .log: final throwing audit.

All writes stayed in the assigned scope. No network, subagents, environment
edits, Git mutations or modifications to other workers' tasks.

---

# Preserved previous handoff and chronological continuation log

# FINAL — LEAD-CX-H1-I2 (2026-11-16)

Partial results proved and audited; I2 and the original theorem remain OPEN.
Claude leads. All writes are confined to this task directory. No new dispatch.

## Proved
- H1I2Status: improveTargets_of_geometry, exactly the requested accepted-chain
  composition with only g2/g3/g4/g5/stagesMeetFrontier inputs.
- i2GeometryW_of_leaves and non-vacuous i2GeometryR2_of_leaves.
- Actual endpoint level collars, compact arbitrary-X frontier, finite-component
  Mathlib lemma, trace paths, actual closed-cover global core map.
- invUpTo_two_core_to_tail: Inv1 and both boundary pi0 bijections transfer
  unconditionally from the actual core graph to EVERY attaching handle result.
- componentTransferLeaf_of_graphReplacement and
  i2GeometryW_of_arc_network_graph. These reductions remain conditional.

## Exact remaining sufficient leaves
All names below are in Poincare4D.H1.Handle.H1I2.
1. ArcSiteLeaf U: actual smooth embedded transverse k=1 site from ArcRequest.
2. NetworkLeaf R: finite disjoint controlled path graph for arbitrary neat X.
3. GraphReplacementLeaf U: same-endpoint/placement core replacement preserves
   Inv1 and Inv2 of the path graph. The frozen ComponentTransferLeaf is reduced
   to this third leaf; its actual handle-result portion is proved.
See source/H1I2Statements.lean and source/H1I2GraphStatements.lean for all
quantifiers. Both files are pinned by STATEMENT_FREEZE.sha256 and unchanged.

## Official exits and stop reason
15 successful modules (including H1I2Audit), all attempt -001, exit 0.
H1I2Arc, H1I2Network, H1I2Transfer: each -001/-002/-003 exit 1/1/1.
All three per-leaf limits reached. No watchdog kill. Failed source snapshots
are preserved and have no olean; do not import them as proved modules.
H1I2Audit-001 passed exact types and transitive allowed-axiom checks: 66 owned
roots, 61,348 constants, exactly propext/Classical.choice/Quot.sound.
All receipt hashes, 15 successful source/olean pairs, source limits and both
statement freezes verified. H1I2ModuleManifest.json contains the receipt index.

## Files for the lead
- REPORT.md: precise results/open definitions, attempts, 43-line Mathlib task,
  source-line correction and execution deviation.
- PLAN.md: full quantifiers, construction and HandleSiteR2 suppliers.
- source/H1I2GraphReduction.lean: smallest sufficient compiled consumer.
- source/H1I2CoreTransfer.lean: unconditional core-to-handle-result theorem.
- build/H1I2Audit-001.json and .log: final throwing audit receipt and output.

## Earlier chronological handoff (preserved)

# LEAD-CX-H1-I2 handoff

Status: stopped at the assigned per-leaf strike limits, 2026-11-16. Claude leads; Codex is the assigned proof engineer.
Only this task directory is writable. No network, subagents, Git mutations, or environment edits.

## Scope
Prove the accepted-handle-chain H1 status theorem; plan and freeze I2 geometry leaves;
prove the reduction, attempt the highest-risk leaves first, and audit compiled results.
The original topological Poincare theorem remains incomplete.

## Verification
No task module compiled yet. Official build limit: three per module; probes first.
No mathematical result claimed yet.

## H1I2Status
Official build H1I2Status-001: exit 0; probe 004 exit 0.
`Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` composes all accepted
handle suppliers and improvement 1. All requested names were importable;
modelRetractTarget_holds is in namespace HM. No unconditional I2 claimed.
PLAN.md written before new Lean. Source line-number mismatch recorded there.

## H1I2Statements
Official H1I2Statements-001: exit 0 (unused-binder warning only); probe 005 exit 0.
STATEMENT_FREEZE.sha256 records the immutable three leaf definitions, ArcRequest
and Realizes. ArcSiteLeaf is first risk; NetworkLeaf and ComponentTransferLeaf
remain unproved. Each planned proof module has a 400-line limit.

## H1I2Reduction
Official H1I2Reduction-001: exit 0; probe 006 exit 0.
Compiled i2GeometryW_of_leaves and its non-vacuous i2GeometryR2 version.
Both are CONDITIONAL on exactly ArcSiteLeaf, NetworkLeaf, ComponentTransferLeaf.

## H1I2Prelim
Official H1I2Prelim-001: exit 0, probe 009 exit 0.
Proved: path images compact; range(path) intersect X is exactly its two endpoints;
finite networkGraph closed; InvUpTo 2 equivalent to Inv1 and Inv2; endpoint rho
values equal N.c; the off-level endpoint supplier hypothesis is impossible here.
These are prerequisites, not a proof of ArcSiteLeaf.

## H1I2Components
Official H1I2Components-001: exit 0, probe 010 exit 0.
Proved endComponents_of_pair_map: a continuous map back to an old tail, preserving
the boundary stratum, plus ambient and boundary joining paths transfers the two
Joined conditions of EndComponents. This does not yet construct the map from
retract_core or compare path graphs with core graphs.

## Arc attempt 1
H1I2Arc-001: exit 1 (probe 011 exit 1). The available regular-arc theorem
requires a Euclidean4 charted space; W U has the native five-dimensional model.
No false four-dimensional instance was introduced. Trying endpoint collars next.

## H1I2EndpointCollars
Official H1I2EndpointCollars-001: exit 0, probe 014 exit 0.
Actual endpoint compatible collars and collar_negative_exterior are proved.

## Arc leaf strike limit reached
H1I2Arc-001/-002/-003: exit 1/1/1, no watchdog kills.
Attempt 1 tested the existing four-dimensional supplier on W and exposed the
model mismatch. Attempt 2 supplied actual endpoint collars, but the global
embedded arc did not follow. Attempt 3 isolated the exact smooth core data
and fully elaborated the subsequent HandleSiteR2 constructor; only the
relative smooth embedded approximation remained open. Frozen ArcSiteLeaf is
unchanged. Stop this leaf at its prescribed limit; proceed to NetworkLeaf.

## H1I2CompactFrontier
Official H1I2CompactFrontier-001: exit 0; probe 018 exit 0.
For the literal arbitrary X of I2, the upper-tail inclusion implies compact
frontier (no replacement by an original stage). Finite path union compactness
also proved. Compactness alone does not provide open components or finite
component enumeration for the arbitrary neat subspace X.

## Network leaf strike limit reached
H1I2Network-001/-002/-003: exit 1/1/1, no watchdog kills.
Attempt 1 had the actual compact frontier and original-tail enumeration, but no
arbitrary-X network. Attempt 2 exposed the missing LocallyConnectedSpace X
supplier. Attempt 3 used N.regular at every frontier point and R.control, but
could not derive path-connected neat chart neighborhoods or the finite network.
Frozen NetworkLeaf is unchanged. Stop at limit and proceed to transfer.

## H1I2FiniteComponents
Official H1I2FiniteComponents-001: exit 0, probe 024 exit 0.
Self-contained 43-line Mathlib-only component enumeration result. Its local
connectivity and compact-meeting premises are explicit, not supplied for X.

## H1I2TracePaths
Official H1I2TracePaths-001: exit 0; probe 025 exit 0.
An arbitrary StratRetract gives an actual continuous endpoint map on its trace,
with JoinedIn paths staying in the trace and in each of its bottom/top strata.
Global gluing to X and graph replacement still need proof.

## H1I2CoreMap
Official H1I2CoreMap-001: exit 0; probe 029 exit 0.
Proved global_core_map: closed-cover pasting of the trace endpoint map and the
identity on X gives an actual continuous map on Y into X union cores, together
with ambient and bottom/top JoinedIn paths. This closes the global gluing
subproblem mentioned earlier. (One unused hypothesis warning.)

## H1I2Noncompact
Official H1I2Noncompact-001: exit 0; probe 032 exit 0.
A closed Inv1 subset C of Y prevents compact components in Y if every Y-point
is joined inside Y to C. The proof uses ambient connectedComponentIn, compact
images, closedness of C-components, and subtype compactness.

## H1I2CoreTransfer
Official H1I2CoreTransfer-001: exit 0; probe 033 exit 0.
Unconditionally proved Inv1, Inv2 and InvUpTo 2 transfer from X union ACTUAL
core disks to EVERY attaching handle result, including both boundary pi0 maps.
No geometric/path-network assumption is hidden in this theorem.

## H1I2GraphStatements
Official H1I2GraphStatements-001: exit 0; probe 034 exit 0.
GraphReplacementLeaf isolates the remaining part of ComponentTransferLeaf:
replace the disjoint requested path images by same-endpoint actual core disks
while preserving InvUpTo 2. This strengthens the precision of the open boundary;
none of the original frozen declarations was changed.

## H1I2GraphReduction
Official H1I2GraphReduction-001: exit 0; probe 036 exit 0.
Compiled componentTransferLeaf_of_graphReplacement and
i2GeometryW_of_arc_network_graph. The minimal remaining sufficient inputs are
ArcSiteLeaf U, NetworkLeaf R, GraphReplacementLeaf U.
The original ComponentTransferLeaf remains frozen and is now reduced to the
last of those inputs, with the actual handle-result part discharged.

## Transfer leaf strike limit reached
H1I2Transfer-001/-002/-003: exit 1/1/1, no watchdog kills.
The actual core-to-tail transfer was proved between attempts. The remaining
Inv1/Inv2 path-image-to-core-graph replacement is isolated as GraphReplacementLeaf.
No frozen declaration was weakened. The leaf's official budget is exhausted.

## H1I2Audit probe
Probe 038: exit 0, 79 s, peak RSS 4,909,328 KiB.
All five exact-type checks and all-owned declaration checks passed.
66 owned roots, 61,348 transitive constants, exactly standard axioms
propext/Classical.choice/Quot.sound. Official audit is now running.

## H1I2Audit — final official result
H1I2Audit-001: exit 0. All checks described above passed. REPORT.md and
H1I2ModuleManifest.json finalized after receipt/hash verification. Work stopped
at the assigned proof-leaf limits, with the three exact open inputs recorded.

# Continuation 2 — 2026-11-16, IN PROGRESS
Accepted reduction gate c5c8616aae. Work only on NetworkLeaf and graph transfer.
ArcSiteLeaf belongs to another worker; no arc work here. Preserve and never
import H1I2Arc/H1I2Network/H1I2Transfer. NEW: every source must pass probe
(exit 0) before any official build. New Local/Net modules <=300 lines.

## Continuation 2: H1I2LocalRetract
Probe 042 exit 0 BEFORE official H1I2LocalRetract-001 exit 0.
HasLocalRetraction implies LocallyPathConnectedSpace, proved via images of
path-connected neighbourhoods and the local identity section.

## Continuation 2: H1I2LocalNeat
Probe 044 exit 0 BEFORE official H1I2LocalNeat-001 exit 0.
Proved ambient_locallyPathConnected and neat_locallyPathConnected for arbitrary
N : NeatFrontier U X. Actual collar supplies a clamped-time local retraction;
no unprovided inverse/product field is assumed. This closes the previous
arbitrary-neat-tail local-path-connectivity blocker.

## Continuation 2: H1I2NetComponents
Probe 046 exit 0 BEFORE official H1I2NetComponents-001 exit 0.
Proved neat components clopen, same-component Joined escape outside any compact
set from Inv1, and finite components meeting a compact set in any open piece
of an arbitrary neat X. The latter includes the band pieces once their compact
frontier is represented in the subtype.

## Continuation 2: H1I2NetSurjective
Probe 048 exit 0 BEFORE official H1I2NetSurjective-001 exit 0.
Proved automatic Joined-class surjectivity for BOTH boundary ends of arbitrary
neat X with Inv1 and upper-tail inclusion. The sole InvUpTo-1 clause used is
Inv1 (no compact component); local path connectivity converts the connected
component escape into Joined, and R.control h keeps the deformation in X.

## Continuation 2: H1I2NetFrontier
Probe 049 exit 0 BEFORE official H1I2NetFrontier-001 exit 0.
For X above level m and containing the h-tail: Fr X lies in band m (h+1),
and only finitely many components of X intersect that band meet Fr X.
This is the literal arbitrary-X/band assertion requested in step (b).

## Continuation 2: H1I2NetGlue
Probe 051 exit 0 BEFORE official H1I2NetGlue-001 exit 0.
Proved finite closed-cover gluing and existence of a continuous endpoint-fixed
map from a compact Hausdorff set along a given path, via Urysohn. This concerns
only the graph replacement topology and does not construct any HandleSite.

## Continuation 2: H1I2NetAttachMaps and H1I2NetPairMaps
Probes 053/052 exit 0 BEFORE official -001 builds exit 0.
Proved maps on disjoint compact attachments paste to the identity on X, and
EndComponents passes across two pair maps with ambient/boundary composite paths.
No excluded failed module is imported.

## Continuation 2: H1I2NetComparison and H1I2NetInvariantMaps
Probes 054/055 exit 0 BEFORE official -001 builds exit 0.
Proved endpoint-preserving comparison maps of disjoint compact attachments
without requiring injective path parametrizations, and Inv1 preservation for
identity-on-X maps whose image meets every target component.

## Continuation 2: H1I2NetCoreFacts and H1I2NetComposite
Probes 057/058 exit 0 BEFORE official -001 builds exit 0.
Proved realized cores are compact/path connected, meet X at exactly the same
endpoints, and lie in the same uniform physical stratum as their requested paths.
Proved edgewise composite maps are joined to identity in the ambient graph and
each uniform stratum; EndComponents transfers across those maps.

## Continuation 2: H1I2NetGraph — TRANSFER CLOSED
Probe 060 exit 0 BEFORE official H1I2NetGraph-001 exit 0.
GraphReplacementLeaf U and ComponentTransferLeaf U are now UNCONDITIONALLY
proved. The proof uses two continuous edgewise maps fixing X, compact-edge
noncompactness preservation, and uniform-stratum composite paths for both pi0
maps. i2GeometryW_of_arc_network has ONLY ArcSiteLeaf U and NetworkLeaf R.
ArcSiteLeaf was not worked on. Network routing remains under investigation.

## Continuation 2: H1I2NetAugment, H1I2NetRouting, H1I2NetSupports
Probes 061/062/063 exit 0 BEFORE official -001 builds exit 0.
Finite path augmentation preserves Inv1 and both end-surjectivity clauses.
NetInjectiveRouting R isolates ONLY finite controlled simultaneous end-injectivity;
networkLeaf_of_injectiveRouting and i2GeometryW_of_arc_and_injectiveRouting are
compiled. Disjoint compact paths admit disjoint open supports in any open band,
proved separately from the geometrical task of making paths disjoint.

## Continuation 2: routing blocker and stopping boundary
Probe-only H1I2NetRoutingAttempt (064) exited 1; NO official build was made.
All official continuation-2 modules had prior exit-0 probes.
GraphReplacementLeaf and ComponentTransferLeaf are CLOSED.
NetworkLeaf remains reduced to NetInjectiveRouting R (pinned in the freeze).
Its finite controlled simultaneous boundary-injectivity path family is open.
Disjoint open supports are proved once the paths are disjoint. The existing
4D finite-disjoint-regular-arc supplier was read; it is for paths in an open
boundary manifold and does not directly supply the required finite cutting at
rho=c or the two-end component-routing construction. No missing supplier is
silently assumed. ArcSiteLeaf was untouched and belongs to the other worker.
Stop further geometry attempts here; complete Audit2/report/integrity only.

## Continuation 2 final official audit
H1I2Audit2-001 exit 0; all checks and integrity verification passed.
REPORT.md and the second manifest finalized. The precise routing blocker is
recorded above, and geometry work is stopped.

# Continuation 3 — IN PROGRESS (2026-11-16)
Lead gate AcceptH1I2Graph accepts graph replacement/full transfer/routing reduction.
Only target: NetInjectiveRouting R, then networkLeaf_holds'. Arc leaf untouched.
New modules <=300 lines. Same-source successful probe BEFORE every official build.
Old H1I2Arc/H1I2Network/H1I2Transfer stay excluded and unchanged.

## Continuation 3: H1I2R3SidePaths
Identical-source probe 067 exit 0 BEFORE official -001 exit 0.
Proved physical-side retraction, fixed-side property, level control, and
joined_side_above_level: OLD Joined pairs in X above level(m+1) project to
side paths above level m. This proves uniform depth d=1 for these paths.
A path already in X cannot be cut directly into outside pieces; the side
projection is a necessary preceding step.

## Continuation 3: H1I2R3FiniteBand
Probe 070 exit 0 BEFORE official -001 exit 0.
Any finite list of OLD Joined side pairs has projected side paths in ONE finite
band, lower depth d=1 and a common b>=h chosen by compactness of the finite
path-image union and the actual exhaustion. No uniform upper b is assumed.

## Continuation 3: H1I2R3Exterior
Probe 072 exit 0 BEFORE official -001 exit 0.
A positive-radius closed exterior in a normed real space of rank >1 is path
connected, as a radial image of the punctured space. This supports an actual
Euclidean-top-end kernel argument for arbitrary neat Inv1 tails.

## Continuation 3: H1I2R3LocalStrata, H1I2R3Pullback, H1I2R3Connected
Probes 074/075/076 exit 0 BEFORE official -001 builds exit 0.
The clamped local retraction preserves both physical strata. A split-embedding
pullback theorem supplies literal-side local retractions.
IMPORTANT strengthening: neat_all_joined R N Inv1 h upperTail is proved.
The proper Euclidean top end gives one path-connected exterior kernel in X;
each noncompact component escapes a controlling compact set and its top
deformation reaches that kernel inside X. Thus every two points of X are
Joined. No I2 or routing hypothesis is used.

## Continuation 3: H1I2R3SideLocal
Probe 077 exit 0 BEFORE official -001 exit 0.
The literal bottom and top preimages of arbitrary neat X are locally path
connected, via the strata-preserving clamp and the actual split retractions.
This addresses SIDE branches, not merely ambient branches.

## Continuation 3: H1I2R3FiniteFrontier
Probe 078 exit 0 BEFORE official -001 exit 0.
Generic finite-component theorem for a closed locally path-connected subset
of a connected space whose frontier lies in a compact set. Components missing
that compact set must be the entire ambient connected space; one extra
representative handles this case.

## Continuation 3: H1I2R3SideFinite, GenericBand, DisjointPaths, NetworkPaths
Probes 079/080/081/083 exit 0 BEFORE official -001 builds exit 0.
Both actual side tails have finitely many Joined-class representatives.
DisjointPaths U is now officially compiled and frozen: relative general
position/finite cutting of an ALREADY GIVEN finite side-path family in an open
set into disjoint exterior ArcRequests, preserving only those given endpoint
connections. It contains no R, Inv1, routing, margin or injectivity hypothesis.
requests_disjoint_supports proves open support separation afterwards.
Every new side graph point reaches an OLD side point; connected old side
points therefore imply connected full new side graphs.

## Continuation 3: H1I2R3Representatives and H1I2R3Routing
Probes 084/085 exit 0 BEFORE official -001 builds exit 0.
netInjectiveRouting_of_disjointPaths R : DisjointPaths U → NetInjectiveRouting R
is proved with NO other open input and uniform margin d=1.
networkLeaf_holds' R : DisjointPaths U → NetworkLeaf R is proved.
i2GeometryW_of_arc_disjointPaths R requires only the other worker's ArcSiteLeaf
and the frozen DisjointPaths input. Neither is asserted to hold here.
Finite branch representatives, connected old X, finite path selection, band
bound and support separation have ALL been discharged. The remaining input
only normalizes given finite side paths into disjoint exterior requests,
including finite cutting at the frontier. Audit3 is next.

## Continuation 3: audit probe
H1I2Audit3 probe 086 exit 0, 75 s, 4,936,224 KiB peak.
14 exact-type checks; 153 owned roots; 61,670 transitive constants; exactly
propext/Classical.choice/Quot.sound. Excluded old modules absent and no
unconditional netInjectiveRouting_holds/disjointPaths_holds imported.
Official Audit3 now running. All 14 R3 mathematical modules have verified
same-source successful probes BEFORE their official -001 exit-0 builds.

## Continuation 3 final audit and integrity
H1I2Audit3-001 exit 0. Same-source probe-first, all hash/freeze checks and
excluded-module checks passed. REPORT.md, H1I2R3SPEC.md and the third manifest
finalized. Single frozen geometric input DisjointPaths remains open.
