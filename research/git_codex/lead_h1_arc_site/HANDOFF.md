# LEAD-CX-H1-ARC handoff

Status: continuation 2 conditional fallback delivered — E accepted, T OPEN, 2026-11-16. Claude leads; this scope only.
No network, subagents, state-changing Git, installs or environment edits.
Lean is run only through the supplied probe/build wrappers (240 s / 8 GiB).
Every module must have a successful probe before an official build; at most
three official builds per module. Modules are bounded by 300 lines.

Targets open: embeddedArcTarget, arcSiteLeaf_holds.
Initial work: inspect the exact I2 reduction and endpoint collars, verify
the proposed bump perturbation step before relying on it, then reachability.
No new theorem or target completion is claimed. Official builds: none.
The I2 workspace and all files outside this scope are read-only.

## ARCBump completed
Probe 006 exit 0; official ARCBump-001 exit 0, no watchdog kill.
Proves contraction-perturbation global bijectivity, continuous inverse,
invertible derivative, smooth inverse, and local_move with arbitrary ball
support and exact translation on its concentric half-radius ball.
No dimension-at-least-two premise is needed for these local results.
No target E or T proof is claimed. Next: punctured reachability.

## ARCMoves completed
Probe 008 exit 0; official ARCMoves-001 exit 0.
AmbientMove packages actual smooth homeomorphisms, support in O and identity
on a neighbourhood of p. Composition, inverses and preservation of O proved.
local_ambient_move and reachable_local prove genuine local orbit homogeneity
on O minus p, with the uniform-inverse argument at a limit point.
E and T remain open.

## ARCReach completed
Probe 010 exit 0; official ARCReach-001 exit 0.
propagate proves preconnected propagation of locally constant membership.
punctured_ball_preconnected uses the actual dimension hypothesis.
reach_joined proves global supported-smooth ambient orbit reachability from
a seed in an initial ball to every distinct endpoint joined to p in O.
This closes the topological core of route step 2, including the start point.
It is not yet an embedded arc with prescribed terminal tangent.

## ARCStatements frozen
Probe 011 exit 0; official ARCStatements-001 exit 0.
STATEMENT_FREEZE.sha256 records the exact officially compiled source.
Final form: positive constant c multiplying the exact start germ; terminal
derivative a positive multiple d of v. Both c,d positive, 0<b≤1.
The weaker terminal clause is explicitly authorized in the task and supplies
the required transversality sign by the derivative chain rule.
The dimension-one obstruction is documented in the definition comment.
The theorem asserting embeddedArcTarget E remains OPEN.

## ARCStart completed
Probe 013 exit 0; official ARCStart-001 exit 0.
embedded_arc_start constructs an actual globally C∞ map ℝ→E, injective
and immersed on [0,1], inside O, with the requested endpoints and a positive
scaled exact initial germ. No terminal direction is asserted by this theorem.
The only remaining Euclidean condition is the prescribed terminal tangent.

## ARCTurn attempt correction
Official ARCTurn-001 was mistakenly launched in the same orchestration call
as reading probe 016, before inspecting that failed result. It exited 1
(the same real-scalar instance mismatch); this was a procedural violation of
the probe-before-official rule. No theorem completion is claimed. One strike
is used; no further official build will run without an inspected exit-0 probe.

## ARCTurn completed
Probe 019 exit 0, inspected before official ARCTurn-002 exit 0.
local_tangent_move supplies small prescribed changes of a nonzero velocity
at q by actual smooth ambient maps fixing q, supported in O, and fixing a
neighbourhood of p. Construction: scalar bump times a linear functional,
then the same strict-contraction perturbation theorem.
ARCTurn official history: 001 exit 1; 002 exit 0; one strike remains.

## ARCEnd completed
Probe 021 exit 0; official ARCEnd-001 exit 0.
terminal_tangent_move proves transitivity on all nonzero tangent directions,
using local_tangent_move and connectedness of E minus zero.
embeddedArcTarget_holds proves the frozen Euclidean target, in the section
with CompleteSpace and Nontrivial E; the final interface/audit will check
that these are supplied from finite dimension and the dimension bound.
The terminal scalar is actually d=1. E is proved at this interface; T remains
open because a global relative manifold/exterior transport is not supplied.

## ARCSite completed (conditional)
Probe 023 exit 0; official ARCSite-001 exit 0.
exactArcCoreTarget is the literal exact-core input from the excluded third
I2 attempt. arcSiteLeaf_of_exactCore constructs the frozen HandleSiteR2
without changing its disk, attaching, stratum or transversality requirements.
This is only a conditional reduction. exactArcCoreTarget and ArcSiteLeaf U
remain OPEN; Euclidean endpoint movement does not establish relative
exterior avoidance at frontier endpoints in the manifold strata.

## ARCStraight completed
Probe 024 exit 0; official ARCStraight-001 exit 0.
straight_segment_instance proves the frozen conclusion directly with the
explicit affine segment, u=v=q-p and b=c=d=1.

## ARCFinal completed
Probe 026 exit 0; official ARCFinal-001 exit 0 (one style warning only).
ARC.Final.embeddedArcTarget_holds has exactly the finite-dimensional real
inner-product-space interface, with no external completeness/nontriviality
premises. The dimension bound supplies Nontrivial internally, and finite
dimension supplies completeness. This is the final Euclidean supplier.

## Audit probe and remaining stop boundary
Probe 028 exit 0 (80 s; peak RSS 4,728,784 KiB).
Exact public Euclidean and conditional site types PASS.
All 78 owned declarations, including private/generated declarations, PASS
flag checks and standard-three-axiom closure (47,562 constants).
No unexpected unconditional arcSiteLeaf_holds is present.
Official ARCAudit-001 is running; final result will be recorded below.
REPORT.md contains six exact proposed Mathlib-level sublemma interfaces
and proof hints (estimated 40–70-line local tasks) for manifold and relative
exterior transport/gluing. These are explicitly not proved claims.

Protocol note: the first broad read-only file inventory exceeded the output
cap. Subsequent tool outputs were bounded. The separate failed-probe/official
launch error for ARCTurn-001 is documented above. No files outside this
scope were changed; no Git state changes, network, installs, environment
edits or subagents were used.

## ARCAudit completed; final stop
Probe 028 exit 0; official ARCAudit-001 exit 0, no watchdog kill.
Official peak RSS 4,756,784 KiB. All 78 owned roots and their 47,562-constant
closure pass; only Quot.sound, Classical.choice, propext occur as axioms.
The public Euclidean type and the conditional site type pass exact checks.
An unconditional arcSiteLeaf_holds is absent.

### Official exit codes (all attempts)

| Module | Exit codes in attempt order |
|---|---|
| ARCAudit | 0 |
| ARCBump | 0 |
| ARCEnd | 0 |
| ARCFinal | 0 |
| ARCMoves | 0 |
| ARCReach | 0 |
| ARCSite | 0 |
| ARCStart | 0 |
| ARCStatements | 0 |
| ARCStraight | 0 |
| ARCTurn | 1, 0 |

All current source hashes match their successful latest official receipts.
All current successful sources match archived exit-zero probes. All eleven
modules have at most 300 lines; no module used more than three official builds.
The statement freeze hash matches. ARCManifest.json records this inventory.

### Unconditional result and exact remaining statements

PROVED: ARC.Final.embeddedArcTarget_holds : ARC.embeddedArcTarget E, with
only finite-dimensional real inner-product-space typeclasses. The target
itself assumes 2 ≤ finrank and allows a positive scaled straight start germ
and a positive prescribed terminal tangent; the proof takes terminal d=1.

OPEN: Poincare4D.H1.Handle.H1I2.exactArcCoreTarget U (full exact type in
source/ARCSite.lean and REPORT.md). Consequently the original frozen
Poincare4D.H1.Handle.H1I2.ArcSiteLeaf U remains OPEN. The proved conditional
arcSiteLeaf_of_exactCore retains every frozen requirement.

STOP REASON: no global relative manifold/exterior transport and two-collar
gluing supplier has been proved. A Euclidean arc inside an open support does
not ensure avoidance of X at all nonendpoint times. Existing endpoint
collars do not by themselves bridge several stratum charts or prove that
global relative embedding. No success premise has been silently supplied.
See REPORT.md for six precise bounded follow-up lemmas and proof hints.
No more work or leadership/task-allocation changes are performed.

## Continuation 2 start
Lead accepts E (AcceptH1ArcEuclid). New authorized route: supported stratum
moves of one seed, endpoint straightening, one null-set-avoiding connector.
Order: ARCEndStraight; frozen ARCTransportStatements; individual step proofs;
exact core assembly and arcSiteLeaf_holds, or an explicit named-statement
conditional reduction if individual proof steps cannot be closed.
Previously frozen/accepted source is preserved. Probe before every official
build; official builds are the three-per-module strikes. No stop merely on
an unresolved step. No network/subagents/Git state/environment edits.

## ARCCutoff completed (continuation 2)
Probe 031 exit 0; official ARCCutoff-001 exit 0.
cutoff_lipschitz proves a global Lipschitz bound for a cutoff product from
local Lipschitz/value bounds on its support. cutoff_smooth proves global
smoothness from smoothness on a neighbourhood of the cutoff's closed support.
These are new helpers for compact endpoint graph straightening.

## ARCJetExtension and ARCEndCoordinate completed
ARCJetExtension: probe 036 exit 0; official 001 exit 0. Smooth zero-first-jet
germs have globally smooth, ball-supported extensions with Lipschitz K<1.
ARCEndCoordinate: probe 037 exit 0; official 001 exit 0 (style warnings only).
endpoint_coordinate proves the scalar inverse, its derivative, smoothness on
one actual open interval, and both local inverse identities.

## ARCEndStraight completed (deliverable a)
Probe 041 exit 0; official ARCEndStraight-001 exit 0.
endpoint_graph_straightening proves a genuine smooth ambient homeomorphism
with smooth inverse, fixing q and identity off any prescribed ball around q.
On a smaller scalar interval it sends γ(η(s)) exactly to q+s•w. The scalar
coordinate η is smooth on that interval, η(0)=1, η'(0)=1, and is the local
inverse of ℓ(γ(t)-q). This discharges both new Euclidean sublemmas.

## ARCTransportStatements frozen (deliverable b)
Probe 044 exit 0; official 001 exit 0. Hash in ARC_TRANSPORT_FREEZE.sha256.
ChartMove is a homeomorphism of the stratum subtype, supported compactly
inside one exterior chart, with explicit Euclidean conjugacy and smooth/
immersion action laws in both directions. Finite composites are lists.
MoveTarget, ReachTarget, EndTarget, ConnectorTarget freeze steps 1,3,4,5.
SeedTarget, JoinedTipsTarget and AssemblyTarget make the additional collar,
path-component and one-junction gluing obligations explicit.

## ARCTransportMoves and ARCEndParam completed
ARCTransportMoves probe 045 / official 001 both exit 0. Finite composition,
inverses, exterior preservation, compact support and identity neighbourhoods
are proved. Smoothness, immersion and injectivity propagate through composites.
The actual chart-move producer MoveTarget is still a separate open statement.
ARCEndParam probe 046 / official 001 both exit 0. The stronger
endpoint_parameter_straightening gives φ(γ(t))=q+(t-1)•w near t=1,
with prescribed ball support and smooth inverse. This retains the original
seed parametrisation required by Prepared.straight.

## ARCTransportReach completed
Probe 049 / official 001 both exit 0. Topological propagation now works
on the stratum subtype without assuming a global metric or one chart.
reachTarget_of_joinedTips proves ReachTarget from JoinedTipsTarget; the only
other reach premise is the frozen local MoveTarget. The half-ball comparison
for the actual request path remains explicit as JoinedTipsTarget.

## ARCConnectorAvoidance completed
Probe 051 / official 001 both exit 0. connector_middle_avoidance proves
arbitrarily small tangential offsets outside the image of the forbidden
parameter map χ(s(t))⁻¹•y(t), by Hausdorff dimension ≤1. It covers all
nonzero-cutoff intersections. connector_regular proves every connector
is globally smooth, injective and immersed. Compact support/zero-cutoff
segments and actual target-chart assembly remain in ConnectorTarget.

## ARCTransportReduction completed
Probe 052 / official 001 both exit 0.
exactArcCoreTarget_of_transportTargets and arcSiteLeaf_of_transportTargets
consume MoveTarget, SeedTarget, JoinedTipsTarget, EndTarget, ConnectorTarget,
and AssemblyTarget. ReachTarget is supplied by reachTarget_of_joinedTips.
All six remaining geometric inputs are explicit; no unconditional T claimed.

## ARCSeedAxis completed
Probe 054 / official 001 both exit 0. collar_axis uses the actual HCLevelCollars
fflow, not an assumed chart: the negative-time axis is smooth on its collar
interval, injective by the exact height equation, exterior at positive time,
and preserves each side stratum. SeedTarget still needs extension to a global
Disk-1 seed and the full target collar product chart.

## ARCTransportGlue and ARCConnectorLocal completed
ARCTransportGlue probe 057 / official 001 both exit 0. smooth_glue works
directly into the actual W U, using a common smooth model on the two relevant
half-germs. injective_glue proves injectivity from separated branch images.
ARCConnectorLocal probe 058 / official 001 both exit 0. The offset-avoidance
argument now assumes only chart-local ContDiffOn on an arbitrary parameter
set. Compactness separates any excluded endpoint from an earlier curve piece,
and connector_cutoff constructs the required positive middle cutoff exactly.
The full AssemblyTarget and ConnectorTarget still include chart/model
conversion and their geometric support/germ obligations.

## Continuation 2 audit probe
Probe 059 exit 0 (75 s, peak RSS 4,740,272 KiB). All 285 owned
declarations in 23 mathematical modules and their 48,521-constant closure
pass the throwing gate; axioms are only Quot.sound, Classical.choice, propext.
The exact named-input conditional type, reach reduction and accepted E type
pass, and no unconditional arcSiteLeaf_holds is present.
Official ARCContinuationAudit-001 is running.

## Current six open producer statements (one line each)
MoveTarget U: finite chart-move laws proved; actual chart-supported move construction not supplied.
SeedTarget U: actual smooth/injective/exterior collar axes proved; global seed and target product chart not supplied.
JoinedTipsTarget U: stratum orbit propagation proved; actual request-path/collar half-ball comparison not supplied.
EndTarget U: compact Euclidean exact-parameter straightening proved; target-stratum chart action not supplied.
ConnectorTarget U: chart-local null-image avoidance, cutoff and compact separation proved; complete chart connector packaging not supplied.
AssemblyTarget U: native smooth gluing and injective gluing proved; matching rescalings and all Disk-1 core clauses not supplied.

These are precise frozen definitions, not newly asserted axioms. T is still
open. The requested explicit conditional fallback is compiled in
ARCTransportReduction. No module with a placeholder proof was submitted,
no new official attempt failed, and no artificial repeat/failure builds
were used to consume strike counters. The accepted E sources are unchanged.

## ARCContinuationAudit completed; continuation 2 delivery
Probe 059 exit 0; official ARCContinuationAudit-001 exit 0. Peak RSS
4,767,040 KiB. All 285 owned roots / 48,521 closure constants PASS, only
Quot.sound, Classical.choice, propext. Named conditional types PASS.
No unconditional arcSiteLeaf_holds is present.

### New modules and official exits

| Module | Official attempt and exit |
|---|---|
| ARCConnectorAvoidance | 001 → 0 |
| ARCConnectorLocal | 001 → 0 |
| ARCContinuationAudit | 001 → 0 |
| ARCCutoff | 001 → 0 |
| ARCEndCoordinate | 001 → 0 |
| ARCEndParam | 001 → 0 |
| ARCEndStraight | 001 → 0 |
| ARCJetExtension | 001 → 0 |
| ARCSeedAxis | 001 → 0 |
| ARCTransportGlue | 001 → 0 |
| ARCTransportMoves | 001 → 0 |
| ARCTransportReach | 001 → 0 |
| ARCTransportReduction | 001 → 0 |
| ARCTransportStatements | 001 → 0 |

Every current source matches its successful official source snapshot and an
archived successful probe. All 25 source modules are ≤300 lines, and official
attempt counts are ≤3. Both freeze hashes verify. All eleven continuation-1
source modules, including accepted E, are unchanged. No new protocol incident.
ARCManifest.json records the full table; old manifest/report are archived
inside this scope as ARCManifest_CONTINUATION1.json and
ARC_REPORT_CONTINUATION1.md.

### Main new theorem names
ARC.endpoint_coordinate
ARC.small_jet_extension
ARC.endpoint_graph_straightening
ARC.endpoint_parameter_straightening
ARC.connector_middle_avoidance_on
Poincare4D.H1.Handle.H1I2.ARCTransport.collar_axis
Poincare4D.H1.Handle.H1I2.ARCTransport.reachTarget_of_joinedTips
Poincare4D.H1.Handle.H1I2.ARCTransport.smooth_glue
Poincare4D.H1.Handle.H1I2.ARCTransport.injective_glue
Poincare4D.H1.Handle.H1I2.ARCTransport.exactArcCoreTarget_of_transportTargets
Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_transportTargets

### Exact remaining boundary
The six frozen producer statements above are still open, with the one-line
attempt record given above and in REPORT.md. ReachTarget itself is reduced
to JoinedTipsTarget (and its already frozen MoveTarget premise).
exactArcCoreTarget U and ArcSiteLeaf U remain unproved unconditionally.
The conditional fallback explicitly permitted in continuation 2 is delivered;
no success premise is silently supplied. All file changes are confined to
this scope. No Git state change, network, install, subagent or environment
edit was performed.
