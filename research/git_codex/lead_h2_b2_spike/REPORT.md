# B2S continuation 2 — funded programme checkpoint

Lead: Claude. Original four-dimensional topological Poincaré theorem INCOMPLETE.
The earlier NO-GO concerned existing libraries and is superseded by the lead's
funding decision. No funded producer B2S1–B2S8 is proved in this packet yet.
There are compiled statement interfaces, a conditional reduction, sanity results,
and substantive local polynomial and radial-circle core lemmas.

## Item 0 — complete, no environment repair

ENV_NOTE.md records the breadth-first shortest chain of eight edges from the
one affected inventory root, the relative cancellation assembly theorem, to
`Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws`.
`RebasePackage.olean` and `Radius.olean` on the frozen path mention the name.
The defining marked-tube `RadiusTarget.lean:63` and its object EXIST, but the
frozen path resolves RadiusTarget to the unrelated corner-radius scope.
This is an observed module-name collision. The other nine inventory roots do
not reach that name. No environment/source/object repair was attempted.
All new successful declarations avoid the affected root and dangling name;
the final throwing audit checks this transitively.

## Item 1 — statements frozen, precise reduction boundary

STATEMENT_FREEZE.sha256 pins:

- source/B2SData.lean: actual RelTriad/native cylinder data, smooth prescribed
  face/side collar and reference field, MorseState, joint support, native strip
  pair, pi1/component inputs, RelativeMorse23 and literal consumer/bridge.
- source/B2SLocalStatements.lean: B2S4 local compact birth with the explicit cubic
  blend, exact critical points/indices/trajectory; B2S5Disk and B2S5Extend, with
  the lead's disk/radius route and a concrete countable smooth-curve obstacle cover.
- source/B2SStatements.lean: B2S1/2/3/6/7/8; OneCrossing has actual native flow,
  unique orbit, regular-level stable/unstable pieces and tangent complement.
  B2S8Reverse and B2S8Eliminate are separate producers.

A preliminary freeze was strengthened before delivery to control the field as
well as the function outside one support. The old hash list is preserved as
B2S-STATEMENT_FREEZE-pre-support.sha256; the CURRENT freeze matches Data-003,
LocalStatements-002 and Statements-001 source hashes. No theorem was accepted
against a silently weakened support condition.

The 42-line B2SReduce.lean proves `b2_of_leaves` to RelativeMorse23 from the
funded leaves plus Pi1Data. `consumer_of_leaves` reaches the literal frozen
ChunkMorse consumer with the additional PresentationBridge premise.
**No reduction from these eight leaves ALONE to the literal consumer is proved.**
That consumer already contains B3's handle presentation/OneTriad51 and its own
height. This is a semantic missing producer, not a line-budget overflow.

Two further input adapters remain explicit and unproved: A3 actual smooth chunk
and collars -> BoundaryData (including reference height/field), and B1 -> Pi1Data
(including component-to-face paths). Consequently the statement packet is a
library interface freeze, not a complete decomposition of actual B2 from the
original frozen A3/B1 inputs. Their production must not be silently assumed.
PROOF_DAG.md records these gaps and all eight producer dependencies.

B2SSanity.lean checks identity transitions including field support, zero-critical
outputs for ordering/elimination, and absence of cancellation pairs when the
critical set is empty. It constructs an ambient identity extension when the
boundary circle is already standard. These zero-critical tests take an existing
MorseState as input; no concrete actual A3 chunk/zero-critical state is built.
Local birth has no zero-critical output instance, since it creates two points.
B2SDiskCore additionally proves the standard coordinate disk's rings injective.
Probe 042 rejects the false variant that positive-radius birth points coincide;
BirthCore's compiled `birth_points_distinct` supplies the mathematical refutation.

## Item 2 — actual results and exact stops

B2S4 first:

- B2SBirthCore: explicit model stationary vector zeros, critical values, distinct
  points and their strict height ordering.
- B2SBirthDerivative: actual Fréchet derivative and exact critical set of the
  unblended cubic suspension, plus smoothness.
- B2SBirthHessian: second derivative and exact weighted-squares Hessian.
- B2SBirthIndex: actual project `morseIndex` equals 2 at +r and 3 at -r, r>0.
- B2SBirthPatch: derivative of the blended height, core/exterior identities and
  the exact directional derivative certificate sufficient for noncriticality.

All five modules compile officially, each on its first official attempt.
**Full B2S4/LocalBirth remains open.** Its compact-gluing module B2SBirthAnnulus
used exactly three official attempts, all exit 1; no object exists. Attempt 1
stopped at local constancy and critical-set control; attempt 2 introduced a flat
core but retained a continuity elaboration problem and the critical-set goal;
attempt 3 corrected incidental errors and isolated one unsolved slope inequality
on the cutoff annulus. The final goal and qualifications are in PROOF_DAG.md and
build/B2SBirthAnnulus-003.log. This is a sufficient scalar certificate, not a
proved property of an arbitrary bump, and not asserted necessary for noncriticality.
The module is not imported by successful code. Nondegeneracy, global unique
model orbit, and gluing their geometry into the full LocalBirth record also remain.

Then Euclidean B2S5 core:

B2SDiskCore proves that excluding equal-radius double points makes every positive
concentric circle injective. It allows double points at different radii, and
proves the standard planar disk sanity case. **It does not produce a generic
immersed disk** or prove B2S5Disk/ambient extension. Probe 047 confirms GPLRegular
is unavailable on the frozen path; filesystem resolution also omits GPLSupported.
Their author objects were not copied or appended. This prevents direct reuse of
the requested chart GP modules under current boundaries; it does not imply that
making the imports available will itself prove the generic-disk theorem.

## Item 3 — DAG, worker targets and throwing audit

PROOF_DAG.md gives leaf sizes, dependencies, exact output, existing ancestor
names/paths and the B3/input gaps. B2SWorkerTargets.lean compiles five explicit
Prop-valued bounded helper targets (no proof claims): flat core cutoff,
nondegeneracy, explicit connecting orbit existence, finite radial-gap stability,
and joint-support composition. Exact statements and hints are in the DAG;
40–70-line budgets are estimates, not measured proofs. No worker is dispatched.

B2SAudit-001 exits 0: **12 modules, all 380 owned/private/generated declarations,
41,972 constants in their closure, only propext/Classical.choice/Quot.sound**.
It throws on unknown constants, owned axioms/replacement implementations,
unsafe/partial declarations, nonstandard axioms, wrong Prop-valued producer
kinds, missing modules, and the affected assembly/dangling name in any closure.
It excludes the failed Annulus and old failing InventoryAudit modules; neither
is represented as newly verified. No new axiom or forbidden proof shortcut was used.

## Official exits, resources, provenance

Twenty official builds: **17 exit 0, three exit 1**, no watchdog kill.
All source modules are <=125 lines; proof modules are <=72 lines, the failed
Annulus attempt 87 lines, audit 67 lines. Every official build had a prior probe.
The wrappers enforce 240 seconds / 8 GiB per Lean process. No dependency rebuild,
network, agent, Git state change, installation, environment edit or foreign write.

- B2SData: 001/002/003 -> 0/0/0 (cap reached; no further build in this run).
- B2SLocalStatements: 001/002 -> 0/0.
- B2SStatements, B2SReduce: 001 -> 0 each.
- B2SSanity: 001/002 -> 0/0.
- B2SBirthCore/Derivative/Hessian/Index/Patch: 001 -> 0 each.
- B2SBirthAnnulus: 001/002/003 -> 1/1/1 (stop limit reached).
- B2SDiskCore, B2SWorkerTargets, B2SAudit: 001 -> 0 each.

B2SReduce's receipt contains one unused-section-variable warning, with no proof
warning or kernel error. The final audit and the other latest successful builds
are clean. B2S-CONTINUATION2-VERIFICATION.json records receipt/source/freeze checks;
all latest source hashes match receipts, all freeze hashes match, the forbidden
declaration scan is empty and the failed module has no object. FILES.sha256 pins
the authored packet. Historical continuation-1 report and handoff/progress text
are retained under B2S-prefixed archive filenames.
