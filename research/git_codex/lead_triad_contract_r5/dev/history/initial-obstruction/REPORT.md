# LEAD-CX-TRIAD-R5 report

Status: BLOCKED on a mathematical conflict in the requested geometry.
This package proves a diagnostic obstruction. It does not define or freeze
OneTriad5, construct a nonempty-side product, or adapt R4 to R5.
The original theorem `poincare_4d_topological` is INCOMPLETE.

## Exact proved results

Namespace: `Poincare4D.TriadContractR5.Obstruction`.
Source: `source/TriadR5SideObstruction.lean`.
`SideCutTransport` is explicitly a diagnostic subset of fields, not an R5
contract. It records the retained initial sublevel homeomorphism, interior
cut, upper height, transport endpoints, two preserved-side equations, side
product and upper endpoint compatibility, plus requested pointwise fixation.

1. `SideCutTransport.side_below_cut`: every final side point has height at
   most the initial interior cut.
2. `SideCutTransport.upper_endpoint`: a nonempty side has a point on upper.
3. `SideCutTransport.side_empty`: every term of the diagnostic field set
   has `side = empty`.
4. `SideCutTransport.not_nonempty`: consequently its side cannot be nonempty.
5. `product_compression_not_side_fixed`: for ANY type P and nonempty subset
   S, any map from P times unitInterval into the sublevel `time <= c`, c < 1,
   fails to be pointwise the identity on S times unitInterval. No topology,
   manifold, compactness or handle hypothesis is used for this last result.

The general obstruction uses old `RelativeLayer.side_eq` for both layers.
These are the intended preserved-side equations when handles attach away
from the side. The proof explicitly exposes these assumptions; no axiom
identifies new R5 fields with this diagnostic record. The no-handle product
obstruction also shows the conflict directly for identity characteristic
inclusions, without the stage-side equations.

The retained R4 equations are at R3 Target lines 147–169: the initial
homeomorphism lands below cuts(0), cuts(0) < 1, upper has height 1, and
initial_end is the composite characteristic inclusion. Extending initial_fixed
from lower to the entire propagated side forces height 1 <= cuts(0) < 1.
Changing the smooth model cannot resolve this elementary contradiction.

## Requested item status

| Item | Status |
| --- | --- |
| 1 PLAN.md | Written: field-by-field proposed diff, source printed pages/lines, lower-relative homology choice, blocker. It is not an accepted final interface. |
| 2 TriadContractR5Target.lean / TARGET_FREEZE.sha256 | Not produced or officially compiled; no inconsistent or weakened contract frozen. |
| 3 TriadR5Instances.lean | Not produced; no P selected. Nonempty vertical product sides are excluded by the literal side-fixation requirements above, independently of which smooth P is used. No boundary-zero theorem for an R5 instance is claimed. |
| 4 TriadR5Adapter.lean | Not produced; no R5 target to adapt into. Empty sides avoid this obstruction; impossibility of an empty-side adapter is NOT claimed. |
| 5 throwing audit / REPORT / HANDOFF | Diagnostic-only audit and documentation supplied. This audit does not certify a missing R5 contract or instance. |

## Verification

Only the supplied wrappers were used for Lean. Commands were run from this
scope. Lean version and full commands are pinned in environment/environment.json
and the official build receipts; no environment or dependency was rebuilt.

- `python3 environment/build.py TriadR5SideObstruction`: official attempt
  001, exit 0, no watchdog kill. Receipt: build/TriadR5SideObstruction-001.json.
- `python3 environment/build.py TriadR5Audit`: official attempt 001, exit 0,
  no watchdog kill. Receipt: build/TriadR5Audit-001.json. Official audit confirms
  the counts and allowed axioms below; also summarized in VERIFICATION.json.
- Probe 003 for the obstruction failed on a misspelled Set theorem name;
  004 passed after changing the proof to Set.ext. Audit probe 005 passed.
- Probe-run directory 002 is an empty driver setup failure: a scope-relative
  path was accidentally repeated inside the scope cwd. Lean did not launch;
  the file was then created at the correct in-scope path. It is preserved.
- Official failed Lean builds: 0. Failed Lean probes: obstruction 1, audit 0.
  No three-strike or fifteen-probe limit was reached.

The throwing audit checks the diagnostic record inventory and exact
side-empty theorem type, checks the existence of all five theorem constants,
and scans ALL owned declarations including generated declarations. It rejects
owned axioms, unsafe/partial implementations and implemented-by replacements.
It checks per-declaration transitive axioms and traverses the type/value,
inductive/constructor/recursor dependency closure, rejecting nonstandard axioms.
Probe results: 40 owned declarations; 5 named conclusions; 8,548 closure
constants; axioms exactly propext, Classical.choice, Quot.sound.

All writes stayed inside the assigned scope. No Git state commands, network,
sub-agents, installs, environment edits, cancellation-pair attempt or section
10 export were used. Existing frozen source and sources/ were read-only.
