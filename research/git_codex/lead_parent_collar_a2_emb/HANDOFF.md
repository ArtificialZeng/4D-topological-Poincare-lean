# Continuation 2 completed, 2026-11-16

Both requested theorems are proved and compiled in source/PCEGlue.lean.
Their enclosing namespace is Poincare4D.ParentCollarLead.PCE.

- continuousProduced_holds has exactly hJ : junctionSmallTarget as input.
- embProduced_of_inj has exactly hJ and hI : PCA2.FundamentalInjectivityProduced hJ.

## Official modules and audit

PCEPieces, PCEAgree, PCEPeriodic, PCEGlue and PCEAudit2 each passed official
attempt 001 with exit 0. Successful final probes were 035, 039, 040, 042 and 043.
All five new modules are at most 300 lines.

PCEAudit2 reports PASS across 12 proof modules, 129 owned declarations,
108 theorem constants including private/generated declarations and 59,799
closure constants. Both new targets use only propext, Classical.choice and
Quot.sound. The audit records existing library compiler overrides and rejects
owned overrides. Independent review of the continuation remains pending.

## Proof route

PCEPieces constructs continuous local/outside and CLOSED cone formulas,
including the zero-depth singular limit and port membership at the eta endpoint.
PCEAgree identifies these formulas with the actual map, extends the core trace,
and proves cone/local and cone/outside agreement on every shared point.
PCEPeriodic proves integer-shift invariance and agreement of outside phase 1
with false-cone phase 0. Two adjacent translated closed strips yield continuity
on the whole parent domain once the fundamental interval has been glued.
PCEGlue uses the exact Mathlib lemma ContinuousOn.union_of_isClosed on four
closed phase bands in the parent-domain subtype. The closed core is retained
inside those pieces. This discharges the accepted consumer's continuity input.

## Provenance and verification

Core trace arguments are adapted with attribution from the read-only
PCA2CoreCase9 source. Regularized polar conversion adapts
JunctionFormula.patchCoord_jLocal. Both adaptations are proved locally.
The accepted gate and commit supplied by the lead are AcceptPCollA2Emb and
867bca7b00. No new mathematical premise was introduced by this continuation.

Final source, snapshot, object, log and environment receipt hash checks passed
for all five new modules. Seventeen recorded supplier objects and six read-only
source references passed final hash readback. Evidence is in INPUTS2.json,
VERIFICATION2.json and build/*-001.json. REPORT.md contains the expanded route.

## Chronological earlier records

The first-packet gap and continuation-in-progress records below are historical.

---

# Continuation 2 active, 2026-11-16

Accepted gate AcceptPCollA2Emb, commit 867bca7b00. Current scope is whole-parent
continuity. The previous accepted modules and receipts are preserved.
PCEPieces, PCEAgree, PCEPeriodic, PCEGlue and PCEAudit2 are the new modules.
Current status is definition and endpoint verification, with no new theorem claim.

---

# LEAD-CX-PCOLL-A2-EMB handoff

## Final status

BLOCKED_ON_WHOLE_PARENT_CONTINUITY. Stopped with compiled partial results.
The requested theorem with inputs hJ and hI remains open.

The compiled consumer is
`Poincare4D.ParentCollarLead.PCE.embProduced_of_inj_of_continuous`.
Its exact inputs are hJ, hI and hC, where hC is
`Poincare4D.ParentCollarLead.PCE.ContinuousProduced hJ`.
See REPORT.md for the fully expanded quantifiers.

Steps 2 and 3 are complete and consumed by the window proof. Reflection
invariance of domain, actual block boundary charts, actual source-window
coordinates, width-1/2 window injectivity and the actual boundary law are all
connected. Whole-parent continuity is the sole added geometric input.
Step 1 has compiled continuity on the closed core, continuous regularized depth,
prepared negative-cone continuity and bounded interpolation at matching branches.

## PCEAudit and final verification

PCEAudit official attempt 001 exit 0, probe 024 exit 0.
Eight proof modules, 69 owned declarations, 59 theorem constants including
private/generated declarations, 59,631 closure constants. Transitive axioms
are propext, Classical.choice and Quot.sound. Imported compiler implementation
overrides are recorded in the audit and REPORT.md. Owned overrides are rejected.

All nine official builds used attempt 001 and exited 0. Final receipt checking
verified source, snapshot, object, log and environment hashes. INPUTS.json
records ten resolved external objects and ten read-only references. The ten
object hashes passed the final readback. Independent review remains pending.

One deprecated-name warning remains in PCEWindowGeometry. Some early discovery
outputs exceeded the requested 8 KB tool-output limit.

## Continuation for the lead

Prove ContinuousProduced by closed phase-piece extensions, branch agreement on
the closed core and interfaces, bounded interpolation at zero regularized depth,
and periodic endpoint agreement after phaseReduce. PCEInterpolation is a compiled
47-line Mathlib-level task with exact statement and hints in REPORT.md.

The product half-space reflection proof was adapted with attribution from the
existing local DifferentialGeometry source because its separate .olean was
missing. InvarianceOfDomainManifold imports successfully. The environment and
all other authors' scopes were accessed read-only throughout this task.

## Chronological work record

# LEAD-CX-PCOLL-A2-EMB

Task accepted 2026-11-16 under Claude lead. Only this scope is writable.

## Current state

Initial definition and dependency inspection in progress. No theorem claimed.
Official builds have not run. Existing Imp probe run 001 was supplied by lead.

## Intended deliverables

PCEContinuous, PCEHalfSpaceID, PCEBlockBoundary, PCEMain, PCEAudit,
PLAN.md and REPORT.md, with exact remaining assumptions and actual exit codes.

## Boundaries

A2 injectivity and smoothness scopes are read-only. Preserve all source,
environment, history and counters. Official Lean through supplied wrappers only,
240 seconds and 8 GiB. Three official attempts per module. No network or agents.

## PCEHalfSpaceID

Official attempt 001 exit 0. Probe 005 exit 0. Reflection proof adapted with
attribution from the existing DifferentialGeometry source. Importing
InvarianceOfDomainManifold succeeds. The separate HalfSpaceInvarianceOfDomain
object is missing at the first supplier overlay, so its proof was adapted here.
This establishes openness for maps between relative open product half-spaces
under continuity, injectivity and the exact boundary-height equivalence.
The manifold-chart localization and produced-map continuity still require work.
ChartImport probe 006 exit 0 confirms SBaseBlockChartsFamily is usable.

## PCEContinuous

Official attempt 001 exit 0, probe 010 exit 0. Proves continuity of regDepth
including zero depth, actual pieceMap on the entire closed core disk including
its rim, and the prepared negative polar cone. Whole-parent continuity remains
unproved. These statements alone do not imply it.

## PCEBlockBoundary

Official attempt 001 exit 0, probe 012 exit 0. Proves actual half-space charts
with the exact retained-boundary height-zero equivalence at every block point.
Boundary points use SBase charts. Interior points use canonical half charts.
No new manifold instance or geometric hypothesis was introduced.

## PCEHalfCoordinates

Official attempt 001 exit 0, probe 013 exit 0. Explicit homeomorphisms convert
H4 and the complex closed parent half-space to (R x R x R) x Ici 0.
These are coordinate rearrangements, with the parent depth sign reversed.

## PCEManifoldID

Official attempt 001 exit 0, probe 015 exit 0. Proves openness of images in an
arbitrary target covered by boundary-reading product half-space charts. The
proof localizes the reflection theorem to each target chart. No boundary-version
invariance-of-domain hypothesis is added.

## Work in progress

Window-coordinate localization and final continuity-conditional embedding
consumer are being probed. Whole-parent continuity remains the mathematical gap.

## PCEWindowGeometry

Official attempt 001 exit 0, probe 017 exit 0. The original phase-window domain
is explicitly homeomorphic to a relatively open product half-space domain.
Block charts are transported to that same product model. Reflection then yields
an open embedding for each continuous injective map with these boundary charts.
One deprecation warning remains for Set.mem_setOf_eq.

## PCEMain

Probe 019 exit 0. Official attempt 001 launched. The final consumer has the
explicit additional input ContinuousProduced hJ. It eliminates any independent
openness, inverse-readout or block-chart premise using the proved reflection,
actual boundary law and actual block charts. The requested two-input theorem
has not been proved.

PCEMain official attempt 001 exit 0. Its exact inputs are hJ, hI and hC.
No independent openness or half-space invariance-of-domain hypothesis remains.

## PCEInterpolation

Official attempt 001 exit 0, probe 021 exit 0. The 47-line self-contained
Mathlib-level module proves bounded interpolation continuity where branches
agree, including a relative/within-set form. This is available for the
zero-depth junction limit. It does not prove the needed branch identities.

## Continuation 2 PCEPieces

Probe 035 exit 0. Official attempt 001 started. The module supplies continuous
corrected local formulas, the singular cone limit by bounded interpolation,
continuity and membership on both CLOSED cones including eta, and continuous
block-valued local/outside formulas. Pointwise identification follows in PCEAgree.

PCEPieces official attempt 001 exit 0. Accepted prior modules remain in use.
PCEAgree is being probed for closed-core extensions, regularized polar/local
conversion, and identification of pieceMap with all four closed-piece formulas.

## Continuation 2 PCEAgree

Probe 039 exit 0, official attempt 001 exit 0. All four closed formulas equal
pieceMap, with explicit closed-core extension and regularized polar conversion.
Cone/local and cone/outside overlaps agree by these proved identities.
Core arguments retain attribution to the read-only PCA2CoreCase9 source.

## Continuation 2 PCEPeriodic

Probe 040 exit 0. Official attempt 001 started. Proves endpoint agreement of the
outside-at-1 and false-cone-at-0 formulas, invariance under every integer phase
shift, and continuity on the whole parent domain from continuity on [0,1].
The argument glues two adjacent translated closed strips around each point.

PCEPeriodic official attempt 001 exit 0. PCEGlue is being probed for the
four-piece finite closed cover and the two requested final theorems.

## Continuation 2 PCEGlue

Probe 042 exit 0, official attempt 001 exit 0. continuousProduced_holds now
proves whole-parent continuity from hJ alone. embProduced_of_inj has exactly
hJ and hI as its inputs. The finite gluing lemma used is
ContinuousOn.union_of_isClosed, applied on the parent-domain subtype.
PCEAudit2 is the pending cumulative verification step.
