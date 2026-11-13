# LEAD-CX-TRIAD-R4 handoff

Status COMPLETE for the assigned statements-only packet, using L2's
missing-field alternative. Lead Claude. Original poincare_4d_topological
INCOMPLETE. A usable typed §10 adapter and nonempty-handle instances remain OPEN.

## Item status

1. COMPLETE. PLAN.md gives the field-by-field R3 diff and corner analysis.
2. COMPLETE. TriadContractR4Target.lean officially compiled and frozen by
   TARGET_FREEZE.sha256. Instances4.lean reuses R3's retained product
   projections. noHandles4 inhabits OneTriad4 for Sphere4 × unitInterval.
   noHandles4_boundary_zero proves its actual derived boundary is zero.
3. COMPLETE. CornerSanity4.lean officially compiled. cornerMap has an
   injective Euclidean derivative on the nonnegative quadrant off the
   common-normal corner. Its derivative at zero is noninjective.
   The exact R4 tangent projections require the off-corner premise,
   unavailable on Foot ∩ FreeFace. The full-free-face boundary equation
   is preserved. This is local corner sanity. Global nonempty-handle
   existence and global logical independence remain unproved.
4. COMPLETE via L2's field-list alternative. ADAPTER_GAPS.md lists exact
   old fields and the required same-source index, characteristic-map,
   orientation, incidence, class-lift and marked-tube comparisons.
   Section10AdapterTarget.lean pins the old CanonicalPresentationR3 and
   PresentationExportR3 Q types, states necessary SameSourceCarriers,
   and proves the old record still requires corner tangent injectivity.
   SECTION10_ADAPTER_FREEZE.sha256 freezes the module and gap list.
   The actual adapter remains OPEN. REPORT.md and the throwing AuditR4
   are complete. No cancelling-pair construction was attempted.

## Official evidence

All commands were python3 environment/build.py <Module> in this scope.
Every official build used Lean 4.35.0 under the prepared 240 s / 8 GiB caps.
Every official log is warning-free.

| Module | Receipt | Exit |
|---|---|---|
| TriadContractR4Target | build/TriadContractR4Target-001.json | 0 |
| Instances4 | build/Instances4-001.json | 0 |
| CornerSanity4 | build/CornerSanity4-001.json | 0 |
| Section10AdapterTarget | build/Section10AdapterTarget-001.json | 0 |
| AuditR4 | build/AuditR4-001.json | 0 |

The throwing audit checks 138 owned declarations, including private and
generated names, and 45,271 closure constants. Counts are 69 target,
21 instance, 16 corner and 32 adapter declarations. Audit module count 0.
Exact theorem and tangent-projection types, full R4 field inventory,
derived maps, owned safety, owned-axiom exclusion and the transitive
three-axiom boundary pass. Every closure lookup precedes cache use and
throws on an unknown constant. Axioms are exactly propext,
Classical.choice and Quot.sound.

VERIFICATION.json checks five current official receipts, nine resolved
supplier receipts, both freezes and the source token scan. Skeleton copies
of three interface objects match their original receipt-bound hashes.
FILES.sha256 fingerprints the final scope. R3 frozen source is unchanged.

## Attempt accounting

Official failures are zero for every module. Probe commands used only
python3 dev/probe/run.py dev/probe/X.lean [X.olean].

| Module | Successful Lean probes | Failed Lean probes | Other attempts |
|---|---|---|---|
| TriadContractR4Target | 003 | 0 | Wrapper 002 failed before Lean ran |
| Instances4 | 004 | 0 | — |
| CornerSanity4 | 010 | 005, 006, 008 | — |
| Section10AdapterTarget | 009 with warning, 012 warning-free | 011 | 007 interrupted without completion log |
| AuditR4 | 013 | 0 | — |

Run 001-Imp is the lead-prepared exit-0 import check. Wrapper 002's empty
directory is retained. Corner failures were elaboration repairs. Adapter
011 was a misplaced omit directive while removing a linter warning.
Even counting interrupted run 007 as a failed attempt gives two adapter
strikes, below the fifteen-probe cap. No strike limit was reached.

All writes stayed inside this scope. Environment/toolchain/configuration
files and supplier sources remained read-only. Git state, installations,
network and sub-agents were unused.

## Remaining mathematics

The §10 adapter requires the old full-corner fields, ambient realization
and exact transport comparisons listed in ADAPTER_GAPS.md. Actual B/X
chunk provenance, side-free relative gluing, B-to-tail basis identification,
H2 and the exchanged-boundary/intersection comparison remain OPEN.
The original theorem remains INCOMPLETE.
