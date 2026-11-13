# LEAD-CX-TRIAD-R3b handoff

Status PARTIAL. No further process is running for this task.
The original `poincare_4d_topological` remains INCOMPLETE.

## Finished items

- Item 1 DONE. The original no-handle product data remain unchanged.
- Item 2 PARTIAL. The two reported derivative goals are fixed. The module
  proves the smooth factor-sphere calculation in S² × S² and local oriented
  incidence 1. The actual five-dimensional cancelling-handle quotients,
  face/regularization maps and their singular-homology comparison are OPEN.
  These missing constructions block a cancelling-pair `OneTriad` term.
  Item 3 continued with item 1, following the brief's fallback.
- Item 3 DONE for the delivered side-free contract and no-handle instance.
  `TriadContractR3Target.lean` is officially compiled and frozen by
  `TARGET_FREEZE.sha256`. `Instances.lean` supplies `ProductInstance.noHandles`.
  It describes one compact smooth five-triad with actual characteristic
  attachments, regular-cut smooth collars/transports, actual singular
  homology and tied marks. The side-free scope was chosen for this instance.
  An original ambient Morse-exhaustion producer remains outside this term.
- Item 4 DONE. Official throwing audit passes. `REPORT.md` records exact
  proved statements, scope decisions and missing cancelling-pair fields.

## Official receipts

All five current sources, snapshots, objects, logs and environment bindings
were verified against their receipts. Every official attempt exited 0.
The official runner retained the prepared 240-second / 8-GiB caps.

| Module | Receipt | Exit | Failed official builds |
|---|---|---:|---:|
| InstanceNoHandles | `build/InstanceNoHandles-001.json` | 0 | 0 |
| InstanceOnePair | `build/InstanceOnePair-001.json` | 0 | 0 |
| TriadContractR3Target | `build/TriadContractR3Target-001.json` | 0 | 0 |
| Instances | `build/Instances-001.json` | 0 | 0 |
| AuditR3 | `build/AuditR3-001.json` | 0 | 0 |

## Throwing audit and negative checks

The official audit checks exact anchor types and all 548 owned declarations,
including private/generated constants. Counts are 97 / 35 / 314 / 102 for
the four mathematical modules. The audit module has zero owned declarations.
All are safe with no owned axioms and only `propext`, `Classical.choice`,
`Quot.sound` transitively. Its explicit multi-root closure walk checked
46,391 constants. It looks up every encountered name and throws on unknown
constants. It includes types, theorem/opaque/definition bodies, mutual
inductives, constructors and recursor rules. The visited cache reuses
previously checked closures. `collectAxioms` is also checked independently.

Probe 033 `RejectedVacuity` exits 1 as EXPECTED. All four diagnostics are
semantic field/type failures for derived-boundary erasure, derived-trace
erasure, arbitrary homology substitution and a predecessor same-point
identification. Probe 034 `PositiveGuards` exits 0 and includes the actual
predecessor contradiction and nonempty characteristic traces per label.
Audit probes 032 and 035 both exit 0.

## Failed-probe counts

| Module | Failed probes | Runs |
|---|---:|---|
| NoHandlesApi | 1 | 002 |
| InstanceNoHandles | 4 | 003–006 |
| InstanceOnePair | 4 | 008–011, including the lead's 011 |
| TriadContractR3Target | 4 | 013, 015, 028, 029 |
| RegularDerivative | 3 | 014, 016, 018, final proof incorporated into Instances |
| Instances | 4 | 019–022 |
| RegularCollar | 1 | 023, then 025 passed |
| RejectedVacuity | 1 expected | 033 |
| AuditR3 | 0 | 032 and 035 passed |
| PositiveGuards | 0 | 034 passed |

No module reached its failed-build or failed-probe limit. No watchdog kill
occurred. The full cancelling-pair construction remains the mathematical
residual in item 2. No user input is needed to inspect the delivered terms.

## Current source SHA-256

| Module | SHA-256 |
|---|---|
| AuditR3 | `88a3751e2dcfa169f89c505d86fa69e284b42032c6ea864c5661e37fe74cf410` |
| InstanceNoHandles | `2cf044f6cb258600112cd27be8087116c34624d369a2b36a94ee00acaf3465b5` |
| InstanceOnePair | `4d8ed4b1c3b178ee8dfdec6444724aa0b9e2427be9f7952ceabd109582e80640` |
| Instances | `9fdb50a4e8b8ad8fbdedaaee706ab76cf68d324f671e863c6a909407d2743c42` |
| TriadContractR3Target | `e25817ffb0f7a35e430a1464265488115e0b48ec4447e015e59172b76ea1c249` |

`FILES.sha256` lists every regular file in this scope except the manifest
itself, including this handoff, source snapshots, receipts and probe logs.
All previous work and failed-run evidence are preserved. Writes stayed
inside the assigned scope. No environment edits, Git state changes,
network calls, installations or sub-agents were used.
