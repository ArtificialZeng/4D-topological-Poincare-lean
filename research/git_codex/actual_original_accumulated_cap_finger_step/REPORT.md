# LEAD-CX-Q2 phase 2 report

Status: DONE — author compiled, source bound and throwing audits passed. Independent implementation review/lead acceptance remain pending. The frozen phase-1 files remain byte-identical.

The frozen raw step supplier `originalAccumulatedCapFingerStepTarget_holds` is proved. From an admissible cumulative state and a chosen remaining interior lens–cap mixed pair, it constructs the actual same-window compact cap finger and the complete next state, exact Pacc/Removed updates, exact cap self-pair/double-image/triple ledgers, native signed new pairs, and an exact one-element decrease of the mixed-pair ledger. It consumes one Q1 window and retains its same γ/B/U/A₂/Ewin.

**The decreasing set consists of remaining interior lens–cap mixed pairs. Each finger ADDS two physical cap double images and four ordered self-pairs.** This is not an embedding theorem. The literal consumer uses the unchanged frozen full-literal equivalence. The frozen iteration target is proved by finite induction with the step contract as its only geometric input: any valid initial state with n remaining mixed pairs admits n actual transitions to an empty mixed set and Removed = M₀.

**Initialization is assumed. No unconditional application to the original data is supplied.** `INITIAL_STATE.md` gives every initial field's existing generic/conditional supplier or exact NO SUPPLIER obligation on the same tuple. In particular, the corrected disk's regularity and lens self-pair finiteness have conditional suppliers and are not counted as wholly absent. The joint original mixed-position/sphere/exit binding remains open. A simultaneous final signed-chart ledger is not a field of the frozen state; no extra such corollary is claimed. The original four-dimensional topological Poincaré theorem remains INCOMPLETE.

## Implementation and consumption

- CapFingerTypes: minimal generic window record/read; imports only the needed Mathlib geometry/model/complex files.
- CapFingerWindow: one accepted Q1 invocation, output-to-input re-entry and same selected window. Long projections use shallow groups after the measured RCases bottleneck.
- CapFingerUpdate: one accumulated-room invocation; exact cumulative source/support/deletion identities and next-state ledger algebra.
- CapFingerFinish: the current-cap native clearance/ledger consumer, actual same-F witness transfer, all-source protected iff/germs, next-state assembly and exact ncard decrease.
- CapFingerCore and CapFingerMain: frozen raw supplier and full-literal consumer.
- CapFingerFiniteWalk: generic finite induction, adapted with attribution from independent reviewer ReviewInduction.lean. CapFingerIteration instantiates it at the exact frozen types and imports no implementation geometry.
- Four separate throwing audit gates check all owned declarations and their actual closure, exact frozen types/literal equivalence, actual provider origins and unique consumption through generated auxiliaries, then aggregate the checks. The aggregate verifies the meta-only gates export no unchecked declarations.

The named accepted native move itself consumes the actual compact clearance and generic double/signed-ledger suppliers, all origin checked; no historical-D cap theorem was applied as though D belonged to the current f. No second γ, B, U, A₂ or matched Ewin is chosen.

## Verification

Audit counts: {"owned": 105, "private": 0, "generated": 46, "closure": 94689, "suppliers": 13, "exact_targets": 3, "literals": 1}. Only `propext`, `Classical.choice`, `Quot.sound`; all owned and transitive closure declarations safe. All thirteen audited consuming edges have one consuming declaration, following generated proof/match auxiliaries; the binder also verifies a single source invocation per edge. The iteration's implementation does not consume the concrete geometric implementation internally: its step is a bound hypothesis.

Each module had a successful no-receipt probe before its official build; the official build and handoff update completed before the next module. Original Lean 4.35.0, exact unchanged 1740-entry LEAN_PATH, 8M heartbeats, 240 s and 8 GiB throughout. No dependency rebuild, environment repair, toolchain change, new model/sub-agent, Git mutation, external message, public push or write outside this scope. Independent raw review was read first; the implementation has not been independently reviewed or rebuilt.

`verification_binder.py` checks the original frozen files and all phase-1 evidence (except the expressly updated handoff, archived byte-identically), command/config hashes, snapshots, logs, final objects, first object resolution, supplier source commits/receipts, probe/build order, audit results and single source invocations. `PHASE2_VERIFICATION.json` preserves all attempt records and the exact provider bindings. The historical phase-1 VERIFICATION.json is unchanged.

## Every official receipt

| Receipt | Exit | Peak GiB |
|---|---:|---:|
| `CapFingerAudit-001.json` | 0 | 4.567 |
| `CapFingerAuditConsumption-001.json` | 0 | 4.646 |
| `CapFingerAuditContracts-001.json` | 0 | 4.598 |
| `CapFingerAuditOwned-001.json` | 0 | 5.177 |
| `CapFingerCore-001.json` | 0 | 4.598 |
| `CapFingerFinish-001.json` | 0 | 4.695 |
| `CapFingerFiniteWalk-001.json` | 0 | 1.479 |
| `CapFingerIteration-001.json` | 0 | 4.605 |
| `CapFingerMain-001.json` | 0 | 4.585 |
| `CapFingerTypes-001.json` | 0 | 2.486 |
| `CapFingerUpdate-001.json` | 0 | 4.613 |
| `CapFingerWindow-001.json` | 0 | 4.864 |
| `OriginalAccumulatedCapFingerIterationTarget-001.json` | 0 | 4.596 |
| `OriginalAccumulatedCapFingerStepLiteral-001.json` | 0 | 4.619 |
| `OriginalAccumulatedCapFingerStepTarget-001.json` | 0 | 4.62 |

Official failed counts per module: `{"OriginalAccumulatedCapFingerStepTarget": 0, "OriginalAccumulatedCapFingerStepLiteral": 0, "OriginalAccumulatedCapFingerIterationTarget": 0, "CapFingerTypes": 0, "CapFingerWindow": 0, "CapFingerUpdate": 0, "CapFingerFinish": 0, "CapFingerCore": 0, "CapFingerMain": 0, "CapFingerFiniteWalk": 0, "CapFingerIteration": 0, "CapFingerAuditOwned": 0, "CapFingerAuditContracts": 0, "CapFingerAuditConsumption": 0, "CapFingerAudit": 0}`.

## Every failed probe

- `CapFingerFinish-001`, exit 1: Set.ncard_sdiff_singleton_add_one attempted its default finite-set parameter before the following tactic. Passed the history/ledger finiteness proof explicitly. Log: `dev/probe/CapFingerFinish-001.log`.
- `CapFingerTypes-001`, exit 124: TIME_LIMIT at 240 s for combined window/move type interface; split interfaces. Log: `dev/probe/CapFingerTypes-001.log`.
- `CapFingerTypes-002`, exit 124: TIME_LIMIT at 240 s with original-state import; generalized the state output predicate. Log: `dev/probe/CapFingerTypes-002.log`.
- `CapFingerTypes-003`, exit 124: TIME_LIMIT at 240 s with project geometry imports; own-process stack sample located importModules/findOLean/stat. Replaced them by minimal Mathlib imports and generic lens/axis/source arguments. Log: `dev/probe/CapFingerTypes-003.log`.
- `CapFingerTypes-004`, exit 1: Missing half-space model definitions after import reduction; added Mathlib.Geometry.Manifold.Instances.Real. Log: `dev/probe/CapFingerTypes-004.log`.
- `CapFingerWindow-001`, exit 1: Reserved omega binder token; renamed it win. Log: `dev/probe/CapFingerWindow-001.log`.
- `CapFingerWindow-002`, exit 124: TIME_LIMIT at 240 s in the large projection consumer; reduced unused context and adjusted the existing transparency setting. Log: `dev/probe/CapFingerWindow-002.log`.
- `CapFingerWindow-003`, exit 124: TIME_LIMIT at 240 s; own-process stack sample located deep RCases/FVarSubst. Changed all long patterns to shallow five-field groups. Log: `dev/probe/CapFingerWindow-003.log`.
- `CapFingerWindow-004`, exit 1: Extra safety slot copied from the older second-finger matcher caused projection mismatch. Removed the slot to match the accepted Q1 target exactly. Log: `dev/probe/CapFingerWindow-004.log`.
- `CapFingerWindow-005`, exit 1: Middle-support compactness hPC shadowed cumulative Pacc compactness. Renamed the latter hPaccCompact. Log: `dev/probe/CapFingerWindow-005.log`.

Failed probe counts: `{"CapFingerFinish": 1, "CapFingerTypes": 4, "CapFingerWindow": 5}`. Guard hits: 5 (all retained in their own receipts/logs; no unchanged killed source was rerun). All failed sources, logs, objects that were produced, and own-process samples remain in dev/probe. No strike threshold was reached.

## Remaining work for the lead

Review/commit the scoped implementation and evidence. Use INITIAL_STATE.md to allocate the jointly bound initialization/mixed-position/exit packets; none was started here. Retain the distinction between conditional mixed-pair clearing, cap self-double creation and the still-unproved original theorem.
