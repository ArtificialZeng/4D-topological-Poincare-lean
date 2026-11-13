# HA2b author report

Status: AUTHOR_VERIFIED — exact frozen R2 HA2b theorem PROVED and throwing audit PASSED.
The original `poincare_4d_topological` remains INCOMPLETE.

## Exact result

`Poincare4D.H1.Handle.handleGlueTarget_holds : handleGlueTarget U`
is defined in `source/HGMain.lean`. `HGMain-001.json` records official
Lean 4.35.0 exit 0. The only model-retraction assumption is HA2a, exactly
as required by the frozen target. The model is the original R2
`HandleModel`; no R2.1 smooth inverse is assumed.

The proof constructs all `HandleResultR2` fields: the exact model tail,
supplied closedness and neat frontier, equality outside O, nesting, core
absorption, actual parametrized cocores, and both stratum-preserving
strong deformation retractions of the actual trace. `PLAN.md` gives the
construction and the thin-edge continuity argument.

## Official evidence

Each row gives ALL official attempt exit codes in order. A failed attempt
is preserved with its source snapshot and log. No module exceeded three
attempts; all eighteen proof modules finish with exit 0 and unchanged
source hashes. Largest proof module: 149 lines (cap 400).

| Module | Lines | Attempt exits | Final receipt |
|---|---:|---|---|
| HGBasic | 124 | 1, 1, 0 | HGBasic-003.json |
| HGCocore | 108 | 1, 1, 0 | HGCocore-003.json |
| HGCocoreGlue | 149 | 1, 1, 0 | HGCocoreGlue-003.json |
| HGCocoreMap | 110 | 0 | HGCocoreMap-001.json |
| HGCocoreModel | 105 | 0 | HGCocoreModel-001.json |
| HGCocoreRadius | 72 | 1, 0 | HGCocoreRadius-002.json |
| HGCocoreSurj | 75 | 1, 0 | HGCocoreSurj-002.json |
| HGCoreGlue | 132 | 1, 1, 0 | HGCoreGlue-003.json |
| HGFrontier | 109 | 1, 0 | HGFrontier-002.json |
| HGGeometry | 112 | 1, 0 | HGGeometry-002.json |
| HGMain | 35 | 0 | HGMain-001.json |
| HGNewFrontier | 97 | 1, 0 | HGNewFrontier-002.json |
| HGOldFrontier | 139 | 1, 0 | HGOldFrontier-002.json |
| HGPaste | 109 | 1, 0 | HGPaste-002.json |
| HGResidual | 123 | 1, 0 | HGResidual-002.json |
| HGStrata | 57 | 0 | HGStrata-001.json |
| HGTransport | 99 | 1, 0 | HGTransport-002.json |
| HGZMap | 60 | 0 | HGZMap-001.json |

HGAudit-001 through HGAudit-017 all passed. Stage 17 covers 241 owned
declarations and 35498 constants in their transitive closure, using only
`propext`, `Classical.choice`, `Quot.sound`. The final HGAudit-018 adds
HGMain and checks the terminal theorem against the exact frozen R2 type
with a throwing definitional-equality check. HGAudit-018 finished with official exit 0: the exact frozen terminal type
passed; all 242 owned declarations and 35505 transitive closure constants
passed; the only axioms are `propext`, `Classical.choice`, `Quot.sound`.
The terminal theorem explicitly prints exactly those three axioms.
Current HGAudit source and object hashes match the successful receipt.

## Scope and limits

This is author verification, ready for Claude's review/integration.
HA2a, HA0, HA1 and the full Poincare theorem are not proved by this packet.
Frozen sources, environment, toolchains and configuration were read only;
all writes remain inside this assigned scope. No Git state changes,
network, installations or sub-agents were used. Only the official build
runner and approved probe runner invoked Lean.

`SOURCE_MANIFEST.json` binds the current proof sources to successful
receipts and objects. `CHECKPOINT_LOG.md` preserves per-module handoffs.
