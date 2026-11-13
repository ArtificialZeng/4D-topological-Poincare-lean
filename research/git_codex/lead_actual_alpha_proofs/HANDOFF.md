# LEAD-CX-ALPHA-PROOFS handoff

Status DONE. The three exact frozen model targets and the throwing audit are complete.

## Delivered roots

All roots are in namespace `Poincare4D.ActualAlphaDesign`.

- `treePathDesignOf_holds : treePathDesignOfTarget`
- `actualAlphaDesignQuotient_holds : actualAlphaDesignQuotientTarget`
- `actualAlphaRecognition_holds : actualAlphaRecognitionTarget`

The first result covers every coherent code with six-step readout and separated disk families. The descent retains the inner seam and the selected θ. Recognition consumes `idealTheorem81_holds` and fixes every supplied parametrization in the protected collar. The actual geometric association remains a separate task. The original theorem `poincare_4d_topological` remains INCOMPLETE.

## Official receipts

- `build/ActualAlphaTree-001.json` exit 0.
- `build/ActualAlphaCarrierGeometry-001.json` exit 0.
- `build/ActualAlphaRepresentatives-001.json` exit 0.
- `build/ActualAlphaDesignQuotient-001.json` exit 0.
- `build/ActualAlphaRecognition-001.json` exit 0.
- `build/AuditActualAlphaProofs-001.json` exit 0.

All six receipts match the current sources, snapshots, logs, objects and unchanged environment. The audit checks exact frozen types, target origins, all 40 owned declarations and the explicit constant closure of each root, rejects unknown constants, passes its negative control, and verifies consumption of `idealTheorem81_holds`.

## Failure counts

| Module | Failed official builds | Failed probes |
| --- | --- | --- |
| `ActualAlphaTree` | 0 | 1 |
| `ActualAlphaCarrierGeometry` | 0 | 0 |
| `ActualAlphaRepresentatives` | 0 | 0 |
| `ActualAlphaDesignQuotient` | 0 | 0 |
| `ActualAlphaRecognition` | 0 | 0 |
| `AuditActualAlphaProofs` | 0 | 0 |

The sole failed probe is `002-ActualAlphaTree`. An index normalization with `change` fixed the successor rewrite, and probe 003 passed. The initial audit invocation was interrupted by the Codex usage limit before a receipt was written. Its empty log and source snapshot are preserved in `build/interrupted-usage-limit/`. The continuation completed audit receipt 001 with exit 0. Every completed build has a null watchdog field.

## Source hashes

| File | SHA256 |
| --- | --- |
| `source/ActualAlphaCarrierGeometry.lean` | `bb4cf5a0238862f19b6be46b6282bd7ca9002066dd0767c8c0020e8451425894` |
| `source/ActualAlphaDesignQuotient.lean` | `f4aeea70f3ac0f8e3b8c10741c24af0760d3619957dedda4eefbe742d8756a13` |
| `source/ActualAlphaRecognition.lean` | `8ee1414d14f62dbe0ce3c652034a47e89f27928a77f6197f32ee9e15c9260ef1` |
| `source/ActualAlphaRepresentatives.lean` | `351bf16c64d7a48eeb266ad0665bd1c3b6400893e323ca7f350327e698920d4f` |
| `source/ActualAlphaTree.lean` | `ac2e47389ce22908e324886690deae56eca4f687e4b0e55e996042e5fed8a435` |
| `source/AuditActualAlphaProofs.lean` | `48ca6295e0a329d43bfe8ac62385ad47480e47857ecbd7696bb5c336ec39fcaa` |
| `REPORT.md` | `625661e03591a35638a59c8d5b92bb64b6e819b372385de1bd3e4e28923135f0` |

`ARTIFACTS.sha256` supplies hashes for every scoped artifact, including this handoff, the probe records, official receipts, source snapshots and compiled objects. It excludes its own self-hash and unchanged prepared environment/runner files.

## First reviewer checks

1. Check the universal coherent-code clause in `ActualAlphaTree`, including the six-step extension and disk-family construction for the supplied code.
2. Check the height-zero seam in `designWhGen_imp_alpha`, carrier representatives on hole and central frontiers, and descent properness with the same θ.
3. Check exact target types and original modules in `AuditActualAlphaProofs`, its independent unknown-constant walks and its use of the accepted ideal theorem.

## Open points

The assigned model-adapter targets have no remaining proof obligations. Geometric selection and realization of the actual code, the β-side identification and terminal Casson-handle assembly remain outside these model statements. No additional association hypothesis was added to the frozen descent target.
