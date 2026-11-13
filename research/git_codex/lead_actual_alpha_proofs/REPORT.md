# LEAD-CX-ALPHA-PROOFS report

Status DONE. All three frozen model targets are proved in namespace `Poincare4D.ActualAlphaDesign`.

## Delivered theorems

- `treePathDesignOf_holds : treePathDesignOfTarget` supplies a coherent-code witness and the universal readout for every coherent code. It constructs the six-step path design, nonempty path sets, separated disk families and `AdmissibleDesign` for every allowed radius function.
- `actualAlphaDesignQuotient_holds : actualAlphaDesignQuotientTarget` retains the inner seam, the selected code and the selected θ. The protected collar lies in the carrier, every α class meets the carrier, and the seam-inclusive design projection descends to an onto proper quotient map with the frozen representative and kernel equations.
- `actualAlphaRecognition_holds : actualAlphaRecognitionTarget` specializes `Poincare4D.IdealHandleModel.idealTheorem81_holds`. It supplies the metric quotient, the canonical relative homeomorphism, properness and relative majorant approximation for every metric α quotient, and the exact equation on each supplied collar parametrization.

These statements retain their frozen hypotheses, including coherence of the code and admissibility of the selected θ. The actual geometric association of a Casson tree with its selected code remains a separate task. The original theorem `poincare_4d_topological` remains INCOMPLETE.

## Proof modules

| Module | Construction |
| --- | --- |
| `ActualAlphaTree` | Split vertex paths at an arbitrary depth, use six-step prefix agreement for extensions, and apply `idealDiskSep_holds.2` for the disk data. |
| `ActualAlphaCarrierGeometry` | Recover chart height, exclude the lower hole face from the hole interior, separate hole images, and place the central frontier and protected collar in the carrier. |
| `ActualAlphaRepresentatives` | Send height-zero Wh pairs through the central α class. Move central interior points to the central frontier and hole interior points to the lower hole face. |
| `ActualAlphaDesignQuotient` | Descend by `Quot.lift`. Restrict the proper α quotient to the closed carrier, then use surjectivity and quotient-map cancellation to obtain the proper quotient on `DesignSpace`. |
| `ActualAlphaRecognition` | Extract the existing ideal theorem with the same θ. Use the constant positive majorant 1 to obtain the supplied collar equation. |

The descent proof also consumes the properness clause of `idealTheorem81_holds`. The frozen descent target is proved with its existing hypotheses.

## Official receipts

Each module was officially compiled before work proceeded to the next module. Every completed official build used Lean 4.35.0 through `python3 environment/build.py <Module>` and stayed within the supplied caps.

| Receipt | Exit code | Peak RSS in KiB |
| --- | --- | --- |
| `build/ActualAlphaTree-001.json` | 0 | 3670768 |
| `build/ActualAlphaCarrierGeometry-001.json` | 0 | 3673872 |
| `build/ActualAlphaRepresentatives-001.json` | 0 | 3798960 |
| `build/ActualAlphaDesignQuotient-001.json` | 0 | 3670752 |
| `build/ActualAlphaRecognition-001.json` | 0 | 3677392 |
| `build/AuditActualAlphaProofs-001.json` | 0 | 4303712 |

Every receipt's current source, source snapshot, log, object and environment hashes have been checked. Every watchdog field is null. There are zero failed official builds for each module.

## Probe ledger and interruption

| Probe | Exit code | Result |
| --- | --- | --- |
| `001-Imp` | 0 | Prepared import test supplied with the scope. |
| `002-ActualAlphaTree` | 1 | The successor rewrite did not match the index `m + (k + 1)`. Normalize it to `(m + k) + 1` with `change` before rewriting. |
| `003-ActualAlphaTree` | 0 | Corrected readout proof. |
| `004-ActualAlphaCarrierGeometry` | 0 | Carrier geometry. |
| `005-ActualAlphaRepresentatives` | 0 | Carrier representatives. |
| `006-ActualAlphaDesignQuotient` | 0 | Descent and properness. |
| `007-ActualAlphaRecognition` | 0 | Recognition specialization. |
| `008-AuditActualAlphaProofs` | 0 | Throwing audit. |

The usage-limit interruption left the first audit invocation with an empty log and source snapshot, without a JSON receipt or Lean diagnostic. Those files are preserved in `build/interrupted-usage-limit/`. After checking that the process had ended, the continuation completed the unfinished official audit with the probe-validated source. The completed receipt is `build/AuditActualAlphaProofs-001.json`.

## Audit

`AuditActualAlphaProofs` checks exact syntactic types against `mkConst` of each frozen target and checks each target's original module. It enumerates all 40 constants of the five mathematical modules through `env.header.moduleData[i]!.constNames`, including private and generated declarations. It rejects owned axioms, unsafe declarations, partial declarations, implemented-by overrides and any axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The audit explicitly resolves the transitive constant closure through declaration types, values, inductive constructors and recursor rules, throwing on every unknown constant. Its unknown-constant negative control passes. It walks all owned constants together and every delivered root independently.

| Closure | Constants |
| --- | --- |
| All owned declarations | 40110 |
| `treePathDesignOf_holds` | 24544 |
| `actualAlphaDesignQuotient_holds` | 39487 |
| `actualAlphaRecognition_holds` | 39427 |

The recognition closure contains `Poincare4D.IdealHandleModel.idealTheorem81_holds`, whose origin is checked as module `IdealTheorem81`. Each delivered root has exactly the three allowed axioms. The official audit prints `ACTUAL_ALPHA_EXACT_FROZEN_TYPES_SAFE_STD3_EXPLICIT_CLOSURE_PASS`.

## Files and retained boundaries

`ARTIFACTS.sha256` records all scoped artifacts, including source modules, probe files, logs, snapshots, objects, receipts, this report and `HANDOFF.md`. The manifest excludes itself and the unchanged prepared environment and probe runner. The three upstream frozen target files match their original `TARGET_FREEZE.sha256`. All writes were confined to this scope.
