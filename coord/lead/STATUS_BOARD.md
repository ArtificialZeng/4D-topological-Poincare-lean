# Status board of the lead (overwritten at every round; last update 2026-11-11, round 8, CLOSED at checkpoint 20261110T190249Z; nothing is running)

Mode: lead-only (plan, brief, review, commit); workers prove. **Stopped at a checkpoint on the human's instruction: restart guide `coord/resumptions/20261111-checkpoint/CHECKPOINT.md`.** The original theorem `poincare_4d_topological` is
INCOMPLETE. Branch heads are the commits named here; `integration` has the α-side scopes up to (C′).

## Proved and accepted since the takeover's last ledger (`CURRENT.md` §5d)
| Item | Where | Evidence |
|---|---|---|
| H3 `idealHoleCone_holds`, (E′) `idealHoleE_holds`, reduction `idealStepThree_reduce` (conditional) | `claude/research/git_claude/ideal_step_three` | `agent/claude 6937bcf97`, `bd20ad07b`; audits pass |
| (C′) `idealHoleC_holds` | worker scope `codex-2/research/git_codex/lead_ideal_hole_c` | `agent/codex-2 5a6598778`; lead gate `AcceptIdealHoleC-001` (`agent/claude 9df00d031`) |
| `originalAccumulatedSphereQtMatchedWindowTarget_holds` (one bridge of stage C) | `codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window` | `agent/codex-desk 351c2163c`; receipts and audit line checked; no semantic review |
| `exists_chart_of_injOn_compact` (Mathlib-level) | `deepseek-2/research/git_deepseek/DS-LEAD-001-compact-injective-chart` | `agent/deepseek-2 8f6c7e939` |
| Adapter I2: `oneStepAdapter_holds`, `treePathDesign_holds`, `treeTubeAdapter_holds`, `decompositionAdapter_holds`, `actualIdealRootComparison_holds` (3D root comparison only) | worker scope `codex/research/git_codex/lead_ideal_adapter` | `agent/codex 865f16f5f`; lead gate `lead_accept/AcceptIdealAdapter` (`agent/claude de81728e1`) |
| `idealCompactAssembly_holds`, `idealAmbientRelation_holds`, `idealAmbientLocalization_holds` (on `Ambient`; Step 3 an explicit hypothesis of the first and third) | worker scope `codex-2/research/git_codex/lead_ideal_whole_model_proofs` | `agent/codex-2 9a8af8de3`; lead gate `lead_accept/AcceptIdealWholeModel` (`agent/claude 8cef83ba8`) |

## Closed in the last round
| Item | Scope | Evidence |
|---|---|---|
| (M) `idealHoleM_holds` | `codex-3/…/lead_ideal_hole_m` (`6666a1e6c`) | lead gate `AcceptIdealHoleM` |
| **Step 3 `idealStepThree_holds`** | `claude/research/git_claude/ideal_step_three` (`agent/claude 921588205`) | `AuditIdealStepThree-001` |
| Cap finger step and finite iteration (conditional on the initial state; 14 fields without supplier) | `codex-desk/…/actual_original_accumulated_cap_finger_step` (`7310d6ade`) | lead gate `AcceptCapFingerStep` |

## Theorem 8.1 for the ideal design: frozen model, reviewed, obligations
Model and statements: `codex-2/…/lead_ideal_handle_model` (`943ecd915`); review PASS_WITH_SCOPE, no major defect
(`agent/codex 23864cea9`). `idealTheorem81Target` follows from the proved Ambient statements, Step 3 and eight
obligations. Seven are proved and accepted by the lead's gates (`claude/research/git_claude/lead_accept/`):
| Obligation | Worker scope and commit | Lead gate |
|---|---|---|
| `ambientManifoldTarget` | `deepseek-3/…/DS-LEAD-002-ambient-manifold` (`e49f812be`, DeepSeek harness) | `AcceptAmbientManifold` |
| `typeIIIFlatTarget` | `codex-4/…/lead_handle_flat_cell` (`5e899525d`) | `AcceptHandleFlatCell` |
| `annularSaturationTarget` | `codex/…/lead_handle_saturation` (`0e49c246d`) | `AcceptHandleSaturation` |
| `handleQuotientTopologyTarget` | `codex-2/…/lead_handle_quotient_topology` (`15469b198`) | `AcceptHandleQuotientTopology` |
| `majorantTransportTarget`, `annularCollarGluingTarget` | `codex-2/…/lead_handle_majorant_gluing` (`4a1596ae8`) | `AcceptHandleMajorantGluing` |
| `singleFlatCellCompletionTarget` | `codex-desk/…/lead_handle_cell_completion` (`4c0fe608a`) | `AcceptHandleCellCompletion` |

NOT provable as frozen: `majorantOpenRestrictionTarget` is equivalent (proved, `agent/codex 26346a715`) to the general
majorant shrinking principle (Freedman 7.3) for arbitrary proper quotient maps of 4-manifolds, which needs a
deformation theorem the project does not have. Lead decision: replace its one use (the Ambient quotient restricted
to the annular domain) by an application-specific statement `annularMajorantTarget` and a revised reduction
`idealTheorem81ReductionR2Target`; both are FROZEN in `codex/…/lead_handle_annular_majorant` (`38a62a8e0`), UNPROVED and UNREVIEWED; next: independent review,
then proofs. RISK: elements may accumulate at the frontier of the annular domain.

## Design (statements only)
| Task | Scope | State |
|---|---|---|
| Compact triad interface | `codex-4/…/lead_triad_interface` | revision 1 REJECTED by review; revision 2 BLOCKED (`b1f7873cc`: honest instances not constructed); PARKED by the lead |
| §10 skeleton | `codex-4/…/lead_section10_skeleton` | revision 3 committed (`e4f944f96`), not re-reviewed; H1–H6 DESIGN-OPEN |
| Threading contract and `CONSUMER_OF_ROWS_8_10.md` | `codex-3/…/lead_threading_contract` (`9a2fe1edd`) | reviewed (`c6c9b60be`) |
| Relative-collar endpoint, `ofCommonQuotient` adapter (proved, elementary) | `codex-3/…/lead_collar_endpoint` (`c37ecd26b`) | reviewed (`agent/codex-2 d93745dad`): interfaces PASS_WITH_SCOPE, adapters PASS |
| Theorem 5.1 placement contract, `ROW8_STATE.md` | `codex-3/…/lead_placement_contract` (`07ffa4285`) | reviewed (same record): **BLOCKER** (frontier taken in an ambient with boundary) and two MAJOR findings; the projection PASS; must be revised and re-frozen |

## Known gaps without an owner (do not report as planned work)
- The heightwise branch comparison between the ideal 4D design and the actual Casson design (adapter review,
  finding 1); the β side (row 8: controlled reembedding, `OpenCassonPlacement`, `ControlledSBPlacement`).
- `RelativeOpenStandard P` (row 10's final consumer: the open Casson space is the standard open handle relative to
  the prescribed collar): the chain from the α/β approximation statements to it is being written by the threading
  review.
- H1–H6 of §10 as theorems (improved ends, blueprint, Whitney towers, deferred Whitney isotopy, chunk products);
  block charts onto the marked product `P × unitInterval`; the initial state of the cap finger iteration.

Briefs: `TASK.md` in each scope; dispatch logs and follow-ups:
`claude/research/git_claude/top_down_skeleton/dispatch/<task>/`. Resume a session with its thread id (first line of
its `events.jsonl`): `codex exec resume --dangerously-bypass-approvals-and-sandbox -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' --json -o … <thread> - < PROMPT.md`.
