# Status board of the lead (overwritten at every round; last update 2026-11-11, round 6)

Mode: lead-only (plan, brief, review, commit); workers prove. The original theorem `poincare_4d_topological` is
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

## Frozen, reviewed, proof running
| Task | Scope | State |
|---|---|---|
| (M) `idealHoleMTarget` | `codex-3/…/lead_ideal_hole_m` | fibre formula done; model neighbourhood theorem compiled; transport and chart RUNNING |
| Cap finger step and its iteration | `codex-desk/…/actual_original_accumulated_cap_finger_step` | review PASS/PASS_WITH_SCOPE (`agent/codex-desk 4d004ce00`); proofs RUNNING; the initial state is assumed |

## Theorem 8.1 for the ideal design: frozen model, reviewed, obligations in proof
Model and statements: `codex-2/…/lead_ideal_handle_model` (`943ecd915`); review PASS_WITH_SCOPE, no major defect
(`agent/codex 23864cea9`). `idealTheorem81Target` follows from the proved Ambient statements, Step 3 and:
| Obligation | Worker scope | State |
|---|---|---|
| `annularSaturationTarget` | `codex/…/lead_handle_saturation` | RUNNING |
| `typeIIIFlatTarget` | `codex-4/…/lead_handle_flat_cell` | RUNNING |
| `handleQuotientTopologyTarget` | `codex-2/…/lead_handle_quotient_topology` | RUNNING |
| `ambientManifoldTarget` | `deepseek-3/…/DS-LEAD-002-ambient-manifold` (DeepSeek harness) | RUNNING |
| `majorantOpenRestrictionTarget` (hardest: needs a majorant shrinking principle) | `codex/…/lead_handle_majorant_restriction` | RUNNING (plan first) |
| `majorantTransportTarget`, `annularCollarGluingTarget`, `singleFlatCellCompletionTarget` | — | NOT dispatched yet (next free sessions) |
| `idealTheorem81ReductionTarget` | — | after the obligations |

## Design (statements only), review running or pending
| Task | Scope | State |
|---|---|---|
| Compact triad interface | `codex-4/…/lead_triad_interface` | revision 1 REJECTED by review (`274764b7d`: BLOCKER, compiled); revision 2 RUNNING (honest instances are now a deliverable) |
| §10 skeleton | `codex-4/…/lead_section10_skeleton` | revision 2 has a MAJOR defect (same review); revision 3 RUNNING |
| Threading contract and `CONSUMER_OF_ROWS_8_10.md` | `codex-3/…/lead_threading_contract` (`9a2fe1edd`) | reviewed (`c6c9b60be`): PASS_WITH_SCOPE / PASS; chain of 13 links to `RelativeOpenStandard P` with owners |
| Relative-collar endpoint and the official `ofCommonQuotient` adapter | `codex-3/…/lead_collar_endpoint` | RUNNING |
| Theorem 5.1 placement contract and the state of row 8 | `codex-3/…/lead_placement_contract` | RUNNING |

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
