# Status board of the lead (overwritten at every round; last update 2026-11-11, round 4)

Mode: lead-only (plan, brief, review, commit); workers prove. The original theorem `poincare_4d_topological` is
INCOMPLETE. Branch heads are the commits named here; `integration` has the α-side scopes up to (C′).

## Proved and accepted since the takeover's last ledger (`CURRENT.md` §5d)
| Item | Where | Evidence |
|---|---|---|
| H3 `idealHoleCone_holds`, (E′) `idealHoleE_holds`, reduction `idealStepThree_reduce` (conditional) | `claude/research/git_claude/ideal_step_three` | `agent/claude 6937bcf97`, `bd20ad07b`; audits pass |
| (C′) `idealHoleC_holds` | worker scope `codex-2/research/git_codex/lead_ideal_hole_c` | `agent/codex-2 5a6598778`; lead gate `AcceptIdealHoleC-001` (`agent/claude 9df00d031`) |
| `originalAccumulatedSphereQtMatchedWindowTarget_holds` (one bridge of stage C) | `codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window` | `agent/codex-desk 351c2163c`; receipts and audit line checked; no semantic review |
| `exists_chart_of_injOn_compact` (Mathlib-level) | `deepseek-2/research/git_deepseek/DS-LEAD-001-compact-injective-chart` | `agent/deepseek-2 8f6c7e939` |

## Frozen, reviewed, proof running
| Task | Scope | State |
|---|---|---|
| (M) `idealHoleMTarget` | `codex-3/…/lead_ideal_hole_m` | fibre formula done; model neighbourhood theorem compiled; transport and chart RUNNING |
| Adapter I2 (three targets + composed comparison) | `codex/…/lead_ideal_adapter` | review PASS/PASS_WITH_SCOPE (`agent/codex-4 8fa9a474d`); proofs RUNNING |
| Cap finger step and its iteration | `codex-desk/…/actual_original_accumulated_cap_finger_step` | review PASS/PASS_WITH_SCOPE (`agent/codex-desk 4d004ce00`); proofs RUNNING; the initial state is assumed |
| Compact assembly, Ambient relation, Ambient localization | targets `codex-2/…/lead_ideal_whole_model` (`54367ae20`), proofs `…/lead_ideal_whole_model_proofs` | review PASS/PASS_WITH_SCOPE (`d8f60adf9`); proofs RUNNING (the reviewer as prover) |

## Design (statements only), review running or pending
| Task | Scope | State |
|---|---|---|
| Standard-handle model: chart, type III cell, collar, `idealTheorem81Target` | `codex-2/…/lead_ideal_handle_model` | design RUNNING |
| §10 skeleton, revision 2; compact triad interface | `codex-4/…/lead_section10_skeleton`, `…/lead_triad_interface` (`b680846f9`) | review `LEAD-CX-REVIEW-TRIAD-R2` RUNNING |
| Threading contract and `CONSUMER_OF_ROWS_8_10.md` | `codex-3/…/lead_threading_contract` (`9a2fe1edd`) | review `LEAD-CX-REVIEW-THREADING` RUNNING |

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
