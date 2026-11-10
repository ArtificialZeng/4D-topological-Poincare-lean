# Checkpoint 20261110T190249Z — restart guide (lead: Claude)

The human asked on 2026-11-11 to stop after the running round, to archive a checkpoint that is easy to restart
from, and to push the progress to the private GitHub repository. Nothing is running. No worker task is in flight.
**The original theorem `poincare_4d_topological` is INCOMPLETE.**

## 1. Restart in five steps
1. Read `CLAUDE.md` of the worktree `/Users/zeng/Lean4D-worktrees/claude` (it loads
   `integration/coord/resumptions/20261110-claude-lead/CURRENT.md`, whose §0 points here).
2. Read this file, then `integration/coord/lead/STATUS_BOARD.md` (the same facts as tables).
3. Mode: the human's instruction of 2026-11-10 late evening stands — the lead plans, prepares scopes, writes briefs,
   accepts and commits; workers (Codex CLI `gpt-6.1-sol` ultra, DeepSeek harness) prove. Rules and launch commands: §6.
4. Start with the queue of §5, top to bottom. Every item names the scope, the frozen files and the session to
   resume.
5. Before trusting any scope: `shasum -a 256 -c TARGET_FREEZE.sha256` in it, and re-run the lead's gate
   (`claude/research/git_claude/lead_accept/<Gate>/`, `python3 environment/build.py <Gate>`).

## 2. Where the state is
| Branch | Head at the checkpoint |
|---|---|
| `integration` | the commit that contains this file |
| `agent/claude` | `9215882052` |
| `agent/codex` | `38a62a8e07` |
| `agent/codex-2` | `d93745dad5` |
| `agent/codex-3` | `6666a1e6c2` |
| `agent/codex-4` | `e4f944f96e` |
| `agent/codex-desk` | `7310d6ade9` |
| `agent/deepseek-2` | `8f6c7e939c` |
| `agent/deepseek-3` | `e49f812be5` |

GitHub (private; SSH with the machine's key; HTTPS has no stored credential):
`git@github.com:ArtificialZeng/4D-topological-Poincare-lean.git`. This checkpoint is pushed, without force and without
touching the remote `main`, as `checkpoint-history/20261110T190249Z/branches/<branch>` for the nine branches above and as
`claude/latest-checkpoint-20261110` (= `integration`). Verify: `git ls-remote <remote> | grep 20261110T190249Z`.
Not in Git: the uncommitted work-in-progress files of earlier Codex sessions in the worktrees `codex` (about 2050
files) and `codex-desk` (about 280 files), left untouched as before; the lead's session scratchpad (its tools are
copied to `claude/research/git_claude/top_down_skeleton/dispatch/tools/`).

## 3. Proved and accepted (official Lean 4.35.0; axioms `propext`, `Classical.choice`, `Quot.sound`)
Lead's gates: `claude/research/git_claude/lead_accept/<Gate>` (exact frozen type, worker constants safe and on the
standard axioms). Worker proof texts were not read line by line; acceptance is by frozen target, receipts and gate.
| Result | Scope | Gate |
|---|---|---|
| Freedman §8 Steps 1–2, Lemma 8.1, §6 for the ideal path design (before this round) | `claude/research/git_claude/ideal_*` | own audits |
| **Step 3: `idealStepThree_holds`** (every hole image has a star-like chart) | `claude/research/git_claude/ideal_step_three` (`IdealStepThree`, `AuditIdealStepThree`) | own audit |
| H1 `idealHoles_holds`, H2 `branchWh_holds`, H3 `idealHoleCone_holds`, (E′) `idealHoleE_holds`, `idealStepThree_reduce` | same scope (lead's proofs) | own audits |
| (C′) `idealHoleC_holds` | `codex-2/research/git_codex/lead_ideal_hole_c` | `AcceptIdealHoleC` (in `ideal_step_three`) |
| (M) `idealHoleM_holds` | `codex-3/research/git_codex/lead_ideal_hole_m` | `AcceptIdealHoleM` |
| Adapter I2 (3D root comparison): `oneStepAdapter_holds`, `treePathDesign_holds`, `treeTubeAdapter_holds`, `decompositionAdapter_holds`, `actualIdealRootComparison_holds` | `codex/research/git_codex/lead_ideal_adapter` | `AcceptIdealAdapter` |
| On `Ambient`: `idealCompactAssembly_holds`, `idealAmbientRelation_holds`, `idealAmbientLocalization_holds` (the first and third take `idealStepThreeTarget` as an explicit hypothesis, now supplied by `idealStepThree_holds`; nobody has compiled that one-line instantiation yet) | `codex-2/research/git_codex/lead_ideal_whole_model_proofs` | `AcceptIdealWholeModel` |
| Seven of the eight obligations of the ideal Theorem 8.1: `ambientManifold_holds` (DeepSeek), `typeIIIFlat_holds`, `annularSaturation_holds`, `handleQuotientTopology_holds`, `majorantTransport_holds`, `annularCollarGluing_holds`, `singleFlatCellCompletion_holds` | `deepseek-3/…/DS-LEAD-002-ambient-manifold`, `codex-4/…/lead_handle_flat_cell`, `codex/…/lead_handle_saturation`, `codex-2/…/lead_handle_quotient_topology`, `codex-2/…/lead_handle_majorant_gluing`, `codex-desk/…/lead_handle_cell_completion` | `AcceptAmbientManifold`, `AcceptHandleFlatCell`, `AcceptHandleSaturation`, `AcceptHandleQuotientTopology`, `AcceptHandleMajorantGluing`, `AcceptHandleCellCompletion` |
| Stage C bridge `originalAccumulatedSphereQtMatchedWindowTarget_holds`; the cap finger step and its finite iteration (CONDITIONAL on an initial state; each round removes one mixed lens–cap pair and adds cap double points) | `codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window`, `…/actual_original_accumulated_cap_finger_step` | receipts and audit line; `AcceptCapFingerStep` |
| Elementary adapters: common quotient with collar-compatible relative approximations ⟹ `RelativeOpenStandard P`; normalization adapter; projection from a supplied `ControlledSBPlacement` | `codex-3/research/git_codex/lead_collar_endpoint`, `…/lead_placement_contract` | reviewed PASS (`codex-2/…/lead_review_placement_collar`) |
| `exists_chart_of_injOn_compact` (Mathlib-level, DeepSeek) | `deepseek-2/…/DS-LEAD-001-compact-injective-chart` | receipt |

## 4. Not proved: frozen statements, defects, gaps
- **Ideal Theorem 8.1** (`idealTheorem81Target`, model in `codex-2/…/lead_ideal_handle_model`, reviewed PASS_WITH_SCOPE):
  the eighth obligation `majorantOpenRestrictionTarget` is equivalent (proved, `codex/…/lead_handle_majorant_restriction`)
  to the general majorant shrinking principle (Freedman 7.3), which needs a deformation theorem the project does
  not have. Replacement frozen, UNPROVED and UNREVIEWED: `annularMajorantTarget` and
  `idealTheorem81ReductionR2Target` (`codex/…/lead_handle_annular_majorant`). The route (a locally finite,
  variable-depth construction on the annular domain) is proposed, not validated.
- **Placement contract for Theorem 5.1** (`codex-3/…/lead_placement_contract`): review BLOCKER (the frontier equations
  are taken in an ambient that may have boundary and exclude a relatively open attaching collar) and two MAJOR
  findings; must be revised and re-frozen before use. Its `ROW8_STATE.md` lists, field by field, what the existing
  reembedding lane proves: preparation only, no field of Theorem 5.1 is supplied.
- **§10 skeleton** (`codex-4/…/lead_section10_skeleton`): revision 3 committed, not re-reviewed; H1–H6 DESIGN-OPEN.
  **Compact triad interface** (`codex-4/…/lead_triad_interface`): revision 1 rejected, revision 2 blocked (honest
  instances not constructed); PARKED. **Chunk products ⟹ block charts** (`codex-4/…/lead_chunk_block_charts`): only a
  fallback is proved, not the marked product the terminal consumes.
- **Cap finger iteration**: `INITIAL_STATE.md` in its scope lists 14 fields with NO SUPPLIER.
- **Gaps without an owner** (chain of 13 links to `RelativeOpenStandard P` in
  `codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d)): the 4D heightwise branch comparison between
  the ideal design and the actual Casson design; the whole actual α recognition; the whole actual β recognition;
  Theorem 5.1 (controlled placement, ledger row 8); the collar normalization producer; H1–H6 of §10.

## 5. Queue for the next lead session (in this order)
1. One-line module: instantiate `idealCompactAssembly_holds` and `idealAmbientLocalization_holds` with
   `idealStepThree_holds` (needs both worker object directories on one path; trivial glue).
2. Independent review of `annularMajorantTarget` and `idealTheorem81ReductionR2Target` (fresh Codex session, scratch
   scope, the brief pattern of `dispatch/LEAD-CX-REVIEW-HANDLE/PROMPT.md`); then proofs of both (resume
   `LEAD-CX-OB-ANNULAR`), then `idealTheorem81_holds`. This closes the α side for the ideal design.
3. Revise the placement contract from its review (resume `LEAD-CX-REVIEW-THREADING`, the author), re-review; then
   the decomposition of Theorem 5.1 into at most eight statements (table in the review) becomes the plan of row 8.
4. Design the 4D heightwise branch comparison (link 5) on top of the handle model and the adapter (resume
   `LEAD-CX-HOLE-C`, the author of the handle model); freeze, review, prove.
5. Suppliers for the initial state of the cap finger iteration (resume `LEAD-CX-Q1`), one packet per group of
   fields of `INITIAL_STATE.md`.
6. Re-review skeleton revision 3; only then more §10 design. The triad interface stays parked until someone
   constructs honest instances.

## 6. Running workers
- Codex: `codex exec --dangerously-bypass-approvals-and-sandbox -C <worktree> -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' --json -o <dir>/last_message.txt - < <dir>/PROMPT.md > <dir>/events.jsonl`
  in the background; resume a session (keeps its context) from inside its worktree:
  `codex exec resume --dangerously-bypass-approvals-and-sandbox -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' --json -o <dir>/last_messageN.txt <thread id> - < <dir>/PROMPTN.md > <dir>/eventsN.jsonl`.
- DeepSeek: `python3 integration/tools/dsh_bounded_worker.py --worktree <deepseek-N> --task <id> --prompt <file> --runtime <new dir> --seconds 1200 --steps 40`;
  about 40–70 lines of proof per run, with a scaffold file and a step-by-step plan; it may hit the step limit
  after the probe passes (then the lead copies the unchanged probe file to `source/` and runs the official build).
- Tools (`claude/research/git_claude/top_down_skeleton/dispatch/tools/`): `mkscope.py` (worker scope with a tested
  environment and a probe runner), `mkobligation.py` (scope and brief for an obligation of the handle model),
  `mkgate.py` (the lead's acceptance gate), `accept.py` (receipts, forbidden tokens, frozen hashes, gate, commits),
  `push_checkpoint.py`. They contain absolute paths of this machine.
- Rules that worked: prepare and TEST the environment before launch; frozen and reviewed targets; one scope per
  session; workers do not touch Git; three strikes per module; independent reviews by a separate Codex session
  (they rejected two design packages and one target turned out unprovable as frozen); say in every follow-up
  "continue until the exact gate passes" and "guidance may be weakened, the frozen target may not" (workers stop
  early at a good-looking place or at a false sentence of the brief).
- Thread ids (resume from the worktree named in §3/§4; briefs and transcripts in `dispatch/<task>/`):

| Dispatch directory | Thread id |
|---|---|
| `LEAD-CX-Q1` (matched window, cap finger step; `codex-desk`) | `01a1c609-e61e-7643-9cf2-dfa103b22407` |
| `LEAD-CX-HOLE-C`, `LEAD-CX-OB-QUOTIENT` ((C′), whole-model and handle-model design, quotient topology; `codex-2`) | `01a1c620-fa0e-7512-aec7-495d549a0eec` |
| `LEAD-CX-HOLE-M` ((M); `codex-3`) | `01a1c622-3e30-7a72-89f7-c2f493b49099` |
| `LEAD-CX-H7` (chunk charts, triad interface; `codex-4`) | `01a1c624-3dd4-7ca0-a43b-b464adb9ed2d` |
| `LEAD-CX-ADAPTER`, `LEAD-CX-OB-SATURATION` (adapter, saturation; `codex`) | `01a1c63b-7eae-75e0-bb07-057b38dead8f` |
| `LEAD-CX-SKELETON` (§10 skeleton; `codex-4`) | `01a1c63b-89c9-7ac1-9cee-dae3fcf79e2e` |
| `LEAD-CX-REVIEW-ADAPTER`, `LEAD-CX-OB-FLATCELL` (`codex-4`) | `01a1c649-96c2-7cc0-898d-ef2013c79bcb` |
| `LEAD-CX-REVIEW-SKELETON` (skeleton review, threading contract, collar endpoint; `codex-3`) | `01a1c64a-c956-7843-9c8f-f3a1855f5ba1` |
| `LEAD-CX-REVIEW-CAPSTEP` (`codex-desk`) | `01a1c64d-e28f-7a91-9ac1-53f3c884fcbe` |
| `LEAD-CX-REVIEW-H10`, `LEAD-CX-OB-GLUING` (whole-model review and proofs, transport and gluing; `codex-2`) | `01a1c672-ad05-7c02-a852-1ed89e8a9e51` |
| `LEAD-CX-REVIEW-TRIAD-R2` (`codex-4`) | `01a1c687-f14a-7de3-8d63-7e64a952025d` |
| `LEAD-CX-REVIEW-THREADING` (threading review, placement contract author; `codex-3`) | `01a1c688-8e1d-7da1-a170-d519ac7c5b74` |
| `LEAD-CX-REVIEW-HANDLE`, `LEAD-CX-OB-MAJORANT`, `LEAD-CX-OB-ANNULAR` (handle model review, majorant restriction, its replacement; `codex`) | `01a1c692-00ec-7ac3-b08c-1d981ad4f535` |
| `LEAD-CX-OB-COMPLETION` (`codex-desk`) | `01a1c6a6-c066-7cc1-89a4-a4797c555ce1` |
| `LEAD-CX-REVIEW-PLACEMENT` (`codex-2`) | `01a1c6b6-eb08-7682-880b-89d79f607565` |

## 7. Ledger at the checkpoint (engineering weights of `CURRENT.md` §5; not difficulty)
About 71% weighted (62% at the takeover). Row 10 (standardness): about 58% — the α side of the IDEAL design is
proved up to Step 3 and seven of eight obligations of its Theorem 8.1; the comparison with the actual Casson
design, the β side and the collar normalization are not started. Row 8 (reembedding): 82% is the old own estimate
of that lane; the placement contract shows it measures preparation. Row 11: about 21% (conditional cap finger
iteration). Rows 12–14 as before; rows 15–16 (blueprint, Whitney towers) have statements only.
