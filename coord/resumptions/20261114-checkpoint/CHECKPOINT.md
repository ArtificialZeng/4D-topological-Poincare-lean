# Checkpoint 20261113T175842Z — restart guide (lead: Claude)

The human said on 2026-11-14 (local): "现在停在检查点". All workers were stopped at 2026-11-13T17:58:42Z. Nothing is running.
**The original theorem `poincare_4d_topological` is INCOMPLETE.** No conditional result below counts as the original theorem.

Why the stop: the lead reported that, on the project's weighted ledger (§4), three days of lead-only work moved the total from
about 70% to about 71%; most accepted work fell in rows the ledger does not weight (§10) or was design, review and re-freezing.
The human chose to stop at a checkpoint rather than continue in that mode.

## 1. Restart in five steps
1. Read `CLAUDE.md` of the worktree `/Users/zeng/Lean4D-worktrees/claude` (it loads
   `integration/coord/resumptions/20261110-claude-lead/CURRENT.md`, whose §0 points here).
2. Read this file, then `integration/coord/lead/STATUS_BOARD.md`.
3. Mode (human's rule, unchanged): the lead writes NO Lean proof; it prepares scopes, writes briefs, runs gates, commits. Workers
   prove: Codex CLI (`gpt-6.1-sol` ultra), DeepSeek harness, Claude CLI on the human's API key (never the machine login).
4. Before any new dispatch, read §6 (what the lead recommends changing) and take the queue of §5 top to bottom.
5. Before trusting a scope: verify its freeze manifests (`shasum -a 256 -c …`) and re-run the lead's gate
   (`claude/research/git_claude/lead_accept/<Gate>`, `python3 environment/build.py <Gate>`).

## 2. Where the state is
| Branch | Head at the checkpoint |
|---|---|
| `integration` | the commit that contains this file (round 14 integrated in `48262886cf`) |
| `agent/claude` | `f8eed660a3` (gates, dispatch records, tools) |
| `agent/claude-q` | `dec1eb80d9` |
| `agent/codex` | `1c5db524be` |
| `agent/codex-2` | `f205cea04d` |
| `agent/codex-3` | `b408ab69f6` |
| `agent/codex-4` | `d069a83c3b` |
| `agent/codex-desk` | `ece1700b93` |
| `agent/deepseek-5` | `98a923ca2a` |
| `agent/deepseek-6` | `7fa6d2f289` |

**Pushed 2026-11-14 on the human's instruction ("推送到私有仓库")** to the private repository
`git@github.com:ArtificialZeng/4D-topological-Poincare-lean.git`, without force; remote `main` (`2707bd748`) untouched; every ref below was
verified with `git ls-remote`. (This paragraph was committed after the push: the remote holds `integration 5353c2cc31`.)
- Identical to the local heads, as `checkpoint-history/20261113T175842Z/branches/<branch>`: `agent/claude`, `agent/claude-q`, `agent/codex`,
  `agent/codex-2`, `agent/codex-4`, `agent/deepseek-5`, `agent/deepseek-6`.
- GitHub rejects files over 100 MB, and the history of three branches contains two worker-written dumps:
  `research/git_codex/lead_placement_contract_r3/FROZEN_TYPES.txt` (347.5 MB) and
  `research/git_codex/lead_corrected_prefix_comparison/FROZEN_TYPES.txt` (149.4 MB). For these branches the remote holds SNAPSHOT commits
  as `checkpoint-history/20261113T175842Z/snapshots/<branch>`: tree = the branch head's tree minus those files (checked: no other
  difference), parent = the commit pushed at checkpoint 20261110T190249Z, the files' sha256 in the commit message:
  `agent/codex-3` → `42c6656a24`, `agent/codex-desk` → `0d088f0ea3`, `integration` → `d6cb7bae4f`
  (= `claude/latest-checkpoint-20261113`). Local history is unchanged; the snapshots are also kept locally under
  `refs/checkpoint-snapshots/20261113T175842Z/<branch>`. The two dumps exist only in the local repository.
Tool: `dispatch/tools/push_checkpoint.py <ts> <branches…>` (it prints only the last error line; a rejected push needs a manual
`git push` to see the reason; in zsh write `"${c}:refs/…"`, never `$c:refs`). Not in Git: the workers' ignored `events-*.jsonl` logs (on disk under
`claude/research/git_claude/top_down_skeleton/dispatch/<task>/`), object directories, the union symlink directories of the unified
environment, and old uncommitted WIP that predates the lead (left untouched). The Claude API key was only ever in the lead's
session scratchpad, never in a repository; its account has no credit left and the human was advised to rotate it.

## 3. What rounds 12–14 produced (lead gates in `claude/research/git_claude/lead_accept/`)
Proved, unconditional for their frozen targets:
- **H1 handle model**: compact level collars (`hcCompactLevelCollarsTarget_holds`), tube parts T1–T4, HA1, HA2a, HA2b; assembly
  `handleCollarTarget_holds` (HA0a), `handleTubularTarget_holds_unconditional` (HA0b), and
  `handleNeatTargetR2_of_normalForm : handleNormalFormTarget U → ∀ mode, handleNeatTargetR2 U mode` (AcceptH1HandleAssembly).
  HA0c: `handleNormalFormTarget_of_HNF : hnf_signControlTarget U → hnf_coordinatesTarget → handleNormalFormTarget U`, with
  `hnf_signControlTarget_holds` PROVED (AcceptH1SignControl); `hnf_coordinatesTarget` OPEN (profile, map, inverse compiled).
- **Parent collar**: `junctionUniformTarget_holds`, `junctionSmallTarget_holds` (exact types); A2: cone membership, `boundary`,
  `off_outer`, the certified output conditional, `offTubesAnnulusProduced_of_inj`, cone/local/outside smoothness pieces.
- **H6**: `cancellationProductTarget_holds`, bridge H6→H7. **Row 4 helpers**: `cylinderSphereHomeomorph`, two homotopy-equivalence
  lemmas (DeepSeek), chart-level transversality `exists_small_finite_transverse`.
Frozen and reviewed (designs, not proofs): H3 revision 4 (round-4 review PASS_WITH_SCOPE; no further H3 refreeze required), H4/H5
design and its migration to H3 R4 with both H6 versions (`live_h45_to_h6`), Theorem 5.1 row 4 (14 OPEN leaves, `row4_of_leaves`),
the general-position layer statements, SmoothStage R4 certified-collar interface.
Refuted (compiled): the lead's coarse-region route for A2 injectivity; the lead's single continuous real-phase readout
(`no_produced_continuous_readout`); `ParentCompatibilityTargetR3` replaced by R4 over junction-certified collars.

Gates since the round-13 integration (name, commit on `agent/claude`): AcceptPCollSmooth `3231fb3212`; AcceptH1HandleHA1
`56f46ca7cb`; AcceptH1HandleHA2b `cd2240ddd6`; AcceptStageBaseA5Residual `92764421c4`; AcceptH3Design `521cb89bd4`;
AcceptH1HandleHA0bReduction `29435467ed`; AcceptPCollA2Support `d35406adb6`; AcceptH1HandleHA0aReduction `e841b73249`;
AcceptPCollA2Transition `564deeab86`; AcceptH3Review `e509aeba3e`; AcceptH3DesignR2 `4d4392c9ef`; AcceptPCollJunction2
`3dc7dd724a`; AcceptH1Analytic `d0ef17052f`; AcceptPCollA2Uniform `c8ef0ba179`; AcceptH3ReviewR2 `3d04d81a0f`;
AcceptH1LevelField `e974c2a518`; AcceptPCollJunctionUniform `f3be5c5ee1`; AcceptStageBaseA5R3 `99e7db8ac6`; AcceptH1TubeT1
`bb62398b2b`; AcceptH3DesignR3 `a95f0d0f36`; AcceptRow4Design `57a395dfb1`; AcceptStageBaseA5R4 `9777f22377`;
AcceptDSHomotopyPathConnected `e33d73079c`; AcceptDSHomotopyPi1 `c4ef71be62`; AcceptPCollA2Small `cfa98fe253`;
AcceptPCollJunctionSmall `e95c49c545`; AcceptH3ReviewR3 `bef5d018ea`; AcceptH45Design `22dd831914`; AcceptPCollA2TubesSmooth
`296b9ebcc3`; AcceptStageBaseA5R4b `21be26af71`; AcceptH1TubeT2 `93c585ccac`; AcceptCylinderSphere `91323c975c`;
AcceptH3DesignR4 `f25e774061`; AcceptPCollA2Cert `c984ae9311`; AcceptH1TubeT34 `fe9691b5d3`; AcceptH3ReviewR4 `504e02145f`;
AcceptStageBaseA5R4c `d174c81bf3`; AcceptPCollA2Readout `f2cb353b6a`; AcceptH1HandleAssembly `40b6bc41b3`;
AcceptH1NormalFormPartial `95bdb06600`; AcceptGPLayerDesign `b0af36a2dd`; AcceptH456Migration `5ea60d1553`;
AcceptPCollA2SmoothPieces `46b2475ee8`; and, from the five runs interrupted at the stop (only modules with official exit-0
receipts and matching source hashes; no worker final message, see each task's `checkpoint-note.txt`): AcceptH1SignControl
`39fe0aa30f`, AcceptPCollA2ReadoutWIP `735cf28992`, AcceptGPLRegular `08a03b493a`, AcceptHNFCoordsWIP `77da269d23`,
AcceptStageBaseA5ShapesWIP `03babbcb61`.

## 4. The ledger (the human's reference table; use THIS table in every future report)
Estimates are the lead's judgment, not measurements. "Then" = the report of about 2026-11-11.
| # | Module | Weight | Then | Now | Note |
|---|---|---|---|---|---|
| 1–3 | outer reductions, proper homotopy and 5-dimensional W, smoothing | 13% | 100% | 100% | untouched |
| 4 | Morse, level bands, countable attaching | 8% | 70% | 70% | untouched |
| 5–7 | finite Casson stages, disks and caps, normal tubes | 21% | 85–99% | 85–99% | untouched |
| 8 | Freedman 4.3–5.1 reembedding | 14% | 82% | book 82%; lead's estimate 35–40% | rows 1–3 and SmoothStage advanced; row 4 has 14 open leaves; rows 5–8 not started |
| 9 | Theorem 9.1 shrinking tool | 4% | 100% | 100% | untouched |
| 10 | infinite Casson standardness | 18% | ~55% | ~60% | α recognition, β capped layers; the actual comparison has no supplier |
| 11 | Whitney disks, moves, DET | 12% | ~20% | ~20% | cap-finger line parked (no consumer) |
| 12–13 | 2/3-handle cancellation, infinite cancellation | 9% | 55% / 20% | ~65% / ~25% | H6 cancellation and bridge proved |
| 14 | final theorem | 1% | ~15% | ~15% | untouched |
| 15–16 | §10 blueprint, middle-level towers | none | statements only | H1 ~60%, H2 ~15%, H3–H5 designs settled, H6 ~50% | where rounds 12–14 went |
Total on the original weights: about 71% (about 65% with row 8 at the lead's estimate). The table gives §10 no weight although
it is required work; a restart should first add a real weight for §10 and then never change the weights again.

## 5. Queue (closest to closing first; resume the named Codex thread from its worktree with `dispatch/tools/launch.sh`)
| # | Item | Scope | Task dir (last brief), thread |
|---|---|---|---|
| 1 | H1 HA0c: `hnf_coordinatesTarget_holds` (write `HNFCMain`: the record from the compiled profile/map/inverse), then one-line `handleNormalFormTarget_holds` and the unconditional H1 handle chain | `codex-3/…/lead_h1_hnf_coordinates`, `codex/…/lead_h1_normal_form`, `codex-3/…/lead_h1_handle_assembly` | `LEAD-CX-HNF-COORDS` (PROMPT), `01a1d608-6a73-7103-be14-fa82ba2eeb31`; `LEAD-CX-H1-HA0C` (PROMPT2), `01a1d5df-4c5b-7393-8df4-e554210817ca` |
| 2 | Parent collar A2: `FundamentalInjectivityProduced`, `EmbProduced` (piecewise readout with normalised phase; per-window lift; `PCA2MainS4` unbuilt) | `codex-4/…/lead_parent_collar_a2` | `LEAD-CX-PCOLL-A2` (PROMPT7), `01a1d54a-e8e7-7722-bc4a-2f7c7fd07433` |
| 3 | Parent collar A2: `SmoothNegProduced` (endpoint neighbourhoods, integer phase gluing) | `codex-desk/…/lead_parent_collar_a2_tubes_smooth` | `LEAD-CX-PCOLL-A2-TS` (PROMPT2), `01a1d5c7-11a2-7111-b497-fb78d8a45eaf` |
| 4 | SmoothStage A5: A1-shape index identification, the three boundary case targets, then `smoothStage_of_A2certified` (+ items 2, 3 and `junctionSmallTarget_holds` close SmoothStage) | `codex-2/…/lead_stage_base_assembly` | `LEAD-CX-STAGE-BASE-A5` (PROMPT8), `01a1d4da-f41d-7d70-a941-c84f728472be` |
| 5 | General position: `GPLSupported` (bump translation; unbuilt), `supportedAvoidanceTarget`, based-relative loop avoidance | `codex/…/lead_row4_general_position` | `LEAD-CX-GP-DESIGN` (PROMPT2), `01a1d5e5-f12a-7232-9451-dd2a319c1758` |
| 6 | H2 owner obligations from the H3 round-4 review (RR4-1 initial producer, RR4-2 geometric joint export) and the H2 producer leaves | `claude-q/…/lead_h2_export_r5`, `…/lead_h3_design` (`OWNER_EDITS_R4.md`), `codex-3/…/lead_review_h3_r4` | not dispatched |
| 7 | Row 4 leaves (B7a tree/topology first), immersed-disk tubular neighbourhood (B5.2) design | `claude-q/…/lead_row4_design` (`PROOF_DAG.md`) | not dispatched |
| 8 | H1 improvements I2–I5 geometry, `stagesMeetFrontier R`, improvement-4 corner question | `claude-q/…/lead_h1_handle_leaf` | not dispatched |
Finished threads (for context only): junction `01a1d4f6-cb2c-7d73-b803-dd42b989ccb9`, tube parts `01a1d589-4bde-7540-9ccf-6d901f04d7d9`,
T3/T4 and assembly `01a1d59a-8d64-7ee0-8516-778c6ed03553`, H3 R4 `01a1d5d9-c705-7e90-a42d-778f1411b29f`, migration
`01a1d5fb-feaa-7ab1-b20e-699bccc61ee2`, H3 reviews `01a1d5c7-a97d-7761-bc28-bf95d8d21ddc` (R3), `01a1d5ed-dd75-77b3-8598-65974527d787` (R4),
H4/H5 design `01a1d5c9-6428-7322-a1b4-50765f5b274a`.

## 6. What the lead recommends changing before any restart
1. One fixed ledger (§4 with a weight for §10), credited only by unconditional accepted theorems, reported unchanged every time.
2. No breadth-first design: per node, attempt the riskiest leaf before another design or review round (H3 took four revisions,
   the triad contract three, the parent-collar interface three; each passed gates and moved no theorem).
3. Time-boxed feasibility spikes on the two decisive unknowns before more breadth: Theorem 5.1 rows 4–8 (controlled reembedding,
   Casson tower to topological handle) and the H2 relative Morse function with only index-2/3 handles. Stop if neither has a route.
4. Close the near-closed chains first (queue items 1–4: days, not weeks).
The lead's estimate at the stop: 4–9 months to completion at this resource level, under 5% within one month, no guarantee.

## 7. Lessons recorded this period
- A producer statement with an existential scale (`∃ η₀ ≤ 1/32`) cannot be forced small by a consumer: freeze `∀ η₁ > 0, ∃ η₀ ≤ η₁`;
  let constructed objects carry certificates (`ParentJunctionCertified`). Check producer quantifiers against consumers.
- The lead's proof routes were wrong three times and were corrected by workers' compiled evidence; a brief should ask the worker
  to check the route numerically or against the definitions before coding.
- Codex stops at the first unresolved step unless told otherwise, and counts failed probes as strikes unless told otherwise.
- The Claude CLI lane (designs, reviews) stopped when the API key ran out of credit; Codex finished two designs and two reviews.
- DeepSeek: 40–70-line Mathlib-level lemmas from a scaffold with lead-checked lemma names only (2 of 2 this round).

## 8. Commands
- Codex: `zsh dispatch/tools/launch.sh <task dir> <worktree> <PROMPT file> [<thread id>]`; wait with `dispatch/tools/watch.sh <task> [stem]`.
- Claude CLI: `zsh dispatch/tools/launch_claude.sh <task> <worktree> <PROMPT> [model] [session id]` (needs an API key file; none is stored).
- DeepSeek: `python3 integration/tools/dsh_bounded_worker.py --worktree <deepseek-N> --task … --prompt … --runtime <new dir>`.
- Scope: `python3 dispatch/tools/mkscope_from.py <scope> <purpose> <base environment.json> [extra object dirs]`, then an import probe.
- Accept: `python3 dispatch/tools/accept.py <task> <final message file> <worktree> <scope rel> <Gate> "<summary>" [--root NAME] [--exclude=M]`.
(`dispatch` = `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch`.)
