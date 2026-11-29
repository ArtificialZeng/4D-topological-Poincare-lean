# PAUSED since 2026-11-25T12:26Z — round 18 ended on the human's condition (the project runs only if the lead is confident of finishing within a month; the lead is not); nothing is running; a restart needs a new instruction of the human. Checkpoint: coord/resumptions/20261125-checkpoint/CHECKPOINT.md (record of the round: coord/resumptions/20261125-round18/ROUND18.md). `poincare_4d_topological` is INCOMPLETE; strict ledger about 41%.

(Previous header: WINDING DOWN since 2026-11-25T09:21Z — round 18 ends on the human's condition; running sessions finish and are gated, then PAUSED)

(Previous header: RUNNING since 2026-11-25T05:19Z — round 18, a paired comparison of two models (Claude is lead by the human's instruction of 2026-11-10, renewed 2026-11-22 and 2026-11-25))

## 0. Round 18, from 2026-11-25T05:19Z — three Gemini 4 Neon high and three Gemini 4 Carbon high sessions on the same three briefs

The human resumed the project on 2026-11-25: "请假设agy额度是无限的， 你分别开三个neon high 还有Carbon high，看看哪个写lean会更快，更适合4d庞加莱猜想的lean形式化
，你还是主要当leader，写好边界，分配任务，不要实际参与". The lead writes no Lean. Design, tasks, scopes, measures and the starting state on one
ruler: `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261125-round18/ROUND18.md`. Binding worker rules:
`claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`. Live log: `coord/lead/STATUS_BOARD.md` ("Round 18 log").
Starting state: the checkpoint of 2026-11-22 below, with one correction — its weighted ledger of 46% still holds two estimates
of the lead; counted strictly it is about 41% (status board, 2026-11-25). The original theorem is INCOMPLETE.

## 0h. Pause of 2026-11-22 (checkpoint 20261122; ended by the resumption above)

The human ordered the wind-down on 2026-11-22 about 18:30Z: "子agent所有进展回复后就收尾吧， 收尾冻结检查点，并把最新成果git pr上去" and
"等最后所有的子agent agy完成后就全部再停止这个项目". Every running session finished its own run and was gated and recorded;
nothing is running. **Do not launch workers until the human says to resume.** Read
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261122-checkpoint/CHECKPOINT.md`: §1 the status in percentages
(weighted ledger 46% after the audit's re-basing of six rows; H1 98%: all four improvements closed, the assembly term is
the first restart step), §2 what round 17 proved, §3 the lead's decisions, §4 the open work by lane with files and
conversation ids, §7 the rules in force (among them: progress is reported in percentages; Antigravity is the main force;
a running worker is never force-stopped), §8 suggested restart steps. The original theorem is INCOMPLETE.

## 0g. Round 17, 2026-11-22T14:15Z–19:04Z (ended by the pause above) — five Antigravity sessions, Opus 5.5 high then Gemini 4 Neon xhigh

The human resumed the project on 2026-11-22 about 14:00Z: "再尝试开启该项目， 你作为主控leader，主要给agy定方向，写好边界条件，开5个agy
--dangerously-skip-permissions 帮你。agy的模型选opus 5.5 思考high最高档". The lead sets direction and boundary conditions and writes
no Lean; the workers are five `agy --dangerously-skip-permissions --model claude-opus-5-5-high --effort high` sessions; no
Codex session. Record of the round (direction, the lead's decisions, lanes with scopes and conversation ids, reporting rule):
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261122-round17/ROUND17.md`. Binding worker rules:
`claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`. Live log: `coord/lead/STATUS_BOARD.md` ("Round 17 log").
Starting state: the checkpoint of 2026-11-21 below (ledger about 59%; H1 three leaves open). The original theorem is INCOMPLETE.

## 0f. Pause of 2026-11-21 (checkpoint 20261121; ended by the resumption above)

The human ordered a wind-down on 2026-11-21 about 03:58Z: "我对你的能力，报假警 虚报进度这个事大失所望， 所有的子agent（agy 、codex） 进度规约后
就停止， 设置检查点方便后续有更新的模型重启任务）". Every worker finished its current run and was gated and recorded; nothing is
running; nothing was pushed. **Do not launch workers until the human says to resume.** Read
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261121-checkpoint/CHECKPOINT.md` — its §1 explains why the lead's
earlier percentages were too high (ledger about 59%, not 71%), §3 what round 16 really proved, §4 the open leaves by lane, §5
the 27 frozen statements found false or vacuous, §7 the open decisions, §8 the rules in force (among them: Antigravity is the
main worker force, agy : Codex at least 7 : 3; never force-stop a running worker). The original theorem is INCOMPLETE.

## 0e. Round 16, 2026-11-21 (ended by the pause above; Claude led; workers: Codex CLI gpt-6.2-sol ultra, Antigravity CLI)

The human resumed the project on 2026-11-21: "继续拉取消化codex做出的最新成果，然后作为主控leader（不写一行代码） 只做leader 把控方向，定策略，
写好边界条件，和拆分任务尽可能快速的完成全盘的lean 4d庞加莱猜想全盘形式化 … codex你用6.2 sol ultra， agy用neon extra；可以都多开几个，
在其中你要记录好每个模型完成时间和完成百分比 … 原则上你不插手，他们实在写不会，你可以偶尔插手，仅限最难的部分".
Between 2026-11-16 and 2026-11-19 a Codex desktop thread led a continuation on the human's instruction (250 integration commits,
`45bfc863c0..32ca0c1273`; inventory `coord/resumptions/20261118-return/CURRENT.md`; pause note
`coord/checkpoints/20261119-verified/README.md`; private draft PR #1). SmoothStage is unconditional since then
(`smoothStageTarget_holds_nov18`, integrated at `d358bad36d`). Live state: `coord/lead/STATUS_BOARD.md` (round 16) and the per-model
scoreboard `coord/lead/MODEL_SCOREBOARD.md`. Common worker rules: `claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md`.
The original theorem is INCOMPLETE.

## 0d. Pause of 2026-11-16 (checkpoint 20261116T035237Z; ended by the resumptions above)

The human paused the project on 2026-11-16 ("如果这么艰难，就先冻结检查点， 先暂停吧， 但是等所有agent回复最新的进展后再暂停"). All eight running
workers reported and were accepted; nothing is running; round 15 is integrated (`1cca3d4883`). Read
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261116-checkpoint/CHECKPOINT.md` (branch heads, what round 15 proved,
the ledger, the queue with thread ids, failure counts) and `coord/lead/SCHEDULE.md`. Do not resume without the human's instruction.
The original theorem is INCOMPLETE. The paragraph below describes the restart of 2026-11-16 that this pause ends.

## 0c. Restart of 2026-11-16 (from checkpoint 20261113T175842Z; ended by the pause above)

The human restarted the project on 2026-11-16: "继续带着你的多个agent完全全盘4d 庞加莱猜想的lean形式化吧，根据他们的智力，分配好任务，确定方向，
写好边界条件。有两次他们递交的任务不满意没通过，你才可以开始动手。不然只是领导身份". Live state (what runs, failure counts per task):
`/Users/zeng/Lean4D-worktrees/integration/coord/lead/STATUS_BOARD.md` (round 15). Rules in force: lead-only, hands-on allowed only for a
task after two failed submissions; report on the fixed 16-row ledger (checkpoint file §4); depth first (close near-closed chains, then
the registered open obligations, spikes before breadth). The checkpoint text below remains the reference for everything before the restart.

## 0b. Checkpoint 20261113T175842Z (UTC; 2026-11-14 local)

Everything is stopped at a checkpoint made on the human's instruction ("现在停在检查点", 2026-11-14). No worker is running. Read
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261114-checkpoint/CHECKPOINT.md` (restart steps, branch heads, what
rounds 12–14 proved, the ledger, the queue with thread ids, what the lead recommends changing before a restart) and
`/Users/zeng/Lean4D-worktrees/integration/coord/lead/STATUS_BOARD.md`. In short: on the weighted ledger the project stands at about
71% (about 65% with the reembedding row at the lead's estimate); the H1 handle model lacks one Euclidean supplier, SmoothStage lacks
A2 injectivity/embedding/smoothness and three boundary cases; §10 H2–H5 geometry, Theorem 5.1 rows 4–8 and the actual comparison
of the infinite design are open. The original theorem is INCOMPLETE.

## 0a. Earlier checkpoint 20261110T190249Z (UTC; 2026-11-11 local) — superseded by §0

Everything is stopped at a checkpoint made on the human's instruction. No worker is running. Read
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261111-checkpoint/CHECKPOINT.md` (restart steps, what is
proved, what is frozen, defects, the queue, worker commands and thread ids) and
`/Users/zeng/Lean4D-worktrees/integration/coord/lead/STATUS_BOARD.md`. In short: Step 3 of Freedman §8 for the ideal
path design is PROVED (`idealStepThree_holds`); seven of the eight obligations of the ideal Theorem 8.1 are proved,
the eighth needs a reviewed replacement; the comparison with the actual Casson design, the β side, Theorem 5.1 and
§10 (H1–H6) are open. Mode: the lead plans, briefs, accepts and commits; Codex CLI and DeepSeek workers prove.
Sections 1–6 below are the takeover record of 2026-11-10 and are older than the checkpoint where they differ.
The original theorem is INCOMPLETE.


Observed 2026-11-10T02:00Z (+08 09:50–10:00). The full original Freedman four-dimensional topological Poincaré goal is
ACTIVE and UNPROVED. This file is the current source of truth for leadership, in-flight work and priorities. Every
earlier CURRENT/RESUME file, checkpoint, WIP tree, failure log, counter and attribution stays unchanged.

## 1. Authority

Human, verbatim, to the Claude session (worktree `claude`, branch `agent/claude`):

> 查看当前的git 是不是最新的， 以及现在我是让你当主控了， 把gpt之前的进度接过来， 现在是多少进度（各个模块的进度）， 并且全力完成 4d庞加莱猜想的全盘Lean形式化

- Leader, route decisions, task decomposition and allocation: **Claude** (`coord/LEADERSHIP.json`, entry 2026-11-10).
- Codex: proof engineer under this lead, if and when the human resumes it. No autonomous dispatch, route change,
  acceptance decision or session control by Codex. A resumed Codex reads this file first and takes only a task listed
  in §6.
- No daemon, heartbeat, orchestrator or new permission layer was installed. The Engine stays disabled and the legacy
  queues stay held.

Hard rules that stay in force (human, repeated across the project):

- Formal proofs contain no `sorry`, `admit`, `sorryAx` or new unproved axiom; accepted work uses only
  `propext`, `Classical.choice`, `Quot.sound`.
- A conditional reduction is never reported as the original theorem. Sub-theorems are never reported as the main one.
- All WIP, history, sources and failure logs are preserved. No reset, clean, force or history rewrite. No overwrite
  of another author's files. No public push without the human's instruction.
- No account, provider, payment or global security change.

## 2. Git state at takeover

| Ref | Head | Date (+08) | Note |
|---|---|---|---|
| `integration` | `abec93675` | 2026-11-07 11:05 | Codex's last commit. Five modified `task.json`/`state.json` files and two untracked `coord/` directories are Codex's uncommitted administrative WIP; left untouched. |
| `agent/claude` | `23c68394d` | 2026-11-07 11:05 | Clean except old untracked scratch. |
| `agent/codex-desk` | `38b9cd22b` | 2026-11-07 11:01 | Untracked in-flight sources and receipts, see §3. |
| public `main` (GitHub) | `2707bd748` | 2026-11-07 07:07 | Read over SSH on 2026-11-10: unchanged. |
| public branch `codex/latest-verified-progress-20261107` | `713061b8e` | 2026-11-07 22:24 | Seven follow-up packets; exists locally and on GitHub, not merged into public `main`. |

The GitHub checkout of `713061b8e` is the worktree `/Users/zeng/Lean4D-worktrees/pr-latest-verified-progress`. All 266
research files it adds beyond public `main` exist byte-identically on local `integration` (checked by blob id on
2026-11-10). The root directory `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182` holds the
shared `.git`, toolchains, libraries and sources; its own checkout is `main` at the 2026-10-18 baseline `8180f12bb` and
is not the current work.

Nothing newer exists on GitHub than what is local. No commit by any author between 2026-11-07 22:24 and this takeover.
No Lean process was running at takeover.

## 3. In-flight work taken over

1. **`CX-ORIGINAL-ACCUMULATED-SPHERE-QT-MATCHED-WINDOW-20261107`** (Codex root; scope
   `codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window`).
   Raw and full literal are frozen and committed (`38b9cd22b`, both official `-001` exit 0, `RAW_REVIEW.json` PASS).
   Untracked on disk, preserved in place, not accepted:

   | File | sha256 (first 16) | Receipt |
   |---|---|---|
   | `source/…Ambient.lean` | `82cb323d121be888` | `-001` exit 0 |
   | `source/…Transport.lean` | `c9721c58320b81d5` | `-001` exit 1 (kept), `-002` exit 0 |
   | `RAW_REVIEW.json` | `900c9d80e8239134` | — |

   The assembly (Core/Main), the literal consumer and the audit are not written. The original producer is UNPROVED.
2. **`CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE`** (Claude; scope
   `claude/research/git_claude/actual_type_ii_ramified_first_normal_inverse`). Raw and full literal frozen and ACKed
   (`fe3c9f02f`, handoff `23c68394d`); root's specification review `1cf1d886c` passed. The raw review that the task
   required before Core was never done by Codex. **Closed on 2026-11-10 after takeover:** independent raw review
   `80ff29f6e`, proof `19eccd872` (seven official modules, std3, 67 owned declarations audited), integrated
   `bb400626f`.
3. Seven packets released on the public branch `713061b8e` are complete and need no action.

## 4. The one remaining endpoint input

`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`
(`codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean`) proves
`Nonempty (M ≃ₜ Sphere4)` from `M ≃ₕ Sphere4` and ONE explicit hypothesis: for the actual smooth structures and every
open `U` of the punctured space `P = {p}ᶜ` with the listed properties (smooth 5-manifold `CappedCylinder U` with
boundary `bottom ∪ top`, simply connected, simply connected at infinity, `CappedEndEquivalences U`),

`Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`.

That hypothesis is the five-dimensional proper h-cobordism theorem for this cobordism. Everything still open
(rows 4–14 below) is the proof of that product.

## 5. Module ledger (Codex's last published assessment, 2026-11-07; nothing has changed since)

Weighted engineering estimate ≈ 62%. The weights are not difficulty; the unproved part is the mathematical core.

| # | Module | Weight | Estimate | Open boundary |
|---|---|---:|---:|---|
| 1 | Outer reduction, depuncture, one-point compactification | 3% | 100% | conditional outer contract only |
| 2 | Proper homotopy, five-dimensional W, initial end control | 5% | 100% | not the final product |
| 3 | Compatible smoothing of this punctured space | 5% | 100% | this contract only |
| 4 | Morse, level bands, countable attachment on the same W | 8% | 70% | global assembly |
| 5 | Finite Casson stages, marked attaching pairs | 7% | 85% | finite stages only |
| 6 | Original disks, caps, finite general position | 6% | 97% | full intersection removal not assembled |
| 7 | Normal tubes, orientation, Whitney framing preparation | 8% | 99% | not an embedded Whitney disk |
| 8 | Freedman 4.3–5.1 reembedding preparation and interfaces | 14% | 82% | full-scale controlled reembedding in the original tower is open |
| 9 | Theorem 9.1 shrinking tools (relative, countable) | 4% | 100% | tools only |
| 10 | Infinite Casson standardness, controlled shrinking | 18% | 15% | four-dimensional assembly, shrinking, recognition |
| 11 | Embedded separated Whitney disks, Whitney move, DET | 12% | 17% | embedding and the move chain |
| 12 | Actual 2/3-handle finite geometric cancellation | 5% | 55% | geometric conditions on the actual handles |
| 13 | Proper infinite cancellation and product on the same W | 4% | 20% | end control, infinite assembly |
| 14 | Final unconditional theorem, unified build, delivery | 1% | 10% | no terminal proof; clean-checkout build unverified |

### 5a. Changes since takeover (lead's assessment, 2026-11-10 afternoon)

Only row 10 moved. Lead's estimate for row 10: 15% → about 30% (the whole of Freedman §6 for path designs is proved: `idealDisks_holds`); the weighted total is about 65%. The top of the chain also moved: a terminal for the Morse realization's own `U` (`originalRealizationTerminal_holds`, scope `research/git_claude/top_chain_terminal`).

- Done today on the `α` side (Freedman §6, the design in the standard handle), all proved in official Lean 4.35.0
  with the three standard axioms, on `agent/claude` and integrated here: the ideal one-step chart and its clean
  trace (`idealCleanTrace_holds`, `idealPathTrace_holds`), the hatch pieces (`idealHatchPieces_holds`), the height
  engines (`pieceTreeHeights_holds`, `digitPieceHeights_holds`, `digitPieceMargin_holds`), one disk
  (`idealDiskHeights_holds`), path designs (`idealPathDesign_holds`) and the heights of all disks with the outer
  induction (`idealDiskFamily_holds`). Details and commits: `coord/lead/LEAD_PLAN-20261110.md` §4b.
- Still open in row 10: the four-dimensional placement and Freedman §6 (1)–(4) as statements about sets; Step 1,
  Lemma 8.1, Steps 2–3 (Theorem 8.1); the whole `β` side (needs row 8); the comparison of the ideal design with the
  actual tubes; the recognition step.
- Rows 11–14 are unchanged and have no top-down statement yet (plan §4). A read-only draft of the conditional
  skeleton for the product hypothesis is being prepared.

### 5b. Changes since §5a (lead's assessment, 2026-11-10 evening)

Row 10 only: about 30% → about 36%. Freedman §8 Step 1 is proved for path designs (scope
`claude/research/git_claude/ideal_step_one`, integrated `64f39accd`): the four-dimensional stages
(`idealStages_holds`), their shrinking (`idealStageShrink_holds`), the decomposition space with the approximation of
its quotient map by homeomorphisms supported in any stage (`idealStepOne_holds`, on the general
`pieceQuotient_holds`), and the position of the elements of Wh against the disks and the holes
(`idealWhDisks_holds`). Two independent reviews were run: the §6 chain (PASS_WITH_SCOPE, three forward gaps, two of
them closed by this work) and the Step 1 targets before their proofs (PASS_WITH_SCOPE, two minor findings adopted
as revision 2 of the targets). Records: plan §4b.

- Next in row 10 (lead's own work): Lemma 8.1. The October relative criterion does not fit Freedman's disks (the
  hatch meets both strands of every doubled tube at different heights); the lead is building a slice-fixing model
  move and stages adapted to a disk (plan §4b, row I6a). After that Step 2, Step 3, the assembly on a compact core.
- Open review gap: the separation of the realized pieces of one disk must be exported from the height engine before
  Lemma 8.1 can cite the §6 chain.
- Rows 11–14 unchanged. The original theorem is INCOMPLETE.

### 5c. Changes since §5b (lead's assessment, 2026-11-10 night)

Row 10 only: about 36% → about 45%. Lemma 8.1 and Steps 1–2 on a compact core are proved for the ideal path design:

- `slice_unclasp`: a model move fixing a whole meridional slice, the stage criterion with a fixed slice, the angular
  reparametrization (`sliceMove_holds`, `sliceStages_holds`, `angleShift_holds`).
- `ideal_disk_sep`: the separation export (`idealDiskSep_holds`) — the open review gap of §5b is closed.
- `ideal_lemma81`: `diskShrink_holds` (the stages shrink relative to every disk with separated hatch pieces) and
  `idealLemma81_holds` (the image of the disk in the Step 1 quotient is a flat 2-cell).
- `ideal_step_two`: generic compact quotients (`compactQuotient_holds`), star-like charts in subspaces
  (`starLikeSubtype_holds`), nullity/disjointness/injectivity for the images of the disks (`idealDiskNull_holds`),
  the compact core (`idealCore_holds`) and Steps 1–2 on it (`idealStepTwo_holds`: the disk quotient `α₂` exists and
  is approximable by homeomorphisms relative to any closed set missing the disk images).
- Three independent pre-proof reviews were run and recorded today (slice targets, I6a targets, Step 2 targets);
  two of them changed a target before its proof was compiled (redundant depth functions removed; relative sets
  generalized and the core facts frozen as a statement).

Next in row 10: Step 3 (route specification `claude/research/git_claude/ideal_step_three/SPEC.md`: star-like charts
of the crushed holes through a model decomposition — a relative Addendum E, Theorem 7.4 with Addendum C as a
statement about pairs, an explicit red blood cell chart) — the largest remaining piece of the `α` side; then the
assembly and the adapter I2. Rows 8, 11–14 unchanged. **The original theorem is INCOMPLETE.**

Row 10 in more detail is the lane map `claude/research/git_claude/actual_design_decomposition/SPEC.md` (S0–S12):
S1–S4 and the S9 tools are done; S10 (Edwards, Theorem 8.1) is in progress through the Type-II chain; S5–S8, the S11
application and S12 are open; S6–S7 depend on row 8.

## 6. Lead decisions (2026-11-10)

1. **Review cadence** (amended the same day; see `coord/lead/LEAD_PLAN-20261110.md` §2). Every leaf: target frozen
   and officially compiled before any proof, official proof compile, light audit, short record, commit. Milestones:
   full audit and an independent fresh-context review. The human's 2026-10-19 instruction puts produced Lean ahead
   of per-leaf review.
2. **Order of work.** (a) `CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE`: DONE, `agent/claude 19eccd872`,
   integrated `bb400626f`. (b) Route decision for row 10 after the clasp-slice certificate
   (`agent/claude 1f2b78ee2`): the `α` side moves to an ideal standard design; the leaves I1–I6 and the reasons are
   in the lead plan §3. (c) Rows 6, 7, 8, 11–13 as in the lead plan §4.
3. **Codex queue (only if the human resumes Codex as engineer).**
   - CX-Q1: finish its own in-flight packet of §3 item 1 on the SAME frozen raw: assembly, literal consumer, audit,
     report; commit its untracked sources and receipts first.
   - CX-Q2: the successor already named by Codex itself, finite repetition of the protected cap finger on the same
     original data (public progress report 2026-11-07, gap 1).
   Codex writes only inside `research/git_codex/**` of its own worktrees and reports through its usual handoff files.
4. **No publication** of this takeover or of later packets until the human asks for it.

The original theorem is INCOMPLETE.

## 5d. State on 2026-11-10 late evening (lead-only mode)

- **Mode:** by the human's instruction the lead only plans, briefs, reviews and commits; workers prove
  (`coord/lead/LEAD_PLAN-20261110.md` §5a). The original theorem is INCOMPLETE.
- **Row 10, α side, Step 3** (scope `claude/research/git_claude/ideal_step_three`, `REPORT.md` there): officially
  proved H1 `idealHoles_holds`, H2 `branchWh_holds`, H3 `idealHoleCone_holds` (`agent/claude 6937bcf97`), (E′)
  `idealHoleE_holds` and the conditional reduction `idealStepThree_reduce` (`bd20ad07b`); all Step 3 targets reviewed
  PASS. NOT proved: (C′) `idealHoleCTarget`, (M) `idealHoleMTarget`, hence Step 3, the whole model (H10) and the
  adapter I2.
- **Workers running (Codex CLI, gpt-6.1-sol ultra):** `LEAD-CX-Q1` (`codex-desk`, Codex's own matched-window packet),
  `LEAD-CX-HOLE-C` (`codex-2/research/git_codex/lead_ideal_hole_c`), `LEAD-CX-HOLE-M`
  (`codex-3/research/git_codex/lead_ideal_hole_m`), `LEAD-CX-H7` (`codex-4/research/git_codex/lead_chunk_block_charts`).
  Briefs: `TASK.md` in each scope; dispatch logs: `claude/research/git_claude/top_down_skeleton/dispatch/<task>/`
  (`events.jsonl`, `last_message.txt`, `run.txt` appear when a session ends). No result is known yet.
- **When a worker returns:** read `HANDOFF.md` and `REPORT.md` in its scope; check the receipts (exit 0, source
  hashes), that the audit module ran and prints its PASS line, and that the frozen target hash is unchanged; then
  commit the scope on the worker's branch (exact paths, `git add -f`) and integrate. For (C′) and (M): after both,
  H9 is `idealStepThree_reduce idealHoleE_holds idealHoleC_holds idealHoleM_holds` (one module in the lead's scope
  whose environment gets the two worker scopes' `objects/` appended).
- **Next to plan (lead):** H10 and I2 of row 10; `CX-Q2` after `LEAD-CX-Q1`; rows 8 and 11–16 (§5).
