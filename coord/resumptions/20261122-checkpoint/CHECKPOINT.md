# CHECKPOINT 2026-11-22 (round 17) — PAUSED again on the human's instruction

**`poincare_4d_topological` is INCOMPLETE. Nothing is running. Do not launch workers until the human says to resume.**

Written by the lead (Claude, LEAD-011) at the wind-down the human ordered on 2026-11-22 about 18:30Z, verbatim:

> 子agent所有进展回复后就收尾吧， 收尾冻结检查点，并把最新成果git pr上去
> 等最后所有的子agent agy完成后就全部再停止这个项目

Round 17 ran from 14:15Z to 19:04Z on 2026-11-22 (4 h 49 min). The human restarted the project at about 14:00Z ("再尝试开启该项目，
你作为主控leader，主要给agy定方向，写好边界条件，开5个agy --dangerously-skip-permissions 帮你。agy的模型选opus 5.5 思考high最高档"), switched
every lane to Gemini 4 Neon xhigh at 14:40Z when the Opus quota ran out ("额度上限到了赶紧全部换Neon 思考 Extra high模式"), and
set a reporting rule at 18:05Z ("记住进展都是百分比输出").

Companion files here: `GATES_R17.txt` (the 17 acceptance gates with commits), `THREADS_R17.txt` (every worker run: brief,
worktree, model, times, conversation id to resume, lead score), `HEADS.txt` (branch heads), `PR_BODY.md` (title and text of
the pull request, section 10). The state before this round:
`../20261121-checkpoint/CHECKPOINT.md`. Record of the round: `../20261122-round17/ROUND17.md`; running log
`coord/lead/STATUS_BOARD.md` ("Round 17 log"); briefs and run records
`claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-*/`; binding worker rules `dispatch/COMMON_R17.md`.

## 1. Status in percentages (the human's rule; basis: the LOWER verifiable number)

A row rises only with a gated theorem behind it. Rows 4–7 and 12–13 were RE-BASED in this round by the residual audit:
their old figures had no basis; the new figure is the share of the row's consumer connections to the master frame that are
compiled, capped by the old figure. Rows 8, 10, 11 and the §10 frames count closed leaves over all leaves of the row's
reduction theorem, with no credit for reductions or statement repairs.

| # | Module | Weight | 11-21 | Now | Basis |
|---|---|---:|---:|---:|---|
| 1–3 | outer reductions, proper homotopy and W, smoothing | 13% | 100% | 100% | complete and consumed |
| 4 | Morse, level bands, countable attaching | 8% | 70% | 50% | audit: 3 of 6 connections compiled (re-based) |
| 5 | finite Casson stages | 7% | 85% | 30% | audit: 3 of 10 (re-based) |
| 6 | original disks, caps, general position | 6% | 97% | 29% | audit: 2 of 7 (re-based) |
| 7 | normal tubes, framing preparation | 8% | 99% | 50% | audit: 3 of 6 (re-based) |
| 8 | Freedman 4.3–5.1 reembedding | 14% | 25% | 27% | the geometry record now has closed-term inhabitants on both pins and a stage supplier for every tree; the general-tree record and about 20 contract rows are open |
| 9 | Theorem 9.1 | 4% | 100% | 100% | |
| 10 | infinite Casson standardness | 18% | 40% | 40% | frame R4.5 built; no leaf closed (8 own + 1 external open) |
| 11 | Whitney disks, moves | 12% | 20% | 20% | untouched |
| 12 | finite cancellation | 5% | 65% | 50% | audit: 2 of 4 (re-based) |
| 13 | infinite cancellation | 4% | 25% | 25% | audit gives 40%; the lower old figure is kept |
| 14 | final theorem | 1% | 15% | 15% | |
| | **Weighted total** | 100% | 59% | **46%** | the 13-point fall is the audit's re-basing, not lost proofs |

§10 frames (no ledger weight): **H1 88% → 98%** (all four improvements closed; the assembly term and the master wiring
remain); H2 20% (layout R2 adopted, A2 re-proved on it, A3 reduced to two statements); H3–H5 10% (H3 statements R5F
proposed, not final); H6–H7 40% (untouched).

The weighted total is NOT a distance to the theorem: the §10 frames carry no weight and hold most of the open work
(H2 about 20 rows, H3–H5 about 21 groups, H6–H7 6 leaves), fed by rows 8, 10 and 11.

## 2. What round 17 proved (unconditional, non-vacuous, gated; standard three axioms)

H1 — all four improvements are now closed:
- **I4 CLOSED**: `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds (R : OriginalRealization U) : I4C.i4GeometryWR22 R` (gate
  AcceptR17I4Closed; `codex-4/research/git_codex/lead_r17_h1_i4_arc`). On the way: `I4C.i4Stage1ArchFree_holds` (R23 Stage 1,
  AcceptR17I4Stage1), `I4U.i4Stage1ConnectedR24_holds` (Stage 1 on revision R24), `I4V.i4HomotopicHalfArcLeaf_holds` (the last
  leaf, through a strengthened arc-site supplier that returns the homotopy to the requested path),
  `I4T.any_batch_kill_mem_nullFrontier`, `I4T.halfSubtractH2Equiv`.
- **I3 CLOSED**: `Poincare4D.H1.Handle.I3W.i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R` (gate AcceptR17I3Closed;
  `codex-2/research/git_codex/lead_r17_h1_i3/c3`), through `I3W.linkedHalfCutUpdateLeafR3_holds` (both modes and sides, every
  opaque `HandleResultR2`).
- With I2 (`H1I2.R16.i2GeometryW_holds`) and I5 (`I5X.i5GeometryW_holds`) of round 16, H1 has NO open leaf.
Row 8:
- `A9Y.smoothStageWithSeamRead (T) (m) : ∃ S : SmoothStage T m, SeamRead S` — the stage supplier with a seam-read certificate,
  every tree, both signs (AcceptR17A9SupplierR2).
- The frozen record is inhabited by CLOSED TERMS on both canonical pins:
  `A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2` and
  `A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2`
  (AcceptR17A9Inhabitants; `codex-4/research/git_codex/lead_r17_a9/c2`).
H2:
- Layout revision R2: `H2N.designedFitR2` (certified index-zero fit), `jointLayoutR2`/`jointSlabsR2`/`jointPushR2`,
  `H2N.a2_on_jointR2` (AcceptR17H2LayoutR2); wall and rim charts at every index and role, the cornered pieces of Y⁺ and Q⁺
  (AcceptR17H2A3Walls); collar data on the short slabs, `a3_on_jointR2_of_chambers` (AcceptR17H2A3Chambers).
Audit (no geometry): rows 5–7, 4, 12–13 — 67 accepted theorems inventoried, 15 connected by compiled terms, 23 gaps as
compiled `Prop`s, 6 orphans, 22 named statements to close (AcceptR17ResidualAudit;
`claude-q/research/git_codex/lead_r17_residual_audit`: `RESIDUALS.md`, `COUNTS.md`).
Everything else accepted in the round is a reduction, a frame revision or a refutation; `GATES_R17.txt` says which.

## 3. Decisions taken by the lead in round 17 (all adopted revisions have a re-proved consumer)

1. H2: the certified index-zero fit — layout revision R2 is the canonical H2 layout (checkpoint 11-21 §7.3).
2. I4: route R24 (connected-frontier split) instead of the obstructed R23 Stage 2; closed on it.
3. I3: the frozen leaf `LinkedHalfCutUpdateLeaf` abandoned (compiled loophole in `BoundaryCut`); R2, then R3 adopted; an
   anti-churn rule (a leaf's wording changes again only on a compiled, unconditional refutation); closed on R3.
4. Row 8: the stage supplier R2 with `SeamRead` and the R2 pins replace the opaque `.some` pins; the support of the core
   track is DERIVED from the construction (`joinSupportR2`), since nothing downstream constrains it.
5. Row 10: frame R4.5 with the compiled repairs `RepairedBallControl`, `RepairedFramedTower` (checkpoint 11-21 §7.8); 4 dead
   binders removed, 1 smoothness leaf moved into the iteration data — bookkeeping, no leaf closed.
6. H3: the Whitney framing datum belongs to the selected towers; the constant-height law is affirmed.
7. Reporting: rows 4–7, 12–13 re-based by the audit; progress is reported in percentages with their basis.

## 4. Open work by lane, with where to read (in restart order)

| Lane | State | First step on restart | Read |
|---|---|---|---|
| H1 assembly | every leaf closed; `H1Target` on the anchored realization NOT assembled (the four closures live in three scopes) and `OwnH1LeavesR22` not wired into the master frame | one scope whose environment sees I3 (`lead_r17_h1_i3/c3`), I4 (`lead_r17_h1_i4_arc`) and I5 (`lead_h1_i5_chain_r16_cx/r6`); compose with `exists_anchored_h1Target_of_i3_i4R22_i5` | `codex-4/…/lead_r17_h1_i4_arc/HANDOFF.md`, `codex-2/…/lead_r17_h1_i3/c3/HANDOFF.md` |
| H2 A3 | reduced to the collar data of the two pushed raw chambers; three closing modules are unbuilt drafts | build `H2NChamberBandsR2`, `H2NChamberCollarsR2`, `H2NA3R2` → `a3_on_jointR2` | `codex-3/…/lead_r17_h2_fit/t5/HANDOFF.md` (conversation `6b6879ca-…`) |
| H2 other rows | about 18 rows of 21 open; NEW upstream obligation from H3: `H3Y.H2CharacteristicHeightNorm` | B1, B2 (revision R3c) on `jointLayoutR2`; decide the height normalisation | `codex/…/lead_h2_frame_r16/leaves2/WAVE_R31.md`; `codex-desk/…/lead_h3_chain_r16/agy4/FOR_MASTER.md` |
| H3 | statements R5F PROPOSED, not final: the B-active MODEL package is not built (10 unbuilt drafts in `source/`) | build the ten model modules; only then freeze R5F; then leaves (12 groups) | `codex-desk/…/lead_h3_chain_r16/agy4/HANDOFF.md`, `LEAVES_H3_R5F.md`, `CHANGES_R5F.md` (conversation `2bbe6917-…`) |
| Row 8 | record inhabited on the two pins; the record for a general low-nonterminal tree with several ports NOT built; B5's port from the old record needs a decision (the old `core_image` equality has no replacement near the lower spine) | the general multi-port assembly; decide the B5 spine statement | `codex-4/…/lead_r17_a9/c2/GENERAL.md`, `HANDOFF.md`, `SUPPORT.md`; `codex-2/…/lead_row34_contract_r3/LEAVES_R3.md` |
| Row 10 | frame R4.5: 8 own leaves (`CF`, `U`, `J`, `O`, `M`, `Bind`, `SphereSource`, `B8`) + the Row 8 leaf `P`; its statements were written and attacked by ONE session | an independent attack of R4.5, then the engulfing leaf `U` | `codex-4/…/lead_row10_frame_r16/continuation8/LEAVES_ROW10_R45.md`, `HANDOFF.md`, `FOR_MASTER.md` (conversation `ac566a2a-…`) |
| Row 11 | 10 open leaves, untouched in round 17 | — | `codex-3/…/lead_row11_frame_r16/continuation6/LEAVES_ROW11.md` |
| Rows 5–7, 4, 12–13 | 22 named residual statements; almost all are the H3/H4/H6 leaves above; three bridges of their own (`rawStageComparisonTarget`, `CorrectedRequestRead`, `GPL.Global.globalDiskTransversalityTarget`); staging gaps (H1 I5 and the H2 layout are not on the master frame's `LEAN_PATH`) | the gap statements are UNREVIEWED descriptions — attack before use | `claude-q/…/lead_r17_residual_audit/RESIDUALS.md` |
| H6–H7, master | untouched; the master frame R4 must switch to R5F, R4.5 and the R2 layout | — | `codex-2/…/lead_h7_first_seam_r16/MASTER_R4.md` |

`…` = `research/git_codex`.

## 5. Statements found false or empty in round 17, and what the round taught

- `I3U.LinkedHalfCutUpdateLeaf` (degenerate carrier loophole, compiled; refutation criterion with a prose instance) → R3, proved.
- `I3V.HalfPatchCircleLeaf` (attach-mode patch unconditionally empty, compiled) and `I3V.LinkedHalfCutUpdateLeafR2`
  (criterion) — both written during the round, both retired.
- `I4S.I4Stage2ControlledGeneratorStep` and the first session's rank-drop residue: force `NullFrontierSubmodule = ⊤`
  (compiled obstruction, no actual counter-tail) → route R24; `I4T.I4Stage2ConnectedHalfPrepLeaf` (trap at the top of
  the band, compiled) → R2 of that leaf, proved.
- `Row3GeometryR32` with the old support `joinSupport`: EMPTY on the negative pin (compiled); the fixed cont5 core has no
  regular immersion on the positive pin (compiled) → derived support, inhabited.
- Row 10 R4.3/R4.4: the two refuted leaves replaced in R4.5; four dead binders.
- Two verdicts of the first (Opus, 19-minute) sessions were overturned by the second model with compiled theorems (the
  I3 leaf "survives"; the I4 Stage 2 route claims).
- Lessons: (a) a second model as reviewer of the first pays for itself; (b) but each fresh reviewer tends to rewrite the
  statement it reviews — cap it (a compiled, unconditional refutation or the proof goes on); (c) the author's own
  kernel-checked proof is the strongest test of its statement; (d) "opaque choice" blocks (`.some` pins, an opaque fit,
  an arc site with no homotopy statement) are resolved by strengthening the supplier, never by analysing the choice;
  (e) a support, a route or a wording fixed by the lead's decree was wrong repeatedly — derive it from the construction.

## 6. Workers and models

- Antigravity CLI only (`dispatch/tools/launch_agy.sh <task> <worktree> <PROMPT> [conversation]`, permissions auto-approved);
  no Codex session in this round. `THREADS_R17.txt` lists every run with its conversation id.
- Claude Opus 5.5 (high) in Antigravity: five sessions exhausted the individual quota in 17–19 minutes (reset 4.5 h): about
  95 session-minutes per window. In that time it closed I4 Stage 1 and built the H2 revision; lead scores 90/55/30/25/10.
- Gemini 4 Neon xhigh: 15 runs of the round (14 main runs and one 6-minute fix run); lead scores of the main runs
  100, 100, 100, 90, 80, 75, 70, 70, 70, 65, 65, 65, 60, 40 (mean 75%); three of them closed their target (I4, I3, the A9 inhabitants); one packet
  was sent back once by the gate (`_unsafe_rec`).
- All-time scoreboard (`coord/lead/MODEL_SCOREBOARD.md`): Codex gpt-6.2-sol ultra 82 scored runs, mean 77%, 55 min; Gemini 4
  Neon xhigh 37 scored runs, mean 82%, 58 min; Claude Opus 5.5 high 5 runs, mean 42%, 19 min (cut by the quota). Paired briefs of round 16 (13): 87% vs 82%; proving on sound statements
  82% vs 89% (84 vs 56 min); redesign 89% vs 77%; review 92% vs 82%.
- Machine: five sessions, one Lean process each, load 10–28; no incident. Boundary check from the event streams
  (`dispatch/tools/r17_status.py`): clean, except one depth-limited `find` on the worktrees root and two `pkill` by pattern
  on a session's own probes (rules sharpened in `COMMON_R17.md`).

## 7. Rules in force

- From the human: formal proofs without `sorry`/`admit`/new axioms; a conditional reduction is never the theorem; the lead
  writes no Lean; Antigravity is the main force (agy : Codex at least 7 : 3) and a running worker is never force-stopped;
  **progress is reported in percentages** (2026-11-22); no push unless asked, never force, remote `main` untouched.
- For workers: `dispatch/COMMON_R17.md` — boundaries of action; soundness rules (attack before proving, non-vacuity on
  every case, one canonical witness, opaque choices, revisions with re-proved consumers, four honest classes); recursive
  definitions through the recursor (no `_unsafe_rec` constant); the worker's audit walks the constants.
- For the lead: gate every packet (`accept.py`, exact types with `--expect`) before crediting it; the headline is the lower
  verifiable percentage; a re-basing is named as such.

## 8. Suggested first steps on restart (a suggestion, not a plan the human approved)

1. H1: the assembly scope and `H1Target` on the anchored realization (hours, not days) — the first frame fully closed.
2. H2: finish A3 (three drafts), then B1/B2 on `jointLayoutR2`; put `H2CharacteristicHeightNorm` into the H2 frame.
3. H3: build the B-active model package, freeze R5F, switch the master frame (6 modules listed in `FOR_MASTER.md`).
4. Row 8: the general multi-port record; then B4 → B5 on the R3.2 record (decide the B5 spine statement first).
5. Row 10: independent attack of R4.5, then the engulfing leaf; Row 11; H6–H7.
6. An Opus or Codex cross-check of the round's fresh statements that only one model family has seen (R4.5, R5F, the
   audit's 23 gap statements).

## 9. Closing record

The last worker run ended at 2026-11-22T19:04:11Z (A9 continuation 3, accepted). No worker process is running (checked: 0
Antigravity sessions of this project; two `agy` processes of another project of the human were never touched). All
accepted scopes of rounds 16 and 17 and the 120 gates are integrated on `integration` (`4da13b795c`, `40581ce09c`).
Publication: section 10 below.

## 10. Publication (2026-11-22, 19:12Z – about 21:20Z)

The human asked for the checkpoint to be frozen and the latest results to be put up as a pull request. Remote: the private
repository `ArtificialZeng/4D-topological-Poincare-lean`, by SSH. Nothing was forced; the remote `main` was not touched;
no local branch was rewritten.

**Five branch heads pushed unchanged** to `refs/heads/checkpoint-history/20261122T190411Z/branches/<branch>` (each
verified against `git ls-remote`): `agent/claude` `77a66ddf6d`, `agent/claude-q` `fc90293095`, `agent/codex` `050afc001d`,
`agent/codex-2` `c9bc3f69fc`, `agent/codex-4` `6bb3069595`.

**Three branches published as snapshot commits** under `…/snapshots/<branch>`, as at the checkpoints 20261113T175842Z and
20261116T035237Z. GitHub rejects their history ("GH001: Large files detected … pre-receive hook declined") because of two
dumps of frozen types committed on 2026-11-13, each over its 100 MB file limit:

- `research/git_codex/lead_placement_contract_r3/FROZEN_TYPES.txt` — 364,424,690 bytes, sha256
  `1bbd023754616bce8350f7330cd9c1d75587e3d77b20b3ad304550d1465d9e83` (in `agent/codex-3` and `integration`);
- `research/git_codex/lead_corrected_prefix_comparison/FROZEN_TYPES.txt` — 156,628,418 bytes, sha256
  `b4b165fca07649bc0d3a9bf25772c1eadb7fcfda2db05d4afe4d9f0c761d17d9` (in `agent/codex-desk` and `integration`).

A snapshot commit has the tree of the local head WITHOUT these files and, as parent, the snapshot of the same branch at
the previous checkpoint. So for these three branches the remote holds the complete tree of the head minus the named files,
but NOT the commit-by-commit history since 2026-11-10 and not the two files: those exist only in the local repository
(the shared object store of the worktrees). Each snapshot is also kept locally at
`refs/checkpoint-snapshots/20261122T190411Z/<branch>`; the tool checks that its tree differs from the head by exactly the
removed files.

- `agent/codex-3`: head `22f32b142c` → snapshot `085f0ad33b` (pushed, verified);
- `agent/codex-desk`: head `954f090e0a` → snapshot `146a8539bc` (pushed, verified);
- `integration`: head `b5a9f8dde0` (the commit that first added this section) → snapshot `e14fb36f2e` (pushed, verified;
  parent `cec10bbbef`, the snapshot of 2026-11-16). A second snapshot on top of it carries the commit that completed this
  section; its hash cannot stand in its own tree — it is at `…/snapshots/integration` and, by the convention of the earlier
  checkpoints, at `refs/heads/claude/latest-checkpoint-20261122` (`git ls-remote`), and in the local status board.

**The first attempt, for the record (the lead's error).** From 19:12Z to 20:48Z `tools/push_checkpoint.py` tried to push all
eight heads unchanged. Five were accepted; `integration`, `agent/codex-3` and `agent/codex-desk` were rejected eight times
each, because that tool retries a permanent rejection and prints only the last line of the server's answer. The lead had
met the same rejection on 2026-11-13 and 2026-11-16 and solved it with snapshots, but had left neither the method in the
tool nor a note in the checkpoint files, so it was found again from the remote's refs. Now `tools/publish_checkpoint.py`
(branch `agent/claude`, `research/git_claude/top_down_skeleton/dispatch/tools/`) checks what a push would upload for
oversized blobs first, builds the snapshot when needed, does not retry a pre-receive rejection and keeps the server's full
output in `push_logs/`. Use that tool at the next checkpoint: `python3 publish_checkpoint.py <timestamp> <branch>…`.

**Pull request.** Head `claude/latest-checkpoint-20261122` (the integration snapshot), base
`claude/latest-checkpoint-20261116` (the lead's previous checkpoint). It is two commits (the two snapshots): everything
integrated since the checkpoint of 2026-11-16 (74,988 files added, 6 modified — the coordination records, the accepted
scopes of the rounds since then with their compiled objects, 120 gates). The existing draft pull request #1 (`codex/verified-checkpoint-20261119`,
Codex's archive of 2026-11-19) has the SAME base and is two commits on it; it is NOT merged into this checkpoint — its
author-compiled packets were not gated by the lead — and it is not changed by this one. The lead cannot open a pull
request itself (no `gh` on this machine; the built-in browser is not signed in to GitHub): the human opens it from
`https://github.com/ArtificialZeng/4D-topological-Poincare-lean/compare/claude/latest-checkpoint-20261116...claude/latest-checkpoint-20261122?expand=1`
with the text of `PR_BODY.md` in this directory. Whether it has been opened is recorded on the status board.

**Seven local-only branches of Codex's continuation of 2026-11-18/19 backed up as first snapshots** (21:01Z–21:04Z; each
pushed and verified at `…/snapshots/<branch>`). They fork from `integration` at `bd8870c1de` (the head of the 2026-11-16
checkpoint), so their history contains the same two oversized files; each snapshot has the tree of the branch head without
them and, as parent, `cec10bbbef` (the published snapshot of `bd8870c1de`). These are Codex's working branches, 36–207
commits beyond that point; the lead has NOT reviewed or gated their content — the backup only protects it.

- `codex/actual-whitehead-meridian-disk-cut` `ce3a359f2f` → `9e71ce7b00`
- `codex/actual-whitehead-outer-loop-theorem` `16f684fd05` → `e4af446669`
- `codex/whitney-sheet-pair` `d13fbfca83` → `cec8a4e112`
- `codex/b7-graft-tree` `d23d7f9e65` → `e83b990c28`
- `codex/b7-smooth-collar` `e675f3bb7f` → `f90f125ea2`
- `codex/h1-arc-assembly` `79b5378677` → `090ecc2ee7`
- `codex/gpl-global` `2c9b5812a2` → `c5416c4663`

**What the remote does not hold** after this publication: the two oversized files; the commit-by-commit history of the ten
snapshot branches since their last published point; untracked files of the worktrees (run directories, scratch).
