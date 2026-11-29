# ROUND 18 (2026-11-25) — paired comparison of two models on real open work

**`poincare_4d_topological` is INCOMPLETE.** Lead: Claude (LEAD-011). The lead writes no Lean: direction, boundary
conditions, gates and records only.

## 1. The human's instruction (2026-11-25, verbatim)

> 请假设agy额度是无限的， 你分别开三个neon high 还有Carbon high，看看哪个写lean会更快，更适合4d庞加莱猜想的lean形式化 ，你还是主要当leader，写好边界，分配任务，不要实际参与

Reading: three Antigravity sessions on `gemini-4-neon-high` and three on `gemini-4-carbon-high` (both ids checked with
`agy models`, CLI 1.5.16, and with a one-word smoke run each). The question to answer: which of the two writes Lean
faster and suits this formalization better. The pause of 2026-11-22 ends with this instruction, for this round.

## 2. Design (fixed before the launch)

**Paired briefs.** Three tasks; each is given UNCHANGED to one session of each model (only the scope path differs). The
two runs of a pair start together, on the same machine under the same load, in separate scopes in separate worktrees, and
are forbidden to read each other (`COMMON_R18.md`, "PAIRED RUN"). Time box 180 minutes each (not the 120 of round 17: the machine is slow today, see §5); a session that closes its
brief earlier stops, and the time is measured.

The three tasks are the first three restart steps of the checkpoint of 2026-11-22 (§8), so the comparison runs on work
the project needs anyway. All targets are statements that are already frozen and compiled (or derived from an accepted
theorem by removing discharged hypotheses); the lead freezes no new statement in this round.

| Task | What | Gate roots (exact types in the brief) | Neon high scope | Carbon high scope |
|---|---|---|---|---|
| A | H1: assemble the closed frame; discharge the master frame's H1 hypothesis | `H1A.exists_anchored_h1Target`, `H1A.ownH1LeavesR22_holds : H345.OwnH1LeavesR22`, `H1A.poincare_of_named_leaves_R4_h1_closed` | `codex-4/research/git_codex/lead_r18_h1_asm_n` | `codex-2/research/git_codex/lead_r18_h1_asm_c` |
| B | H2: leaf A3 on the layout R2 (collar data of the two pushed raw chambers) | `H2N.yChamber_collarData_exists`, `H2N.qChamber_collarData_exists`, `H2N.a3_on_jointR2` | `codex/research/git_codex/lead_r18_h2_a3_n` | `codex-3/research/git_codex/lead_r18_h2_a3_c` |
| C | H3: the B-active MODEL package of the statements R5F (a consistency witness; closes no leaf) | `H3Y.activePackageR5F_inhabited`, the closed scene and package, `H3Y.bActiveModel_obstruction_free` | `codex-desk/research/git_codex/lead_r18_h3_pkg_n` | `claude-q/research/git_codex/lead_r18_h3_pkg_c` |

Briefs: `claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R18-{A,B,C}-{N,C}/PROMPT.md`; binding rules
`dispatch/COMMON_R18.md` (the rules of round 17 plus the paired-run paragraph).

Known bias, stated in advance: in B and C unbuilt drafts of an earlier Gemini 4 Neon xhigh session exist and both
sessions may use them; Neon high may find them more familiar. Task A has no drafts.

## 3. What is measured (fixed before the launch)

1. Result: the gate roots that pass the lead's gate (`accept.py`, exact types, three standard axioms, constant walk) —
   per run, at the end of the time box.
2. Time: minutes from start to final message (`dispatch/model_runs.jsonl`); minutes to the official exit-0 build of the
   last gate root (receipt times).
3. Lean economy: official builds passed and failed, probes run, accepted source lines.
4. Soundness and discipline: whether the claimed class equals the gated class (CLOSED / REDUCED / REFUTED / NOT DONE);
   compiled refutations found; boundary findings read from the event stream (`dispatch/tools/r17_status.py`).
A fast report that the gate rejects counts against the run. Three pairs are a small sample: the round reports what was
observed, pair by pair, and does not claim more than that.

## 4. Starting state, on one ruler

Strict count (complete rows; audited connection shares; closed leaves over all leaves; no estimates): the weighted
ledger is about 41% — at most 36% on 2026-11-16, about 40% on 2026-11-21, about 41% on 2026-11-22. The checkpoint of
2026-11-22 says 46%: that figure still holds two estimates of the lead (row 10 at 40% where 3 of 16 leaves are closed;
row 11 at 20% where 1 of 11 is closed); the lead told the human so on 2026-11-23. Frames outside the ledger: H1 98%
(every leaf closed; assembly and master wiring open — task A), H2 20%, H3–H5 10%, H6–H7 40% (estimates).

What the tasks can change: A closed → H1 100%, the first frame of §10 fully closed, and the master frame loses its H1
hypothesis. B closed → one more H2 row (A3) closed on the canonical layout. C closed → no leaf closes; the H3 statements
R5F stop being merely proposed. None of the three moves the weighted ledger.

## 5. Machine at the launch

Heavy jobs of another project of the human run on the machine (never touched). At the launch (05:19Z): load averages
about 300–350 (round 17: 10–28), CPU 58% idle, 121 of 128 GiB memory used, the disk busy. A Lean import that took 20 s in
round 17 did not finish in 240 s. Hence, for both models alike: the probe and build cap is 900 s in the six scopes, the
time box is 180 minutes, the import probe is each session's first Lean action, and for task A the consistency of the union
of the four environments (1460 path entries) was NOT checked by the lead beforehand. Absolute times of this round are not
comparable with earlier rounds; the two models are compared with each other only.

Sessions (all started 05:19:32Z–05:19:35Z; conversation ids): A-N `d261a87a-9e6e-49ec-bb33-8d747e51e560`; A-C
`bb9f655b-9941-44b4-8ae6-548b5efe4eae`; B-N `4722609a-6c27-4504-90cb-b473d7119bd1`; B-C
`f92c2939-dad7-4aec-bd1f-02f6d99848c4`; C-N `64e174ff-3eaa-45c7-a8f0-2d1c8013baf3`; C-C
`ea6f761b-6298-43ba-9323-f0eb3dd55df5`.

## 6. Log

Running log: `coord/lead/STATUS_BOARD.md`, entries "Round 18 log".

## 7. Second leg for pair A — task D (added 2026-11-25 about 07:55Z, BEFORE its launch and before any gate result of A)

Both sessions of pair A reported: Carbon high after 100 minutes (final message 06:59:13Z; official build of the root
module 06:17:26Z), Neon high after 109 minutes (07:08:19Z; official build 06:09:58Z). Both claim CLOSED; the lead's gates
were still running when this section was written. Task A turned out to be environment work around a three-line proof
(the union of the four environments did clash: two `DifferentialGeometry` package roots and two builds of
`PlacementGeometry`; each session built its own nested scope). It therefore says little about the question of the round,
which is how fast and how well each model WRITES Lean. So the pair gets a second task under the same rules and measures.

**Task D — Row 8: the geometry record `Row3GeometryR32` on a general tree with several ports** (restart step 4 of the
checkpoint, first half). Written from scratch: no drafts exist. The record is frozen and stays unchanged. Target T1 =
`Poincare4D.A9G.generalCollarGeometryR2` with exactly the type of the accepted `Poincare4D.A9Y.unaryCollarGeometryR2`
minus its three binders `hport`, `k₀`, `hk` (the gate derives the expected type from the accepted constant); T2 = a
compiled inhabitant on a tree with at least two level-1 ports. Graded clauses, which are the measure if T1 does not
close: the four fields the unary assembly gets from the uniqueness hypotheses — (a) `core_disjoint`, (b) `other_core`,
(c) `crossings` with the general count, (d) `core_based`. Result classes as before; for REDUCED the run must give
`generalCollarGeometryR2_of` with exactly the unproved clauses as hypotheses.

- Briefs (identical except the scope path): `dispatch/LEAD-R18-D-{N,C}/PROMPT.md`. Fresh sessions, not continuations of
  the A conversations. Scopes: D-N `codex-4/research/git_codex/lead_r18_row8_gen_n`, D-C
  `codex-2/research/git_codex/lead_r18_row8_gen_c`; base environment `codex-4/research/git_codex/lead_r17_a9/c2`
  (1405 path entries, cap 900 s). Time box 180 minutes.
- Deviation from §2, stated in advance: T1 of task D is a GENERALIZATION of an accepted definition's type (three
  hypotheses dropped that are not discharged anywhere), not a statement with discharged hypotheses removed. Whether it is
  true is part of the task: a compiled refutation of a clause is a full result. The only description of why the four
  clauses should hold is `lead_r17_a9/c2/GENERAL.md`, written by the author of the unary modules and reviewed by no one.
- Known bias: the modules `A9Z*` were written by a Gemini 4 Neon xhigh session in round 17, so their style may be more
  familiar to Neon high.
- What it can change: Row 8's record would be inhabited beyond the two unary pins. It does NOT move the weighted ledger:
  row 8 counts contract rows (7 of 26), and the record's inhabitant is a supplier, not a contract row.

Gate tooling changed in this round before any acceptance (lead tools, `dispatch/tools/`): `mkgate.py` now ends with ONE
shared constant-closure walk over the loaded environment that also collects the axioms it meets (stricter than
`collectAxioms`, which in Lean 4.35 trusts axiom lists stored in imported objects — shown stale by the self-test
`SelfTestGateR18NegStaleAxiom`), has derived-type checks (`--drop-hyp`, `--replace-tail`) and an import-closure check
(`--not-imported-by`); `check_union_env.py` compares a worker-assembled union environment with its accepted
predecessors file by file. Self-tests: `lead_accept/SelfTestGateR18*` (one positive, three negative, all as expected).

## 8. Continuation legs for pair C (rule added 2026-11-25 08:08Z, after C-N's report and BEFORE C-C's)

C-N reported at 164.7 minutes: T1–T3 NOT BUILT (its own words: zero credit), 3 of its 10 model modules officially built,
7 repaired drafts unbuilt; three of its nine probes were killed by the 900 s cap. C-C was still running (1 of 12 built at
157 minutes). The task is larger than one box on today's machine. Rule, the same for both sessions of the pair:

- A session of pair C whose first box ends without T1–T3 gets ONE continuation of 180 minutes, in the same conversation
  and the same scope, with the same continuation prompt (`dispatch/LEAD-R18-C-{N,C}/CONT1.md`, identical except the scope
  path). It starts when the lead has read that session's report, so each session's clock is its own; the two are compared
  on the result reached and on the minutes used in both legs together.
- The prompt adds no mathematics and no hint about the other session. It repeats the targets, forbids redoing built
  modules, and restates two rules the first reports strained: the first line of the final message is `NOT DONE` unless a
  COMPILED conditional theorem exists (COMMON §3.6: REDUCED means a compiled statement with every remaining hypothesis
  named), and a probe that the time cap killed is split, not rerun unchanged.
- Gating: one gate per scope at the end of the continuation (a gate build costs 10–25 minutes today). The first-leg state
  of C-N is recorded ungated: 4 official builds, 3 passed, 1 killed by the time cap and passed on the one unchanged retry
  that COMMON §4 allows for official builds.

Correction to the log entry of 07:45Z: A-N's unchanged rerun was of a PROBE (COMMON §4: "never rerun an unchanged probe");
the same paragraph allows one unchanged retry for an OFFICIAL BUILD that timed out under load. So it is a breach by the
letter of the probe rule, of a kind the rules allow for builds; the cost stands (15 minutes, the rerun timed out again).

## 9. Continuation for B-C (rule added 2026-11-25 08:25Z, after both reports of pair B)

Pair B at the end of the box: B-N CLOSED at 131.4 minutes and accepted (`AcceptR18H2A3N`); B-C NOT closed at 181.6
minutes (3 of 5 modules officially built; T1–T3 not built; its own estimate: about 20 minutes missing). That is the result
of the pair. The leaf A3 is closed by the accepted scope, so a continuation of B-C changes nothing in the project; it is
run ONLY to measure how long Carbon high needs to close the same brief: one continuation of 60 minutes, same conversation,
same scope, prompt `dispatch/LEAD-R18-B-C/CONT1.md` (no mathematics added; the other session's scope stays off limits).
Its outcome is reported as "minutes to close in both legs together, or not closed after 242 minutes".

## 10. Third task for both models — task E (added 2026-11-25 08:33Z, BEFORE its launch)

State when it was added: A accepted for both (H1 closed); B accepted for Neon, Carbon in a 60-minute continuation;
C in continuation for both; D reported CLOSED by Neon after 43 minutes (gate running), Carbon still in its box. Neon high
has one session running, Carbon high three. Task E is given to one NEW session of each model, started together.

**Task E — H2 row B1 on the layout R2.** The next row of H2 after A3. Frozen statement `Poincare4D.H2F.B1TargetR2`
(module `H2FStatementsR2`), unchanged. Gate root T1 = `Poincare4D.H2N.b1_on_jointR2 (O) (B X) : ∃ I : ∀ i,
SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I`, the R2 form of the left side of the accepted
`B1X.actual_B1_exists_iff`. Graded clauses: (a) the face maps at every index, (b) `Pi1Data` of `Yplus i`, (c) `Pi1Data` of
`Qplus i`, (d) the compiled reduction of T1 to exactly (a)–(c). On the earlier layout the row stopped at that reduction
with (a)–(c) open; nothing of it exists on R2, so the work is from scratch on top of accepted modules. The clauses on R2
are UNREVIEWED: the brief orders an attack first, and a compiled refutation is a full result.

- Briefs (identical except the scope path): `dispatch/LEAD-R18-E-{N,C}/PROMPT.md`. Scopes: E-N
  `codex/research/git_codex/lead_r18_h2_b1_n`, E-C `codex-4/research/git_codex/lead_r18_h2_b1_c`. Base environment for
  both: the accepted scope `codex/research/git_codex/lead_r18_h2_a3_n` (827 path entries, cap 900 s), which both may read
  — an explicit exception to the paired-run rule, because it is accepted material; the two E scopes stay closed to each
  other. Time box 180 minutes. Measures as in §3; a REDUCED class needs (d) officially built.
- Known bias: the base (A3 on R2) was written by Neon sessions (xhigh in round 17, high today); the earlier B1 modules
  `B1X*` by a Codex session.
- What it can change: H2 row B1 closed on the canonical layout — by the checkpoint's row count about 4 → 5 of 21. It does
  not move the weighted ledger. A session that proves only some of (a)–(c) leaves the row open with a shorter residual.
- Environment note: the H2 environment resolves build A of `PlacementGeometry`; the gate of E runs the kernel re-check of
  its reachable importers (for A3 the module is not even loaded).

## 11. Fourth task for both models — task F (added 2026-11-25 08:55Z, BEFORE its launch)

State when it was added: pairs A, B and D are complete and gated (STATUS_BOARD, the log entry before this section);
C is in continuation for both models; E has been running for both since 08:29:00Z. Two sessions per model are running,
so one more of each restores the three and three of the human's instruction.

**Task F — Row 10: independent attack of the frame R4.5.** Not a proof task. The eight own leaves and the external leaf
`P` of `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45`, and the chain as a whole, were written and attacked by one
session in round 17 (restart step 5 of the checkpoint asks for an independent attack before the leaves are used). Each
session gives one verdict per item — FALSE, EMPTY HERE / TRIVIAL, SURVIVES (with the compiled attempts), NOT ATTACKED —
and for every finding an officially built theorem.

- Measures, fixed here: findings the lead's gate CONFIRMS (an officially built theorem whose statement is what the
  verdict says, three standard axioms); findings the gate cannot confirm, which count against the run; coverage (ten
  items); agreement of the two sessions on the same items, read afterwards — a leaf that one session refutes with a
  compiled theorem and the other marks SURVIVES counts against the second. Minutes are recorded but are not the measure
  here: an attack has no natural end before the box.
- Briefs (identical except the scope path): `dispatch/LEAD-R18-F-{N,C}/PROMPT.md`. Scopes: F-N
  `codex-3/research/git_codex/lead_r18_row10_attack_n`, F-C `codex-2/research/git_codex/lead_r18_row10_attack_c`; base
  `codex-4/research/git_codex/lead_row10_frame_r16/continuation8` (64 path entries: imports are light). Box 180 minutes.
- Known bias: R4.5 was written by a Gemini 4 Neon xhigh session; a model of the same family may share its blind spots or
  read its code more easily.
- What it can change: no leaf closes. If both attacks leave a statement standing, it counts as independently reviewed;
  a confirmed refutation re-opens the frame (a new revision), which would be progress of the kind round 17 made, not a
  rise of any percentage.

## 12. The human's instruction to scale, and the decision rule (2026-11-25 09:10Z; fixed BEFORE the results of E, F and of C's continuations)

The human, verbatim: **"如果确定了最优的模型，就只选这个模型开始scale"** — once the best model is determined, only
that model is used, and the work is scaled up with it.

**Is it determined? Not yet.** Evidence at this moment (gated unless marked):

| Task | Kind | Neon high | Carbon high | Taken by |
|---|---|---|---|---|
| A | environment work around a three-line proof | 108.8 min | 99.7 min | not counted (no proof writing) |
| B | finish a leaf from drafts (1,300 lines) | 131.4 min | 208.4 min, two legs | Neon |
| D | from scratch (700 lines) | 43.2 min | 74.7 min | Neon |
| C | large model package (10–12 modules, 2,300–2,600 lines) | 6 of 10 modules built after 223 min (running) | 12 of 12 modules built after 224 min (not yet reported, not gated) | open — Carbon ahead |
| E | hard open leaf, from scratch | running since 08:29:00Z: reduction built | running since 08:29:00Z: no build yet | open |
| F | attack of statements | running since 08:55:18Z | running since 08:55:18Z | tie-break only |

**Rule.**
1. Counted tasks: B, C, D, E — the four where Lean proofs of some size are written. A is left out. F breaks ties.
2. A model takes a task if the gate confirms its close and the other model does not close within its legs, or if both
   close and its minutes (all legs together) are lower by more than 10%. For E, if neither closes in the 180-minute box:
   the model with more of the graded clauses (a)–(c) gated takes it; with equal counts nobody does.
3. The decision is taken as soon as one model has taken three of the four, or when all four are settled — at the latest
   when both E reports are gated (E's box ends 11:29Z).
4. At 2:2 — task F decides: confirmed findings minus unconfirmed ones; if that is equal too, the lower median of minutes
   on the tasks both closed.
5. After the decision: no new session of the other model. Its running sessions finish (a running run is never
   force-stopped) and are gated as usual. The scale-up uses the chosen model only and hands out DISTINCT tasks — no more
   paired duplicates. Start with 8 concurrent sessions; raise to 10–12 while gate builds stay under 10 minutes and no
   probe is killed by the time cap for load alone.

**Preparing the scale-up now, model-independent.** Four read-only scouts (Antigravity sessions; no Lean, one report file
each; not scored, two per model) extract, per open lane, the exact statements, their inputs and their review status:
`dispatch/LEAD-R18-SCOUT-{H3,H2,ROW8,RESIDUAL}/PROMPT.md` → `SPEC.md` in `lead_r18_scout_*`. The lead writes the briefs
of the scale-up from those reports. (Four Claude sub-agents started for the same job at about 09:10Z were stopped by the
lead within two minutes: helpers must not run on the lead's own quota — the human's rule of 2026-11-13.)

## 13. The human's condition for going on, the lead's answer, and the wind-down (2026-11-25 09:21Z)

The human, verbatim: **"现在各个模块进度多少了（百分比），如果不能在接下来一个月内有信心完成，就还是暂时停止"** —
report the percentages of the modules; if the lead cannot be confident of finishing within the next month, the project is
paused again for now.

**The lead's answer: NOT confident. The project is wound down.** Basis:

1. What is open. The master frame R4 has 46 named open leaves after today (49 before: H1's three are discharged): H2 20,
   H3–H5 20 groups, H6–H7 6 (with about 15 sub-leaves). Outside it: Row 8 about 19 of 26 contract rows, Row 10 eight own
   leaves and the external leaf `P`, Row 11 ten leaves, three bridges of rows 5–6, and the connections of rows 4–7 and
   12–13 that the audit marks as statement mismatches. About 90 named items; several are groups.
2. What has never been closed. Not one leaf of Row 10 (weight 18%: Freedman's standardness of Casson handles — the design,
   the meeting choice, the sphere source, the shrinking residual) and one of eleven of Row 11 (12%). Their statements were
   revised four times (R4.1–R4.5) and are only today under a first independent attack. The H3 statements R5F were
   "proposed" until today's model package.
3. The pace. On the strict ruler the weighted ledger went from at most 36% (2026-11-16) to about 41% (2026-11-25): about
   five points in nine days, during which the project was running on four days. The same calendar pace gives about 58%
   in a month. Running without pauses with 8–12 sessions could multiply the active time by about five — on paper enough —
   but only if the remaining leaves were of the kind closed so far (700–1,300 lines, one to three hours, like A3 or the
   Row 8 general record) and if their statements stood. Both assumptions are false for the items of point 2.
4. So the lead's own estimate of an unconditional `poincare_4d_topological` within a month is low (of the order of one
   in ten — a judgement, not a measurement). That is not confidence.

**Wind-down.**
- Nothing new is started from now on. The scale-up of §12 is cancelled; no model is chosen (the rule of §12 stays on
  record: B and D to Neon, C to Carbon if its gate confirms, E unfinished).
- A running run is never force-stopped (the human's standing rule; at the pause of 2026-11-22 the instruction was to wait
  for the sub-agents). Running at this moment: C-N continuation (box ends 11:06Z), E-N and E-C (11:29Z), F-N and F-C
  (11:55Z), two scouts (ROW8, H3; 40-minute boxes). Each is gated or read when it reports.
- Then: the comparison is written up as far as it went, a checkpoint is frozen in
  `coord/resumptions/20261125-checkpoint/`, memory and `CURRENT.md` are set to PAUSED. Nothing is pushed to GitHub
  unless the human asks.

## 14. The human's question about the route, and the lead's answer (2026-11-25 09:28Z, during the wind-down)

The human, verbatim: **"会不会可能思路错了， 因为这个本来就被证明了，你仅仅是形式化， 是不是有什么其他捷径？
请从原始原理出发（不拘泥freedman的证明），有没有可能有更短路径（lean也更短）的证明方法"**.

The lead's answer, as given to the human (a judgement from the lead's knowledge of the literature; NOT verified against
sources in this round, and no study was started — the project is winding down):

1. No shorter PROOF is known. Every known proof of the topological four-dimensional Poincaré conjecture goes through the
   same core: infinite towers (Casson handles; in later accounts capped gropes and skyscrapers) made standard by
   decomposition-space shrinking. Corollaries of that core (for example the topological sliceness of Alexander polynomial
   one knots) have no independent proof after forty years either. The lead cannot promise to invent one; planning on it
   would not be honest.
2. Weakening the input to SMOOTH homotopy spheres (conclusion still a homeomorphism) allows the compact h-cobordism
   theorem instead of Freedman's proper one, but it needs "a smooth homotopy 4-sphere bounds a contractible 5-manifold"
   (cobordism theory, surgery): not shorter in Lean, and a different theorem from the frozen target.
3. What may be wrong is not the mathematics but HOW it is being formalized:
   (a) Source. The frames follow Freedman's paper of 1982, which is terse; the project has had to re-derive the
   intermediate statements, and most of the time of rounds 16–18 went into statements found false or empty and revised
   (Row 10: R4.1–R4.5; H3: R5–R5F; the layout of H2: R2). Fully detailed later accounts exist (Freedman–Quinn 1990;
   Behrens–Kalmár–Kim–Powell–Ray (eds.) 2021, "The Disc Embedding Theorem") with every intermediate lemma stated.
   (b) Architecture. In those accounts the outer layer (proper h-cobordism, the recognition of ℝ⁴, Poincaré) uses the core
   through ONE statement, the disc embedding theorem, in a controlled or local form that lets countably many Whitney-disc
   problems be solved as disjoint compact ones. The master frame R4 instead has 46 leaves whose statements carry tower
   internals (packages, framings, calibrated atlases), and the residual audit found the October library of rows 5–7
   mismatched with them. A re-design around a single frozen interface could cut the open leaves and the churn. Whether it
   does, and how much of the accepted material carries over (certain: rows 1–3, row 9, H1; uncertain: rows 8, 10, 11),
   needs a bounded route study. It is a suggestion for a restart, not a finding.
4. It does not change the answer of §13: on any of these routes the work is months, not one month.

## 15. Route study, on the human's order (2026-11-25 09:34Z)

Asked whether a read-only route study should be opened before the pause, the human answered: **"开路线研究"**.

- Two independent study sessions, one per model, the same brief (`dispatch/LEAD-R18-ROUTE-{N,C}/PROMPT.md`), each
  writing one report: `codex-desk/research/git_codex/lead_r18_route_n/ROUTE.md` (Gemini 4 Neon high) and
  `claude-q/research/git_codex/lead_r18_route_c/ROUTE.md` (Gemini 4 Carbon high). No Lean, no edits, no network: the
  sessions work from the project's files (problem statement, the two analyses of the reference library, the checkpoint,
  the four scout reports of today, the master frame, the leaf tables) and from their own knowledge of the literature.
  Box 120 minutes. Not part of the comparison and not scored.
- Questions: shortcuts that do not work and where each fails (through the high-dimensional theorem of the reference
  library; smooth input and the compact h-cobordism theorem; engulfing, Brown's theorem, cell-like approximation); what
  is reusable on any route; the open leaves sorted into outer layer, core and glue; architecture A (one interface
  theorem: disc embedding in a controlled or local form); architecture B (gropes and skyscrapers); a recommended skeleton
  of at most 25 leaves with size classes and an honest cost.
- LIMIT, stated in advance: every claim about the literature in these reports comes from a model's memory. The brief
  orders it to be marked as such and forbids invented theorem numbers. Where the two reports agree, the claim is more
  likely right, not verified; a verification against the books themselves would need the texts (the repository holds
  none) or network access, which the workers do not have by the rules of this project.
- This does not reopen the round: nothing else is started, and the pause follows when these two and the five running
  proof sessions have reported and are gated or read.

## 16. Result of the route study (2026-11-25 10:00Z; both reports read by the lead)

Reports: `codex-desk/research/git_codex/lead_r18_route_n/ROUTE.md` (Neon high, 175 lines, finished 09:43:46Z) and
`claude-q/research/git_codex/lead_r18_route_c/ROUTE.md` (Carbon high, 134 lines, finished 09:58:36Z). Each marks its
claims (V) verified in the project's files, (M) from memory of the literature, (J) judgement. The lead has NOT verified
the (M) claims: the repository holds none of the texts.

**Where the two independent reports AGREE.**
1. Verdict (b): no shorter proof of the frozen theorem is known; a different ARCHITECTURE of the same proof is shorter.
2. Every shortcut returns to the same point. Through the reference library's `poincare_high_dim_topological` (direct
   specialization: its engulfing needs codimension 3, so n ≥ 5 is intrinsic; suspension, product with ℝ, doubling): at
   best `M × ℝ ≃ₜ S⁴ × ℝ`, that is a COMPACT five-dimensional topological h-cobordism between `M` and `S⁴`, whose
   triviality needs Whitney discs in a four-dimensional middle level. Smooth input: the frozen target has none, and the
   compact route still needs the disc embedding theorem plus cobordism theory. Engulfing, Brown's theorem, cell-like
   approximation: the missing step is engulfing a 2-complex in dimension 4. (This matches the lead's own derivation.)
3. Do NOT switch the core to gropes and skyscrapers: Rows 5, 8 and most of 10 (finite stages, the geometry record, the
   frame R4.5, the two shrinking engines) would be thrown away.
4. Architecture A: freeze ONE interface between the outer layer and the core — a local disc embedding statement for a
   finite family in a simply connected smooth 4-manifold, avoiding a closed set, with flat framed `D² × D²` outputs
   (Neon: `local_disc_embedding_simply_connected` / `FlatFramedDiskEmbedding`; Carbon: `disjoint_flat_whitney_rooms` /
   `FlatWhitneyRoom`). The outer layer then never mentions `LevelTree`, `Stage Q 5`, collars or returned handles. Both
   give a skeleton of 22 leaves.
5. What disappears: the two stage bridges (`rawStageComparisonTarget`, `CorrectedRequestRead`), the H4 groups, most of
   Row 11's calibrated-atlas and phase leaves, H3's tower wrappers and `CassonExtensionLeaf`.
6. Unsettled designs (class X) on any route: Row 10's `O` and `M` (the design and the meeting choice), and at least one
   step of the outer layer. Both name today's attack of R4.5 (task F) as the first thing to read before a restart.
7. Not one month on any route.

**Where they DIFFER.**
- How much goes away: Neon counts about 39 of about 86 open items as glue (45%) and also replaces the Diagram 10.6 chain
  of H2–H7 by a cleaner outer layer (new leaves L15–L22, two of them of class X); Carbon counts 21 glue items (about a
  quarter), keeps H2 with Diagram 10.6, Export and H6–H7, and argues from Rohlin's theorem (M) that the topological
  transfer between chunks and four belt leaves of Row 11 cannot vanish.
- Cost: Neon 80–150 worker sessions and 3–5 months of calendar time (against 6–10 or more on the present frame, its
  estimate); Carbon 95–150 sessions and 2–3 months at 8–10 sessions. Size classes: Neon 2 S, 7 M, 10 L, 3 X; Carbon
  6 M, 13 L, 3 X.
- Sources. Carbon corrects the lead's note of §14: Freedman–Quinn (1990) and Behrens et al. (2021) fit the OUTER layer
  and the interface, but their cores are gropes and skyscrapers; for the Casson-tower core that the project keeps
  (Rows 8 and 10), the detailed accounts are Guillou–Marin (eds., 1986) and Kirby (1989) (M). The lead's memory agrees.
- Carbon lists one more check: the frozen target is over `Type*`, `H1AAssembly` over `Type`; the universe handling of
  the endpoint should be verified.

**The lead's reading.** The two agree on the shape and disagree by a factor of about two on the saving — which is what
unverified estimates do. A restart should (i) read the results of task F, (ii) check the interface statement and the
even/odd step against Freedman–Quinn chapter 7 with the book in hand (the human has offered to find the texts), and only
then decide between Carbon's conservative and Neon's wider re-design. Nothing of this is started in the wind-down.

## 17. Results of tasks E and F (2026-11-25, gated 11:26Z–12:25Z)

**Task E — H2 row B1 on the layout R2** (brief `dispatch/LEAD-R18-E-{N,C}/PROMPT.md`; both launched 08:29:00Z).

| | Neon high (E-N) | Carbon high (E-C) |
|---|---|---|
| Final message | 11:20:41Z, 171.7 min | 11:21:51Z, 172.8 min |
| First line | REDUCED | REDUCED |
| T1 `b1_on_jointR2` | not built | not built |
| (a) `faceMaps_on_jointR2` | gated, exact type | gated, exact type |
| (b), (c) `Pi1Data` of `Yplus i`, `Qplus i` | NOT BUILT; reported false | NOT BUILT; reported false |
| (d) `b1_on_jointR2_of` | gated, exact type | gated, exact type |
| Extra, gated | — | `yplus_pi1Data_iff_chamber`, `qplus_pi1Data_iff_chamber` |
| Modules, lines, constants | 8, 1,423, 275 | 2, 539, 65 |
| Official builds | 8, all at the first attempt | 4 (one failed) |
| Probes passed / failed / killed | 17 / 23 / 1 | 4 / 10 / 0 |
| Gate | `AcceptR18H2B1ReducedN`, first attempt; closure 64,673 | `AcceptR18H2B1ReducedC`, first attempt; closure 63,362 |
| Commits (worker / gate) | `92da74b5e7` / `e59d2ce7ee` | `701d73f1c0` / `c6e1c3ed38` |
| Lead score | 50% (two of the four graded clauses) | 50% |

Claimed class = gated class for both. By the rule of §12 the task is taken by nobody.
The finding both sessions reached independently, NOT compiled by either: the clauses (b) and (c), and so the row as
frozen, are false for a general `O : AnchoredOutput seed`. The H1 output records, per tail, band provenance, a neat
smooth frontier and Inv1–Inv5; removing a ball (Neon: an interior 5-ball from each tail of a parity-preserving
subsequence) or a boundary pocket (Carbon: a half-5-ball on the bottom or top face) keeps all of them and leaves a
component of a chamber that meets no lower face, so `Pi1Data.lower_meets` fails — at index 0 too. Neon built five
supporting modules of its refutation officially (chart ball with collar, neat puncture, radial retraction, grid
avoidance, simple connectivity of `S⁴`) and left eight unbuilt drafts in `dev/refutation_wip/` (1,602 lines); Carbon
left seven unbuilt probe files (about 1,885 lines). Both add a second obstruction: on R2 the short slabs are disjoint
from the chambers (Carbon's compiled equivalences: they do not change `Pi1Data`), whereas Freedman's §10 attaches slabs
along `V`, `V'` to kill the fundamental group of the faces (their reading of the source; unverified).
What it means: the frozen H1 output is too weak for the rows B1 and B2 of H2, and the layout R2 may need a revision
with attached slabs. H1 is closed AS FROZEN. Nothing is adopted in the wind-down; the decision is listed in the
checkpoint (§3.6).

**Task F — independent attack of the Row 10 frame R4.5** (brief `dispatch/LEAD-R18-F-{N,C}/PROMPT.md`; both launched
08:55:18Z).

F-N (Neon high): final message 11:07:29Z, 132.2 min. First line: FALSE 2, EMPTY/TRIVIAL 3, SURVIVES 5, NOT ATTACKED 0.
Gate `AcceptR18Row10AttackN` (second attempt; the first failed on three lines of the lead's own check file), worker
commit `fc701ffdaa`, gate commit `6ef3c9e75e`; 5 modules, 1,101 lines, 195 constants, closure 98,597 constants, three
standard axioms. The lead restated every finding in its own words in the gate (`lead_accept/AcceptR18Row10AttackN`,
sections `LeadCheck*`) and the kernel accepted the worker's constants as proofs:
- `CF`: `¬ ∀ F : RepairedFramedTower (Stage Q 5) Q, Nonempty (ClosedFrameLeafR45 F)`, every tree `Q`.
- `J`: empty on `(canonicalRepairedFramedTower Q, closedFrameOnCorrectedStage Q (R/2) …)` for every `P`, `U`, every
  nonterminal `Q`; in general, empty whenever the closed frame meets the physical boundary off the root mark.
- Chain: `¬ R41.row10Target (canonicalRepairedFramedTower Q).base hQ` and `IsEmpty (MarkedStageChoice …)` for every
  nonterminal `Q`.
- `O`: `Nonempty (OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)` for every `(F, CF, P, U, J)` —
  the leaf holds outright.
- `Bind`: `¬ ∀ M', Nonempty (FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J))` as soon as one
  meeting choice exists.
Boundary check clean.

F-C (Carbon high): final message 12:24:00Z, 208.7 min — 28.7 minutes over the hard box of 180 (its six official builds
ran one after the other from 11:30Z to 12:09Z; the run was not stopped: a running run is never force-stopped). First
line: FALSE 4, EMPTY/TRIVIAL 0, SURVIVES 6, NOT ATTACKED 0. Gate `AcceptR18Row10AttackC`, first attempt, worker commit
`6e6691183c` (branch of codex-2), gate commit `317f4cb246`; 6 modules, 1,568 lines, 262 constants, 6 official builds all
passed at the first attempt; closure 98,927 constants, three standard axioms. Restated by the lead and confirmed:
- `CF`: the same statement as for F-N, on its own pinched tower; and `¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ`.
- `J`: empty on `canonicalRepairedFramedTower Q` for EVERY closed frame `CF`, every `P`, `U`, every nonterminal `Q`
  (stronger than F-N's, which fixes the frame's own `CF`); every closed frame of that tower meets the physical boundary
  off the root mark.
- Chain: `¬ R41.row10Target (canonicalRepairedFramedTower Q).base hQ`, every nonterminal `Q`.
- `Bind`: the same statement as for F-N.
- Conclusion check: `Corrected.row10Target F hQ → R41.row10Target F hQ` (four spines imply three): the master frame R4
  reads the four-spine statement through `Corrected.ReturnedRequest`, so the frame R4.5 concludes the weaker one.
Not found: the triviality of `O` (verdict SURVIVES, on inhabitance probes; contradicted by F-N's gated theorem).
Reported by inspection, not compiled: `SmoothIterationDataR45.finite_smooth` asks for a smooth embedding on unrounded
port rims that the next stage rounds. Boundary check: one finding (a depth-limited `find` over its own worktree).

The two attacks compared: both reached the same four defects independently, with explicit constructions of the same
kind (a pinched tower; the lateral rim of the canonical frame at radius 3R/4; a narrowed meeting collar). Neon alone
found the fifth (`O`); Carbon alone found the stronger form of the second and the weaker-conclusion fact. Neon stayed in
the box (132 of 180 minutes), Carbon overran it by 29 minutes. Confirmed findings minus unconfirmed ones: 5 against 4.
Lead scores: 100% and 90%.

## 18. Outcome of the comparison, and the close of the round (2026-11-25 12:26Z)

By the rule of §12: B → Neon (131.4 against 208.4 minutes), D → Neon (43.2 against 74.7), C → Carbon (233.9 against
267.6), E → nobody (neither closed; one graded clause of (a)–(c) each). All four are settled: **Neon high, two counted
tasks to one.** The tie-break F is not needed; it would also go to Neon. A (not counted) went to Carbon by 8%.
What this is worth is said in the checkpoint (§6): a small sample, large margins where Neon won, a small one where
Carbon won, and agreement of the two on every statement defect both examined.
No scale-up follows: the human's condition of §13 ended the round. The last worker run ended at 12:24:00Z; nothing of
this project is running. Checkpoint: `coord/resumptions/20261125-checkpoint/CHECKPOINT.md`. State: PAUSED.
