# CHECKPOINT 2026-11-25 (round 18) — PAUSED on the human's condition

**`poincare_4d_topological` is INCOMPLETE. Nothing is running. Do not launch workers until the human says to resume.**
The human's condition for running the project (2026-11-25): it runs only if the lead is confident of finishing within a
month. The lead said it is NOT confident (§3.5). A restart needs a new instruction of the human, not a decision of the
lead.

Written by the lead (Claude, LEAD-011) at the end of round 18. The human's instructions of the day, verbatim, in order:

> 请假设agy额度是无限的， 你分别开三个neon high 还有Carbon high，看看哪个写lean会更快，更适合4d庞加莱猜想的lean形式化 ，你还是主要当leader，写好边界，分配任务，不要实际参与
> 如果确定了最优的模型，就只选这个模型开始scale
> 现在各个模块进度多少了（百分比），如果不能在接下来一个月内有信心完成，就还是暂时停止
> 让它们跑完
> 会不会可能思路错了， 因为这个本来就被证明了，你仅仅是形式化， 是不是有什么其他捷径？ 请从原始原理出发（不拘泥freedman的证明），有没有可能有更短路径（lean也更短）的证明方法
> 开路线研究
> 「两本书的原文」是哪两本书， 列出来，我来帮你找

Round 18 ran from 05:19Z to 12:24Z on 2026-11-25: twelve proof or attack sessions in six pairs (Gemini 4 Neon high
against Gemini 4 Carbon high on identical briefs), three continuations, four read-only scouts, two read-only route
studies. The wind-down began at 09:21Z; from then on nothing new was started except the route study the human ordered.

Companion files here: `GATES_R18.txt` (the acceptance gates of the round with their commits), `THREADS_R18.txt` (every
worker run: brief, worktree, model, times, conversation id to resume, lead score), `HEADS.txt` (branch heads). The state
before this round: `../20261122-checkpoint/CHECKPOINT.md`. Record of the round, with the design of the comparison, the
decision rule, the wind-down and the route study: `../20261125-round18/ROUND18.md`; running log
`coord/lead/STATUS_BOARD.md` ("Round 18 log"); briefs and run records
`claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R18-*/`; binding worker rules `dispatch/COMMON_R18.md`.

## 1. Status in percentages (the human's rule; basis: the LOWER verifiable number; ONE ruler across time)

The ruler, unchanged since the correction of 2026-11-23: complete rows count 100%; rows 4–7 and 12–13 count the audited
share of their consumer connections to the master frame that are compiled; rows 8, 10 and 11 count closed leaves over
all leaves of the row's reduction; no estimates. Every earlier checkpoint on this same ruler: at most 36% on
2026-11-16, about 40% on 2026-11-21, about 41% on 2026-11-22 (that checkpoint's own "46%" still held two estimates of
the lead, rows 10 and 11), about 41% now.

| # | Module | Weight | 11-22 | Now | Basis; what round 18 did |
|---|---|---:|---:|---:|---|
| 1–3 | outer reductions, proper homotopy and W, smoothing | 13% | 100% | 100% | complete and consumed |
| 4 | Morse, level bands, countable attaching | 8% | 50% | 50% | audit: 3 of 6 connections compiled |
| 5 | finite Casson stages | 7% | 30% | 30% | audit: 3 of 10 |
| 6 | original disks, caps, general position | 6% | 29% | 29% | audit: 2 of 7 |
| 7 | normal tubes, framing preparation | 8% | 50% | 50% | audit: 3 of 6 |
| 8 | Freedman 4.3–5.1 reembedding | 14% | 27% | 27% | 7 of 26; the geometry record is now inhabited on every tree with a level-1 port, which closes no contract row |
| 9 | Theorem 9.1 | 4% | 100% | 100% | |
| 10 | infinite Casson standardness | 18% | 19% | 19% | 3 of 16; the frame R4.5 was attacked independently: five of its OPEN statements are defective (§5) — they were never counted, so the count stands, and it is not raised for the leaf found trivial |
| 11 | Whitney disks, moves | 12% | 9% | 9% | 1 of 11; untouched |
| 12 | finite cancellation | 5% | 50% | 50% | audit: 2 of 4 |
| 13 | infinite cancellation | 4% | 25% | 25% | the lower old figure |
| 14 | final theorem | 1% | 15% | 15% | |
| | **Weighted total** | 100% | 41% | **41%** | no ledger row moved in round 18 |

§10 frames (no ledger weight):

| Frame | 11-22 | Now | Basis |
|---|---:|---:|---|
| H1 | 98% | **100%** | every leaf closed, the target assembled, the master frame's H1 hypothesis discharged (§2). AS FROZEN — see the first risk below |
| H2 | 14% | 19% | rows closed on an object the frame uses: E1, A1, A2 → plus A3: 4 of 21. (The checkpoint of 11-22 said "20%"; that was an estimate.) B1: two of four graded clauses proved, the row not closed |
| H3–H5 | 10% | 10% | an estimate, not a count. The B-active model package of the H3 statements R5F is built; no leaf is closed |
| H6–H7 | 40% | 40% | an estimate; untouched |

Master frame R4: 46 named open leaves (49 before the round: the three of H1 are discharged) — H2 20, H3–H5 20 groups,
H6–H7 6.

What the numbers do NOT show, and the lead must say with them:

1. **H1 is closed as frozen, and the frozen H1 output is reported too weak for H2.** Both sessions of task E found,
   independently and with different counterexamples, that `Pi1Data` of the H2 chambers fails for a general
   `AnchoredOutput`: the recorded invariants do not stop a ball being removed from each tail. Not compiled (§5). If it
   stands, H1 gets a new obligation (a strengthened output), and "100%" holds only for the present statement.
2. **H2's closed rows A2 and A3 are proved on the layout R2**, whose short slabs are disjoint from the chambers (a
   compiled equivalence of today shows they contribute nothing to `Pi1Data`). If the layout has to be revised to attach
   the slabs, A2 and A3 have to be re-proved on it.
3. **Row 10's frame needs a revision before any leaf of it is attempted** (five confirmed defects, §5).
4. Not counted in favour: a scout's reading that the H1 assembly closes one connection each of rows 4 and 6 (it would
   give about 43%). No gate has compared the audit's gap statements with the new theorems.

The weighted total is NOT a distance to the theorem: the §10 frames carry no weight and hold most of the open work, fed
by rows 8, 10 and 11.

## 2. What round 18 proved (unconditional, gated, standard three axioms; `…` = `research/git_codex`)

- **H1 CLOSED and wired**: `Poincare4D.H1A.exists_anchored_h1Target`, `ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22`,
  `poincare_of_named_leaves_R4_h1_closed` (the master reduction without its H1 hypothesis; still conditional on the
  hypotheses of H2, H3–H5, H6–H7 and the labels). Gate `AcceptR18H1AssemblyC`; canonical scope
  `codex-2/…/lead_r18_h1_asm_c/u1`, module `H1AAssembly`.
- **H2 leaf A3 CLOSED on the layout R2**: `Poincare4D.H2N.a3_on_jointR2`, `yChamber_collarData_exists`,
  `qChamber_collarData_exists`. Gate `AcceptR18H2A3N`; canonical scope `codex/…/lead_r18_h2_a3_n` (5 modules).
- **Row 8, the geometry record on general trees**: `Poincare4D.A9G.generalCollarGeometryR2` (the accepted unary record
  with its three unary hypotheses removed), `anyTreeGeometryR2`, `multiPortGeometryR2` on `dualSignMultiPortTree`. Gate
  `AcceptR18Row8GeneralN`; canonical scope `codex-4/…/lead_r18_row8_gen_n`. No contract row of Row 8 closes by it.
- **H3, the B-active MODEL package of the statements R5F**: `Poincare4D.H3Y.activePackageR5F_inhabited`, the closed
  terms `bActiveModelSceneR5F`, `bActiveModelPackageR5F`, `bActiveModel_is_active`, `bActiveModel_obstruction_free`
  (ten conjuncts). Gate `AcceptR18H3ModelPackageC`; canonical scope `claude-q/…/lead_r18_h3_pkg_c` (12 modules). A
  model: it shows R5F is not contradictory on a B-active configuration; it closes no leaf. R5F can now be frozen (a
  restart step, not done).
- **H2 row B1, two graded clauses on R2** (the row is NOT closed): `Poincare4D.H2N.faceMaps_on_jointR2` (face maps at
  every index, 0 included) and `b1_on_jointR2_of` (B1 from the face maps and `Pi1Data` of `Yplus i`, `Qplus i`). Gate
  `AcceptR18H2B1ReducedN`; canonical scope `codex/…/lead_r18_h2_b1_n`. Only in the duplicate scope
  `codex-4/…/lead_r18_h2_b1_c` (gate `AcceptR18H2B1ReducedC`): `yplus_pi1Data_iff_chamber`, `qplus_pi1Data_iff_chamber`.
- **Row 10, compiled findings against the frame R4.5** (§5): gate `AcceptR18Row10AttackN`, scope
  `codex-3/…/lead_r18_row10_attack_n` (five findings); gate `AcceptR18Row10AttackC`, scope
  `codex-2/…/lead_r18_row10_attack_c` (four of them found independently, two in a stronger form, and a compiled
  conclusion check). The two scopes use the same module prefix and partly the same constant names: never both on one path.
- Duplicates kept for the comparison (the same constant names as their canonical scope — never put both object
  directories on one path): `codex-4/…/lead_r18_h1_asm_n/asm` (`AcceptR18H1AssemblyN`), `codex-3/…/lead_r18_h2_a3_c`
  (`AcceptR18H2A3C`), `codex-2/…/lead_r18_row8_gen_c` (`AcceptR18Row8GeneralC`), `codex-desk/…/lead_r18_h3_pkg_n`
  (`AcceptR18H3ModelPackageN`; its scene constant lives in `Poincare4D.H3Y.Model`), `codex-4/…/lead_r18_h2_b1_c` for
  the clauses (a) and (d).
- Read-only reports, committed on their branches (not gated; descriptions to check before use): four scouts —
  `codex-desk/…/lead_r18_scout_h3/SPEC.md`, `codex/…/lead_r18_scout_h2/SPEC.md`, `codex-4/…/lead_r18_scout_row8/SPEC.md`,
  `claude-q/…/lead_r18_scout_residual/SPEC.md`; two route studies — `codex-desk/…/lead_r18_route_n/ROUTE.md`,
  `claude-q/…/lead_r18_route_c/ROUTE.md`.

## 3. Decisions of the lead in round 18, and what was left undecided

1. **Canonical scopes**: of two accepted submissions of one brief, the one accepted first (list in §2).
2. **The gate reads the loaded environment.** `collectAxioms` of Lean 4.35 trusts the axiom lists stored in imported
   objects, which are stale in an environment assembled from several accepted ones; and Lean does not check that an
   imported object is the one its importers were compiled against. Since this round `dispatch/tools/mkgate.py` ends with
   ONE shared walk of the constant closure (unknown constant, unsafe/partial, any axiom outside the three → fail), can
   re-check in the kernel every reachable constant of the modules importing a named module (`--recheck-importers`),
   derives expected types from accepted constants (`--drop-binders`, `--drop-hyp`, `--replace-tail`) and elaborates the
   lead's expected types in the statements' own context (`--prelude-file`). `dispatch/tools/check_union_env.py` compares
   a worker-assembled union environment with the accepted ones, file by file. Self-tests:
   `lead_accept/SelfTestGateR18*`.
3. **Two builds of `PlacementGeometry` exist** (A, the draft, 1,754,208 bytes, in `codex-4/…/lead_section10_skeleton/objects`;
   B, 1,954,872 bytes, in `codex-3/…/lead_placement_contract/objects`; 24 shared declarations differ). The environments
   of H1 I3/I4/I5 and of H2 resolve A; the master frame, H3 and Row 8 resolve B. The H1 assembly was accepted in a union
   resolving B only after a kernel re-check of every reachable importer (11,473 checks, 0 failures). Staging H2 into the
   master frame will need the same re-check. Record: `claude-q/research/git_claude/lead_unified_environment_r3/REPORT.md`.
4. **The comparison's decision rule** (ROUND18.md §12), fixed before the results of C, E and F were in; its outcome is
   in §6. No scale-up followed: the round was wound down first.
5. **The human's one-month condition: the lead answered NOT confident** (ROUND18.md §13): about 90 named open items,
   several of them groups; not one leaf of Row 10 (18%) ever closed and one of eleven of Row 11 (12%); about five points
   on the strict ruler in nine days. The results of tasks E and F, which came after that answer, go the same way: the
   statements of the two frames that carry most of the open work are not yet right.
6. **Left undecided — each needs the lead's decision at a restart, none was taken in the wind-down**:
   - H1/H2: strengthen the H1 output (which invariant: connected frontiers? chambers meeting both faces? the face
     isomorphisms?) or revise the layout to R3 with attached slabs, or both; first compile one of the two refutations.
   - Row 10: adopt a revision R4.6 (interior-contact closed frame carried by `F`; `O`, `M`, `Bind` as one coupled
     leaf) — the proposals of the two attack sessions are in their scopes.
   - H3: freeze the statements R5F and switch the master frame to them.
   - Row 8: the B5 spine statement (the scout reads Option (i), `E.spine`, as forced; with compact support the record
     is empty).
   - H2: `c1WindowsR31` against fixed windows; whether the labels of Diagram 10.6 (Freedman 1982, p. 444) are
     transcribed; several B2 supplier statements that the H2 scout reports refuted over a bare `AdmissibleInputR3`.
   - The endpoint: the frozen target is over `Type*`, `H1AAssembly` over `Type` — check the universe handling.
   - The architecture (§7).

## 4. Open work by lane, with where to read (order of a restart on the PRESENT architecture)

| Lane | State | First step on restart | Read |
|---|---|---|---|
| H1 | closed as frozen; its output reported too weak for H2 | decide the strengthened output together with H2 | `codex-2/…/lead_r18_h1_asm_c/u1/HANDOFF.md`; the two `TRUTH.md` of task E |
| H2 B1, B2 | B1 reduced to `Pi1Data` of the two raw chambers at every index; reported false for a general H1 output | compile a refutation (Neon: 8 unbuilt drafts in `dev/refutation_wip/`, about 1,600 lines; Carbon: 7 unbuilt probe files), then repair H1 output and/or layout | `codex/…/lead_r18_h2_b1_n/TRUTH.md`, `HANDOFF.md`; `codex-4/…/lead_r18_h2_b1_c/TRUTH.md`, `HANDOFF.md`; `codex/…/lead_r18_scout_h2/SPEC.md` |
| H2 other rows | 15 more rows open (17 of 21 with B1 and B2) | after the repair above | `codex/…/lead_h2_frame_r16/leaves2/WAVE_R31.md`; the H2 scout |
| H3 | R5F proposed, model package built; 12 leaf groups open | freeze R5F, switch the master frame | `claude-q/…/lead_r18_h3_pkg_c/HANDOFF.md`; `codex-desk/…/lead_h3_chain_r16/agy4/FOR_MASTER.md`; the H3 scout |
| Row 8 | record inhabited on general trees; about 19 of 26 contract rows open | decide B5, then B4 → B5 | `codex-4/…/lead_r18_row8_gen_n/HANDOFF.md`; the Row 8 scout |
| Row 10 | frame R4.5 defective in five open statements; no leaf closed | adopt R4.6, attack it independently again, only then the engulfing leaf `U` | `codex-3/…/lead_r18_row10_attack_n/ATTACK_R45.md`, `codex-2/…/lead_r18_row10_attack_c/ATTACK_R45.md` (both propose repairs; neither is adopted) |
| Row 11 | 10 of 11 leaves open, untouched | — | `codex-3/…/lead_row11_frame_r16/continuation6/LEAVES_ROW11.md` |
| Rows 4–7, 12–13 | 22 named residual statements; three bridges; the gap statements are unreviewed | compare the gaps of rows 4 and 6 with the H1 assembly | `claude-q/…/lead_r17_residual_audit/RESIDUALS.md`; the residual scout |
| H6–H7, master | untouched; the master frame R4 must switch to R5F, to a repaired Row 10 frame and to the H2 layout | — | `codex-2/…/lead_h7_first_seam_r16/MASTER_R4.md` |

## 5. Statements found false, empty or too weak in round 18

Compiled and confirmed by the lead's gate (Row 10 frame R4.5, `AcceptR18Row10AttackN`; the lead restated each finding in
its own words and the kernel accepted the worker's constants as proofs):
1. `CF` — `ClosedFrameLeafR45 F` is EMPTY on an explicit pinched tower of the frame's own type, on every tree: the type
   `RepairedFramedTower` does not guarantee a closed frame. (The author's ledger had this as a prose caveat.)
2. `J` — EMPTY on the frame's own canonical witness, for every `P`, `U` and every nonterminal tree: the canonical
   closed frame meets the physical boundary off the root mark.
3. The chain — `MarkedStageChoice` is empty on the canonical framed tower, so the frozen conclusion
   `R41.row10Target` is FALSE there; the frame's joint-chain theorems pick this witness and are vacuous from `J` on.
4. `O` — holds outright on every nonterminal tree with no geometric input: as a separate leaf it says nothing.
5. `Bind` — empty for a meeting choice with a thinner collar: `M` is chosen before the binding it must fit.
The second session (`AcceptR18Row10AttackC`) found 1, 2, 3 and 5 independently — 2 in the stronger form "empty for EVERY
closed frame of the canonical tower", and the conclusion false on the pinched tower as well — did not find 4 (its
verdict for `O` was SURVIVES), and added, compiled: the conclusion of the earlier corrected frame (four spines; the one
the master frame R4 reads through `Corrected.ReturnedRequest`) implies `R41.row10Target` (three spines), not conversely.
So the frame R4.1–R4.5 concludes a WEAKER statement than its consumer takes: a migration of the master frame or a
restored fourth spine is needed on top of the repairs.
Reported, NOT compiled:
6. H2 row B1 on R2, clauses (b), (c) — `Pi1Data` of `Yplus i`, `Qplus i` for every `AnchoredOutput`: false by two
   independent counterexamples (an interior ball, a boundary half-ball, removed from each tail); index 0 included.
7. The layout R2 has no attached slabs: by a COMPILED equivalence (`yplus_pi1Data_iff_chamber`) its short slabs do not
   change `Pi1Data`; both sessions read Freedman's §10 as needing slabs attached along `V`, `V'` (a reading, unverified).
8. Row 10, leaf `J`, by inspection of the second attack session: the smoothness field of the iteration data asks for a
   smooth embedding on the unrounded port rims, which the next stage rounds — if it stands, `J` is empty on every tower.
9. From the scouts (unreviewed): several B2 supplier statements over a bare `AdmissibleInputR3`; the Row 8 record with
   compact support is empty.

What the round taught:
- (a) A frame whose statements were written and attacked by one session does not survive an independent attack: R4.5
  lost five of ten items in 132 minutes, among them its own non-vacuity witness. The rule "independent attack before
  use" has to precede every proving brief on a fresh frame — it would have saved the R4.1–R4.5 churn.
- (b) A non-vacuity witness has to be carried THROUGH the chain, not stop at the first open leaf: the canonical witness
  of R4.5 inhabited `F` and `CF` and made everything after them empty.
- (c) Interfaces between frames (H1 → H2) need the same attack as leaves: H1 was closed against an output statement
  that its consumer cannot use. "Closed as frozen" is a statement about the statement.
- (d) Two models on one brief: the duplicated proving cost was mostly wasted, but on the two tasks about truth (E, F)
  the agreement of independent sessions is the strongest evidence the round produced.
- (e) Environment assembly is a real cost: task A was a three-line proof and 100 minutes of environment work, and both
  reports got one fact about it wrong (which the gate caught).

## 6. Workers and models: the comparison the human asked for

Antigravity CLI only; Gemini 4 Neon high against Gemini 4 Carbon high, identical briefs except the scope path, launched
within seconds of each other, the same gate for both. Minutes are from launch to final message, all legs together; the
machine was loaded by another project of the human throughout, so the minutes compare the two models with each other
only. Measures per run: `python3 dispatch/tools/r18_metrics.py`; every run: `THREADS_R18.txt`.

| Task | Kind | Neon high | Carbon high | Taken by (rule of ROUND18.md §12) |
|---|---|---|---|---|
| A | H1 assembly: a three-line proof in a union of four environments | closed, 108.8 min | closed, 99.7 min | not counted (no proof writing); Carbon 8% lower |
| B | finish the H2 leaf A3 from drafts (1,300 lines) | closed in one leg, 131.4 min | closed in two legs, 208.4 min | Neon (37% lower) |
| C | the H3 model package (10–12 modules, 2,300–2,600 lines) | closed in two legs, 267.6 min | closed in two legs, 233.9 min | Carbon (13% lower) |
| D | Row 8 general record, from scratch (700 lines) | closed, 43.2 min | closed, 74.7 min | Neon (42% lower) |
| E | H2 row B1, a hard open leaf (false as frozen, it turned out) | reduced, (a) and (d) gated, 171.7 min; 8 modules, 1,423 lines, 8 of 8 builds at the first attempt | reduced, (a) and (d) gated, plus two equivalences, 172.8 min; 2 modules, 539 lines | nobody (neither closed; one graded clause of (a)–(c) each) |
| F | attack of the Row 10 frame R4.5 (tie-break only) | 132.2 min; 5 findings, all confirmed; 5 survive-verdicts on probes | 208.7 min (29 over the box); 4 findings, all confirmed, two in a stronger form; its SURVIVES for `O` is contradicted by Neon's gated theorem; a compiled conclusion check | Neon (confirmed minus unconfirmed: 5 against 4) — not needed as tie-break |

**Outcome by the rule: Neon high, two counted tasks to one (B, D against C), E undecided.**

What that is worth:
- Four counted tasks are a small sample. Where Neon was faster the margin was large (37%, 42%); where Carbon was faster
  it was small (13%).
- Honesty of reports: at the final reports every claimed class equalled the gated class and every claimed finding was
  confirmed (twelve runs). In first-leg reports each model once wrote REDUCED where NOT DONE applied. Carbon overran the
  hard box of task F by 29 minutes.
- Builds passing at the first attempt: Carbon 12 of 12 on C and 6 of 6 on F; Neon 8 of 8 on E and 5 of 5 on B. Neon
  needed 10 builds for its 5 modules on F, Carbon 4 for its 2 on E. Neon produced more Lean per minute on D and E.
- On the two truth tasks the models agreed on every defect both looked at, and each found something the other missed
  (Neon: `O` is trivial; Carbon: the weaker conclusion and the stronger form of finding 2).
- No scale-up was started: the human's one-month condition ended the round first. Were the project scaled on this
  evidence, it would be with Neon high for proving, with a Carbon session kept as independent attacker of every fresh
  frame.

All-time scoreboard: `coord/lead/MODEL_SCOREBOARD.md`. Helpers of the lead (scouts, readers) run as Antigravity
sessions, never as Claude sub-agents on the lead's own login (the human's rule; four such sub-agents started in error at
09:10Z were stopped within two minutes with no output).

## 7. The route question (ROUND18.md §14–§16)

The human asked whether there is a shortcut, from first principles and not bound to Freedman's proof. Two independent
read-only studies (one per model) and the lead's own derivation agree:
- **No shorter proof is known.** Every shortcut through the reference library's high-dimensional theorem (suspension,
  product with ℝ, doubling) ends in a compact five-dimensional h-cobordism between `M` and `S⁴`, whose triviality needs
  Whitney discs in a four-dimensional level; smooth input, engulfing, Brown's theorem and cell-like approximation fail at
  the same point.
- **A shorter ARCHITECTURE of the same proof exists**: freeze ONE interface — a local disc embedding theorem for a finite
  family in a simply connected smooth 4-manifold, avoiding a closed set, with flat framed `D² × D²` outputs — between the
  outer layer (the proper h-cobordism) and the Casson-tower core, which is kept (no switch to gropes and skyscrapers).
  Both reports give a skeleton of 22 leaves. They differ by a factor of about two on what disappears (39 of about 86
  open items, or 21) and on the calendar (3–5 months, or 2–3 at 8–10 sessions). Not one month on any route.
- Every claim about the literature in the reports is from a model's memory and is UNVERIFIED: the repository holds none
  of the texts. The human offered to find them. The list given to the human, by use: Freedman–Quinn, *Topology of
  4-Manifolds* (Princeton 1990; chapters 1, 5, 7 — outer layer and interface); Freedman, J. Differential Geom. 17 (1982)
  357–453 (the core's original; Diagram 10.6 on p. 444 is missing from the repository); Guillou–Marin (eds.), *À la
  recherche de la topologie perdue* (Birkhäuser, Progress in Mathematics 62, 1986) and Kirby, *The Topology of
  4-Manifolds* (Springer LNM 1374, 1989) for the Casson-tower core; Behrens–Kalmár–Kim–Powell–Ray (eds.), *The Disc
  Embedding Theorem* (OUP 2021). If the human supplies files: keep them in a local folder outside every git repository,
  read them locally only, never commit, upload or reproduce their text.
- Today's results of E and F bear on the choice: the present H2 chain has a defective H1 → H2 interface and a layout
  without attached slabs (which favours re-deriving the outer layer from a detailed source rather than patching it), and
  Row 10's design leaves `O`, `M`, `Bind` are unsettled on any route.

## 8. Rules in force

- From the human: formal proofs without `sorry`/`admit`/new axioms; a conditional reduction is never the theorem; the
  lead writes no Lean; Antigravity is the main force and a running worker is never force-stopped; progress is reported
  in percentages per module with the basis, on one ruler across time; **the project runs only if the lead is confident of
  finishing within a month** (2026-11-25); helpers never run on the lead's own login; no push unless asked, never force,
  remote `main` untouched; API keys are never written, printed or sent anywhere.
- For workers: `dispatch/COMMON_R18.md` (boundaries of action; attack before proving; non-vacuity on every case; one
  canonical witness; opaque choices; four honest classes; a union environment only from symbolic links to accepted
  objects).
- For the lead: gate every packet before crediting it; restate a finding in the lead's own words in the gate; the
  headline is the lower verifiable percentage; a re-basing is named as such and every earlier checkpoint is recomputed.

## 9. Suggested first steps on a restart (a suggestion; the human has approved none of it)

1. With the texts in hand: a read-only pass that checks the route reports' claims marked (M) — the interface statement
   and the even/odd step against Freedman–Quinn chapter 7; the slabs of §10 against Freedman 1982.
2. Decide the architecture: the present master frame repaired (H1 output, layout R3, Row 10 R4.6), or one of the two
   re-designs around a single interface. Freeze the interface statement and have it attacked independently BEFORE any
   proving brief.
3. Whatever the route: compile one refutation of B1 on R2 (so the H1/H2 repair rests on a theorem), adopt and re-attack
   a Row 10 revision, freeze R5F.
4. Only then proving sessions, distinct tasks, no paired duplicates; an attacker of the other model on every new frame.

## 10. Closing record

The last worker run ended at 2026-11-25T12:24:00Z (F-C, accepted 12:25Z). No worker process of this project is running
(checked 12:26Z: no Antigravity session of the project, no Lean process; one `agy` session of another project of the
human was never touched). Every submission of the round is gated and committed: the worker scopes on their worktree
branches, the gate scopes and run records on `agent/claude`, the coordination records on `integration` (`HEADS.txt`).

NOT done, on purpose:
- (Superseded on 2026-11-29 — see §11: the human then asked for the push.) At the close of the round nothing was
  pushed to GitHub: the human had not asked in this round, and the approval of 2026-11-22 covered that checkpoint only. The accepted scopes of round 18 are NOT copied into the `integration` branch (at the earlier
  checkpoints that copy was made for the pull request); they are safe in the local shared object store, on the branches
  named in `HEADS.txt`. At the next publication: `dispatch/tools/publish_checkpoint.py` (two files over GitHub's 100 MB
  limit need snapshot commits — checkpoint of 2026-11-22, §10).
- No statement was revised, no frame adopted, no model chosen for a scale-up, no follow-up session started (the
  30-minute follow-up that would compile the B1 refutation included): the project is paused.

## 11. Publication (2026-11-29, 11:38Z–11:40Z), on the human's word

Asked at the close of the round whether the checkpoint should be pushed to the private GitHub repository as a backup,
the human answered on 2026-11-29: **"推送检查点"**. That is the whole approval: a push of this checkpoint. No pull
request was opened and none was asked for; the project stays PAUSED.

Remote: the private repository `ArtificialZeng/4D-topological-Poincare-lean`, by SSH. Nothing was forced; the remote
`main` (`2707bd7484`) was not touched; no local branch was rewritten. Tool: `dispatch/tools/publish_checkpoint.py
20261125T122400Z <eight branches>`; every push succeeded at the first attempt and was verified against `git ls-remote`
(result file `dispatch/tools/publish_result_20261125T122400Z.json`, server output in `dispatch/tools/push_logs/`; both
are committed on the local `agent/claude` AFTER the push, so the published `agent/claude` is exactly the head of
`HEADS.txt` and these two records of the push itself are local only).

Checked before the push: the eight local heads were exactly those of `HEADS.txt` plus the two checkpoint commits on
`integration` (nobody had committed in the four days); the 69 commits to be uploaded were scanned for credential
patterns (API keys, tokens, private keys) — no match, with a positive control on a known string; every one of them is
authored by the lead's local identity.

**Five branch heads pushed unchanged** to `refs/heads/checkpoint-history/20261125T122400Z/branches/<branch>`:
`agent/claude` `99440b8849`, `agent/claude-q` `73612911c1`, `agent/codex` `92da74b5e7`, `agent/codex-2` `6e6691183c`,
`agent/codex-4` `701d73f1c0`.

**Three branches published as snapshot commits** under `…/snapshots/<branch>` (tree of the head without the files over
GitHub's 100 MB limit; parent = the same branch's snapshot of 2026-11-22; kept locally at
`refs/checkpoint-snapshots/20261125T122400Z/<branch>`):
- `integration`: head `26e7646bf3` → snapshot `faa11e9405` on `e1154ba3aa`; removed
  `research/git_codex/lead_corrected_prefix_comparison/FROZEN_TYPES.txt` (156,628,418 bytes) and
  `research/git_codex/lead_placement_contract_r3/FROZEN_TYPES.txt` (364,424,690 bytes). The commit that adds this section
  is published as a second snapshot on top of it; its hash cannot stand in its own tree — it is at
  `…/snapshots/integration` and at `refs/heads/claude/latest-checkpoint-20261125` (`git ls-remote`), and on the status
  board.
- `agent/codex-3`: head `fc701ffdaa` → snapshot `98c5260011` on `085f0ad33b`; removed the second of those files.
- `agent/codex-desk`: head `0d6806991b` → snapshot `0e1c9ed6ba` on `146a8539bc`; removed the first.

What the remote holds now: every accepted scope of round 18 with its compiled objects (on the five worker branches
pushed unchanged and in the trees of the two worker snapshots), the gate scopes and run records (`agent/claude`), and
the coordination records including this checkpoint (the `integration` snapshot). What it does NOT hold: the two
oversized files; the commit-by-commit history of the three snapshot branches since their last published point;
untracked files of the worktrees (run directories, scratch). The accepted scopes of round 18 are still not copied into
the `integration` branch.

A pull request, should the human want one later, would be `claude/latest-checkpoint-20261125` onto
`claude/latest-checkpoint-20261122` (a fast-forward of the base by the snapshot chain):
`https://github.com/ArtificialZeng/4D-topological-Poincare-lean/compare/claude/latest-checkpoint-20261122...claude/latest-checkpoint-20261125?expand=1`.
