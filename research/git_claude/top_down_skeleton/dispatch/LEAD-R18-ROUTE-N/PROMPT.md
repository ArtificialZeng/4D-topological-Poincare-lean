# LEAD-R18-ROUTE — route study: is there a shorter path to the frozen theorem?

Round 18, wind-down (lead: Claude, 2026-11-25). You are a STUDY session: you read, you think, you write ONE report. You
prove nothing and you compile nothing.

## Boundaries (hard)

- NO Lean: do not run `lean`, a probe, a build or any compiler. NO edits to any existing file. NO git command that changes
  state. NO network, NO browser, NO sub-agent tools: you work from the files named below and from your own knowledge of
  the mathematical literature.
- You write exactly one file: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_route_n/ROUTE.md` (create the directory if it is missing). Nothing else, anywhere.
- No whole-worktree scans: never run `find`, `grep -r`, `rg` or `ls -R` on `/Users/zeng/Lean4D-worktrees` or on a worktree
  root; search inside named directories only. No single tool output above 8 KB.
- Every directory named `lead_r18_*` is off limits, except the ones named below. Another session writes its own study; you
  do not read it.
- Time box: 120 minutes, hard. Write `ROUTE.md` early (an outline after 30 minutes) and improve it.
- HONESTY, the rule that matters most here. Every statement about the literature is from your memory: mark it so, give
  chapter or section level references only when you are sure, and never invent a theorem number, a page or a quotation.
  Separate, in every section, (V) what you verified in the files of this project, (M) what you recall from the
  literature, and (J) what is your judgement. A wrong confident claim is worse than "I do not know".

## The question (the human's words)

> 会不会可能思路错了， 因为这个本来就被证明了，你仅仅是形式化， 是不是有什么其他捷径？ 请从原始原理出发（不拘泥freedman的证明），
> 有没有可能有更短路径（lean也更短）的证明方法

The frozen target (`/Users/zeng/Lean4D-worktrees/integration/problem.md`): for a Hausdorff space `M` with a
`ChartedSpace (EuclideanSpace ℝ (Fin 4)) M` structure and `h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`,
`Nonempty (M ≃ₜ sphere)`. Topological input: no smoothness, no compactness, no axiom beyond `propext`, `Quot.sound`,
`Classical.choice`. A conditional reduction is not the theorem.

The project follows Freedman's paper of 1982: puncture and smooth, a proper h-cobordism `W` between the punctured manifold
and ℝ⁴, Morse and handle theory on `W`, Casson towers in the middle level made standard by the design and by shrinking,
then the proper cancellation of §10. After six weeks the strict count of the weighted ledger is about 41%, the master
frame has 46 named open leaves (H2 20, H3–H5 20 groups, H6–H7 6), Row 8 has about 19 of 26 contract rows open, Row 10
eight own leaves (none ever closed), Row 11 ten. Many statements had to be revised several times because Freedman's paper
does not state the intermediate lemmas. The lead told the human that no shorter PROOF is known, and that what may be wrong
is the SOURCE (a terse paper instead of the later detailed accounts) and the ARCHITECTURE (46 leaves that carry tower
internals instead of one interface theorem). Your job is to test that answer and to make it concrete or to refute it.

## Read

- `/Users/zeng/Lean4D-worktrees/integration/problem.md`, `/Users/zeng/Lean4D-worktrees/integration/analysis/fourdim-gap.md`,
  `/Users/zeng/Lean4D-worktrees/integration/analysis/highdim-audit.md` (what the reference library already has: the
  topological Poincaré theorem in dimensions ≥ 5 by engulfing, and what of it is usable here).
- `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261122-checkpoint/CHECKPOINT.md` (§1–§5: the ledger, what
  is proved, the open work) and `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261125-round18/ROUND18.md`
  (§13, §14).
- The four scout reports of today (exact statements, inputs, review status of the open lanes):
  `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_scout_h3/SPEC.md`,
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_scout_h2/SPEC.md`,
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_scout_row8/SPEC.md`,
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r18_scout_residual/SPEC.md`.
- The master frame: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/MASTER_R4.md` and the
  module `r4/source/H345MasterR4.lean` there; the closed H1: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1/source/H1AAssembly.lean`.
- Leaf tables: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8/LEAVES_ROW10_R45.md`,
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row11_frame_r16/continuation6/LEAVES_ROW11.md`,
  `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3/LEAVES_R3.md`.
- Statement modules these documents name, when you need an exact type.

## Write to `ROUTE.md` (at most 260 lines), in this order

1. **Verdict in ten lines.** Is there a shorter route to the FROZEN theorem — (a) a different proof, (b) a different
   architecture of the same proof, (c) neither? What would you do in the lead's place?
2. **Shortcuts that do not work, and the exact point where each fails** — so that nobody proposes them again. At least:
   (i) through the reference library's `poincare_high_dim_topological` (suspension, product with ℝ, doubling a
   contractible 5-manifold: what do they give, and what is still missing); (ii) weakening the input to smooth homotopy
   spheres and using the compact h-cobordism theorem; (iii) recognising ℝ⁴ or S⁴ by engulfing, by Brown's monotone union
   theorem, or by cell-like approximation; (iv) anything else you can think of from first principles. For each: what it
   needs, where the four-dimensional difficulty reappears, (M)/(J) marks.
3. **What is accepted and reusable on ANY route**, with exact names from the files: the outer reductions and the
   smoothing, the proper h-cobordism `W`, Theorem 9.1 (the approximation or shrinking theorem), H1, the finite stages, the
   general-position library, the Row 8 geometry record. For each: what it provides in mathematical terms.
4. **The present architecture, measured.** Sort the open leaves (master frame, Rows 8, 10, 11, the three bridges) into
   three layers — OUTER (handle theory of the proper h-cobordism, independent of how discs are embedded), CORE (building
   infinite towers and proving them standard), GLUE (statements that exist only because the outer layer refers to tower
   internals, and the mismatches the residual audit lists). Give the counts and name the worst couplings with the exact
   constants involved.
5. **Architecture A — one interface theorem.** Formulate the disc embedding statement the outer layer would need, in the
   controlled or local form that lets countably many Whitney-disc problems be solved as disjoint compact ones (as you
   recall it from Freedman–Quinn's book; (M)). Write it as a Lean-style statement sketch over the project's existing types
   where they fit, and say which types are missing. Then two lists: the leaves needed to derive the product structure of
   `W` FROM the interface, and the leaves needed to PROVE the interface from what exists. Which present leaves disappear,
   which stay, which are new?
6. **Architecture B — gropes and skyscrapers** (the account of Behrens, Kalmár, Kim, Powell and Ray, 2021; (M)): its main
   steps as you recall them, mapped to what the project has (Theorem 9.1, the finite stages, the reembedding rows). Would
   switching the core to it shorten the work that is LEFT, given that the towers are half built?
7. **Recommendation as a skeleton**: at most 25 leaves for the route you recommend; for each a statement sketch, the
   source in the literature (chapter level, (M)), what accepted material it reuses, a size class (S under 500 lines of
   Lean, M 500–2,000, L above 2,000, X a design problem whose statement is not settled), and the critical path. Then the
   honest cost: how many L and X leaves, and what that means in sessions and weeks at today's measured speed (a session
   closed a 700-line from-scratch leaf in 43–75 minutes and a 1,300-line one in 131–208 minutes; X leaves have so far
   taken several rounds each).
8. **What you could not determine**, and which document or expert question would settle it.

## Final message

At most 12 lines: the path of `ROUTE.md`, your verdict (a), (b) or (c), and the three points the lead should read first.
