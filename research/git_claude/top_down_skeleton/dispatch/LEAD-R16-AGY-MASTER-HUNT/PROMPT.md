# LEAD-R16-AGY-MASTER-HUNT (time box: 75 minutes) — hunt for false, vacuous or too-weak leaves in the master contracts

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding (note the
non-vacuity rule at its end).
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_master_hunt_r16_agy` (module prefix `MHA`; create
it with the lead's tool, base environment = `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/environment/environment.json`
plus that scope's `objects`).

The master frame is accepted: `Poincare4D.H345.poincare_of_all_named_leaves (labels) (h1 : OwnH1LeavesR22) (h2 : OwnH2LeavesR2 labels)
(h345 : OwnH345Leaves labels) (h67 : OwnH67Leaves labels) : H9Target` in
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16` (`source/H345Leaves.lean`, `H7SLeaves.lean`,
`H345Frame*.lean`, `MASTER.md`: 49 open items), with the H2 contract in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/r2` and the row 10 leaves in
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16` (`source/R10FLeaves.lean`, `DESIGN_QUESTIONS.md`).
Every one of the nine frozen designs that failed today failed in one of four ways: an input structure with no inhabitant; a leaf
false on degenerate inputs; a field unsatisfiable at a rim, seam or boundary point; an existential leaf whose easiest witness is
useless to the next leaf (the H2 layout). Workers are about to spend days on these 49 items. Find the next failures BEFORE they do.
Targets:
T1 (first 30 minutes). `SUSPECTS.md`: walk the four contracts and the row 10 leaves; for each open item one line: its exact name
    and file:line, and SOUND / SUSPECT with the failure mode you suspect and the concrete instance or point. Rank the suspects.
T2. For the five highest-ranked suspects: a compiled theorem in `MHA<Name>` — a refutation, an emptiness proof, or a proof that
    the easiest witness of leaf X cannot satisfy leaf Y — or a compiled inhabitant that clears the suspicion. Stop one at its
    strike limit.
T3. The three open design questions of row 10 (`DESIGN_QUESTIONS.md` items 3–5: the frontier identity specification against
    Freedman pp. 401–403, F:1862–1872; the closed-handle quotient with the seam relation at the missing normal rim; the
    source/target route for the relative sphere stage): `ROW10_ANSWERS.md` with, for each, what the text says (F: line numbers),
    your recommendation, the exact statement change, and whether it can make a leaf false or vacuous.
T4. `REPAIRS.md` (≤ 50 lines): for every confirmed defect the smallest repair that keeps `poincare_of_all_named_leaves` valid,
    and which contracts need a named canonical witness before their leaves are dispatched in parallel.
Done = T1, at least three suspects settled by compiled theorems (either way), T3, T4, and the audit `MHAAudit`.
