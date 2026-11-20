# LEAD-R16-AGY-H2Q (time box: 50 minutes) — H2: answers to the seven design questions of the frame

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h2_design_answers_r16_agy` (plain files, no Lean builds).
Paired run: another model answers the same questions in the sibling scope `lead_h2_design_answers_r16_cx`. Do not read it.

The H2 frame is accepted (gate AcceptH2FrameR16): `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16`
(`source/H2FStatements.lean`, `source/H2FFrame.lean` with `h2Target_of_leaves`, `LANE_STATUS.md`, `WAVE.md`). Its author left seven
choices to the lead in `DESIGN_QUESTIONS.md` (initial piece and index parity; carvings and opens; B3 joins; C2 slides; D1 reorder;
Diagram 10.6; C3 and H3). The lead decides today and needs text-grounded proposals. Sources: Freedman's paper
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (§10; cite line numbers
as F:NNNN), the H2 design `claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md` and its SPEC files, the H3 design
`claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md` (`JointExportR4`, `initialEmpty`, `OneMoveActionR4`), the H4/H5/H6
migration gate `claude-q/research/git_claude/lead_h456_migration` (or its integrated copy), the H1 output (`H1Output`).
Deliver `ANSWERS.md` (≤ 160 lines): for EACH of the seven questions
(a) what Freedman's text says, with F: line numbers quoted in at most one short phrase each;
(b) the choice you recommend and the alternative you reject, with the reason in terms of which downstream statement
    (H3 `INIT`, `JointExportR4` fields, the H6 itinerary, `H2TargetR21`) consumes it;
(c) the exact change to `H2FStatements.lean`, if any: the declaration name, the clause, old text → new text; or NO CHANGE;
(d) whether the choice can make a frozen leaf false or vacuous (the recent lesson: universally quantified leaves over degenerate
    inputs were refuted) — name the leaf and the degenerate instance, or say NONE FOUND and what you checked.
Then `SUMMARY.md` (≤ 25 lines): the seven recommendations in one line each, ordered by how much later work depends on them, and
the two you are least sure of. No Lean edits; an independent pair of answers will be compared by the lead.
