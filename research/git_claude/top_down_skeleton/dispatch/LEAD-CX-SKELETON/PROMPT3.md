# LEAD-CX-SKELETON, revision 3 (follow-up from the lead, 2026-11-11)

Your revision 2 is committed (`agent/codex-4 b680846f9`) and independently reviewed: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_triad_r2/REVIEW.md`
(read it completely first). Verdict for revision 2: **MAJOR** (the legacy boundary remains independently
replaceable); of the eleven first-review findings four are FIXED, six PARTLY, one OPEN.
Boundaries as before (no sandbox, binding): write ONLY inside your own scope named below; everything else read-only; no Git state changes; no environment edits; no `sorry`/`admit`/new axioms; three strikes per module. Keep every earlier file byte-identical and add the revision as NEW modules and documents. Statements and small conditional lemmas only; the original theorem stays INCOMPLETE.
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton`.

Task: revision 3 (new modules with suffix `R3`, new documents under `revision3/`):
1. Fix the MAJOR finding and every PARTLY finding of the review that can be fixed inside the skeleton; for each
   say in `SKELETON_R3.md` what changed and re-run the reviewer's witness against the new statement (it must fail to
   type-check; keep the failing probe).
2. Do NOT redo the compact triad interface (its author revises it in `lead_triad_interface`), the threading
   contract (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract`, reviewed, with the
   chain of links in `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d)),
   the collar endpoint (`…/lead_collar_endpoint`) or the placement contract (`…/lead_placement_contract`): IMPORT
   their frozen statements where they exist and replace your own stand-ins for them (H4 and the "standardness,
   framing and return" finding, which is OPEN in your skeleton, is owned by those packages).
3. One table in `SKELETON_R3.md`: for every node H1–H9 and every link: the Lean name, the owning scope, the status
   (proved / stated on actual objects / stated over an interface with a compiled honest instance / DESIGN-OPEN),
   and the single next action. This table is the project's map of Freedman §10; keep it exact and short.
4. Audit (throwing), `REPORT.md`, `HANDOFF.md`. STOP after item 4. Final message: status, exit codes, path.
