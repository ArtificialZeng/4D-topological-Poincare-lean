# LEAD-CL-H1-HANDLE, revision 2 (lead: Claude Opus 5.5, 2026-11-13): answer the review

Your package was accepted by the lead's gate `AcceptH1HandleDesign` for its reductions. An independent review
(`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1_handle/REVIEW.md`, overall BLOCKER; compiled checks in its
`source/RevHHChecks.lean`) requires R1–R5. Freedman's text IS available:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`; F:3462–3536).

Same scope (`lead_h1_handle_leaf`), boundaries and rules as your first run (prefix `H1H`; outputs ≤ 8 KB; `HANDOFF.md` first and after every
step; three strikes per module; do NOT edit the frozen `H1HandleTarget.lean` — write revision-2 files `H1HandleTargetR2.lean` etc.).
1. R1: for half-handles along `V`/`V'`, replace the frozen (4−k)-disk cocore inside `V` by the correct dual object, a (5−k)-dimensional
   half-disk whose flat face lies in `V` (resp. `V'`); restate `HandleResult` and the retraction clauses accordingly. Keep interior handles
   as they are (the reviewer argues they are fine).
2. R2: `i4Geometry` with mixed sites: attaching circles of the subtracted 2-handles in `Fr(W_n) ∪ V'_n`, possibly crossing the corner between
   them (F:3510, F:3515); improvement 5 keeps the attaching region in `Fr(W_n)` (F:3531–3532).
3. R3: `i3Geometry` and `i5Geometry` with finite SEQUENCES of batches (alternating attach and subtract, "back and forth", F:3502), and handles
   along `V` in i3 (the arc γ′ lies in `V_{n−1}`, F:3504–3505).
4. R4: freeze the handle-model split in this order: the corrected `HandleResult`; a `HandleModel` structure (an embedding of an explicit
   model handle around each core plus a normal form of the tail in that chart; its existence — tubular neighbourhood plus collar — is its own
   leaf `handleModelExistsTarget`); HA1 as "the new tail is a fixed model set in those charts"; HA2a the retractions on Euclidean model sets;
   HA2b their gluing (continuity where the trace thins to zero). Each a named `Prop` with explicit domains, for a Codex worker.
5. R5: re-prove (or re-export) the reductions for the revised statements: `improveTarget R 1..4` from the revised `handleNeatTarget` and
   geometry, and close the vacuity hole the reviewer compiled (a batch that has no result must not make I2/I4 trivially true).
6. Audit, `REPORT.md` with sizes, `HANDOFF.md`. Final message: status per item, official exit codes, `HANDOFF.md` path.
