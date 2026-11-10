# LEAD-CX-TRIAD, revision 2 (follow-up from the lead, 2026-11-11)

Your triad interface is committed (`agent/codex-4 b680846f9`) and independently reviewed: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_triad_r2/REVIEW.md`
(read it completely first). Verdict for your package: **BLOCKER**. Compiled by the reviewer: `RelativeModification`
forces an empty upper face, so both honest examples are excluded. Nothing may be built on revision 1.
Boundaries as before (no sandbox, binding): write ONLY inside your own scope named below; everything else read-only; no Git state changes; no environment edits; no `sorry`/`admit`/new axioms; three strikes per module. Keep every earlier file byte-identical and add the revision as NEW modules and documents. Statements and small conditional lemmas only; the original theorem stays INCOMPLETE.
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_interface`.

Task: revision 2 of the interface (new modules with suffix `R2`, new `TARGET_FREEZE_R2.sha256`):
1. Fix every finding of the review's table "Findings by severity and concrete fixes" that concerns your package,
   the BLOCKER first, each with the reviewer's concrete fix or a better one (say why).
2. NON-VACUITY IS NOW A DELIVERABLE: compile, as official modules, the two honest instances the review asked for —
   the product triad with no handles, and a product triad with one cancelling 2/3 pair (or, if the second is too
   long, the smallest instance with at least one handle of each index) — as actual terms of your revised
   structures. An interface without a compiled honest instance will not be accepted.
3. Re-run the reviewer's vacuity witnesses against revision 2 (boundary erasure, independently chosen incidence):
   they must FAIL to type-check; keep the failing probes as evidence in `dev/probe/`.
4. Section C of the review ("What the actual Morse realization supplies"): add `ACTUAL_SLABS.md` listing, per field
   of the revised interface, the existing theorem that supplies it for a slab of `OriginalRealization U`, or the
   named construction that is missing.
5. Audit (throwing), `REPORT.md`, `HANDOFF.md` (status, hashes, what changed against revision 1, three points for
   the next reviewer). STOP after item 5. Final message: status, exit codes, `HANDOFF.md` path.
