# LEAD-CL-PARENT-COLLAR, revision 2 (lead: Claude Opus 5.5, 2026-11-13): redesign the junction cone after the review

Your package was accepted by the lead's gate `AcceptParentCollar` for `pcollEstimate_holds`, `pcollInj_holds`, `pcollCornerHomeo_holds`.
An independent review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/REVIEW.md`, overall BLOCKER;
compiled checks in its `source/RevPCCore.lean`, `RevPCProfile.lean`, `RevPCPlug.lean`; float search in its `dev/num/`) found:
- For the POSITIVE sign the corrected junction cone is not injective near depth zero: the cone width uses the regularised depth `D̃` while
  the radial jump still carries the true depth `D`; where `D ≪ D̃` the monotonicity factor drops from ≥ 1/2 to ≤ 0 (X-derivative of the
  radial row ≈ −3/2 + (y·smoothTransition)′, peak ≈ 1.94). Linear model: `modelR_not_inj` (compiled); the frozen formulas have two distinct
  negative-depth points with the same image (float). Shrinking `L` does not help; PLAN.md:129–132 ("O(L) errors") is wrong.
- The junction target chooses `η` after the profile (too weak); `κ = ε` (PCollStatements.lean:124) couples the profile bound to the shared
  collar width.
- Good news, compiled: the depth-zero trace equals the old `explicitAttachMap` for EVERY admissible profile (`RevPCCore`); an admissible
  profile exists for every `δ, ε` (`exists_profile`: `c·smoothTransition(s − δ)`, Lipschitz 1/4); the plug into `SeamCollar` is faithful
  given the A0 gluing fact `parentMark a = childMark a` (available: `SSLeafCarrier.childMark_eq_parentMark` in
  `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_smooth_stage_leaves`).

Same scope, boundaries and rules as your first run (prefix `PColl`; keep tool outputs ≤ 8 KB; `HANDOFF.md` first and after every step;
three strikes per module; do NOT edit the frozen `PCollStatements.lean` — write revision-2 files).
1. Redesign the cone so the radial jump scales with the SAME regularised depth as the width (or another shape), and VERIFY numerically first
   (a float Jacobian-sign scan and a collision search like the reviewer's, both signs, recorded in `dev/num/`), then prove the 1D/2D
   monotonicity lemma it rests on in Lean.
2. Freeze `PCollStatementsR2.lean`: the junction target with injectivity on the parent side and `η` chosen uniformly BEFORE the profile;
   `κ` decoupled from `ε`; everything else as in revision 1; re-prove (or re-export) the three accepted theorems for the revised formulas if
   they change. Official compile; `STATEMENT_FREEZE_R2.sha256`.
3. Prove the redesigned junction injectivity (both signs) if it is at most ~600 lines; otherwise a precise DAG with sizes for Codex.
4. Audit, `REPORT.md`, `HANDOFF.md`. Final message: status per item, official exit codes, `HANDOFF.md` path.

Environment note (lead): the lead added the review objects and the SmoothStage leaves objects to this scope's LEAN_PATH; `RevPCCore`, `RevPCProfile` and `SSLeafCarrier` are importable together with `PCollStatements` (lead probe `dev/probe/LeadImp2.lean`, run 029, exit 0).
