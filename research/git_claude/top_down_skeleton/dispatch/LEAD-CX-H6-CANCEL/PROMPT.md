# LEAD-CX-H6-CANCEL (lead: Claude, 2026-11-13): §10 H6 branch C — `cancellationProductTarget` (C1, C3, C4, C5, then C2) (M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `TopChunkTarget`, `OneChunkReductions`, `RevH6Check`,
  `DifferentialGeometry.Topology.InvarianceOfDomainManifold` (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module.
  Prefix modules with `H6C`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module: three failed OFFICIAL builds or fifteen failed probes; then stop that module, record the last error and
  your diagnosis in `HANDOFF.md`, and go on with what does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h6_cancellation`.

## Inputs (read with the output cap)
- Frozen target `Poincare4D.Section10H6.cancellationProductTarget` in
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/source/TopChunkTarget.lean` (`RelTriad U`, `TopCertificate`,
  `CancellingPresentation` with `cell2`, `cell3`, `matching`, `crossing`, `crossing_only`, `foot2`, `foot3`, `acrossCo`, `alongCo`,
  `upper_eq`, `base_lower`, `base_side`). Plan: `SPEC.md` §3 and `PROOF_DAG.md` "Branch C" rows C1–C5 of that scope.
- Its independent review (PASS for this target): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h6/REVIEW.md` Q1
  and `source/RevH6Check.lean`: `revH6_lower_open_image` already proves C3 (invariance of domain in dimension 4 applied to the
  `lower_manifold` charts of `Z.lower`) — import and use it, do not reprove; C4 needs NO tameness of the attaching region (extend τ by
  zero and use the pasting lemma with C3); `crossing_only` holds after thinning the matched handles (argued).

## Items (one module each, officially compiled, `HANDOFF.md` after each)
1. `H6CPair.lean` — C1 (point-set): for each `k` the union of the two cell images is homeomorphic to the quotient of
   `Handle 2 ⊔ Handle 3` by the crossing relation, compatibly with both cell maps; distinct pairs disjoint; a pair meets
   `range baseMap` exactly in its feet. State it precisely in `PLAN.md` first.
2. `H6CLens.lean` — C4 (+ C3 by import): given disjoint closed `E_k ⊆ Z.lower` off the side with `τ_k` continuous, zero exactly on
   `frontier E_k`: `range baseMap ∪ lenses ≃ₜ range baseMap`, identity off the collar lines over `⋃ E_k`, identity on the lower face and
   the side, new top to `baseMap '' {t = 1}` (fibrewise affine rescale `[0,1+τ] → [0,1]`).
3. `H6CAssemble.lean` — C5 conditional: `cancellationProduct_of_pairModel : PairModelStatement → cancellationProductTarget`, where
   `PairModelStatement` is the exact C2 statement (glued pair ≃ lens rel `E`, as in PROOF_DAG C2) frozen as a `Prop` in `H6CPairModel.lean`
   (official compile and sha256 in `STATEMENT_FREEZE.sha256` BEFORE you prove anything that uses it).
4. `H6CModel*.lean` — C2, only after 1–3: the explicit model homeomorphism of `D²×D³ ∪ D³×D²` glued along the crossing, using the
   tameness fields `acrossCo`, `alongCo` and coning (no Schoenflies). If it exceeds three modules of new geometry, stop and describe the
   remaining pieces precisely in `REPORT.md`.
5. Throwing audit `H6CAudit` (exact types; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`.
Final message: status per item (whether `cancellationProductTarget` is proved unconditionally or only from the frozen C2 statement),
official exit codes, `HANDOFF.md` path.
