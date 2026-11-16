# LEAD-CX-PCOLL-A2-EMB (lead: Claude, 2026-11-16): parent collar A2 — `EmbProduced` from injectivity (continuity + invariance of domain)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_a2_emb` (prefix `PCE`). Everything else is
  read-only — in particular the A2 scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2` (another worker is
  proving injectivity there right now) and the smoothness scope `…/codex-desk/research/git_codex/lead_parent_collar_a2_tubes_smooth`.
  No Git commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `PCA2MainS4`, `PCA2EmbWindow`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes = official builds (three per module). HARD OUTPUT
  CAP 8 KB per tool output. No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms.
- `HANDOFF.md` first and after every module. An unresolved step is a reason to TRY, split, and try again.

## Target
`theorem embProduced_of_inj (hJ : junctionSmallTarget) (hI : PCA2.FundamentalInjectivityProduced hJ) : PCA2.EmbProduced hJ`
(`PCA2.EmbProduced`: for every phase window, the produced map restricted to `parentSide ∩ phaseWindow τ₀` is an `IsOpenEmbedding` into the
block `FiniteKinkPlumbing.Space sign`; read its exact definition in the A2 scope, `grep -n "def EmbProduced"`).

## Route (the lead's; check each step against the definitions and record agreement or the exact obstacle in `PLAN.md`)
Do NOT prove openness piece by piece through the interfaces. Use: an injective continuous map between 4-manifolds with boundary that sends
boundary to boundary and interior to interior is open (invariance of domain).
1. `PCEContinuous`: `producedMap` is continuous on the parent side. Piece table on the fundamental phase interval (frozen structure,
   `claude-q/research/git_claude/lead_parent_collar/source/PCollStatementsR2.lean` l. 76–131): core (depth 0, `‖w‖ ≤ δ`): the attaching map
   (`trace`); `[0, η₀)` cone `j = false`; `[η₀, 1/2 − η₀]` local; `(1/2 − η₀, 1/2]` cone `j = true`; `[1/2, 1]` outside. Continuity of each
   piece on its CLOSED phase piece (the formulas are compositions of continuous maps: `cdisk`, `jDisk`, `jPolarR2`, `localInclusion`,
   `closedPlumbingHomeomorph.symm`, `outsideInclusion`, `parentCoord`), agreement on the shared phase endpoints (the A2 scope's pinned-formula
   lemmas `pieceMap_*_formula` and endpoint lemmas), continuity at the core (`jPolarR2_core`, `regDepth → 0`), periodicity; then
   `ContinuousOn` by a finite closed cover.
2. `PCEHalfSpaceID`: invariance of domain with boundary. The project has invariance of domain: `grep -rl "InvarianceOfDomainManifold"`
   (e.g. `claude-q/research/git_claude/actual_pair_lower_block/source/PairLowerBlockTools.lean`,
   `integration/stable435/formal/Poincare4D/Freedman/Proper/BoundaryEndAdapter.lean`) — check that it is importable in YOUR environment by a
   probe before relying on it. Needed form: `f` continuous injective from a relatively open subset of the closed half-space `{im ≤ 0}` of
   `ℂ × ℂ` into a 4-manifold with boundary `N`, with `f x ∈ ∂N ↔ x` on the bounding hyperplane; then `f` is an open map onto its image and the
   image is open in `N`. Proof idea: in a half-space chart of `N` at a boundary value, reflect both sides across the hyperplane to get an
   injective continuous map between open subsets of `ℝ⁴`, apply invariance of domain, restrict.
3. `PCEBlockBoundary`: the block `FiniteKinkPlumbing.Space sign` is a 4-manifold with boundary `FiniteKinkBoundary.boundarySet sign` in the
   form step 2 needs (half-space charts at boundary points: search `halfspace`, `HalfSpace`, `boundarySet` charts in the Stage-atlas scopes,
   e.g. `codex-4/research/git_codex/lead_stage_base_blocks`, and the library's finite stage atlas).
4. `PCEMain`: on a phase window, `producedMap` is injective (from `hI`; the window is narrower than a full turn — verify the width),
   continuous (1), boundary-to-boundary (the A2 scope's proved `boundary` field), hence an open embedding (2, 3).
5. Throwing audit `PCEAudit`, `REPORT.md` (include any self-contained 40–70-line Mathlib-level sub-lemma for a weaker prover: exact statement
   and hints), `HANDOFF.md`.
If invariance of domain is not importable here, say exactly which object clashes; then prove steps 1, 3 and state step 2 as ONE named hypothesis.
Final message (≤ 20 lines): status per step, exact hypothesis list of the final theorem, official exit codes, `HANDOFF.md` path.
