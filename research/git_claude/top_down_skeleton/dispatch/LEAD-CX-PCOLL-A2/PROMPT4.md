# LEAD-CX-PCOLL-A2, continuation 3 (lead: Claude, 2026-11-13): small junction scale, cone membership, the six residual fields

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2` (your scope). Everything else is read-only.
  No Git commands that change state, no installs, no toolchain/environment/configuration edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe). Caps 240 s / 8 GiB.
  PROBE every module until it compiles, THEN one official build. Prefix `PCA2`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Never edit a frozen file (`PCA2JunctionUniform.lean`, anything in another scope) or an accepted module of yours (all modules
  with an exit-0 receipt). New work goes into NEW modules. Do not touch `PCA2Candidate.lean`, `PCA2Coords.lean` (excluded by the lead).
- Three strikes per module (official builds). An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. A conditional theorem is reported as conditional, with its full hypothesis list.

## What the lead accepted (gate `AcceptPCollA2Uniform`, commit `c8ef0ba17`) and why the current conditional is not enough
Your `pcollA2TargetR2_of_junctionUniform_and_assembly : junctionUniformTarget → UniformAssemblyAvailable → pcollA2TargetR2` compiles. But
`UniformAssemblyAvailable` quantifies over EVERY preparation with `η ≤ 1/32`, and the review
(`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/REVIEW_R2.md` lines 60-71) shows that for the NEGATIVE sign the
port-polar picture degenerates unless `η₀ < 0.0092` (`jBase_tau` needs `2R|X| < gap/2`; at `η₀ = 1/32` the determinant changes sign near
`X ≈ 0.6 η₀`). Since `junctionUniformTarget` only gives SOME `η₀ ≤ 1/32`, nothing can force it small, so `UniformAssemblyAvailable` is very
likely FALSE for the negative sign, and your conditional would then be vacuous. Do not continue on it. Fix the statement, then prove.

Read first (if this is a fresh thread): your scope's `HANDOFF.md`, `REPORT.md`, `PLAN.md`, then `source/PCA2Main.lean`,
`source/PCA2Separation.lean`, `source/PCA2JunctionUniform.lean`.

## Items (in order; update `HANDOFF.md` after EACH item and after each module)
0. `PLAN4.md` (before any Lean): for each of the seven residual obligations below, (a) the mathematical argument in 3-10 lines, (b) the
   constants it needs (in particular an upper bound `ηcap` on `η`), (c) the existing lemmas it uses, with file:line. Then a numeric truth check
   in `dev/num/` (Python): sample the three scalar polar inequalities of `disk_mem_of_polar` and injectivity across the cone/local interface for
   BOTH signs at your chosen `ηcap` and `κ/η ≤ 1/16`. If a check FAILS, lower `ηcap` and recheck; record the numbers in `PLAN4.md`.
1. `PCA2JunctionSmall.lean` — FREEZE (new file, then `STATEMENT_FREEZE_A2S.sha256` over it; do not edit `STATEMENT_FREEZE_A2.sha256`):
   ```
   def junctionSmallTarget : Prop :=
     ∀ (negative : Bool) (ρ : ℝ), ρ < 1 / 16 → ∀ η₁ : ℝ, 0 < η₁ → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ η₁ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
       ∀ j : Bool, <EXACTLY the body of junctionUniformTarget after `∀ j : Bool,`, copied verbatim>
   ```
   and prove `junctionUniformTarget_of_junctionSmall : junctionSmallTarget → junctionUniformTarget` (take `η₁ = 1/32`). The other Codex
   worker (junction scope) will be asked to prove `junctionSmallTarget`; you do NOT prove it — it is your one hypothesis.
2. `PCA2SmallData` (new): the preparation of `PCA2UniformData`/`prepare_uniform_tube` redone from `junctionSmallTarget` with
   `η ≤ ηcap` (`ηcap` from item 0; it must be `< 0.0092`; `1/128` is a reasonable first choice for both signs). Reuse the accepted lemmas by
   calling them, not by copying.
3. `PCA2ConeMem` (new): PROVE cone membership — the three scalar inequalities of `disk_mem_of_polar`
   (`normalRadius < (jPolarR2 …).1.re`, `(jPolarR2 …).1.re < 1/2`, `|(jPolarR2 …).1.im| ≤ normalRadius`) on every parent cone point that
   the map actually sends to a cone branch. If the inequality is false at points the cone branch never uses (e.g. core points
   `q.1.im = 0 ∧ ‖q.2‖ ≤ δ`, which `rawPoint` sends to the core branch first), restrict the quantifier to the used points, i.e. define a new
   `PieceParametersS` whose `cone_mem` has the extra hypothesis, and a new `pieceMapS` (copy of `pieceMap` with the restricted field), and
   re-prove periodicity/trace/pinned formulas for it by calling the accepted lemmas where possible. Record exactly what changed.
4. The six residual fields of `ResidualGeometry` for your map (or a `ResidualGeometryS` with literally the same six statements for
   `pieceMapS`), ONE module each, in this order (cheapest first), each ≤ 400 lines:
   - `PCA2Boundary` — `boundary`: piecewise; core branch lies on the attaching torus; on each other piece use its pinned formula and the
     boundary law of that formula (`pcollA3OutsideTarget_holds`, `pcollParentHalfTargetR2_holds`, the cone formula at depth `im = 0`).
   - `PCA2OffOuter` — `off_outer`, and `PCA2OffTubes` — `off_tubes`: the images of the pieces lie in the block regions of tube `k`
     (`cReg (k, j)` for cones, the local and outside regions otherwise); outer marks and other tubes' attach maps lie elsewhere. Find the
     disjointness lemmas next to `FiniteCorrectedOuterMark.correctedMark`, `CoreFramedTubeBridge.explicitAttachMap`, `FiniteKinkPlumbing`.
   - `PCA2Inj` — `inj`: (i) injectivity inside each piece (junction `InjOn` for the cones, `pcollInj_holds` for the local piece, the outside
     formula for the outside piece); (ii) different pieces have disjoint images except on shared phase boundaries, where the pinned formulas
     agree; (iii) periodicity gives the `∃ z : ℤ` shift. Prove (ii) by locating each image in its region, not by computing preimages.
   - `PCA2Emb` — `emb`: `IsOpenEmbedding.of_continuous_injective_isOpenMap` on each phase window, openness from local homeomorphisms
     (junction `IsOpen` image + invertible derivative; `pcollCornerHomeo_holds` for the local piece).
   - `PCA2SmoothNeg` — `smooth_neg`: compatibility with every block chart in BOTH directions at negative depth. Forward: smoothness of each
     piece formula (`ContDiffOn` from the junction hypothesis, `PCA2Smooth`) composed with the chart. Backward: invertible derivative →
     `ContinuousLinearEquiv` → `HasStrictFDerivAt.toOpenPartialHomeomorph` → `contDiffAt_symm` (Mathlib IFT); do not replace a canonical
     chart inverse by a local smooth inverse of a different chart.
   If a field turns out FALSE for your map, write the explicit counterexample (numbers) into `HANDOFF.md`, stop that field, and continue with
   the others. Never weaken `ParentCollarR2` or `pcollA2TargetR2` (frozen in another scope).
5. `PCA2MainS` (new): `pcollA2TargetR2_of_junctionSmall : junctionSmallTarget → pcollA2TargetR2`, with no other hypothesis. If some field is
   still open, compile instead the conditional with exactly the open fields as hypotheses, each a named `Prop` QUANTIFIED ONLY over the
   parameters your own preparation actually produces (not over every preparation), and state in `REPORT.md` why it is satisfiable.
6. Cumulative throwing audit `PCA2Audit4` (constant-closure walk, throws on unknown constants and on any axiom outside the three),
   `REPORT.md`, `HANDOFF.md`.

Final message (≤ 40 lines): status per item, official exit codes, the exact hypothesis list of the final theorem, `HANDOFF.md` path.
