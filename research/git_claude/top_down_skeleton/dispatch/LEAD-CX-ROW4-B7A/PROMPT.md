# LEAD-CX-ROW4-B7A (lead: Claude, 2026-11-16): Theorem 5.1 row 4, leaf B7a — the sub-tower above a root port (tree and topological half)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row4_b7a` (prefix `B7A`). Everything else is read-only. No Git
  commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `R4DStatements`, `R4DAssembly` and resolves `subTowerTarget`, `SubTower`, `branchSet`; run 001 exit 0). Caps 240 s / 8 GiB. PROBE first;
  strikes = official builds (three per module). HARD OUTPUT CAP 8 KB per tool output.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Never edit the frozen
  `R4DStatements.lean`. If a frozen field is false, prove the counterexample or argue the exact point in `HANDOFF.md`; do not weaken silently.
- Recursive definitions: use `Nat.rec`-style definitions, not the equation compiler, when the result must pass a strict audit (an
  `_unsafe_rec` auxiliary is rejected by the lead's gate).

## The leaf
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design`: `source/R4DStatements.lean` l. ~199–226 (`rootPortOf`, `branchSet`,
`SubTower`, `subTowerTarget`), `SPEC.md` (row B7a: "apply Theorem 4.1 to T⁰₂₋₄", F:1328: the towers above the root ports), `PROOF_DAG.md` §3
row B7a ("tree combinatorics S–M, homeomorphism M, `SmoothStage` of the sub-tower M; the tree and topological part are plan-ready; the
`SmoothStage` part depends on how `SmoothStage` is produced") and §5 (the fields `SubTower.spine_eq`, `SubTower.root_eq` are the design
author's belief, NOT checked).
`SubTower G a` for `G : GeometricTower Q (m+1)` and a root port `a : PortIndex Q 0` needs: `tree : LevelTree`, `tower : GeometricTower tree m`,
`pin`, `into : C(Stage tree m, Stage Q (m+1))`, `embedding`, `range_eq : range into = branchSet Q m a`, `smooth`, `spine_eq`, `root_eq`.

## Items (in order; `HANDOFF.md` after each)
1. `PLAN.md`: the sub-tree above the port `a` as a `LevelTree` (vertices of level `d` = vertices `v` of `Q` at level `d+1` with
   `rootPortOf Q d v = a`; signs, kink counts and child maps restricted), the block-by-block map `Stage tree m → Stage Q (m+1)` (which
   library constructors: `nodeBlock`, `stageSet`, `blockIn`, `stageMap`, the finite-stage gluing lemmas you find by grep), and for EVERY field
   of `SubTower` its supplier or the reason it cannot be supplied without a `SmoothStage` producer.
2. `B7ATree`: the sub-tree and its index equivalences (levels, vertices, ports, children), with the lemmas that its level-`d` data are the
   restricted level-`(d+1)` data of `Q`.
3. `B7AMap`: `into` as a continuous map defined blockwise, `IsEmbedding into` (compact source, Hausdorff target, injective), and
   `range_eq`.
4. `B7ASpines`: decide `spine_eq` and `root_eq` for a tower whose spines and root mark are the restricted ones: PROVE them, or exhibit
   exactly where they fail (the design author did not check them).
5. `B7AReduce`: the strongest compiled statement towards `subTowerTarget`: all fields that need no smoothness proved; the remaining
   ones (`tower.smoothStage`, `smooth`, whatever of `pin` depends on it) isolated as ONE named hypothesis `SubTowerSmoothInput G a` (a `Prop` or
   structure with exactly those fields), and `subTower_of_smoothInput : SubTowerSmoothInput G a → Nonempty (SubTower G a)`.
6. Throwing audit `B7AAudit`, `REPORT.md` (include any self-contained 40–70-line Mathlib-level sub-lemma a weaker prover could do: exact
   statement and hints), `HANDOFF.md`.
Final message (≤ 25 lines): what is proved unconditionally, the exact content of `SubTowerSmoothInput`, the verdict on `spine_eq`/`root_eq`,
official exit codes, `HANDOFF.md` path.
