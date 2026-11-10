# LEAD-CX-HOLE-M (2026-11-10): prove the frozen `idealHoleMTarget` ((M), the cone chart of hole and disk)

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox: the boundaries below are binding. Nobody answers questions; when blocked, write
`HANDOFF.md` and stop.

## Boundaries

- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_ideal_hole_m` (this scope). Everything
  else on the machine is read-only. No Git state changes. No installs, no toolchain or config changes, no sub-agents.
- Lean 4.35.0 through `python3 environment/build.py <Module>` (official: receipt in `build/`, object in `objects/`) and
  the probe `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (no receipt; iterate there). The environment is
  prepared and tested (`dev/probe/Imp.lean`, run 001, exit 0); it contains Mathlib, the October Whitehead library of
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/` and all ideal-design scopes. Do not edit
  `environment/`. Do not rebuild dependencies. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The frozen target `Poincare4D.IdealDesign.idealHoleMTarget` (module
  `IdealStepThreeTarget`, on your `LEAN_PATH`) must not be changed. If you conclude that it is false, write the
  precise obstruction into `HANDOFF.md` and stop.
- Three strikes: at most three failed OFFICIAL builds per module and at most fifteen failed probe compiles per
  module; then stop that module, record the last error and your diagnosis in `HANDOFF.md`, and continue only with
  milestones that do not depend on it. Never rerun a killed job unchanged.
- This is one leaf of Step 3 of Freedman §8 for the ideal design. The original theorem stays INCOMPLETE; report
  exactly what you proved. A milestone is not the target; never call a partial result (M).

## The statement

Sources: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealStepThreeTarget.lean`,
`IdealHoleConeTarget.lean` (definitions `lonW`, `holeHom`, `holeRay`, `faceModel`, `HoleModRel`, `IsHoleModQuotient`),
`IdealHoleCone.lean` (the proved H3 facts: `idealHoleCone_holds` and its lemmas),
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/StarLikeChart.lean` (`StarLikeChart`, `Cone`,
`starLike`, `closedStar`, `openStar`, `isCompact_closedStar`, `isOpen_openStar`), `ConeMapTarget.lean` / `ConeMap.lean`
(`coneMap_holds`), `StarLikeEmbedTarget.lean` (`starLikeEmbed_holds`).

For `p ∈ P e`: `∃ Λ₀ > 1, ∀ lam₁ ∈ (1, Λ₀), ∀ qm` (a quotient of `↥coreK` by `HoleModRel P θ e p lam₁`: classes are the
disk `D = placedDisk p (θ e p)`, the radial copies `holeRay e p lam '' E` of the elements `E` of Wh in the two faces of
the closed hole for `0 < lam ≤ lam₁`, and points): `Nonempty (StarLikeChart (qm '' holeSet e p))`.

## Design to follow (read first, in this order)

1. `SPEC.md` of the lead's scope (`…/ideal_step_three/SPEC.md`): §6 (why the disk must be in the model), §9 (tube
   coordinates, strip coordinates, the cylinder gauge, the fibre formula (FF), injectivity (INJ)), §10 "Plan for (M)".
2. `…/ideal_step_three/REVIEW-STEP3-TARGETS-20261110.md`, Part II: answer (b) "(M)" (the base `Z`, the function `q`,
   why the source stays below the ratio `lam₁`) and NOTE 4 (the openness step: restrict to a closed star with
   continuous radius, continuous injection of a compact space into a Hausdorff space, then the open star).
3. `…/ideal_step_three/dev/review-scratch-step3/ReviewFF.lean.scratch.txt`: a compiled proof of (FF) on arc I
   (scratch, not evidence; copy the method).
4. October library names: `tubeChart`, `tubeChart_arcI`, `tubeChart_arcIII`, `tubeChart_hookA`, `tubeChart_hookB`,
   `collarNormal`, `collarMap`, `spanMap`, `truncDisk`, `truncEdge`, `flatShear`, `angleCover`, `exists_clasp_margin`,
   `IsFlatTwoCell`, `heightLift`; ideal design: `IsDiskHeight`, `IsDiskFamily`, `placedDisk`, `placeOf`,
   `disk_in_tube`, `placedEdge_eq`, `idealDiskDisjoint_holds`, `idealLemma81_holds` (a flat chart of ONE disk exists
   there; it is NOT compatible with the tube rays by itself, see SPEC §6).

Picture. Crush the disk to the apex. From an edge point `x₀ φ = (φ, m, lonW φ)` (tube coordinates of `lift4 (pathMap p)`)
the rays are the straight segments of its fibre `{φ} × ℝ × ℂ` into the side of the hole (`holeHom` lines) and, on the
other side, the continuation given by the strip chart; over an interior point of the disk the rays are the straight
segments in the normal plane of the disk (strip coordinates). Radius = the cylinder gauge, equal to the ratio `lam`
on the cone over the faces, so that the faces sit at radius `1`, the hole is `{radius ≤ q}` with `q` upper
semicontinuous, `0 ≤ q ≤ 1`, `q = 1` exactly on the directions through the two faces, and the classes of
`HoleModRel` are the apex and the sets "one radius, one class of directions". Base `Z` = a compact level set of the
gauge modulo the radial projections of the face elements (`compactQuotient_holds`), cone map by `coneMap_holds`.

## Milestones (each one officially compiled and recorded before the next; partial delivery is useful)

- M1 `HoleFibreFormula`: (FF) on arc I, arc III, hook A, hook B, for all `r`, `n′` (no restriction `r ≤ 2`).
- M2 `HoleRayParam`: the combined ray parametrization (tube part and strip part) of a neighbourhood of `H ∪ D` in
  `Ambient`: continuity, the agreement of the two descriptions on the overlap (from M1), injectivity (INJ), and
  that its image is a neighbourhood of `H ∪ D` (the outer collar of the truncated disk is a planar neighbourhood of
  the edge).
- M3 `HoleConeAmbient`: a homeomorphism from an open neighbourhood `U ⊇ H ∪ D` in `Ambient` (inside `coreU`) minus `D`
  onto an open subset of `Z₀ × (0, ∞)`-type cone coordinates over a compact base `Z₀`, under which `H \ D` is
  `{0 < radius ≤ q₀}` and the radial copy `holeRay e p lam X₀` of a face point is the point of radius `lam` on the ray
  of `X₀`; the radius tends to `0` exactly towards `D`.
- M4 `IdealHoleM`: `theorem Poincare4D.IdealDesign.idealHoleM_holds : idealHoleMTarget` (base `Z`, the cone map, the
  induced chart of `Xm` with the openness step of NOTE 4, `k '' (qm '' holeSet e p) = starLike q`).
- `AuditIdealHoleM` (only if M4 is reached): a `run_cmd` gate that THROWS unless `idealHoleM_holds` has type exactly
  `mkConst ``idealHoleMTarget`, the target comes from module `IdealStepThreeTarget`, and every constant of your own
  modules is safe and on the three standard axioms (template:
  `…/ideal_step_three/source/AuditIdealHoleE.lean`).

You may replace M2–M3 by a different correct construction if it is simpler; the frozen target is the only fixed
interface. You may choose `Λ₀` as small as you need (it must be `> 1`).

## Reporting

`REPORT.md`: per milestone the exact statements proved, official receipts with exit codes, failures. `HANDOFF.md`:
status (DONE / PARTIAL with the last finished milestone / BLOCKED), sha256 of every file you created, failed-build
counts per module, and for an unfinished milestone the precise missing statement and what you tried.
Lean 4.35 notes: no `π`/`λ` as identifiers; `push_neg` → `push Not`; `continuousOn_iff_continuous_domRestrict`;
give binder types in `fun x : ↥S => …`. Final message: status, `HANDOFF.md` path, official exit codes.
