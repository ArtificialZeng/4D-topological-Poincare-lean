# CL-005-INSTANCE — Nonvacuity of `KinkyImmersion`: the flat disk in `ℝ⁴`

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-005-STATEMENTS-2** (submitted). Statement-layer support for CL-005: `KinkyImmersion N` is the hypothesis class of `K0Statement N`; this task shows it is nonempty for `N = Euclidean4`, so the K0 bridge is not vacuous (the user's rule against vacuous statements, cf. the M0 lesson).
- Dependencies: `CL-005-STATEMENTS-2` (imports `TowerConsumer`). Canonical: `DifferentialGeometry.Topology.Manifold.ImmersionCriterion` (`isImmersionAt_of_injective_hasFDerivAt`, finite-dimensional boundaryless models). Mathlib: `contMDiff_iff_contDiff`, `PiLp.continuousLinearEquiv`, `ContinuousLinearMap.pi`, `Complex.reCLM`/`imCLM`, `instIsManifoldModelSpace`.
- Write scope: `research/git_claude/statements/`, `coord/milestones/CL-005-INSTANCE/`, `coord/tasks/CL-005-INSTANCE.md` (+ `coord/handoffs/CL-005-INSTANCE-*.md`).
- Source: Freedman 1982 p. 377 — the kinky handle with no kinks is the standard 2-handle, the trivial case of the "exercise"; the flat disk `z ↦ (re z, im z, 0, 0)` is its core.

## Exact Lean content (namespace `Poincare4D.Consumers`, file `research/git_claude/statements/TowerConsumerInstances.lean`)

```lean
def flatCoords : Fin 4 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM, 0, 0]

/-- `z ↦ (re z, im z, 0, 0)` as a real-linear map. -/
def flatMap : ℂ →L[ℝ] Euclidean4 :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm : (Fin 4 → ℝ) →L[ℝ] Euclidean4).comp
    (ContinuousLinearMap.pi flatCoords)

theorem flatMap_injective : Function.Injective flatMap

/-- The flat disk as a kinky immersion of `ℝ⁴` (field `f := flatMap`). -/
def flatKinkyImmersion : KinkyImmersion Euclidean4

theorem nonempty_kinkyImmersion : Nonempty (KinkyImmersion Euclidean4)

theorem doublePoints_flatMap : doublePoints Euclidean4 flatMap = ∅
```

## Faithfulness notes

- The example has no double points, so `doublePoints_finite`, `doublePoints_interior`, `noTriple` and `transverse` hold vacuously; the content is that `smooth`, `immersionAt` and `injOn_sphere` are jointly satisfiable with them, i.e. the structure is consistent and `K0Statement Euclidean4` has a genuine hypothesis. It does **not** show that kinky (double-point) examples exist; a one-kink instance (e.g. Codex's `f(x,y) = (x², x³ − x/4, y, xy)` from the CL-005-STATEMENTS review, or the library's `ExplicitKinkDifferential.core`) is the natural follow-up and would certify the double-point fields non-vacuously.
- `immersionAt` uses the library criterion with the map itself as its derivative (`ContinuousLinearMap.hasFDerivAt`); smoothness is `ContinuousLinearMap.contDiff` through `contMDiff_iff_contDiff`.
- Nothing about K0 (the existence of the model neighbourhood) is proved.

## Completion criteria

`tools/lean_check.py --task CL-005-INSTANCE research/git_claude/statements/TowerConsumer.lean research/git_claude/statements/TowerConsumerInstances.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, no unsafe auxiliaries; Codex review; handoff.
