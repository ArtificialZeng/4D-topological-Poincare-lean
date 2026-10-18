# CL-005-INSTANCE-3 — Nonvacuity of `KinkyImmersion`: the flat disk in `ℝ⁴` (against CL-005-K0)

> **Assembly resubmission of `CL-005-INSTANCE-2`** (candidate `e7cc48953f02f1273bc0fb48620d3e5f50fc1b37`; Codex PASS; blocked behind CL-005-K0, whose assembly failed). The orchestrator assembles a candidate by applying its base→candidate diff onto `integration`; the earlier candidate's diff *modified* or presupposed Lean files that only exist in never-merged candidates (`merge_probe`: "git apply failed: … does not exist in index"). This candidate's diff *adds* every file not yet on `integration`; the Lean content is byte-identical. Author gate `coord/milestones/CL-005-INSTANCE-3/20261018T110118Z/`.

Supersedes **CL-005-INSTANCE** (candidate `c36ddcae59494c1aa2712abd909a7f6123a470b9`; Codex review PASS with the specification accepted, job `CL-005-INSTANCE-review-5941a6672a`, but BLOCKED on CL-005-STATEMENTS-3, which is NEEDS_HUMAN). Lean content identical except `import K0Statement` in place of `import TowerConsumer`.

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-005-K0-2** (assembly resubmission of K0). Statement-layer support for CL-005: `KinkyImmersion N` is the hypothesis class of `K0Statement N`; this task shows it is nonempty for `N = Euclidean4`, and that `Euclidean4` is `Orientable` (identity chart) and Hausdorff, so every hypothesis of `K0Statement Euclidean4` is satisfiable and the K0 bridge is not vacuous (the user's rule against vacuous statements, cf. the M0 lesson).
- Dependencies: `CL-005-K0-2` (imports `K0Statement`). Canonical: `DifferentialGeometry.Topology.Manifold.ImmersionCriterion` (`isImmersionAt_of_injective_hasFDerivAt`, finite-dimensional boundaryless models). Mathlib: `contMDiff_iff_contDiff`, `PiLp.continuousLinearEquiv`, `ContinuousLinearMap.pi`, `Complex.reCLM`/`imCLM`, `instIsManifoldModelSpace`.
- Write scope: `research/git_claude/statements/`, `coord/milestones/CL-005-INSTANCE-3/`, `coord/tasks/CL-005-INSTANCE-3.md` (+ `coord/handoffs/CL-005-INSTANCE-3-*.md`).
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

theorem orientationCompatible_refl :
    OrientationCompatible Euclidean4 (OpenPartialHomeomorph.refl Euclidean4) (OpenPartialHomeomorph.refl Euclidean4)

instance orientable_euclidean4 : Orientable Euclidean4          -- atlas `{OpenPartialHomeomorph.refl Euclidean4}`

theorem k0_hypotheses_satisfiable :
    T2Space Euclidean4 ∧ Orientable Euclidean4 ∧ Nonempty (KinkyImmersion Euclidean4)
```

## Faithfulness notes

- The example has no double points, so `doublePoints_finite`, `doublePoints_interior`, `noTriple` and `transverse` hold vacuously; the content is that `smooth`, `immersionAt` and `injOn_sphere` are jointly satisfiable with them, i.e. the structure is consistent and `K0Statement Euclidean4` has a genuine hypothesis. It does **not** show that kinky (double-point) examples exist; a one-kink instance (e.g. Codex's `f(x,y) = (x², x³ − x/4, y, xy)` from the CL-005-STATEMENTS review, or the library's `ExplicitKinkDifferential.core`) is the natural follow-up and would certify the double-point fields non-vacuously.
- `immersionAt` uses the library criterion with the map itself as its derivative (`ContinuousLinearMap.hasFDerivAt`); smoothness is `ContinuousLinearMap.contDiff` through `contMDiff_iff_contDiff`.
- `orientable_euclidean4`: the single chart `OpenPartialHomeomorph.refl Euclidean4` lies in the maximal atlas (`IsManifold.chart_mem_maximalAtlas`, `chartAt_self_eq`), covers `ℝ⁴`, and its transition with itself is the identity, whose derivative has determinant `1` (`fderiv_id`, `LinearMap.det_id`).
- Nothing about K0 (the existence of the model neighbourhood) is proved.

## Completion criteria

`tools/lean_check.py --task CL-005-INSTANCE-3 research/git_claude/statements/K0Statement.lean research/git_claude/statements/TowerConsumerInstances.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, no unsafe auxiliaries; Codex review; handoff.
