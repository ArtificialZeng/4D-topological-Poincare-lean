# CL-005-KINKY-3 — A kinky immersion with one transverse double point (against CL-005-K0)

> **Assembly resubmission of `CL-005-KINKY-2`** (candidate `43a4dc01980494d88978bc8582f018cfff3a08e9`; Codex PASS; blocked behind CL-005-K0, whose assembly failed). The orchestrator assembles a candidate by applying its base→candidate diff onto `integration`; the earlier candidate's diff *modified* or presupposed Lean files that only exist in never-merged candidates (`merge_probe`: "git apply failed: … does not exist in index"). This candidate's diff *adds* every file not yet on `integration`; the Lean content is byte-identical. Author gate `coord/milestones/CL-005-KINKY-3/20261018T110126Z/`.

Supersedes **CL-005-KINKY** (candidate `ec2c0fb4a3aba58c87f2871b77f7cadc9383d3d2`, submitted minutes before CL-005-STATEMENTS-3 went NEEDS_HUMAN, hence permanently BLOCKED). Lean content identical except `import K0Statement` in place of `import TowerConsumer`.

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-005-K0-2** (assembly resubmission of K0). Statement-layer support for CL-005: the flat disk of CL-005-INSTANCE-2 satisfies the double-point fields of `KinkyImmersion` only vacuously; here a genuinely kinky disk is exhibited, so `K0Statement Euclidean4` has instances of the intended kind (one kink).
- Dependencies: `CL-005-K0-2` (imports `K0Statement`). Canonical: `DifferentialGeometry.Topology.Manifold.ImmersionCriterion` (`isImmersionAt_of_injective_hasFDerivAt`). Mathlib: `hasMFDerivAt_iff_hasFDerivAt`, `HasMFDerivAt.mfderiv`, `hasDerivAt_pow`, `hasDerivAt_iff_hasFDerivAt`, `HasFDerivAt.prodMk`, `HasFDerivAt.restrictScalars`, `ContDiff.restrict_scalars`, `PiLp.continuousLinearEquiv`, `ContinuousLinearMap.pi`, `ContinuousLinearMap.toSpanSingleton`, `linear_combination`.
- Write scope: `research/git_claude/statements/`, `coord/milestones/CL-005-KINKY-3/`, `coord/tasks/CL-005-KINKY-3.md` (+ `coord/handoffs/CL-005-KINKY-3-*.md`).
- Source: Freedman 1982 p. 377 — a kinky handle is the regular neighbourhood of an immersed disk with finitely many transverse double points ("exercise": determined by the signed double points). The map is the holomorphic form of the example in Codex's review of CL-005-STATEMENTS (`f(x,y) = (x², x³ − x/4, y, xy)`): `z ↦ (z², z³ − z/4)` read in `ℝ⁴ = ℂ × ℂ`.

## Exact Lean content (namespace `Poincare4D.Consumers`, file `research/git_claude/statements/TowerConsumerKinky.lean`)

```lean
def pairCoords : Fin 4 → (ℂ × ℂ →L[ℝ] ℝ)                     -- (re a, im a, re b, im b)
def pairToE4 : ℂ × ℂ →L[ℝ] Euclidean4
theorem pairToE4_injective : Function.Injective pairToE4
theorem pairToE4_surjective : Function.Surjective pairToE4

def kinkPair (z : ℂ) : ℂ × ℂ := (z ^ 2, z ^ 3 - z / 4)
def kinkMap (z : ℂ) : Euclidean4 := pairToE4 (kinkPair z)

theorem kinkPair_eq_iff (z w : ℂ) : kinkPair z = kinkPair w ↔ z = w ∨ (w = -z ∧ z ^ 2 = 1 / 4)
theorem kinkMap_eq_iff (z w : ℂ) : kinkMap z = kinkMap w ↔ z = w ∨ (w = -z ∧ z ^ 2 = 1 / 4)

def kinkPair' (z : ℂ) : ℂ →L[ℝ] ℂ × ℂ                        -- u ↦ (u·2z, u·(3z² − 1/4))
theorem hasFDerivAt_kinkPair (z : ℂ) : HasFDerivAt kinkPair (kinkPair' z) z
theorem kinkPair_contDiff : ContDiff ℝ ∞ kinkPair
def kinkMap' (z : ℂ) : ℂ →L[ℝ] Euclidean4 := pairToE4.comp (kinkPair' z)
theorem hasFDerivAt_kinkMap (z : ℂ) : HasFDerivAt kinkMap (kinkMap' z) z
theorem kinkMap_contDiff : ContDiff ℝ ∞ kinkMap
theorem kinkMap'_injective (z : ℂ) : Function.Injective (kinkMap' z)
theorem kinkMap_transverse_pos : Function.Surjective ((kinkMap' (1 / 2)).coprod (kinkMap' (-1 / 2)))
theorem kinkMap_transverse_neg : Function.Surjective ((kinkMap' (-1 / 2)).coprod (kinkMap' (1 / 2)))

theorem mem_doublePoints_kinkMap_iff (p : ℂ × ℂ) :
    p ∈ doublePoints Euclidean4 kinkMap ↔ p = (1 / 2, -1 / 2) ∨ p = (-1 / 2, 1 / 2)

/-- `f := kinkMap`; one transverse double point `kinkMap (1/2) = kinkMap (−1/2)`. -/
def kinkyImmersion : KinkyImmersion Euclidean4

theorem doublePoints_kinkyImmersion_nonempty : (doublePoints Euclidean4 kinkyImmersion.f).Nonempty
```

## Faithfulness notes

- `kinkPair_eq_iff` is an exact fibre computation: `z² = w²` gives `w = ±z`; for `w = −z`, `z³ − z/4 = −z³ + z/4` gives `z(4z² − 1) = 0`, so `z = 0` (then `w = z`) or `z² = 1/4`. Hence the only double fibre on the disk is `{1/2, −1/2}`, both in the open disk (`‖±1/2‖ = 1/2`), so the boundary circle is embedded and no fibre has three points (`noTriple`).
- The derivative `kinkMap' z` is injective at every `z`: `u·2z = 0` and `u·(3z² − 1/4) = 0` with `u ≠ 0` force `z = 0` and `3z² = 1/4`, impossible. `immersionAt` is the library criterion with this derivative.
- Transversality at the double point is an explicit solve: `(u, v) ↦ (u − v, (u + v)/2)` is onto `ℂ × ℂ`, and `pairToE4` is a real-linear bijection `ℂ × ℂ → ℝ⁴`. The field `transverse` is stated with `mfderiv`; it is reduced to `kinkMap'` by `hasMFDerivAt_iff_hasFDerivAt` and `HasMFDerivAt.mfderiv` *before* substituting the concrete points (with concrete points in the tangent-space types, elaborating `coprod` forces Lean to unify complex-number arithmetic and times out).
- The sign of the kink is not computed: `KinkyImmersion` and `K0Statement` are sign-free (the model determines `σ`). Nothing about K0 itself (the model neighbourhood of this disk) is proved.

## Completion criteria

`tools/lean_check.py --task CL-005-KINKY-3 research/git_claude/statements/K0Statement.lean research/git_claude/statements/TowerConsumerKinky.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, no unsafe auxiliaries; Codex review; handoff.
