import TowerConsumer
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

/-!
# Nonvacuity of `KinkyImmersion`: the flat disk in `ℝ⁴`

`KinkyImmersion N` (CL-005-STATEMENTS-2) is the hypothesis of `K0Statement N`; were it empty,
`K0Statement` would hold vacuously. This file exhibits the flat disk `z ↦ (re z, im z, 0, 0)`, a
real-linear injection `ℂ →L[ℝ] Euclidean4`, as a kinky immersion of `Euclidean4` with no double
points: it is smooth, an immersion at every point (the library's criterion
`isImmersionAt_of_injective_hasFDerivAt`: injective derivative), injective, hence with empty
double-point set, so the double-point conditions hold vacuously. It also shows that `ℝ⁴` is
`Orientable` in the sense of `TowerConsumer` (the identity chart is an oriented atlas), so all ambient
hypotheses of `K0Statement Euclidean4` are satisfiable. Nothing about K0 itself is proved.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Consumers

open Set Topology Manifold
open scoped Manifold ContDiff

/-- The four coordinate functionals of the flat disk: `(re, im, 0, 0)`. -/
def flatCoords : Fin 4 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM, 0, 0]

/-- The flat disk `z ↦ (re z, im z, 0, 0)` as a real-linear map `ℂ →L[ℝ] Euclidean4`. -/
def flatMap : ℂ →L[ℝ] Euclidean4 :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm : (Fin 4 → ℝ) →L[ℝ] Euclidean4).comp
    (ContinuousLinearMap.pi flatCoords)

theorem flatMap_injective : Function.Injective flatMap := by
  intro z w h
  have h' : (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm
      (ContinuousLinearMap.pi flatCoords z) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm
      (ContinuousLinearMap.pi flatCoords w) := h
  have h1 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.injective h'
  have h0 := congrFun h1 0
  have h2 := congrFun h1 1
  simp only [ContinuousLinearMap.pi_apply, flatCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.reCLM_apply, Complex.imCLM_apply] at h0 h2
  exact Complex.ext h0 h2

/-- The flat disk is a kinky immersion of `ℝ⁴` without double points. -/
def flatKinkyImmersion : KinkyImmersion Euclidean4 where
  f := flatMap
  smooth := contMDiff_iff_contDiff.2 flatMap.contDiff
  immersionAt := fun x _ =>
    DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_hasFDerivAt (n := ∞)
      (by simp) isOpen_univ (mem_univ x) flatMap.contDiff.contDiffOn flatMap.hasFDerivAt
      flatMap_injective
  injOn_sphere := flatMap_injective.injOn
  doublePoints_finite :=
    Set.Finite.subset finite_empty fun _p hp => absurd (flatMap_injective hp.2.2.2) hp.2.2.1
  doublePoints_interior := fun _p hp => absurd (flatMap_injective hp.2.2.2) hp.2.2.1
  noTriple := fun x _ y _ z _ hxy _ => Or.inl (flatMap_injective hxy)
  transverse := fun _p hp => absurd (flatMap_injective hp.2.2.2) hp.2.2.1

/-- `KinkyImmersion Euclidean4` is nonempty, so `K0Statement Euclidean4` is not vacuous. -/
theorem nonempty_kinkyImmersion : Nonempty (KinkyImmersion Euclidean4) := ⟨flatKinkyImmersion⟩

/-- The identity chart is orientation-compatible with itself (Jacobian determinant `1`). -/
theorem orientationCompatible_refl :
    OrientationCompatible Euclidean4 (OpenPartialHomeomorph.refl Euclidean4)
      (OpenPartialHomeomorph.refl Euclidean4) := by
  intro y _
  have h : (⇑((OpenPartialHomeomorph.refl Euclidean4).symm.trans
      (OpenPartialHomeomorph.refl Euclidean4)) : Euclidean4 → Euclidean4) = id := rfl
  rw [h, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- `ℝ⁴` is orientable: the identity chart alone is an oriented atlas. Together with `T2Space Euclidean4`
this shows the ambient hypotheses of `K0Statement` are satisfiable. -/
instance orientable_euclidean4 : Orientable Euclidean4 where
  exists_atlas := by
    refine ⟨{OpenPartialHomeomorph.refl Euclidean4}, ?_, ?_, ?_⟩
    · intro e he
      rw [Set.mem_singleton_iff] at he
      subst he
      have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euclidean4)) (n := ∞) (0 : Euclidean4)
      rwa [chartAt_self_eq] at h
    · intro x
      exact ⟨_, Set.mem_singleton _, Set.mem_univ x⟩
    · intro e he e' he'
      rw [Set.mem_singleton_iff] at he he'
      subst he
      subst he'
      exact orientationCompatible_refl

/-- Every hypothesis of `K0Statement Euclidean4` is satisfiable: `ℝ⁴` is Hausdorff and orientable, and
there is a kinky immersion into it. -/
theorem k0_hypotheses_satisfiable :
    T2Space Euclidean4 ∧ Orientable Euclidean4 ∧ Nonempty (KinkyImmersion Euclidean4) :=
  ⟨inferInstance, inferInstance, nonempty_kinkyImmersion⟩

/-- The flat disk has no double points at all. -/
theorem doublePoints_flatMap : doublePoints Euclidean4 flatMap = ∅ :=
  Set.eq_empty_of_subset_empty fun _p hp => absurd (flatMap_injective hp.2.2.2) hp.2.2.1

end Poincare4D.Consumers

end
