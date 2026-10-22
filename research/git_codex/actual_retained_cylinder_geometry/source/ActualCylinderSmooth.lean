import ActualCylinderInverse

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRetainedCylinderGeometry
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedRetainedTorus ManifoldRelativeImmersion
open CanonicalSphereArcNormal ActualCompressionHemisphereRank
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp⟩
local instance : Fact (Module.finrank ℝ E3=2+1) := ⟨by simp⟩

private theorem equalSet_cylinder_codRestrict (a : ℝ) (S T : Set E3) (heq : S=T)
    [ChartedSpace E2 T] (f : Circle × heightWindow a → E3)
    (hs : ∀ q, f q∈S) (ht : ∀ q, f q∈T)
    (hf : ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (fun q => (⟨f q,ht q⟩ : T))) :
    let _ := equalSetChartedSpace (H:=E2) heq
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (fun q => (⟨f q,hs q⟩ : S)) := by
  subst T
  exact hf

/-- Smoothness of the actual ambient cylinder vector, on the literal Circle atlas
and the actual open height window. Square root is used only at positive arguments. -/
theorem cylinderVector_native_smooth (a : ℝ) (ha : a<1) :
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E3) ∞
      (fun q : Circle × heightWindow a => cylinderVector q.1 q.2.val) := by
  have hh : ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : Circle × heightWindow a => q.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := heightWindow a)).comp contMDiff_snd
  have hc : ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) IPlane ∞
      (fun q : Circle × heightWindow a => (q.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst
  have hr : ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : Circle × heightWindow a => Real.sqrt (1-q.2.val^2)) := by
    intro q
    apply (Real.contDiffAt_sqrt (n := ∞) ?_).comp_contMDiffAt
      (contMDiff_const.sub (hh.pow 2)).contMDiffAt
    exact ne_of_gt (Real.sqrt_pos.mp (cylinder_radius_pos ha q))
  have hv : ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun q : Circle × heightWindow a =>
        ![Real.sqrt (1-q.2.val^2)*(q.1:ℂ).re,
          Real.sqrt (1-q.2.val^2)*(q.1:ℂ).im,q.2.val]) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hr.mul (Complex.reCLM.contMDiff.comp hc)
    · exact hr.mul (Complex.imCLM.contMDiff.comp hc)
    · exact hh
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contMDiff.comp hv

/-- Actual smooth codRestrict to the unchanged transported canonical sphere atlas. -/
theorem cylinderPoint_native_smooth (a : ℝ) (ha : a<1) :
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (cylinderPoint a ha) := by
  let f : Circle × heightWindow a → E3 := fun q => cylinderVector q.1 q.2.val
  have hs : ∀ q, f q∈{x : E3 | ‖x‖=1} := fun q =>
    cylinderVector_norm q.1 ((window_abs_lt q.2).trans ha)
  have ht : ∀ q, f q∈Metric.sphere (0:E3) 1 := fun q => mem_sphere_zero_iff_norm.mpr (hs q)
  apply equalSet_cylinder_codRestrict a _ _ cellBoundary3_set_eq_sphere f hs ht
  exact (cylinderVector_native_smooth a ha).codRestrict_sphere ht

theorem bandPoint_native_smooth (a : ℝ) (ha : a<1) :
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (bandPoint a ha) := by
  apply (ContMDiff.subtypeVal_comp_iff (sphereBand a) (bandPoint a ha)).mp
  exact cylinderPoint_native_smooth a ha

end Poincare4D.ActualRetainedCylinderGeometry
#print axioms Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_smooth
