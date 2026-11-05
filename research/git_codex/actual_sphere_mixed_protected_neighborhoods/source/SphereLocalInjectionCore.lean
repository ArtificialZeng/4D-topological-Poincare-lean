import SphereLocalInjectionLiteral

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods

open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)

theorem actual_sphere_local_injection : sphereLocalInjectionTarget := by
  intro X _ _ _ _ S hS p hRank
  let e := extChartAt SphereModel p
  let f := writtenInExtChartAt SphereModel JFour p S
  have hSmooth : ContDiffAt ℝ ∞ f (e p) := by
    simpa only [f, e, writtenInExtChartAt, SphereModel.range_eq_univ, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp (hS p)).2
  have hWrittenRank : Injective (fderiv ℝ f (e p)) := by
    have hDiff := (hS p).mdifferentiableAt (by simp)
    rw [hDiff.mfderiv_abuse, SphereModel.range_eq_univ, fderivWithin_univ] at hRank
    exact hRank
  obtain ⟨W, hOpen, hp, hInj⟩ :=
    ParametricImmersionSeparation.exists_open_injOn_of_euclidean_rank f (e p) hSmooth hWrittenRank
  refine ⟨e.source ∩ e ⁻¹' W, ?_, ⟨mem_extChartAt_source p, hp⟩, ?_⟩
  · exact (continuousOn_extChartAt (I := SphereModel) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) hOpen
  · intro x hx y hy hxy
    apply e.injOn hx.1 hy.1
    apply hInj hx.2 hy.2
    calc
      f (e x) = extChartAt JFour (S p) (S x) :=
        writtenInExtChartAt_apply_extChartAt hx.1
      _ = extChartAt JFour (S p) (S y) := congrArg (extChartAt JFour (S p)) hxy
      _ = f (e y) := (writtenInExtChartAt_apply_extChartAt hy.1).symm

end Poincare4D.ActualSphereMixedProtectedNeighborhoods

#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_local_injection
