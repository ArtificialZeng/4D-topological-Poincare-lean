import SupportedPlumbingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy

theorem path_axis (C : TriangularChange) (t : ℝ) (u : ℂ) :
    triangularPath C t (u,0) = (u,0) := by
  rw [triangularPath,triangularLift_apply,map_zero,map_zero,add_zero]

theorem supportedPathTarget_holds : supportedPathTarget := by
  intro C K U hK hU ht
  have hj := triangularPath_joint_smooth C
  obtain ⟨V,hV,hKV,Φ,hΦ,hΦi,hΦ0,heq,haxis,_,hsupport⟩ :=
    Diffeomorph.exists_contDiff_compact_isotopy_eqOn_preserving_linear_map
      (fun t => (triangularPath C t).toDiffeomorph) hj.1 hj.2
      (0 : Ambient →L[ℝ] ℝ) (by intros; rfl)
      (A := range (fun u : ℂ => (u,(0:ℂ))))
      (by intro t p hp; rcases hp with ⟨u,rfl⟩; exact path_axis C t u) hK hU ht
  refine ⟨V,hV,hKV,Φ,hΦ,hΦi,hΦ0,?_,?_,hsupport⟩
  · intro t ht x hx
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph,triangularPath_before C 0 le_rfl]
      using heq t ht x hx
  · intro t u
    exact ⟨(haxis t).1 (mem_range_self u),(haxis t).2 (mem_range_self u)⟩

theorem inverse_matching (C : TriangularChange) (Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient))
    (t : ℝ) (x : Ambient) (h : Φ t (C.Lambda x) = triangularPath C t x) :
    (Φ t).symm (triangularPath C t x) = C.Lambda x := by
  rw [← h]; exact (Φ t).symm_apply_apply _


end Poincare4D.ActualSupportedPlumbingIsotopy
