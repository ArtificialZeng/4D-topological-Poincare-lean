import ActualBandAmbientEnds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

variable {r ρ : ℝ} (hρ : 0<ρ) (hρr : ρ≤r) (a : E2)

include hρr in
/-- The already proved small-cutoff plane dynamics preserves the OLD larger
normal ball. This is actual inverse/stationarity, not a support assumption. -/
theorem controlledNormalFlow_mem_old_ball (x : E2) (hx : ‖x‖<r) (t : ℝ) :
    ‖normalPlaneFlow ρ hρ a x t‖<r := by
  by_contra! hn
  have hback := (normalPlaneDiffeomorph ρ hρ a t).left_inv x
  change normalPlaneFlow ρ hρ a (normalPlaneFlow ρ hρ a x t) (-t)=x at hback
  have hstationary := normalPlaneFlow_stationary ρ hρ a
    (normalPlaneFlow ρ hρ a x t) (by linarith : 3*ρ/4≤‖normalPlaneFlow ρ hρ a x t‖) (-t)
  rw [hstationary] at hback
  exact (not_lt_of_ge hn) (hback.symm ▸ hx)

/-- Same original normal ball, genuinely smaller field support. -/
def controlledNormalBallFlow (x : NormalBall r) (t : ℝ) : NormalBall r :=
  ⟨normalPlaneFlow ρ hρ a x.val t,controlledNormalFlow_mem_old_ball hρ hρr a x.val x.property t⟩

theorem controlledNormalBallFlow_smooth :
    ContMDiff (𝓘(ℝ,E2).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E2) ∞
      (fun p : NormalBall r×ℝ=>controlledNormalBallFlow hρ hρr a p.1 p.2) := by
  apply (ContMDiff.subtypeVal_comp_iff (I:=𝓘(ℝ,E2).prod 𝓘(ℝ,ℝ))
    (I':=𝓘(ℝ,E2)) (normalBallOpen r) _).mp
  exact (normalPlaneFlow_smooth ρ hρ a).comp
    (((normalBall_val_smooth r).comp contMDiff_fst).prodMk contMDiff_snd)

def controlledNormalBallDiffeomorph (t : ℝ) : NormalBall r ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ NormalBall r where
  toFun x := controlledNormalBallFlow hρ hρr a x t
  invFun x := controlledNormalBallFlow hρ hρr a x (-t)
  left_inv x := by
    apply Subtype.ext
    change normalPlaneFlow ρ hρ a (normalPlaneFlow ρ hρ a x.val t) (-t)=x.val
    rw [←normalPlaneFlow_add,add_neg_cancel,normalPlaneFlow_zero]
  right_inv x := by
    apply Subtype.ext
    change normalPlaneFlow ρ hρ a (normalPlaneFlow ρ hρ a x.val (-t)) t=x.val
    rw [←normalPlaneFlow_add,neg_add_cancel,normalPlaneFlow_zero]
  contMDiff_toFun := (controlledNormalBallFlow_smooth hρ hρr a).comp
    (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (controlledNormalBallFlow_smooth hρ hρr a).comp
    (contMDiff_id.prodMk contMDiff_const)

def controlledNormalProductDiffeomorph (t : ℝ) :
    NormalSphereProduct r ≃ₘ⟮NormalProductModel,NormalProductModel⟯ NormalSphereProduct r :=
  (controlledNormalBallDiffeomorph hρ hρr a t).prodCongr
    (Diffeomorph.refl 𝓘(ℝ,E2) (CellBoundary 3) ∞)

theorem controlledNormalProduct_zero (w : NormalSphereProduct r) :
    controlledNormalProductDiffeomorph hρ hρr a 0 w=w := by
  apply Prod.ext
  · apply Subtype.ext
    exact normalPlaneFlow_zero ρ hρ a w.1.val
  · rfl

theorem controlledNormalProduct_stationary (w : NormalSphereProduct r)
    (hw : 3*ρ/4≤‖w.1.val‖) (t : ℝ) :
    controlledNormalProductDiffeomorph hρ hρr a t w=w := by
  apply Prod.ext
  · apply Subtype.ext
    exact normalPlaneFlow_stationary ρ hρ a w.1.val hw t
  · rfl

theorem controlledNormalProduct_joint_smooth :
    ContMDiff (NormalProductModel.prod 𝓘(ℝ,ℝ)) NormalProductModel ∞
      (fun p : NormalSphereProduct r×ℝ=>controlledNormalProductDiffeomorph hρ hρr a p.2 p.1) :=
  ((controlledNormalBallFlow_smooth hρ hρr a).comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)

end Poincare4D.SimultaneousFiniteAmbientTransversality
