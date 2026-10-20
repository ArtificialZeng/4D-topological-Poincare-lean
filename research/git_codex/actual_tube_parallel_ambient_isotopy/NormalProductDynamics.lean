import NormalPlaneDynamics

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

variable (r : ℝ) (hr : 0<r) (a : E2)

/-- Restrict the actual complete plane flow to the genuinely invariant old ball. -/
def normalBallFlow (x : NormalBall r) (t : ℝ) : NormalBall r :=
  ⟨normalPlaneFlow r hr a x.val t,normalPlaneFlow_mem_ball r hr a x.val x.property t⟩

theorem normalBallFlow_smooth :
    ContMDiff (𝓘(ℝ,E2).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E2) ∞
      (fun p : NormalBall r×ℝ=>normalBallFlow r hr a p.1 p.2) := by
  apply (ContMDiff.subtypeVal_comp_iff (I:=𝓘(ℝ,E2).prod 𝓘(ℝ,ℝ))
    (I':=𝓘(ℝ,E2)) (normalBallOpen r) _).mp
  exact (normalPlaneFlow_smooth r hr a).comp
    (((normalBall_val_smooth r).comp contMDiff_fst).prodMk contMDiff_snd)

/-- Actual same-ball diffeomorphism, using the same negative-time inverse. -/
def normalBallDiffeomorph (t : ℝ) : NormalBall r ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ NormalBall r where
  toFun x := normalBallFlow r hr a x t
  invFun x := normalBallFlow r hr a x (-t)
  left_inv x := by
    apply Subtype.ext
    change normalPlaneFlow r hr a (normalPlaneFlow r hr a x.val t) (-t)=x.val
    rw [←normalPlaneFlow_add,add_neg_cancel,normalPlaneFlow_zero]
  right_inv x := by
    apply Subtype.ext
    change normalPlaneFlow r hr a (normalPlaneFlow r hr a x.val (-t)) t=x.val
    rw [←normalPlaneFlow_add,neg_add_cancel,normalPlaneFlow_zero]
  contMDiff_toFun := (normalBallFlow_smooth r hr a).comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (normalBallFlow_smooth r hr a).comp (contMDiff_id.prodMk contMDiff_const)

/-- The actual whole old sphere coordinate is unchanged. -/
def normalProductDiffeomorph (t : ℝ) :
    NormalSphereProduct r ≃ₘ⟮NormalProductModel,NormalProductModel⟯ NormalSphereProduct r :=
  (normalBallDiffeomorph r hr a t).prodCongr (Diffeomorph.refl 𝓘(ℝ,E2) (CellBoundary 3) ∞)

@[simp] theorem normalProductDiffeomorph_apply (t : ℝ) (w : NormalSphereProduct r) :
    normalProductDiffeomorph r hr a t w=(normalBallFlow r hr a w.1 t,w.2) := rfl

@[simp] theorem normalProductDiffeomorph_symm_apply (t : ℝ) (w : NormalSphereProduct r) :
    (normalProductDiffeomorph r hr a t).symm w=(normalBallFlow r hr a w.1 (-t),w.2) := rfl

theorem normalProductDiffeomorph_zero (w : NormalSphereProduct r) :
    normalProductDiffeomorph r hr a 0 w=w := by
  apply Prod.ext
  · apply Subtype.ext
    exact normalPlaneFlow_zero r hr a w.1.val
  · rfl

theorem normalProductDiffeomorph_stationary (w : NormalSphereProduct r)
    (hw : 3*r/4≤‖w.1.val‖) (t : ℝ) : normalProductDiffeomorph r hr a t w=w := by
  apply Prod.ext
  · apply Subtype.ext
    exact normalPlaneFlow_stationary r hr a w.1.val hw t
  · rfl

/-- Joint C∞ on time and the ENTIRE original normal-product domain. -/
theorem normalProductDiffeomorph_joint_smooth :
    ContMDiff (NormalProductModel.prod 𝓘(ℝ,ℝ)) NormalProductModel ∞
      (fun p : NormalSphereProduct r×ℝ=>normalProductDiffeomorph r hr a p.2 p.1) := by
  exact ((normalBallFlow_smooth r hr a).comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)

/-- Exact zero-section track through the original product, not a renamed sphere. -/
theorem normalProductDiffeomorph_zero_section (ha : ‖a‖<r/4)
    (t : ℝ) (ht : t∈Icc 0 1) (u : CellBoundary 3) :
    (normalProductDiffeomorph r hr a t (⟨0,by simpa only [norm_zero] using hr⟩,u)).1.val=t•a :=
  normalPlaneFlow_zero_segment r hr a ha t ht

end Poincare4D.ActualTubeParallelAmbientIsotopy
