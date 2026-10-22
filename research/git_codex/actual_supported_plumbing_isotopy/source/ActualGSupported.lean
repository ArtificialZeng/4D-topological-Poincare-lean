import FiniteRooms
import ActualGSupportedTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem actualGSupportedTarget_holds : actualGSupportedTarget := by
  intro X _ _ _ _ d S P G
  classical
  letI : Fintype P.representatives := P.representatives_finite.fintype
  let R : Set Ambient := Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho
  have hR : IsOpen R := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0 : (0:Ambient) ∈ R := by
    exact ⟨Metric.mem_ball_self G.delta_pos,Metric.mem_ball_self G.rho_pos⟩
  let C : P.representatives × Bool → TriangularChange :=
    fun j => if j.2 then (G.jets.right j.1).change else (G.jets.left j.1).change
  obtain ⟨ε,hε,hN⟩ := finite_source_rooms C R hR h0
  refine ⟨ε,hε,?_⟩
  intro i
  let NL : SourceNormalization (G.jets.left i).change R ε :=
    Classical.choice (hN (i,false))
  let NR : SourceNormalization (G.jets.right i).change R ε :=
    Classical.choice (hN (i,true))
  have hleft : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NL.V,
      G.H (i.val.val.1 + (NL.Psi t p).1,(NL.Psi t p).2) =
        H0 (P.normal_form i) (triangularPath (G.jets.left i).change t p) := by
    intro t ht p hp
    have hroom := (NL.preserves t).1 (NL.V_sub hp)
    rw [G.left_matches i _ hroom.1 _ hroom.2,NL.matching t ht p hp,
      ContinuousLinearEquiv.apply_symm_apply]
  have hright : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NR.V,
      G.H (i.val.val.2 + (NR.Psi t p).1,(NR.Psi t p).2) =
        H1 (P.normal_form i) (triangularPath (G.jets.right i).change t p) := by
    intro t ht p hp
    have hroom := (NR.preserves t).1 (NR.V_sub hp)
    rw [G.right_matches i _ hroom.1 _ hroom.2,NR.matching t ht p hp,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨NL,NR,hleft,hright,?_,?_⟩
  · intro p hp
    rw [hleft 1 ⟨by norm_num,le_rfl⟩ p (NL.core_sub hp)]
    exact congrArg (H0 (P.normal_form i))
      (triangularPath_after_formula (G.jets.left i).change 1 le_rfl p.1 p.2)
  · intro p hp
    rw [hright 1 ⟨by norm_num,le_rfl⟩ p (NR.core_sub hp)]
    exact congrArg (H1 (P.normal_form i))
      (triangularPath_after_formula (G.jets.right i).change 1 le_rfl p.1 p.2)

end Poincare4D.ActualSupportedPlumbingIsotopy
