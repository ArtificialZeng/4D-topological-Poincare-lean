import TwoLiftNormalTransverseTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Function
open ActualSmoothMorseNormalProducts

/-- A radial readout kills the actual sphere derivative and recovers the normal
derivative. Together with the ALREADY proved native immersion this yields a
full four-dimensional tangent equivalence, not merely a rank bound. -/
theorem paired_radial_equiv
    (A : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (R : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℝ × ℝ))
    (hA : Injective A) (hRA : ∀ v,R (A v)=0) (hRB : ∀ w,R (B w)=(2:ℝ) • w) :
    ∃ L : (E2 × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ v w,L (v,w)=A v+B w := by
  let F:=A.coprod B
  have hF : Injective F := by
    intro x y he
    have hr:=congrArg R he
    change R (A x.1+B x.2)=R (A y.1+B y.2) at hr
    simp only [map_add,hRA,hRB,zero_add] at hr
    have hw : x.2=y.2 := by
      have hh:=congrArg (fun z : ℝ × ℝ=>(1/2:ℝ) • z) hr
      norm_num [smul_smul] at hh
      exact hh
    have hv : x.1=y.1 := by
      apply hA
      apply add_right_cancel (b:=B y.2)
      change A x.1+B x.2=A y.1+B y.2 at he
      simpa only [hw] using he
    exact Prod.ext hv hw
  have hd : Module.finrank ℝ (E2 × (ℝ × ℝ))=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [E2,Module.finrank_prod]
  let L:=(F.toLinearMap.linearEquivOfInjective hF hd).toContinuousLinearEquiv
  exact ⟨L,fun _ _=>rfl⟩
end Poincare4D.ActualPhaseLiftCompression
