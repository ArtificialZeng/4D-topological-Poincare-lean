import TwoLiftOpposingTransverseTarget
import TwoLiftRadialLinear

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Function
open ActualSmoothMorseNormalProducts

/-- Replace the original torus tangent plane by the actual sphere tangent
plane in the SAME kernel of a surjective radius readout. Original transverse
geometry supplies normal rank of B; it is not a new success premise. -/
theorem transverse_kernel_replacement
    (A B : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (C N : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (R : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℝ × ℝ))
    (hA : Injective A) (hRA : ∀ v,R (A v)=0) (hRC : ∀ v,R (C v)=0)
    (hRN : ∀ v,R (N v)=(2:ℝ) • v)
    (L : ((ℝ × ℝ) × E2) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : ∀ v w,L (v,w)=C v+B w) :
    ∃ K : (E2 × E2) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ v w,K (v,w)=A v+B w := by
  have hs : Surjective (R.comp B) := by
    intro z
    let x:=L.symm (N ((1/2:ℝ) • z))
    refine ⟨x.2,?_⟩
    have he : C x.1+B x.2=N ((1/2:ℝ) • z) :=
      (hL x.1 x.2).symm.trans (L.apply_symm_apply _)
    have hr:=congrArg R he
    simpa only [ContinuousLinearMap.comp_apply,map_add,hRC,zero_add,hRN,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hr
  have hd : Module.finrank ℝ E2=Module.finrank ℝ (ℝ × ℝ) := by simp [E2,Module.finrank_prod]
  have hi : Injective (R.comp B) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  let F:=A.coprod B
  have hF : Injective F := by
    intro x y he
    have hr:=congrArg R he
    change R (A x.1+B x.2)=R (A y.1+B y.2) at hr
    simp only [map_add,hRA,zero_add] at hr
    have hw : x.2=y.2:=hi hr
    have hv : x.1=y.1 := by
      apply hA
      apply add_right_cancel (b:=B y.2)
      change A x.1+B x.2=A y.1+B y.2 at he
      simpa only [hw] using he
    exact Prod.ext hv hw
  have hdim : Module.finrank ℝ (E2 × E2)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [E2,Module.finrank_prod]
  let K:=(F.toLinearMap.linearEquivOfInjective hF hdim).toContinuousLinearEquiv
  exact ⟨K,fun _ _=>rfl⟩
end Poincare4D.ActualPhaseLiftCompression
