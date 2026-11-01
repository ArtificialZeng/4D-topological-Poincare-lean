import NormalDiskRoundContinuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Topology
open ActualContinuousNormalDiskRounding

/-- Standard complex operator topology; no dependent native fibre inference. -/
lemma common_operator_of_joint {B : Type} [TopologicalSpace B]
    (T : B → ℂ ≃L[ℝ] ℂ)
    (h : Continuous (fun p : B × ℂ=>T p.1 p.2)) :
    Continuous (fun b : B=>(T b : ℂ→L[ℝ]ℂ)) := by
  exact (continuous_clm_apply (𝕜:=ℝ) (E:=ℂ) (F:=ℂ)
    (f:=fun b : B=>(T b : ℂ→L[ℝ]ℂ))).mpr
      (fun w=>h.comp (continuous_id.prodMk continuous_const))

lemma common_inverse_of_operator {B : Type} [TopologicalSpace B]
    (T : B → ℂ ≃L[ℝ] ℂ)
    (h : Continuous (fun b : B=>(T b : ℂ→L[ℝ]ℂ))) :
    Continuous (fun p : B × ℂ=>(T p.1).symm p.2) := by
  have hInv : ∀ b : B,(T b : ℂ→L[ℝ]ℂ).IsInvertible := fun b=>⟨T b,rfl⟩
  have hi : Continuous (fun b : B=>(T b : ℂ→L[ℝ]ℂ).inverse) :=
    continuous_inverse_family (A:=fun b : B=>(T b : ℂ→L[ℝ]ℂ)) h hInv
  have hj : Continuous (fun p : B × ℂ=>(T p.1 : ℂ→L[ℝ]ℂ).inverse p.2) :=
    (hi.comp continuous_fst).clm_apply continuous_snd
  apply hj.congr
  intro p
  exact congrArg (fun A : ℂ→L[ℝ]ℂ=>A p.2) (ContinuousLinearMap.inverse_equiv (T p.1))

lemma common_det_of_operator {B : Type} [TopologicalSpace B]
    (T : B → ℂ ≃L[ℝ] ℂ)
    (h : Continuous (fun b : B=>(T b : ℂ→L[ℝ]ℂ))) :
    Continuous (fun b : B=>LinearMap.det (T b : ℂ→ₗ[ℝ]ℂ)) :=
  ContinuousLinearMap.continuous_det.comp h

lemma common_det_nonzero (T : ℂ ≃L[ℝ]ℂ) : LinearMap.det (T : ℂ→ₗ[ℝ]ℂ)≠0 := by
  have h : (↑(LinearEquiv.det T.toLinearEquiv) : ℝ)≠0 := Units.ne_zero _
  simpa only [LinearEquiv.coe_det] using h
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.common_operator_of_joint
#print axioms Poincare4D.ActualUnitCapCommonOrientation.common_inverse_of_operator
#print axioms Poincare4D.ActualUnitCapCommonOrientation.common_det_nonzero
