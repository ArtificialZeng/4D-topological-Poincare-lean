import CrossParentPositiveTarget
import HalfCollar
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Poincare4D.ActualCrossParentPositiveDeterminant
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (leftParameter rightParameter epsilon phaseConstant)
open GlobalSelfPlumbing (normalRadius)

abbrev V := ℂ × ℂ
abbrev D := V →L[ℝ] ℝ

def c0 : D := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
def c1 : D := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
def c2 : D := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
def c3 : D := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

@[simp] theorem c0_apply (p : V) : c0 p = p.1.re := rfl
@[simp] theorem c1_apply (p : V) : c1 p = p.1.im := rfl
@[simp] theorem c2_apply (p : V) : c2 p = p.2.re := rfl
@[simp] theorem c3_apply (p : V) : c3 p = p.2.im := rfl

def mkD (a b : D) : V →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (a.prod b)

@[simp] theorem mkD_re (a b : D) (p : V) : (mkD a b p).re = a p := by
  simp [mkD, Complex.equivRealProdCLM_symm_apply]
@[simp] theorem mkD_im (a b : D) (p : V) : (mkD a b p).im = b p := by
  simp [mkD, Complex.equivRealProdCLM_symm_apply]

theorem hmk {f g : V → ℝ} {a b : D} {p : V}
    (hf : HasFDerivAt f a p) (hg : HasFDerivAt g b p) :
    HasFDerivAt (fun q => (⟨f q, g q⟩ : ℂ)) (mkD a b) p := by
  convert Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hf.prodMk hg) using 1
  · funext q
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  · rfl

theorem hdiv {f : V → ℝ} {a : D} {p : V} (hf : HasFDerivAt f a p) (r : ℝ) :
    HasFDerivAt (fun q => f q/r) (r⁻¹ • a) p := by
  simpa only [div_eq_mul_inv] using hf.mul_const r⁻¹

def basis4 : Module.Basis (Fin 4) ℝ V :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

theorem real_matrix (L : V →L[ℝ] V) :
    LinearMap.toMatrix basis4 basis4 L.toLinearMap =
      !![(L (1,0)).1.re, (L (Complex.I,0)).1.re, (L (0,1)).1.re, (L (0,Complex.I)).1.re;
         (L (1,0)).1.im, (L (Complex.I,0)).1.im, (L (0,1)).1.im, (L (0,Complex.I)).1.im;
         (L (1,0)).2.re, (L (Complex.I,0)).2.re, (L (0,1)).2.re, (L (0,Complex.I)).2.re;
         (L (1,0)).2.im, (L (Complex.I,0)).2.im, (L (0,1)).2.im, (L (0,Complex.I)).2.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis4, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
      show (finSumFinEquiv (m := 2) (n := 2)).symm (0:Fin 4) = Sum.inl (0:Fin 2) from rfl,
      show (finSumFinEquiv (m := 2) (n := 2)).symm (1:Fin 4) = Sum.inl (1:Fin 2) from rfl,
      show (finSumFinEquiv (m := 2) (n := 2)).symm (2:Fin 4) = Sum.inr (0:Fin 2) from rfl,
      show (finSumFinEquiv (m := 2) (n := 2)).symm (3:Fin 4) = Sum.inr (1:Fin 2) from rfl,
      Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem pair_linear (L : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    L (a,b) = a * L (1,0) + b * L (0,1) := by
  have h : (a,b) = a • ((1:ℝ),0) + b • ((0:ℝ),1) := by ext <;> simp
  calc
    L (a,b) = L (a • ((1:ℝ),0) + b • ((0:ℝ),1)) := congrArg L h
    _ = a * L (1,0) + b * L (0,1) := by rw [map_add, map_smul, map_smul]; rfl

/-- Affine source coordinates retain the actual longitudinal scale and depth sign. -/
def sourceStage (negative : Bool) (q : V) : V :=
  (⟨leftParameter negative + 2*q.1.re*(rightParameter negative-leftParameter negative), q.2.re⟩,
   ⟨q.2.im, -q.1.im⟩)

theorem source_stage_derivative (negative : Bool) (p : V) :
    HasFDerivAt (sourceStage negative)
      ((mkD ((2*(rightParameter negative-leftParameter negative)) • c0) c2).prod (mkD c3 (-c1))) p := by
  have h0 := c0.hasFDerivAt (x := p)
  have h1 := c1.hasFDerivAt (x := p)
  have h2 := c2.hasFDerivAt (x := p)
  have h3 := c3.hasFDerivAt (x := p)
  have hs := (h0.const_mul (2*(rightParameter negative-leftParameter negative))).const_add (leftParameter negative)
  convert (hmk hs h2).prodMk (hmk h3 h1.neg) using 1
  · funext q
    apply Prod.ext
    · apply Complex.ext
      · change leftParameter negative + 2*q.1.re*(rightParameter negative-leftParameter negative) =
          leftParameter negative + (2*(rightParameter negative-leftParameter negative))*q.1.re
        ring
      · rfl
    · rfl

theorem source_stage_det (negative : Bool) (p : V) :
    LinearMap.det (fderiv ℝ (sourceStage negative) p).toLinearMap =
      -2*(rightParameter negative-leftParameter negative) := by
  rw [(source_stage_derivative negative p).fderiv, ← LinearMap.det_toMatrix basis4, real_matrix]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply]

end Poincare4D.ActualCrossParentPositiveDeterminant
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.source_stage_det
