import OriginalIncomingOrientationTarget
import SeamCoords
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)
open BoundaryPeriodicOutside (gamma)

/-- The full real four-dimensional seam parent determinant, retaining its sign. -/
theorem parent_coordinate_det_positive {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {q : ℂ × ℂ}
    (hre : q.1.re ∈ Icc (1/2:ℝ) 1) (hu : |q.2.re| < 1/16) (hρ : 0 < normalRadius + q.1.im) :
    0 < LinearMap.det (fderiv ℝ (parentCoord sign k) q).toLinearMap := by
  set L := fderiv ℝ (parentCoord sign k) q with hLdef
  have hF : HasFDerivAt (parentCoord sign k) L q :=
    ((contDiff_parentCoord sign k).differentiable (by simp) q).hasFDerivAt
  have hdir : ∀ e : ℂ × ℂ, HasDerivAt (fun s : ℝ => parentCoord sign k (q + s • e)) (L e) 0 := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => q + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    exact hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  set t := 2 - 2 * q.1.re with ht
  set u := q.2.re
  set φ0 := BoundaryPeriodicFamily.normalAngle (sign k) t u q.2.im
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hre.2], by linarith [hre.1]⟩
  -- (1, 0): first component
  have e1 : (L ((1 : ℂ), (0 : ℂ))).1 = (-2 : ℝ) • gT t u := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) (hdir ((1 : ℂ), (0 : ℂ)))
    have hin : HasDerivAt (fun s : ℝ => 2 - 2 * (q.1.re + s)) (-2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add q.1.re).const_mul 2 |>.const_sub 2
      convert this using 1 <;> [rfl; ring]
    have hg := (hasDerivAt_gamma_t (2 - 2 * (q.1.re + 0)) u).scomp (0 : ℝ) hin
    have h2 := hg.const_add (FiniteKinkGeneratorTubes.blockCenter k)
    have hfun : (Prod.fst ∘ fun s : ℝ => parentCoord sign k (q + s • ((1 : ℂ), (0 : ℂ)))) =
        fun s => FiniteKinkGeneratorTubes.blockCenter k + ((fun s => gamma s u) ∘ fun s => 2 - 2 * (q.1.re + s)) s := by
      funext s
      simp only [Function.comp, parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero]
      rfl
    rw [hfun] at h
    refine h.unique ?_
    convert h2 using 1
    simp [ht]
  -- (0, 1): first component
  have e3 : (L ((0 : ℂ), (1 : ℂ))).1 = gU t u := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) (hdir ((0 : ℂ), (1 : ℂ)))
    have hin : HasDerivAt (fun s : ℝ => u + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add u
    have hg := (hasDerivAt_gamma_u t (u + 0)).scomp (0 : ℝ) hin
    have h2 := hg.const_add (FiniteKinkGeneratorTubes.blockCenter k)
    have hfun : (Prod.fst ∘ fun s : ℝ => parentCoord sign k (q + s • ((0 : ℂ), (1 : ℂ)))) =
        fun s => FiniteKinkGeneratorTubes.blockCenter k + ((fun v => gamma t v) ∘ fun s => u + s) s := by
      funext s
      simp only [Function.comp, parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero]
      rfl
    rw [hfun] at h
    refine h.unique ?_
    convert h2 using 1
    simp
  -- (I, 0): full vector
  have e2 : L (Complex.I, (0 : ℂ)) = (0, expI φ0) := by
    refine (hdir (Complex.I, (0 : ℂ))).unique ?_
    have h2 : HasDerivAt (fun s : ℝ => (normalRadius + (q.1.im + s)) • expI φ0) ((1 : ℝ) • expI φ0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add q.1.im).const_add normalRadius).smul_const (expI φ0)
    have h1 : HasDerivAt (fun _ : ℝ => FiniteKinkGeneratorTubes.blockCenter k + gamma t u) (0 : ℂ) 0 :=
      hasDerivAt_const _ _
    have hfun : (fun s : ℝ => parentCoord sign k (q + s • (Complex.I, (0 : ℂ)))) =
        fun s => (FiniteKinkGeneratorTubes.blockCenter k + gamma t u, (normalRadius + (q.1.im + s)) • expI φ0) := by
      funext s
      simp only [parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero]
      rfl
    rw [hfun]
    convert h1.prodMk h2 using 1
    simp
  -- (0, I): full vector
  have e4 : L ((0 : ℂ), Complex.I) = (0, (normalRadius + q.1.im) • (Complex.I * expI φ0)) := by
    refine (hdir ((0 : ℂ), Complex.I)).unique ?_
    have hang : HasDerivAt (fun s : ℝ => expI (φ0 + s)) (Complex.I * expI (φ0 + 0)) 0 :=
      (hasDerivAt_expI (φ0 + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add φ0) |>.congr_deriv (by simp)
    have h2 := hang.const_smul (normalRadius + q.1.im)
    have h1 : HasDerivAt (fun _ : ℝ => FiniteKinkGeneratorTubes.blockCenter k + gamma t u) (0 : ℂ) 0 :=
      hasDerivAt_const _ _
    have hfun : (fun s : ℝ => parentCoord sign k (q + s • ((0 : ℂ), Complex.I))) =
        fun s => (FiniteKinkGeneratorTubes.blockCenter k + gamma t u, (normalRadius + q.1.im) • expI (φ0 + s)) := by
      funext s
      simp only [parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero]
      rw [normalAngle_add_v]
      rfl
    rw [hfun]
    convert h1.prodMk h2 using 1
    simp
  let E := expI φ0
  let r := normalRadius + q.1.im
  let B : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  have hb0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0:Fin 4) = Sum.inl (0:Fin 2) := rfl
  have hb1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1:Fin 4) = Sum.inl (1:Fin 2) := rfl
  have hb2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2:Fin 4) = Sum.inr (0:Fin 2) := rfl
  have hb3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3:Fin 4) = Sum.inr (1:Fin 2) := rfl
  have hM : LinearMap.toMatrix B B L.toLinearMap =
      !![-2*dXt t u,0,dXu t u,0;
         -2*dYt t u,0,dYu t u,0;
         (L (1,0)).2.re,E.re,(L (0,1)).2.re,-r*E.im;
         (L (1,0)).2.im,E.im,(L (0,1)).2.im,r*E.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,LinearMap.toMatrix_apply,Module.Basis.reindex_apply,hb0,hb1,hb2,hb3,
        Module.Basis.prod_apply,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,
        Complex.coe_basisOneI_repr,Complex.coe_basisOneI,e1,e2,e3,e4,E,r,
        gT,gU,Complex.real_smul]
    all_goals ring
  have hE : E.re^2 + E.im^2 = 1 := by
    calc
      E.re^2 + E.im^2 = Complex.normSq (expI φ0) := by simp [E,Complex.normSq_apply,pow_two]
      _ = ‖expI φ0‖^2 := Complex.normSq_eq_norm_sq _
      _ = 1 := by rw [norm_expI]; norm_num
  have hDet : LinearMap.det L.toLinearMap = 2*r*(dXt t u*dYu t u-dYt t u*dXu t u) := by
    have hm : LinearMap.det L.toLinearMap =
        2*r*(dXt t u*dYu t u-dYt t u*dXu t u)*(E.re^2+E.im^2) := by
      rw [← LinearMap.det_toMatrix B,hM,Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ,Matrix.submatrix_apply,Matrix.det_fin_three,show (2:Fin 4).succAbove (2:Fin 3) = 3 from rfl]
      ring
    rw [hm,hE,mul_one]
  rw [hDet]
  exact mul_pos (mul_pos (by norm_num) hρ) (det_pos htI hu)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.parent_coordinate_det_positive
