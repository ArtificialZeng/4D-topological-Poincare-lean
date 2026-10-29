import IncomingChildDeterminantTarget
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius)

lemma hasDerivAt_incoming_eArg (x : ℝ) :
    HasDerivAt eArg ((2*Real.pi:ℝ) • (Complex.I * eArg x)) x := by
  have h := (hasDerivAt_expI (2*Real.pi*x)).scomp x ((hasDerivAt_id x).const_mul (2*Real.pi))
  change HasDerivAt (fun y : ℝ => expI (2*Real.pi*y))
    ((2*Real.pi:ℝ) • (Complex.I * expI (2*Real.pi*x))) x
  simpa only [Function.comp_def,mul_one] using h

/-- The actual 4D child determinant, including the integer phase twist. -/
theorem child_coordinate_det_eq (nC : ℕ) (m : ℤ) (δ : ℝ) (q : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ (childCoord nC m δ) q).toLinearMap =
      2*Real.pi*(outerRadius nC-q.1.im)*(normalRadius/δ)^2 := by
  let L := fderiv ℝ (childCoord nC m δ) q
  have hF : HasFDerivAt (childCoord nC m δ) L q :=
    ((contDiff_childCoord nC m δ).differentiable (by simp) q).hasFDerivAt
  have hdir : ∀ e : ℂ × ℂ,HasDerivAt (fun s : ℝ => childCoord nC m δ (q+s•e)) (L e) 0 := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => q+s•e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add q
    exact hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  let E := eArg q.1.re
  let r := outerRadius nC-q.1.im
  let c := normalRadius/δ
  let A : ℂ := E^m*(c:ℂ)
  have e1 : (L ((1:ℂ),0)).1 = r • ((2*Real.pi:ℝ) • (Complex.I*E)) := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt 0 (hdir (1,0))
    have he := (hasDerivAt_incoming_eArg (q.1.re+0)).scomp 0 ((hasDerivAt_id (0:ℝ)).const_add q.1.re)
    have hf := he.const_smul r
    have heq : (Prod.fst ∘ fun s : ℝ => childCoord nC m δ (q+s•((1:ℂ),0))) =
        fun s => r • eArg (q.1.re+s) := by funext s; simp [childCoord,r]
    rw [heq] at h
    change HasDerivAt (fun s : ℝ => r • eArg (q.1.re+s)) _ _ at hf
    exact h.unique (by simpa [E] using hf)
  have e2 : L (Complex.I,(0:ℂ)) = (-E,0) := by
    have hleft := (((hasDerivAt_id (0:ℝ)).const_add q.1.im).const_sub (outerRadius nC)).smul_const E
    have hright := hasDerivAt_const (0:ℝ) (eArg q.1.re^m*((normalRadius/δ)•q.2))
    have heq : (fun s : ℝ => childCoord nC m δ (q+s•(Complex.I,(0:ℂ)))) =
        fun s : ℝ => ((outerRadius nC-(q.1.im+s))•E,eArg q.1.re^m*((normalRadius/δ)•q.2)) := by
      funext s
      simp [childCoord,E]
    have h := hdir (Complex.I,0)
    rw [heq] at h
    exact h.unique (by simpa using hleft.prodMk hright)
  have e3 : L ((0:ℂ),1) = (0,A) := by
    have hleft := hasDerivAt_const (0:ℝ) ((outerRadius nC-q.1.im)•E)
    have hright : HasDerivAt (fun s : ℝ => A*(q.2+(s:ℂ))) A 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).ofReal_comp).const_add q.2).const_mul A
    have heq : (fun s : ℝ => childCoord nC m δ (q+s•((0:ℂ),1))) =
        fun s : ℝ => ((outerRadius nC-q.1.im)•E,A*(q.2+(s:ℂ))) := by
      funext s
      simp [childCoord,E,A,c,Complex.real_smul]
      ring
    have h := hdir (0,1)
    rw [heq] at h
    exact h.unique (hleft.prodMk hright)
  have e4 : L ((0:ℂ),Complex.I) = (0,A*Complex.I) := by
    have hleft := hasDerivAt_const (0:ℝ) ((outerRadius nC-q.1.im)•E)
    have hright : HasDerivAt (fun s : ℝ => A*(q.2+(s:ℂ)*Complex.I)) (A*Complex.I) 0 := by
      simpa using ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const Complex.I).const_add q.2).const_mul A
    have heq : (fun s : ℝ => childCoord nC m δ (q+s•((0:ℂ),Complex.I))) =
        fun s : ℝ => ((outerRadius nC-q.1.im)•E,A*(q.2+(s:ℂ)*Complex.I)) := by
      funext s
      simp [childCoord,E,A,c,Complex.real_smul]
      ring
    have h := hdir (0,Complex.I)
    rw [heq] at h
    exact h.unique (hleft.prodMk hright)
  let B : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  have hb0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0:Fin 4) = Sum.inl (0:Fin 2) := rfl
  have hb1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1:Fin 4) = Sum.inl (1:Fin 2) := rfl
  have hb2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2:Fin 4) = Sum.inr (0:Fin 2) := rfl
  have hb3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3:Fin 4) = Sum.inr (1:Fin 2) := rfl
  have hM : LinearMap.toMatrix B B L.toLinearMap =
      !![-2*Real.pi*r*E.im,-E.re,0,0;
         2*Real.pi*r*E.re,-E.im,0,0;
         (L (1,0)).2.re,0,A.re,-A.im;
         (L (1,0)).2.im,0,A.im,A.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,LinearMap.toMatrix_apply,Module.Basis.reindex_apply,hb0,hb1,hb2,hb3,
        Module.Basis.prod_apply,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,
        Complex.coe_basisOneI_repr,Complex.coe_basisOneI,e1,e2,e3,e4,Complex.real_smul]
    all_goals ring
  have hE : E.re^2+E.im^2 = 1 := by
    calc
      E.re^2+E.im^2 = Complex.normSq E := by simp [Complex.normSq_apply,pow_two]
      _ = ‖E‖^2 := Complex.normSq_eq_norm_sq _
      _ = 1 := by simp [E,norm_eArg]
  have hnA : ‖A‖ = |c| := by simp [A,E,norm_zpow,norm_eArg]
  have hA : A.re^2+A.im^2 = c^2 := by
    calc
      A.re^2+A.im^2 = Complex.normSq A := by simp [Complex.normSq_apply,pow_two]
      _ = ‖A‖^2 := Complex.normSq_eq_norm_sq _
      _ = c^2 := by rw [hnA,sq_abs]
  have hDet : LinearMap.det L.toLinearMap = 2*Real.pi*r*(E.re^2+E.im^2)*(A.re^2+A.im^2) := by
    rw [← LinearMap.det_toMatrix B,hM,Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ,Matrix.submatrix_apply,Matrix.det_fin_three,
      show (1:Fin 4).succAbove (2:Fin 3) = 3 from rfl]
    ring
  rw [hDet,hE,hA,mul_one]

/-- Primitive radial guards, also usable on junction windows outside this seam arc. -/
theorem child_coordinate_det_positive (nC : ℕ) (m : ℤ) (δ : ℝ) (q : ℂ × ℂ)
    (hδ : 0 < δ) (hr : 0 < outerRadius nC-q.1.im) :
    0 < LinearMap.det (fderiv ℝ (childCoord nC m δ) q).toLinearMap := by
  rw [child_coordinate_det_eq]
  have hc : 0 < normalRadius/δ := div_pos (by norm_num [normalRadius]) hδ
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr) (sq_pos_of_pos hc)

/-- Exact frozen actual-source child sign. -/
theorem childCoordinateSeamOrientationTarget_holds : childCoordinateSeamOrientationTarget := by
  intro nC m δ ε hδ hε q hq
  have hr : 0 < outerRadius nC-q.1.im := sub_pos.mpr ((abs_lt.mp hq.2.2.1).2.trans_le hε)
  exact child_coordinate_det_positive nC m δ q hδ hr

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.child_coordinate_det_eq
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget_holds
