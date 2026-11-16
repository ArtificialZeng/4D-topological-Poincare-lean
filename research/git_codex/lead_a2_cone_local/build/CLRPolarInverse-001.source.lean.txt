import CLRActiveCase

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open FiniteKinkPorts (Label center)
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open BoundaryPeriodicLocal (epsilon phaseConstant)

theorem patchCoord_localR {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    patchCoord sign (k, j) (jDisk (sign k) (center ((k, j) : Label n)) (jLocalR (sign k) j lam q)) =
      collarRealR (sign k) lam (toCollar q) := by
  have he := epsilon_sq (sign k)
  unfold collarRealR collarCoordR toCollar
  unfold patchCoord portMap jDisk jLocalR collarAngle
  cases j
  · simp only [Bool.false_eq_true, ite_false, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    refine Prod.ext rfl ?_
    change _ • expI _ = _ • expI _
    congr 2
    linear_combination (-(smoothWeight (regDepth lam (-q.1.im) q.2) _ * q.2.im)) * he
  · simp only [ite_true, add_sub_cancel_left]
    change KinkyPlumbing.signedSwap (sign k) _ = _
    rw [KinkyPlumbing.signedSwap_apply]
    cases hs : sign k
    · simp only [KinkyPlumbing.planeTwist, Bool.false_eq_true, ite_false, ContinuousLinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]; ring
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]
    · simp only [KinkyPlumbing.planeTwist, ite_true, Complex.conjCLE_apply]
      refine Prod.ext ?_ ?_
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring

def diskInvPi (negative : Bool) (c : ℂ) (x : Ambient) : ℂ × ℂ :=
  (⟨‖x.1-c‖,‖x.2‖⟩,⟨argAt Real.pi (x.1-c),
    argAt Real.pi x.2+epsilon negative*argAt Real.pi (x.1-c)-phaseConstant negative⟩)

theorem diskInvPi_left (negative : Bool) (c : ℂ) (y : ℂ × ℂ)
    (hb : 0 < y.1.re) (hn : 0 < y.1.im)
    (ha : |y.2.re-Real.pi| < Real.pi) (ht : |jTheta negative y-Real.pi| < Real.pi) :
    diskInvPi negative c (jDisk negative c y) = y := by
  unfold jDisk diskInvPi
  simp only [add_sub_cancel_left]
  have hα : argAt Real.pi (y.1.re • expI y.2.re) = y.2.re := argAt_polar hb ha
  have hθ : argAt Real.pi (y.1.im • expI (y.2.im-epsilon negative*y.2.re+phaseConstant negative)) =
      y.2.im-epsilon negative*y.2.re+phaseConstant negative := argAt_polar hn ht
  rw [hα,hθ,norm_smul,norm_smul,norm_expI,norm_expI,mul_one,mul_one,
    Real.norm_of_nonneg hb.le,Real.norm_of_nonneg hn.le]
  refine Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl ?_)
  simp only
  ring

theorem localR_positive_windows {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hs : sign k = true) :
    0 < (jLocalR true j C.lam q).1.re ∧ 0 < (jLocalR true j C.lam q).1.im ∧
      |(jLocalR true j C.lam q).2.re-Real.pi| < Real.pi ∧
      |jTheta true (jLocalR true j C.lam q)-Real.pi| < Real.pi := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hDn : -q.1.im < normalRadius := by
    have hh := (neg_le_abs q.1.im).trans_lt hq.1.1
    norm_num [normalRadius]
    linarith [C.small,ExplicitFiniteGeneratorTubes.radius_pos sign k]
  let σ := (PCA2.regBase true C.lam q).1
  obtain ⟨h1,h2,_,_,_⟩ := collarRadius_bounds hD σ
  have hr1 : 0 < collarRadius1 (-q.1.im) σ := lt_of_lt_of_le (by linarith) h1
  have hr2 : 0 < collarRadius2 (-q.1.im) σ := lt_of_lt_of_le (by linarith) h2
  obtain ⟨ha,ht⟩ := PCA2.actual_local_phase_windows C q hq
  rw [hs] at ha ht
  cases j <;> simp [jLocalR,jTheta,PCA2.regBase,PCA2.localArgCenter,collarCoordR,toCollar,
    collarAngle,epsilon,phaseConstant,σ] at ha ht ⊢
  · refine ⟨hr1,hr2,ha,?_⟩
    convert ht using 1 <;> congr 1 <;> ring
  · refine ⟨hr2,hr1,?_,?_⟩ <;> rw [abs_lt] <;> obtain ⟨hal,hah⟩ := abs_lt.mp ha <;>
      obtain ⟨htl,hth⟩ := abs_lt.mp ht <;> constructor <;> linarith

theorem negative_polar_recovery {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (j : Bool) (q : ℂ × ℂ) (y : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hs : sign k = true) (hy : jPolarOK true y)
    (he : patchCoord sign (k,j) (jDisk true (center (k,j)) y) = collarRealR true C.lam (toCollar q)) :
    y = jLocalR true j C.lam q := by
  have hloc := patchCoord_localR sign k j C.lam q
  rw [hs] at hloc
  have hpc := he.trans hloc.symm
  have hde := congrArg (patchCoordInv sign (k,j)) hpc
  rw [patchCoordInv_patchCoord,patchCoordInv_patchCoord] at hde
  obtain ⟨hb,_,hn,ha,ht⟩ := hy
  have hb0 : 0 < y.1.re := lt_trans (by norm_num [normalRadius]) hb
  have ha' : |y.2.re-Real.pi| < Real.pi := by rw [abs_lt] at ha ⊢; constructor <;> linarith [Real.pi_pos]
  have ht' : |jTheta true y-Real.pi| < Real.pi := by rw [abs_lt] at ht ⊢; constructor <;> linarith [Real.pi_pos]
  obtain ⟨hlb,hln,hla,hlt⟩ := localR_positive_windows C j q hq hs
  rw [←diskInvPi_left true (center (k,j)) y hb0 hn ha' ht',hde]
  exact diskInvPi_left true (center (k,j)) _ hlb hln hla hlt

end Poincare4D.ParentCollarLead.CLR
