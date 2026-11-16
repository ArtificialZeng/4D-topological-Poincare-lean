import B2SBirthProductDeriv
noncomputable section
set_option autoImplicit false
open Function
open scoped ContDiff
namespace Poincare4D.B2S

def triangularD (α : ℝ) (L : BirthTrans →L[ℝ] ℝ) : BirthSpace →L[ℝ] BirthSpace :=
  (α • ContinuousLinearMap.fst ℝ ℝ BirthTrans + L.comp (ContinuousLinearMap.snd ℝ ℝ BirthTrans)).prod
    (ContinuousLinearMap.snd ℝ ℝ BirthTrans)

def triangularEquiv (α : ℝ) (L : BirthTrans →L[ℝ] ℝ) (hα : α ≠ 0) : BirthSpace ≃L[ℝ] BirthSpace := by
  apply ContinuousLinearEquiv.ofBijective (triangularD α L)
  · apply LinearMap.ker_eq_bot.mpr
    intro p q he
    have hy : p.2 = q.2 := by simpa [triangularD] using congrArg Prod.snd he
    have hx : α*p.1+L p.2 = α*q.1+L q.2 := by simpa [triangularD] using congrArg Prod.fst he
    rw [hy] at hx
    exact Prod.ext (mul_left_cancel₀ hα (by linarith)) hy
  · apply LinearMap.range_eq_top.mpr
    intro q
    refine ⟨((q.1-L q.2)/α,q.2),?_⟩
    ext <;> simp [triangularD]
    field_simp
    ring

def baselineChart (s0 : ℝ) (p : BirthSpace) : BirthSpace := (positiveBaseline s0 p,p.2)

theorem baselineChart_smooth (s0 : ℝ) : ContDiff ℝ ∞ (baselineChart s0) := by
  unfold baselineChart positiveBaseline transverseQ
  fun_prop

theorem hasFDerivAt_baselineChart {s0 : ℝ} (hs0 : 0 < s0) (p : BirthSpace) :
    HasFDerivAt (baselineChart s0)
      (triangularEquiv (3*p.1^2+s0) (transverseD p.2) (by nlinarith [sq_nonneg p.1]) :
        BirthSpace →L[ℝ] BirthSpace) p := by
  have ht : HasFDerivAt (fun z : BirthSpace => z.1) (ContinuousLinearMap.fst ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.fst ℝ ℝ BirthTrans).hasFDerivAt
  have hy : HasFDerivAt (fun z : BirthSpace => z.2) (ContinuousLinearMap.snd ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.snd ℝ ℝ BirthTrans).hasFDerivAt
  have hq := (hasFDerivAt_transverseQ p.2).comp p hy
  change HasFDerivAt _ (triangularD (3*p.1^2+s0) (transverseD p.2)) p
  convert (((ht.pow 3).add (ht.const_mul s0)).add hq).prodMk hy using 1
  all_goals first | rfl | (ext w <;> simp [triangularD])

/-- The baseline is a coordinate locally, with a genuinely smooth inverse. -/
theorem baselineChart_local {s0 : ℝ} (hs0 : 0 < s0) (p : BirthSpace) :
    ∃ e : OpenPartialHomeomorph BirthSpace BirthSpace,
      p ∈ e.source ∧ (∀ q, e q = baselineChart s0 q) ∧
      ContDiffAt ℝ ∞ e.symm (e p) := by
  let hf := (baselineChart_smooth s0).contDiffAt (x := p)
  let hd := hasFDerivAt_baselineChart hs0 p
  let hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hf.toOpenPartialHomeomorph (baselineChart s0) hd hn,
    hf.mem_toOpenPartialHomeomorph_source hd hn,fun _ => rfl,?_⟩
  exact hf.to_localInverse hd hn

/-- Why baseline flattening does not automatically implement the accepted
LocalBirth formula: it moves the required positive model point. -/
theorem baselineChart_moves_model_point {r s0 : ℝ} (hr : 0 < r) (hs : r^2+s0 < 1) :
    (baselineChart s0 (r,0)).1 < r := by
  have hm := mul_lt_mul_of_pos_right hs hr
  simp [baselineChart,positiveBaseline,transverseQ]
  nlinarith

/-- A literal consequence of the accepted freeze, used to audit chart transport. -/
theorem LocalBirth.positive_value {V : Set E5} (D : LocalBirth V) :
    D.h (axis D.r) = -2*D.r^3 := by
  obtain ⟨O,_,hsegment,hb⟩ := D.core
  have hmem : axis D.r ∈ O := hsegment ⟨D.r,⟨by linarith [D.positive],le_rfl⟩,rfl⟩
  have hbone : D.bump (axis D.r) = 1 := hb hmem
  calc D.h (axis D.r) = birth (3*D.r^2) (axis D.r) := by
         rw [D.formula,hbone]
         ring
       _ = -2*D.r^3 := (birth_values D.r).1

/-- A raw pullback by the stated baseline chart cannot have the accepted frozen
normalization. Additional transport/normalization is mathematically necessary. -/
theorem frozen_birth_chart_obstruction {V : Set E5} (D : LocalBirth V)
    {r s0 : ℝ} (hr : 0 < r) (hs0 : 0 < s0) (hs : r^2+s0 < 1)
    (hcrit : fderiv ℝ D.h (axis (r^3+s0*r)) = 0)
    (hvalue : D.h (axis (r^3+s0*r)) = -2*r^3) : False := by
  let z := r^3+s0*r
  have hz : 0 < z := by dsimp [z]; positivity
  have hzr : z < r := by
    have hm := mul_lt_mul_of_pos_right hs hr
    dsimp [z]
    nlinarith
  have he : D.r = z := by
    rcases (D.critical_exact (axis z)).mp hcrit with h | h
    · have h0 := congrFun h 0
      simpa [axis] using h0.symm
    · have h0 := congrFun h 0
      simp [axis] at h0
      linarith [D.positive]
  have hv := D.positive_value
  rw [he] at hv
  have hc : z^3 = r^3 := by change D.h (axis z) = -2*r^3 at hvalue; linarith
  have hp : 0 < (r-z)*(r^2+r*z+z^2) := mul_pos (by linarith) (by positivity)
  nlinarith
end Poincare4D.B2S
