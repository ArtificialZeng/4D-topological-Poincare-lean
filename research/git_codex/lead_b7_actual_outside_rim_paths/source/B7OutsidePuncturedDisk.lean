import B7PositiveBoundaryAdjunction
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
open Set Metric Topology
open scoped unitInterval
namespace Poincare4D.B7PositiveRoot
open GlobalSelfPlumbing (Plane portRadius)
open FiniteKinkPorts (Label center centerReal outerRadius outerRadius_pos)

/-- The literal outer disk with precisely the original port centers deleted. -/
def puncturedOutsideDisk (n : ℕ) : Set Plane :=
  closedBall 0 (outerRadius n) \ range (center (n := n))

private theorem center_im {n : ℕ} (a : Label n) : (center a).im = 0 := by
  simp [FiniteKinkPorts.center]

private theorem center_ne_zero {n : ℕ} (a : Label n) : center a ≠ 0 := by
  intro h
  have hr : centerReal a = 0 := by
    simpa [FiniteKinkPorts.center] using congrArg Complex.re h
  rcases a with ⟨a,b⟩
  have ha : 0 ≤ (a.val : ℝ) := Nat.cast_nonneg _
  by_cases h0 : a.val = 0
  · cases b <;> norm_num [centerReal, h0] at hr
  · have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
    cases b <;> norm_num [centerReal] at hr <;> linarith

private theorem zero_mem_puncturedOutsideDisk (n : ℕ) : (0 : Plane) ∈ puncturedOutsideDisk n := by
  refine ⟨mem_closedBall_self (outerRadius_pos n).le, ?_⟩
  rintro ⟨a,ha⟩
  exact center_ne_zero a ha

private theorem I_mem_puncturedOutsideDisk (n : ℕ) : Complex.I ∈ puncturedOutsideDisk n := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [Complex.norm_I]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    unfold outerRadius
    linarith
  · rintro ⟨a,ha⟩
    have hm := congrArg Complex.im ha
    rw [center_im, Complex.I_im] at hm
    norm_num at hm

private theorem joined_punctured_segment {n : ℕ} {x y : Plane}
    (hx : x ∈ puncturedOutsideDisk n) (hy : y ∈ puncturedOutsideDisk n)
    (hxy : (x.im = 0 ∧ y.im ≠ 0) ∨ (x.im ≠ 0 ∧ y.im = 0)) :
    JoinedIn (puncturedOutsideDisk n) x y := by
  refine ⟨Path.segment x y, fun t => ⟨?_, ?_⟩⟩
  · apply (convex_closedBall (0 : Plane) (outerRadius n)).segment_subset hx.1 hy.1
    rw [← Path.range_segment]
    exact mem_range_self t
  · by_cases ht₀ : t = 0
    · subst t
      simpa only [Path.source] using hx.2
    by_cases ht₁ : t = 1
    · subst t
      simpa only [Path.target] using hy.2
    have ht₀' : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht₀ (Subtype.ext h.symm))
    have ht₁' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht₁ (Subtype.ext h))
    rintro ⟨a,ha⟩
    have him := congrArg Complex.im ha
    rw [center_im, Path.segment_apply] at him
    change 0 = (((t : ℝ) • (y - x) + x) : Plane).im at him
    rw [Complex.add_im, Complex.smul_im, Complex.sub_im] at him
    rcases hxy with ⟨h0,hne⟩ | ⟨hne,h0⟩
    · simp only [h0, sub_zero, add_zero] at him
      exact (mul_ne_zero ht₀'.ne' hne) him.symm
    · rw [h0] at him
      apply mul_ne_zero (sub_pos.mpr ht₁').ne' hne
      simp only [smul_eq_mul] at him
      linear_combination -him

/-- The physical centers lie on the real axis, and none is the origin.
Use the imaginary unit for the single necessary detour. -/
theorem isPathConnected_puncturedOutsideDisk (n : ℕ) :
    IsPathConnected (puncturedOutsideDisk n) := by
  refine ⟨0, zero_mem_puncturedOutsideDisk n, ?_⟩
  intro x hx
  by_cases him : x.im = 0
  · have hI : Complex.I.im ≠ 0 := by norm_num
    exact (joined_punctured_segment (zero_mem_puncturedOutsideDisk n)
      (I_mem_puncturedOutsideDisk n) (Or.inl ⟨Complex.zero_im, hI⟩)).trans
      (joined_punctured_segment (I_mem_puncturedOutsideDisk n) hx (Or.inr ⟨hI, him⟩))
  · exact joined_punctured_segment (zero_mem_puncturedOutsideDisk n) hx
      (Or.inl ⟨Complex.zero_im, him⟩)

end Poincare4D.B7PositiveRoot
