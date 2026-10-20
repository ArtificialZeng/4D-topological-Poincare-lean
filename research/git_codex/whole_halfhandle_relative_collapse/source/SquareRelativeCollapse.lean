import Poincare4D.SquareThreeSideStraightening

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace Poincare4D.SquareRelativeCollapse
open SquareThreeSideStraightening

/-- Reflect the physical bottom edge to the old straightener's top edge. -/
def flip : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change 1-(1-p.2)=p.2; ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · change 1-(1-p.2)=p.2; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def standardize : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := flip.trans straighten

theorem standardize_mem_triangle_iff (p : ℝ × ℝ) :
    standardize p ∈ triangle ↔ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  change straighten (flip p) ∈ triangle ↔ _
  rw [straighten_mem_triangle_iff]
  change ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ 1-p.2 ∧ 1-p.2 ≤ 1) ↔
    ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
  constructor <;> rintro ⟨⟨h0,h1⟩,h2,h3⟩
  · exact ⟨⟨h0,h1⟩,by linarith,by linarith⟩
  · exact ⟨⟨h0,h1⟩,by linarith,by linarith⟩

theorem straighten_axis_iff (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    (straighten p).2 = 0 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 := by
  rw [straighten_apply]
  rcases hp with ⟨⟨h0,h1⟩,h2,h3⟩
  dsimp only
  by_cases h : -p.1 ≤ p.2 - 1
  · rw [max_eq_right h]
    by_cases k : 0 ≤ p.1 + p.2 - 2 * (p.2 - 1) - 2
    · rw [max_eq_left k]
      constructor
      · intro he; right; left; linarith
      · rintro (he | he | he) <;> linarith
    · rw [max_eq_right (le_of_not_ge k)]
      constructor
      · intro he; right; right; linarith
      · rintro (he | he | he) <;> linarith
  · rw [max_eq_left (le_of_not_ge h)]
    by_cases k : 0 ≤ p.1 + p.2 - 2 * -p.1 - 2
    · rw [max_eq_left k]
      constructor
      · intro he; exfalso; linarith
      · rintro (he | he | he) <;> linarith
    · rw [max_eq_right (le_of_not_ge k)]
      constructor
      · intro he; left; linarith
      · rintro (he | he | he) <;> linarith

theorem standardize_axis_iff (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    (standardize p).2 = 0 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 := by
  have hf : flip p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    rcases hp with ⟨⟨h0,h1⟩,h2,h3⟩
    exact ⟨⟨h0,h1⟩,by change 0 ≤ 1-p.2; linarith,
      by change 1-p.2 ≤ 1; linarith⟩
  change (straighten (flip p)).2 = 0 ↔ _
  rw [straighten_axis_iff _ hf]
  change (p.1=0 ∨ p.1=1 ∨ 1-p.2=1) ↔ (p.1=0 ∨ p.1=1 ∨ p.2=0)
  constructor <;> rintro (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by linarith))

/-- Vertical contraction in the real triangle, transported by the genuine old
ambient homeomorphism. It fixes the two feet and the physical bottom face. -/
def ambient (u : I) (p : ℝ × ℝ) : ℝ × ℝ :=
  standardize.symm ((standardize p).1, (1-(u:ℝ))*(standardize p).2)

theorem continuous_ambient : Continuous (fun z : I × (ℝ × ℝ) => ambient z.1 z.2) := by
  unfold ambient
  fun_prop

theorem ambient_mem_square (u : I) (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    ambient u p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  apply (standardize_mem_triangle_iff _).mp
  rw [ambient, Homeomorph.apply_symm_apply]
  have ht := (standardize_mem_triangle_iff p).mpr hp
  rcases ht with ⟨hy,hxy,hxy'⟩
  change (1-(u:ℝ))*(standardize p).2 ≤ 0 ∧
    0 ≤ (standardize p).1 + 3*((1-(u:ℝ))*(standardize p).2) ∧
    2*(standardize p).1 - 3*((1-(u:ℝ))*(standardize p).2) ≤ 6
  have hu0 := u.property.1
  have hu1 := u.property.2
  have hlow : (standardize p).2 ≤ (1-(u:ℝ))*(standardize p).2 := by nlinarith
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem ambient_start (p : ℝ × ℝ) : ambient 0 p = p := by
  simp [ambient]

theorem ambient_fixed (u : I) (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hface : p.1=0 ∨ p.1=1 ∨ p.2=0) : ambient u p = p := by
  have h := (standardize_axis_iff p hp).mpr hface
  have he : ((standardize p).1, (0:ℝ)) = standardize p := Prod.ext rfl h.symm
  simp only [ambient,h,mul_zero,he,Homeomorph.symm_apply_apply]

theorem ambient_finish (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    (ambient 1 p).1 = 0 ∨ (ambient 1 p).1 = 1 ∨ (ambient 1 p).2 = 0 := by
  apply (standardize_axis_iff _ (ambient_mem_square 1 p hp)).mp
  simp [ambient]

end Poincare4D.SquareRelativeCollapse
