import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set

namespace DS047CapsuleDomain

noncomputable def mid (a b : ℝ) : ℝ := (a + b) / 2

noncomputable def radius (a b d t : ℝ) : ℝ :=
  (b - a) / 2 + d * Real.sqrt (1 - t ^ 2)

noncomputable def capsule (a b d : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) ≤ p.1 ∧
    p.1 ≤ b + d * Real.sqrt (1 - p.2 ^ 2)}

def unitSquare : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

noncomputable def topSide (a b : ℝ) : Set (ℝ × ℝ) := Set.Icc a b ×ˢ {1}
noncomputable def bottomSide (a b : ℝ) : Set (ℝ × ℝ) := Set.Icc a b ×ˢ {-1}
noncomputable def leftCap (a d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (a - d * Real.sqrt (1 - t ^ 2), t)) '' Set.Icc (-1) 1
noncomputable def rightCap (b d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (b + d * Real.sqrt (1 - t ^ 2), t)) '' Set.Icc (-1) 1

variable {a b d : ℝ}

theorem radius_pos (hab : a < b) (hd : 0 < d) (t : ℝ) : 0 < radius a b d t := by
  unfold radius
  have h1 : 0 < (b - a) / 2 := by linarith
  have h2 : 0 ≤ d * Real.sqrt (1 - t ^ 2) := by positivity
  linarith

theorem continuous_radius : Continuous (fun t : ℝ => radius a b d t) := by
  unfold radius
  have h : Continuous fun t : ℝ => 1 - t ^ 2 := by fun_prop
  exact continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp h))

theorem mid_sub_radius (t : ℝ) :
    mid a b - radius a b d t = a - d * Real.sqrt (1 - t ^ 2) := by
  unfold mid radius
  ring

theorem mid_add_radius (t : ℝ) :
    mid a b + radius a b d t = b + d * Real.sqrt (1 - t ^ 2) := by
  unfold mid radius
  ring

/-- The global fiberwise positive-affine homeomorphism opening the capsule into the square. -/
noncomputable def capsuleHomeomorph (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (mid a b + p.1 * radius a b d p.2, p.2)
  invFun p := ((p.1 - mid a b) / radius a b d p.2, p.2)
  left_inv p := by
    have hr : radius a b d p.2 ≠ 0 := ne_of_gt (radius_pos hab hd p.2)
    have h1 : mid a b + p.1 * radius a b d p.2 - mid a b = p.1 * radius a b d p.2 := by
      ring
    ext
    · show (mid a b + p.1 * radius a b d p.2 - mid a b) / radius a b d p.2 = p.1
      rw [h1]
      exact mul_div_cancel_right₀ p.1 hr
    · rfl
  right_inv p := by
    have hr : radius a b d p.2 ≠ 0 := ne_of_gt (radius_pos hab hd p.2)
    ext
    · show mid a b + ((p.1 - mid a b) / radius a b d p.2) * radius a b d p.2 = p.1
      rw [div_mul_cancel₀ (p.1 - mid a b) hr]
      ring
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_const.add (continuous_fst.mul (continuous_radius.comp continuous_snd))
    · exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.div
      · exact continuous_fst.sub continuous_const
      · exact continuous_radius.comp continuous_snd
      · intro p
        exact ne_of_gt (radius_pos hab hd p.2)
    · exact continuous_snd

theorem capsuleHomeomorph_apply (a b d : ℝ) (hab : a < b) (hd : 0 < d) (p : ℝ × ℝ) :
    capsuleHomeomorph a b d hab hd p =
      (mid a b + p.1 * radius a b d p.2, p.2) := rfl

theorem capsuleHomeomorph_symm_apply (a b d : ℝ) (hab : a < b) (hd : 0 < d) (p : ℝ × ℝ) :
    (capsuleHomeomorph a b d hab hd).symm p =
      ((p.1 - mid a b) / radius a b d p.2, p.2) := rfl

theorem capsuleHomeomorph_image_square (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' unitSquare = capsule a b d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hr := radius_pos hab hd q.2
    have hqabs : |q.2| ≤ 1 := abs_le.mpr hq2
    refine ⟨?_, ?_, ?_⟩
    · show |q.2| ≤ 1
      exact hqabs
    · show a - d * Real.sqrt (1 - q.2 ^ 2) ≤ mid a b + q.1 * radius a b d q.2
      have hle : -radius a b d q.2 ≤ q.1 * radius a b d q.2 := by
        nlinarith [hr, hq1.1]
      have := mid_sub_radius (a := a) (b := b) (d := d) q.2
      linarith
    · show mid a b + q.1 * radius a b d q.2 ≤ b + d * Real.sqrt (1 - q.2 ^ 2)
      have hle : q.1 * radius a b d q.2 ≤ radius a b d q.2 := by
        nlinarith [hr, hq1.2]
      have := mid_add_radius (a := a) (b := b) (d := d) q.2
      linarith
  · rintro ⟨hp2, hp1, hp3⟩
    have hr := radius_pos hab hd p.2
    have hpabs : |p.2| ≤ 1 := hp2
    have h1 : mid a b - radius a b d p.2 ≤ p.1 := by
      rw [mid_sub_radius]; exact hp1
    have h2 : p.1 ≤ mid a b + radius a b d p.2 := by
      rw [mid_add_radius]; exact hp3
    refine ⟨((p.1 - mid a b) / radius a b d p.2, p.2), ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_Icc]
      constructor
      · show -1 ≤ (p.1 - mid a b) / radius a b d p.2
        rw [le_div_iff₀ hr]
        linarith
      · show (p.1 - mid a b) / radius a b d p.2 ≤ 1
        rw [div_le_iff₀ hr]
        linarith
    · rw [Set.mem_Icc]
      exact abs_le.mp hpabs
    · ext
      · show mid a b + ((p.1 - mid a b) / radius a b d p.2) * radius a b d p.2 = p.1
        rw [div_mul_cancel₀ (p.1 - mid a b) (ne_of_gt hr)]
        ring
      · rfl

end DS047CapsuleDomain
#print axioms DS047CapsuleDomain.capsuleHomeomorph_apply
#print axioms DS047CapsuleDomain.capsuleHomeomorph_symm_apply
#print axioms DS047CapsuleDomain.capsuleHomeomorph_image_square
