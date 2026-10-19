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


theorem radius_one (a b d : ℝ) : radius a b d 1 = (b - a) / 2 := by
  unfold radius
  norm_num

theorem radius_neg_one (a b d : ℝ) : radius a b d (-1) = (b - a) / 2 := by
  unfold radius
  norm_num

theorem isCompact_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    IsCompact (capsule a b d) := by
  rw [← capsuleHomeomorph_image_square a b d hab hd]
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  exact hsq.image (capsuleHomeomorph a b d hab hd).continuous

theorem interior_unitSquare : interior unitSquare = Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1) 1 := by
  unfold unitSquare
  rw [interior_prod_eq, interior_Icc]

theorem interior_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    interior (capsule a b d) =
      {p : ℝ × ℝ | |p.2| < 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) < p.1 ∧
        p.1 < b + d * Real.sqrt (1 - p.2 ^ 2)} := by
  rw [← capsuleHomeomorph_image_square a b d hab hd, ← Homeomorph.image_interior,
    interior_unitSquare]
  ext p
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hr := radius_pos hab hd q.2
    have hmid1 := mid_sub_radius (a := a) (b := b) (d := d) q.2
    have hmid2 := mid_add_radius (a := a) (b := b) (d := d) q.2
    refine ⟨?_, ?_, ?_⟩
    · show |q.2| < 1
      rw [abs_lt]
      exact hq2
    · show a - d * Real.sqrt (1 - q.2 ^ 2) < mid a b + q.1 * radius a b d q.2
      rw [← hmid1]
      nlinarith [hr, hq1.1]
    · show mid a b + q.1 * radius a b d q.2 < b + d * Real.sqrt (1 - q.2 ^ 2)
      rw [← hmid2]
      nlinarith [hr, hq1.2]
  · rintro ⟨hp2, hp1, hp3⟩
    have hpabs := abs_lt.mp hp2
    have hr := radius_pos hab hd p.2
    have h1 : mid a b - radius a b d p.2 < p.1 := by
      rw [mid_sub_radius]; exact hp1
    have h2 : p.1 < mid a b + radius a b d p.2 := by
      rw [mid_add_radius]; exact hp3
    refine ⟨((p.1 - mid a b) / radius a b d p.2, p.2), ⟨⟨?_, ?_⟩, hpabs⟩, ?_⟩
    · rw [lt_div_iff₀ hr]
      nlinarith
    · rw [div_lt_iff₀ hr]
      nlinarith
    · ext
      · show mid a b + ((p.1 - mid a b) / radius a b d p.2) * radius a b d p.2 = p.1
        rw [div_mul_cancel₀ (p.1 - mid a b) (ne_of_gt hr)]
        ring
      · rfl

theorem image_leftCap (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' ({-1} ×ˢ Set.Icc (-1 : ℝ) 1) = leftCap a d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hr := radius_pos hab hd q.2
    have hm := mid_sub_radius (a := a) (b := b) (d := d) q.2
    refine ⟨q.2, hq2, ?_⟩
    have hx : mid a b + q.1 * radius a b d q.2 = a - d * Real.sqrt (1 - q.2 ^ 2) := by
      rw [hq1]
      have hm' : mid a b + -1 * radius a b d q.2 = mid a b - radius a b d q.2 := by ring
      rw [hm', hm]
    ext
    · exact hx.symm
    · rfl
  · rintro ⟨t, ht, rfl⟩
    have hm := mid_sub_radius (a := a) (b := b) (d := d) t
    refine ⟨(-1, t), ⟨rfl, ht⟩, ?_⟩
    have hx : mid a b + (-1) * radius a b d t = a - d * Real.sqrt (1 - t ^ 2) := by
      have hm' : mid a b + (-1) * radius a b d t = mid a b - radius a b d t := by ring
      rw [hm', hm]
    ext
    · exact hx
    · rfl

theorem image_rightCap (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' ({1} ×ˢ Set.Icc (-1 : ℝ) 1) = rightCap b d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hm := mid_add_radius (a := a) (b := b) (d := d) q.2
    refine ⟨q.2, hq2, ?_⟩
    have hx : mid a b + q.1 * radius a b d q.2 = b + d * Real.sqrt (1 - q.2 ^ 2) := by
      rw [hq1]
      have hm' : mid a b + 1 * radius a b d q.2 = mid a b + radius a b d q.2 := by ring
      rw [hm', hm]
    ext
    · exact hx.symm
    · rfl
  · rintro ⟨t, ht, rfl⟩
    have hm := mid_add_radius (a := a) (b := b) (d := d) t
    refine ⟨(1, t), ⟨rfl, ht⟩, ?_⟩
    have hx : mid a b + 1 * radius a b d t = b + d * Real.sqrt (1 - t ^ 2) := by
      have hm' : mid a b + 1 * radius a b d t = mid a b + radius a b d t := by ring
      rw [hm', hm]
    ext
    · exact hx
    · rfl

theorem image_topSide (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' (Set.Icc (-1 : ℝ) 1 ×ˢ {1}) = topSide a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hq2' : q.2 = 1 := hq2
    have hm := radius_one a b d
    refine ⟨?_, ?_⟩
    · rw [capsuleHomeomorph_apply, hq2', hm, Set.mem_Icc]
      constructor <;> (simp only [mid]; nlinarith [hq1.1, hq1.2, hab])
    · rw [capsuleHomeomorph_apply, hq2']
      rfl
  · rintro ⟨hp1, hp2⟩
    have hp2' : p.2 = 1 := hp2
    have hm := radius_one a b d
    have hpos : (0 : ℝ) < (b - a) / 2 := by linarith
    refine ⟨((p.1 - mid a b) / ((b - a) / 2), 1), ⟨?_, rfl⟩, ?_⟩
    · rw [Set.mem_Icc]
      constructor
      · rw [le_div_iff₀ hpos]
        simp only [mid]
        nlinarith [hp1.1]
      · rw [div_le_iff₀ hpos]
        simp only [mid]
        nlinarith [hp1.2]
    · ext
      · show mid a b + ((p.1 - mid a b) / ((b - a) / 2)) * radius a b d 1 = p.1
        rw [hm, div_mul_cancel₀ _ (ne_of_gt hpos)]
        ring
      · show (1 : ℝ) = p.2
        rw [hp2']

theorem image_bottomSide (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' (Set.Icc (-1 : ℝ) 1 ×ˢ {-1}) = bottomSide a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hq2' : q.2 = -1 := hq2
    have hm := radius_neg_one a b d
    refine ⟨?_, ?_⟩
    · rw [capsuleHomeomorph_apply, hq2', hm, Set.mem_Icc]
      constructor <;> (simp only [mid]; nlinarith [hq1.1, hq1.2, hab])
    · rw [capsuleHomeomorph_apply, hq2']
      rfl
  · rintro ⟨hp1, hp2⟩
    have hp2' : p.2 = -1 := hp2
    have hm := radius_neg_one a b d
    have hpos : (0 : ℝ) < (b - a) / 2 := by linarith
    refine ⟨((p.1 - mid a b) / ((b - a) / 2), -1), ⟨?_, rfl⟩, ?_⟩
    · rw [Set.mem_Icc]
      constructor
      · rw [le_div_iff₀ hpos]
        simp only [mid]
        nlinarith [hp1.1]
      · rw [div_le_iff₀ hpos]
        simp only [mid]
        nlinarith [hp1.2]
    · ext
      · show mid a b + ((p.1 - mid a b) / ((b - a) / 2)) * radius a b d (-1) = p.1
        rw [hm, div_mul_cancel₀ _ (ne_of_gt hpos)]
        ring
      · show (-1 : ℝ) = p.2
        rw [hp2']

theorem frontier_unitSquare :
    frontier unitSquare =
      (({-1} ×ˢ Set.Icc (-1 : ℝ) 1) ∪ ({1} ×ˢ Set.Icc (-1) 1)) ∪
        ((Set.Icc (-1 : ℝ) 1 ×ˢ {-1}) ∪ (Set.Icc (-1) 1 ×ˢ {1})) := by
  unfold unitSquare
  rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), closure_Icc]
  ext p
  simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

theorem frontier_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    frontier (capsule a b d) =
      topSide a b ∪ bottomSide a b ∪ leftCap a d ∪ rightCap b d := by
  rw [← capsuleHomeomorph_image_square a b d hab hd, ← Homeomorph.image_frontier,
    frontier_unitSquare]
  rw [Set.image_union, Set.image_union, Set.image_union,
    image_leftCap a b d hab hd, image_rightCap a b d hab hd,
    image_topSide a b d hab hd, image_bottomSide a b d hab hd]
  ac_rfl

end DS047CapsuleDomain
#print axioms DS047CapsuleDomain.isCompact_capsule
#print axioms DS047CapsuleDomain.interior_capsule
#print axioms DS047CapsuleDomain.frontier_capsule
