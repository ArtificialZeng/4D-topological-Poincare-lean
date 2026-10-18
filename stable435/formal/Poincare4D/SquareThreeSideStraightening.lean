import Poincare4D.CutSeamCornerFlat

/-! An explicit ambient planar homeomorphism straightens the three marked sides
of the unit square to one segment, preserving their entire length parameters.
Its product with the identity retains every complex normal parameter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SquareThreeSideStraightening
open Set Metric Topology

/-- A linear shear followed by a continuous vertical shear. -/
def secondCorner : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 - 2 * p.2, p.2 + max (p.1 - 2 * p.2 - 1) 0)
  invFun p := (p.1 + 2 * (p.2 - max (p.1 - 1) 0), p.2 - max (p.1 - 1) 0)
  left_inv p := by
    apply Prod.ext
    · dsimp; ring
    · dsimp; ring
  right_inv p := by
    have he : p.1 + 2 * (p.2 - max (p.1 - 1) 0) -
        2 * (p.2 - max (p.1 - 1) 0) - 1 = p.1 - 1 := by ring
    apply Prod.ext
    · dsimp; ring
    · dsimp; rw [he]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The original left, top and right sides become the intervals [0,1], [1,2]
and [2,3] of the same line, respectively. -/
def straighten : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (-1 : ℝ))).trans
    (CutSeamCornerFlat.flatten.trans
      (secondCorner.trans ((Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl ℝ))))

theorem straighten_apply (p : ℝ × ℝ) :
    straighten p =
      (p.1 + p.2 - 2 * max (-p.1) (p.2 - 1),
       max (-p.1) (p.2 - 1) +
         max (p.1 + p.2 - 2 * max (-p.1) (p.2 - 1) - 2) 0) := by
  change ((secondCorner (CutSeamCornerFlat.flatten (p.1, p.2 + -1))).1 + 1,
    (secondCorner (CutSeamCornerFlat.flatten (p.1, p.2 + -1))).2) = _
  rw [CutSeamCornerFlat.flatten_apply]
  simp only [secondCorner]
  have he : p.2 + -1 = p.2 - 1 := by ring
  rw [he]
  apply Prod.ext
  · dsimp; ring
  · dsimp
    congr 2
    ring

theorem straighten_left (s : unitInterval) :
    straighten (0, (s : ℝ)) = ((s : ℝ), 0) := by
  rw [straighten_apply]
  have hs0 := s.property.1
  have hs1 := s.property.2
  rw [max_eq_left (by linarith : (s : ℝ) - 1 ≤ -(0 : ℝ))]
  dsimp
  rw [max_eq_right (by linarith : (0 : ℝ) + (s : ℝ) - 2 * -0 - 2 ≤ 0)]
  simp

theorem straighten_top (s : unitInterval) :
    straighten ((s : ℝ), 1) = (1 + (s : ℝ), 0) := by
  rw [straighten_apply]
  have hs0 := s.property.1
  have hs1 := s.property.2
  rw [show (1 : ℝ) - 1 = 0 by ring, max_eq_right (by linarith : -(s : ℝ) ≤ 0)]
  rw [max_eq_right (by linarith : (s : ℝ) + 1 - 2 * 0 - 2 ≤ 0)]
  simp [add_comm]

theorem straighten_right (s : unitInterval) :
    straighten (1, (s : ℝ)) = (3 - (s : ℝ), 0) := by
  rw [straighten_apply]
  have hs0 := s.property.1
  have hs1 := s.property.2
  rw [max_eq_right (by linarith : -(1 : ℝ) ≤ (s : ℝ) - 1)]
  rw [max_eq_left (by linarith : 0 ≤ (1 : ℝ) + (s : ℝ) - 2 * ((s : ℝ) - 1) - 2)]
  apply Prod.ext <;> dsimp <;> ring

/-- The actual image of the whole square is a closed triangle with marked
horizontal face [0,3] × {0}. -/
def triangle : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1 + 3 * p.2 ∧ 2 * p.1 - 3 * p.2 ≤ 6}

theorem straighten_mem_triangle_iff (p : ℝ × ℝ) :
    straighten p ∈ triangle ↔ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [straighten_apply]
  simp only [triangle, mem_ofPred_eq, mem_prod, mem_Icc]
  by_cases h : -p.1 ≤ p.2 - 1
  · rw [max_eq_right h]
    by_cases k : 0 ≤ p.1 + p.2 - 2 * (p.2 - 1) - 2
    · rw [max_eq_left k]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨by linarith, by linarith, by linarith⟩
    · rw [max_eq_right (le_of_not_ge k)]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨by linarith, by linarith, by linarith⟩
  · rw [max_eq_left (le_of_not_ge h)]
    by_cases k : 0 ≤ p.1 + p.2 - 2 * -p.1 - 2
    · rw [max_eq_left k]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨by linarith, by linarith, by linarith⟩
    · rw [max_eq_right (le_of_not_ge k)]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨by linarith, by linarith, by linarith⟩

theorem image_square : straighten '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = triangle := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (straighten_mem_triangle_iff q).2 hq
  · intro hp
    refine ⟨straighten.symm p, ?_, straighten.apply_symm_apply p⟩
    exact (straighten_mem_triangle_iff _).1 (by rwa [Homeomorph.apply_symm_apply])

/-- An ambient four-dimensional homeomorphism, with the entire normal plane
fixed pointwise in its own coordinate. -/
def normalExtension : ((ℝ × ℝ) × ℂ) ≃ₜ ((ℝ × ℝ) × ℂ) :=
  straighten.prodCongr (Homeomorph.refl ℂ)

theorem normalExtension_left (s : unitInterval) (w : ℂ) :
    normalExtension ((0, (s : ℝ)), w) = (((s : ℝ), 0), w) := by
  change (straighten (0, (s : ℝ)), w) = _
  rw [straighten_left]

theorem normalExtension_top (s : unitInterval) (w : ℂ) :
    normalExtension (((s : ℝ), 1), w) = ((1 + (s : ℝ), 0), w) := by
  change (straighten ((s : ℝ), 1), w) = _
  rw [straighten_top]

theorem normalExtension_right (s : unitInterval) (w : ℂ) :
    normalExtension ((1, (s : ℝ)), w) = ((3 - (s : ℝ), 0), w) := by
  change (straighten (1, (s : ℝ)), w) = _
  rw [straighten_right]

theorem normalExtension_mem_iff (r : ℝ) (p : (ℝ × ℝ) × ℂ) :
    normalExtension p ∈ triangle ×ˢ closedBall (0 : ℂ) r ↔
      p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : ℂ) r := by
  change (straighten p.1 ∈ triangle ∧ p.2 ∈ closedBall (0 : ℂ) r) ↔ _
  rw [straighten_mem_triangle_iff]
  rfl

/-- Exact image of the entire four-dimensional closed product, not merely
its marked side or its central plane. -/
theorem normalExtension_image (r : ℝ) :
    normalExtension '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : ℂ) r) =
      triangle ×ˢ closedBall (0 : ℂ) r := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (normalExtension_mem_iff r q).2 hq
  · intro hp
    refine ⟨normalExtension.symm p, ?_, normalExtension.apply_symm_apply p⟩
    exact (normalExtension_mem_iff r _).1 (by rwa [Homeomorph.apply_symm_apply])

end Poincare4D.SquareThreeSideStraightening
