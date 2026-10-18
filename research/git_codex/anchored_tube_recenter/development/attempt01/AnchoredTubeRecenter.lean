import AnchoredTubeGeometry

/-! Recenter an actual regular ray chart at any point of its positive halfspace image.
Positive scaling of the first coordinate and transverse translation preserve the whole
closed halfspace. The resulting chart has the same tube and ambient range, with a newly
specified ray. No preservation of the original prescribed ray is asserted. -/

open Set
open LashofTubeAssembly
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace AnchoredTubeRecenter

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-- The model coordinate change `(t,x) ↦ (a*t,x+b)`, for `a > 0`. -/
noncomputable def modelNormalize {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
  (Homeomorph.mulLeft₀ a ha.ne').prodCongr (Homeomorph.addRight b)

theorem modelNormalize_apply {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    modelNormalize ha b x = (a * x.1, x.2 + b) := rfl

/-- The model change preserves the actual closed halfspace in both directions. -/
theorem modelNormalize_mem_halfSpace {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    x ∈ HalfSpace k ↔ modelNormalize ha b x ∈ HalfSpace k := by
  change 0 ≤ x.1 ↔ 0 ≤ a * x.1
  exact (mul_nonneg_iff_of_pos_left ha).symm

/-- The restriction is a genuine homeomorphism of the whole closed halfspace. -/
noncomputable def halfNormalize {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) : ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k) :=
  (modelNormalize ha b).subtype (modelNormalize_mem_halfSpace ha b)

/-- An actual new regular ray chart, with proper halfspace restriction inherited by
composition with `halfNormalize`. -/
noncomputable def recentered (r : RegularRayChart M k) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) : RegularRayChart M k where
  ray := fun t => r.F (a * (1 + (t : ℝ)), b)
  F := r.F ∘ modelNormalize ha b
  openEmbedding := r.openEmbedding.comp (modelNormalize ha b).isOpenEmbedding
  properHalf := r.properHalf.comp (halfNormalize ha b).isProperMap
  axis := by
    intro t ht
    change r.F (a * (1 + t), 0 + b) = r.F (a * (1 + t), b)
    rw [zero_add]

theorem recentered_center (r : RegularRayChart M k) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) :
    (recentered r ha b).center = r.F (a, b) := by
  change r.F (a * 1, 0 + b) = r.F (a, b)
  rw [mul_one, zero_add]

theorem recentered_tube (r : RegularRayChart M k) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) :
    (recentered r ha b).tube = r.tube := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨halfNormalize ha b x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (halfNormalize ha b).surjective x
    exact ⟨z, rfl⟩

theorem recentered_range (r : RegularRayChart M k) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin k)) :
    Set.range (recentered r ha b).F = Set.range r.F := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨modelNormalize ha b x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (modelNormalize ha b).surjective x
    exact ⟨z, rfl⟩

/-- Recenter at the original point, while preserving the entire tube and ambient range. -/
theorem exists_recentered (r : RegularRayChart M k) {q : M}
    (hq : q ∈ r.F '' {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1}) :
    ∃ r' : RegularRayChart M k,
      r'.center = q ∧ r'.tube = r.tube ∧ Set.range r'.F = Set.range r.F := by
  obtain ⟨⟨a, b⟩, ha, rfl⟩ := hq
  exact ⟨recentered r ha b, recentered_center r ha b,
    recentered_tube r ha b, recentered_range r ha b⟩

end AnchoredTubeRecenter
