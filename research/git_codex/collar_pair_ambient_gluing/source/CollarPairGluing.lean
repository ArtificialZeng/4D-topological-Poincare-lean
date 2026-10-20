import SignedCollarCoordinates

/-!
# Genuine ambient gluing of a pair of half collars

The inputs are honest one-sided open embeddings into the two closed members
of a cover. The common zero section is the original point of the same `B`.
Ambient openness and injectivity of the signed gluing are conclusions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.CollarPairAmbientGluing

variable {W : Type*} [TopologicalSpace W]

/-- Exactly the two already-constructed half collars and their closed-cover
laws. This record does not contain an ambient gluing or ambient-open image. -/
structure ClosedCollarPair (A C B : Set W) where
  left_closed : IsClosed A
  right_closed : IsClosed C
  cover : A ∪ C = univ
  intersection : A ∩ C = B
  left : C(B × HalfTime, A)
  right : C(B × HalfTime, C)
  left_openEmbedding : IsOpenEmbedding left
  right_openEmbedding : IsOpenEmbedding right
  left_zero : ∀ b : B, (left (b, halfZero) : W) = (b : W)
  right_zero : ∀ b : B, (right (b, halfZero) : W) = (b : W)
  left_boundary : ∀ q, (left q : W) ∈ B ↔ (q.2 : ℝ) = 0
  right_boundary : ∀ q, (right q : W) ∈ B ↔ (q.2 : ℝ) = 0

variable {A C B : Set W} (D : ClosedCollarPair A C B)

def leftMap : C(B × HalfTime, W) where
  toFun q := (D.left q : W)
  continuous_toFun := continuous_subtype_val.comp D.left.continuous

def rightMap : C(B × HalfTime, W) where
  toFun q := (D.right q : W)
  continuous_toFun := continuous_subtype_val.comp D.right.continuous

/-- The same original base point is retained on both sides of zero. -/
def gluedCollar : C(B × SignedTime, W) where
  toFun q := if (q.2 : ℝ) ≤ 0 then
    leftMap D (negativeCoordinates q) else rightMap D (positiveCoordinates q)
  continuous_toFun := by
    apply ((leftMap D).continuous.comp negativeCoordinates.continuous).if_le
      ((rightMap D).continuous.comp positiveCoordinates.continuous)
      (continuous_subtype_val.comp continuous_snd) continuous_const
    intro q ht
    change (q.2 : ℝ) = 0 at ht
    have hneg : negativeClock q.2 = halfZero := by
      apply Subtype.ext
      change max (-(q.2 : ℝ)) 0 = 0
      simp [ht]
    have hpos : positiveClock q.2 = halfZero := by
      apply Subtype.ext
      change max (q.2 : ℝ) 0 = 0
      simp [ht]
    change (D.left (q.1, negativeClock q.2) : W) = (D.right (q.1, positiveClock q.2) : W)
    rw [hneg, hpos, D.left_zero, D.right_zero]

@[simp] theorem gluedCollar_nonpos (q : B × SignedTime) (ht : (q.2 : ℝ) ≤ 0) :
    gluedCollar D q = leftMap D (negativeCoordinates q) := by
  exact ite_eq_left ht

theorem gluedCollar_nonneg (q : B × SignedTime) (ht : 0 ≤ (q.2 : ℝ)) :
    gluedCollar D q = rightMap D (positiveCoordinates q) := by
  by_cases hn : (q.2 : ℝ) ≤ 0
  · have heq : (q.2 : ℝ) = 0 := le_antisymm hn ht
    have hneg : negativeClock q.2 = halfZero := Subtype.ext (by simp [heq, halfZero])
    have hpos : positiveClock q.2 = halfZero := Subtype.ext (by simp [heq, halfZero])
    rw [gluedCollar_nonpos D q hn]
    change (D.left (q.1, negativeClock q.2) : W) = (D.right (q.1, positiveClock q.2) : W)
    rw [hneg, hpos, D.left_zero, D.right_zero]
  · exact ite_eq_right hn

@[simp] theorem gluedCollar_zero (b : B) : gluedCollar D (b, signedZero) = (b : W) := by
  rw [gluedCollar_nonpos D _ (by norm_num [signedZero])]
  change (D.left (b, negativeClock signedZero) : W) = (b : W)
  rw [negativeClock_zero, D.left_zero]

@[simp] theorem gluedCollar_negativeInclusion (q : B × HalfTime) :
    gluedCollar D (negativeInclusion q) = (D.left q : W) := by
  rw [gluedCollar_nonpos D _ (by change -(q.2 : ℝ) ≤ 0; linarith [q.2.property.1]),
    negativeCoordinates_negativeInclusion]
  rfl

@[simp] theorem gluedCollar_positiveInclusion (q : B × HalfTime) :
    gluedCollar D (positiveInclusion q) = (D.right q : W) := by
  rw [gluedCollar_nonneg D _ (by exact q.2.property.1),
    positiveCoordinates_positiveInclusion]
  rfl

/-- A glued point belongs to the first closed side exactly at nonpositive time. -/
theorem gluedCollar_mem_left_iff (q : B × SignedTime) :
    gluedCollar D q ∈ A ↔ (q.2 : ℝ) ≤ 0 := by
  constructor
  · intro hq
    by_contra ht
    have hp : 0 < (q.2 : ℝ) := lt_of_not_ge ht
    rw [gluedCollar_nonneg D q hp.le] at hq
    have hb : (D.right (positiveCoordinates q) : W) ∈ B := by
      exact D.intersection.subset ⟨hq, (D.right _).property⟩
    have hz := (D.right_boundary _).mp hb
    change max (q.2 : ℝ) 0 = 0 at hz
    rw [max_eq_left hp.le] at hz
    linarith
  · intro ht
    rw [gluedCollar_nonpos D q ht]
    exact (D.left _).property

/-- The other closed side corresponds to nonnegative signed time. -/
theorem gluedCollar_mem_right_iff (q : B × SignedTime) :
    gluedCollar D q ∈ C ↔ 0 ≤ (q.2 : ℝ) := by
  constructor
  · intro hq
    by_contra ht
    have hn : (q.2 : ℝ) < 0 := lt_of_not_ge ht
    rw [gluedCollar_nonpos D q hn.le] at hq
    have hb : (D.left (negativeCoordinates q) : W) ∈ B := by
      exact D.intersection.subset ⟨(D.left _).property, hq⟩
    have hz := (D.left_boundary _).mp hb
    change max (-(q.2 : ℝ)) 0 = 0 at hz
    rw [max_eq_left (by linarith)] at hz
    linarith
  · intro ht
    rw [gluedCollar_nonneg D q ht]
    exact (D.right _).property

end Poincare4D.CollarPairAmbientGluing
