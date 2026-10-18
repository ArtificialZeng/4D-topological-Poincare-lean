import FormalSpatialGerms
import FormalReparam
import ClosedRepresentativePasting

noncomputable section
open Set Function
open LashofFormalSpatialGerms

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The time-inclusion parameter map. -/
def atTime (t : unitInterval) : C(P, P × unitInterval) :=
  ⟨fun p => (p, t), continuous_id.prodMk continuous_const⟩

@[simp] theorem atTime_apply (t : unitInterval) (p : P) : atTime (P := P) t p = (p, t) := rfl

/-- Time reversal. -/
def timeReverse : C(P × unitInterval, P × unitInterval) where
  toFun z := (z.1, ⟨1 - z.2, by
    have h := z.2.property
    constructor <;> linarith [h.1, h.2]⟩)
  continuous_toFun := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)

@[simp] theorem timeReverse_fst (z : P × unitInterval) : (timeReverse (P := P) z).1 = z.1 := rfl

/-- The left half of the time interval. -/
def leftHalf : Set (P × unitInterval) := {z | (z.2 : ℝ) ≤ 1/2}

/-- The right half of the time interval. -/
def rightHalf : Set (P × unitInterval) := {z | (1/2 : ℝ) ≤ z.2}

theorem isClosed_leftHalf : IsClosed (leftHalf (P := P)) :=
  isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const

theorem isClosed_rightHalf : IsClosed (rightHalf (P := P)) :=
  isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)

theorem leftHalf_union_rightHalf : leftHalf (P := P) ∪ rightHalf (P := P) = univ := by
  ext z
  simp only [leftHalf, rightHalf, mem_union, mem_setOf_eq, mem_univ, iff_true]
  exact le_total (z.2 : ℝ) (1/2)

/-- Doubling the time on the left half. -/
def doubleLeft : C(↥(leftHalf (P := P)), P × unitInterval) where
  toFun z := (z.1.1, ⟨2 * z.1.2, by
    have h := z.2
    have h' := z.1.2.property
    simp only [leftHalf, mem_setOf_eq] at h
    constructor
    · have := h'.1; linarith
    · have := h; linarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

/-- Doubling minus one on the right half. -/
def doubleRight : C(↥(rightHalf (P := P)), P × unitInterval) where
  toFun z := (z.1.1, ⟨2 * z.1.2 - 1, by
    have h := z.2
    have h' := z.1.2.property
    simp only [rightHalf, mem_setOf_eq] at h
    constructor
    · have := h; linarith
    · have := h'.2; linarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub continuous_const

end DS028
