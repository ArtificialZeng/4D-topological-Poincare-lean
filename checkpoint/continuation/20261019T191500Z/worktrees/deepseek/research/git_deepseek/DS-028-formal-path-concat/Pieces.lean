import TimeMaps
import FormalReparam

noncomputable section
open Set Function
open LashofFormalSpatialGerms

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The left piece of a representative. -/
def leftPiece (F : FormalRepresentative (E := E) (P × unitInterval) M Q X) :
    FormalRepresentative (E := E) (↥(leftHalf (P := P))) M Q X :=
  F.reparam (doubleLeft (P := P))

/-- The right piece of a representative. -/
def rightPiece (F : FormalRepresentative (E := E) (P × unitInterval) M Q X) :
    FormalRepresentative (E := E) (↥(rightHalf (P := P))) M Q X :=
  F.reparam (doubleRight (P := P))

/-- The zero time on the left half. -/
def atZeroLeft : C(P, ↥(leftHalf (P := P))) where
  toFun p := ⟨(p, 0), by show (0 : ℝ) ≤ 1/2; norm_num⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const

/-- The half time on the left half. -/
def atHalfLeft : C(P, ↥(leftHalf (P := P))) where
  toFun p := ⟨(p, ⟨1/2, by norm_num⟩), by
    show ((⟨1/2, by norm_num⟩ : unitInterval) : ℝ) ≤ 1/2
    norm_num⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const

/-- The half time on the right half. -/
def atHalfRight : C(P, ↥(rightHalf (P := P))) where
  toFun p := ⟨(p, ⟨1/2, by norm_num⟩), by
    show (1/2 : ℝ) ≤ ((⟨1/2, by norm_num⟩ : unitInterval) : ℝ)
    norm_num⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const

/-- The unit time on the right half. -/
def atOneRight : C(P, ↥(rightHalf (P := P))) where
  toFun p := ⟨(p, 1), by
    show (1/2 : ℝ) ≤ ((1 : unitInterval) : ℝ)
    norm_num⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const

/-- The left doubling at time zero is the time-zero inclusion. -/
theorem doubleLeft_comp_atZeroLeft :
    (doubleLeft (P := P)).comp atZeroLeft = atTime (P := P) 0 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show 2 * ((0 : unitInterval) : ℝ) = 0
  norm_num

/-- The left doubling at time one half is the time-one inclusion. -/
theorem doubleLeft_comp_atHalfLeft :
    (doubleLeft (P := P)).comp atHalfLeft = atTime (P := P) 1 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show 2 * (((1/2 : ℝ)) : ℝ) = 1
  norm_num

/-- The right doubling at time one half is the time-zero inclusion. -/
theorem doubleRight_comp_atHalfRight :
    (doubleRight (P := P)).comp atHalfRight = atTime (P := P) 0 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show 2 * (((1/2 : ℝ)) : ℝ) - 1 = 0
  norm_num

/-- The right doubling at time one is the time-one inclusion. -/
theorem doubleRight_comp_atOneRight :
    (doubleRight (P := P)).comp atOneRight = atTime (P := P) 1 := by
  apply ContinuousMap.ext
  intro p
  refine Prod.ext rfl ?_
  apply Subtype.ext
  show 2 * ((1 : unitInterval) : ℝ) - 1 = 1
  norm_num

end DS028
