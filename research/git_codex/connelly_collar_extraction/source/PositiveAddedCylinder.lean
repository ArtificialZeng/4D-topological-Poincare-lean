import DifferentialGeometry.Topology.Attachment.MappingCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ConnellyCollarExtraction
open DifferentialGeometry.Topology

abbrev CollarTime := Ico (0:ℝ) 1
abbrev PositiveTime := Ioc (0:ℝ) 1

def reverseTimeHomeomorph : CollarTime ≃ₜ PositiveTime where
  toFun t := ⟨1-(t:ℝ),by linarith [t.property.2],by linarith [t.property.1]⟩
  invFun t := ⟨1-(t:ℝ),by linarith [t.property.2],by linarith [t.property.1]⟩
  left_inv t := Subtype.ext (by dsimp; ring)
  right_inv t := Subtype.ext (by dsimp; ring)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.sub continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.sub continuous_subtype_val

def positiveTimeInclusion : C(PositiveTime,unitInterval) where
  toFun t := ⟨(t:ℝ),t.property.1.le,t.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem isEmbedding_positiveTimeInclusion : IsEmbedding positiveTimeInclusion :=
  IsEmbedding.of_comp positiveTimeInclusion.continuous continuous_subtype_val IsEmbedding.subtypeVal

def reverseClock : C(CollarTime,unitInterval) :=
  positiveTimeInclusion.comp ⟨reverseTimeHomeomorph,reverseTimeHomeomorph.continuous⟩

@[simp] theorem reverseClock_val (t : CollarTime) : (reverseClock t:ℝ)=1-(t:ℝ) := rfl

theorem reverseClock_pos (t : CollarTime) : 0<(reverseClock t:ℝ) := by
  rw [reverseClock_val]
  linarith [t.property.2]

theorem isEmbedding_reverseClock : IsEmbedding reverseClock :=
  isEmbedding_positiveTimeInclusion.comp reverseTimeHomeomorph.isEmbedding

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

def reverseParameters : C(B×CollarTime,B×unitInterval) where
  toFun q := (q.1,reverseClock q.2)
  continuous_toFun := continuous_fst.prodMk (reverseClock.continuous.comp continuous_snd)

theorem isEmbedding_reverseParameters : IsEmbedding (reverseParameters (B:=B)) :=
  IsEmbedding.id.prodMap isEmbedding_reverseClock

/-- The positive added cylinder is parameterized from its outer boundary
at t=0 toward, but never reaching, its old-X seam at t=1. -/
def positiveProduct (e : C(B,X)) : C(B×CollarTime,MappingCylinder e) :=
  (mappingCylinderProduct e).comp reverseParameters

theorem range_positiveProduct (e : C(B,X)) :
    range (positiveProduct e)=(range (mappingCylinderOriginal e))ᶜ := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩ ⟨x,hx⟩
    have ht := ((mappingCylinder_product_eq_original_iff e
      (q.1,reverseClock q.2) x).mp hx.symm).1
    have ht' : (reverseClock q.2:ℝ)=0 := congrArg Subtype.val ht
    exact (ne_of_gt (reverseClock_pos q.2)) ht'
  · refine Quot.inductionOn z ?_
    intro v
    cases v with
    | inl p =>
      intro hp
      have ht : p.2≠0 := by
        intro ht
        exact hp ⟨e p.1,((mappingCylinder_product_eq_original_iff e p (e p.1)).mpr ⟨ht,rfl⟩).symm⟩
      have htpos : 0<(p.2:ℝ) := by
        have hn : (p.2:ℝ)≠0 := by intro hz; exact ht (Subtype.ext hz)
        exact lt_of_le_of_ne p.2.property.1 (Ne.symm hn)
      let t : CollarTime := ⟨1-(p.2:ℝ),by linarith [p.2.property.2],by linarith⟩
      refine ⟨(p.1,t),?_⟩
      change mappingCylinderProduct e (p.1,reverseClock t)=mappingCylinderProduct e p
      congr 1
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change 1-(1-(p.2:ℝ))=(p.2:ℝ)
        ring
    | inr x =>
      intro hx
      exact False.elim (hx ⟨x,rfl⟩)

/-- Positive height gives a genuinely open subset of the original mapping
cylinder. Whole-product embedding alone would not supply this conclusion. -/
theorem isOpenEmbedding_positiveProduct (e : C(B,X)) (he : IsEmbedding e) :
    IsOpenEmbedding (positiveProduct e) := by
  refine ⟨(isEmbedding_mappingCylinderProduct e he).comp isEmbedding_reverseParameters,?_⟩
  rw [range_positiveProduct]
  exact (isClosedEmbedding_mappingCylinderOriginal e).isClosed_range.isOpen_compl

end Poincare4D.ConnellyCollarExtraction
