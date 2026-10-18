import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph
import Mathlib.Topology.UnitInterval

/-! The actual two-foot endpoint attachment is a length-three cylinder.
Both feet attach at their original time-one face; the right foot is
reversed in the long coordinate. The entire D parameter is unchanged. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.StandardJoiningCylinder
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

universe u
variable (D : Type u) [TopologicalSpace D]

abbrev Cylinder := I × D
abbrev Feet := Bool × (I × D)
abbrev Ends := Bool × D
abbrev LongCylinder := Icc (0:ℝ) 3 × D

def endInclusion (p:Ends D) : Cylinder D := (if p.1 then 1 else 0,p.2)

def footAttachment (p:Ends D) : Feet D := (p.1,(1,p.2))

theorem continuous_endInclusion : Continuous (endInclusion D) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  change Continuous (fun w:D => ((if b then 1 else 0:I),w))
  exact continuous_const.prodMk continuous_id

theorem continuous_footAttachment : Continuous (footAttachment D) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  change Continuous (fun w:D => (b,((1:I),w)))
  exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

def tubeMap : C(Cylinder D,LongCylinder D) where
  toFun p := (⟨1+(p.1:ℝ),by constructor <;> linarith [p.1.property.1,p.1.property.2]⟩,p.2)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.add (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd

def feetMap : C(Feet D,LongCylinder D) where
  toFun p := (⟨if p.1 then 3-(p.2.1:ℝ) else (p.2.1:ℝ),by
    cases p.1 <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> linarith [p.2.1.property.1,p.2.1.property.2]⟩,p.2.2)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    cases b
    · exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd

theorem tubeMap_height (p:Cylinder D) : ((tubeMap D p).1:ℝ)=1+(p.1:ℝ) := rfl

theorem feetMap_height (p:Feet D) :
    ((feetMap D p).1:ℝ)=if p.1 then 3-(p.2.1:ℝ) else (p.2.1:ℝ) := rfl

theorem injective_tubeMap : Function.Injective (tubeMap D) := by
  rintro ⟨t,w⟩ ⟨s,v⟩ h
  have ht := congrArg (fun p:LongCylinder D => (p.1:ℝ)) h
  have hw := congrArg Prod.snd h
  apply Prod.ext
  · apply Subtype.ext
    change 1+(t:ℝ)=1+(s:ℝ) at ht
    linarith
  · exact hw

theorem injective_feetMap : Function.Injective (feetMap D) := by
  rintro ⟨b,s,w⟩ ⟨c,t,v⟩ h
  have ht := congrArg (fun p:LongCylinder D => (p.1:ℝ)) h
  have hw := congrArg Prod.snd h
  cases b <;> cases c
  · apply Prod.ext
    · rfl
    · exact Prod.ext (Subtype.ext ht) hw
  · change (s:ℝ)=3-(t:ℝ) at ht
    exfalso
    linarith [s.property.2,t.property.2]
  · change 3-(s:ℝ)=(t:ℝ) at ht
    exfalso
    linarith [s.property.2,t.property.2]
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Subtype.ext
        change 3-(s:ℝ)=3-(t:ℝ) at ht
        linarith
      · exact hw

theorem tube_end (a:Ends D) :
    tubeMap D (endInclusion D a)=feetMap D (footAttachment D a) := by
  rcases a with ⟨b,w⟩
  cases b
  · apply Prod.ext
    · apply Subtype.ext
      change 1+(0:ℝ)=1
      norm_num
    · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change 1+(1:ℝ)=3-1
      norm_num
    · rfl

/-- All cross-branch coincidences are precisely the original complete
endpoint identifications, including every transverse parameter. -/
theorem tube_eq_feet_iff (x:Cylinder D) (y:Feet D) :
    tubeMap D x=feetMap D y ↔
      ∃a:Ends D, endInclusion D a=x ∧ footAttachment D a=y := by
  rcases x with ⟨t,w⟩
  rcases y with ⟨b,s,v⟩
  constructor
  · intro h
    have he := congrArg (fun p:LongCylinder D => (p.1:ℝ)) h
    have hw := congrArg Prod.snd h
    have ht : t=(if b then 1 else 0) := by
      apply Subtype.ext
      cases b
      · change 1+(t:ℝ)=(s:ℝ) at he
        change (t:ℝ)=0
        linarith [t.property.1,s.property.2]
      · change 1+(t:ℝ)=3-(s:ℝ) at he
        change (t:ℝ)=1
        linarith [t.property.2,s.property.2]
    have hs : s=1 := by
      apply Subtype.ext
      cases b
      · change 1+(t:ℝ)=(s:ℝ) at he
        change (s:ℝ)=1
        linarith [t.property.1,s.property.2]
      · change 1+(t:ℝ)=3-(s:ℝ) at he
        change (s:ℝ)=1
        linarith [t.property.2,s.property.2]
    exact ⟨(b,w),Prod.ext ht.symm rfl,Prod.ext rfl (Prod.ext hs.symm hw)⟩
  · rintro ⟨a,ha,hb⟩
    rw [←ha,←hb]
    exact tube_end D a

def representative : C(Cylinder D ⊕ Feet D,LongCylinder D) :=
  ⟨Sum.elim (tubeMap D) (feetMap D),(tubeMap D).continuous.sumElim (feetMap D).continuous⟩

theorem surjective_representative : Function.Surjective (representative D) := by
  rintro ⟨u,w⟩
  by_cases hleft : (u:ℝ)≤1
  · refine ⟨Sum.inr (false,(⟨u,⟨u.property.1,hleft⟩⟩,w)),?_⟩
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  · by_cases hmiddle : (u:ℝ)≤2
    · refine ⟨Sum.inl (⟨(u:ℝ)-1,by constructor <;> linarith⟩,w),?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change 1+((u:ℝ)-1)=(u:ℝ)
        ring
      · rfl
    · refine ⟨Sum.inr (true,(⟨3-(u:ℝ),by
        constructor <;> linarith [u.property.2]⟩,w)),?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change 3-(3-(u:ℝ))=(u:ℝ)
        ring
      · rfl

theorem representative_cross_iff (x:Cylinder D) (y:Feet D) :
    representative D (Sum.inl x)=representative D (Sum.inr y) ↔
      ∃a:Ends D, endInclusion D a=x ∧ footAttachment D a=y :=
  tube_eq_feet_iff D x y

abbrev JoiningSpace := AdjunctionSpace (endInclusion D) (footAttachment D)

variable [CompactSpace D] [T2Space D]

theorem isQuotientMap_representative : IsQuotientMap (representative D) :=
  IsQuotientMap.of_surjective_continuous (surjective_representative D) (representative D).continuous

/-- The ordinary two-foot attachment, with its actual quotient topology,
is exactly the complete long cylinder. -/
def homeomorph : JoiningSpace D ≃ₜ LongCylinder D :=
  adjunctionHomeomorphOfFibers (endInclusion D) (footAttachment D) (representative D)
    (isQuotientMap_representative D) (injective_tubeMap D) (injective_feetMap D)
    (representative_cross_iff D)

@[simp] theorem homeomorph_tube (p:Cylinder D) :
    homeomorph D (adjunctionCell (endInclusion D) (footAttachment D) p)=tubeMap D p := rfl

@[simp] theorem homeomorph_feet (p:Feet D) :
    homeomorph D (adjunctionLower (i:=endInclusion D) (footAttachment D) p)=feetMap D p := rfl

@[simp] theorem homeomorph_symm_tube (p:Cylinder D) :
    (homeomorph D).symm (tubeMap D p)=
      adjunctionCell (endInclusion D) (footAttachment D) p := by
  apply (homeomorph D).injective
  rw [Homeomorph.apply_symm_apply,homeomorph_tube]

@[simp] theorem homeomorph_symm_feet (p:Feet D) :
    (homeomorph D).symm (feetMap D p)=
      adjunctionLower (i:=endInclusion D) (footAttachment D) p := by
  apply (homeomorph D).injective
  rw [Homeomorph.apply_symm_apply,homeomorph_feet]

theorem homeomorph_tube_height (p:Cylinder D) :
    ((homeomorph D (adjunctionCell (endInclusion D) (footAttachment D) p)).1:ℝ)=1+(p.1:ℝ) := rfl

theorem homeomorph_leftFoot (s:I) (w:D) :
    homeomorph D (adjunctionLower (i:=endInclusion D) (footAttachment D) (false,(s,w))) =
      (⟨s,⟨s.property.1,s.property.2.trans (by norm_num)⟩⟩,w) := rfl

theorem homeomorph_rightFoot (s:I) (w:D) :
    homeomorph D (adjunctionLower (i:=endInclusion D) (footAttachment D) (true,(s,w))) =
      (⟨3-(s:ℝ),by constructor <;> linarith [s.property.1,s.property.2]⟩,w) := rfl

end Poincare4D.StandardJoiningCylinder
