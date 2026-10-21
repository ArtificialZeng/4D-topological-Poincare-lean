import TargetInnerCutNormalization

/-! The actual four inner-cut edges and their original four corner equations. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Set Topology
open Poincare4D.UnitSquareBoundaryExtension

def middleClock (u : ℝ) : ℝ := lowerFraction+u*(upperFraction-lowerFraction)

theorem middleClock_mem (u : unitInterval) : middleClock u.val ∈ Icc lowerFraction upperFraction := by
  have h0 := mul_nonneg u.property.1 (sub_nonneg.mpr fractions_order.2.1.le)
  have h1 := mul_le_mul_of_nonneg_right u.property.2 (sub_nonneg.mpr fractions_order.2.1.le)
  exact ⟨by dsimp [middleClock]; linarith,by dsimp [middleClock]; nlinarith⟩

def normalizedInnerFloor : C(unitInterval,Square) where
  toFun u := (0,⟨middleClock u.val,
    fractions_order.1.le.trans (middleClock_mem u).1,
    (middleClock_mem u).2.trans fractions_order.2.2.le⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_const
    · apply Continuous.subtype_mk; unfold middleClock; fun_prop

def normalizedLowerCentral : C(unitInterval,Square) where
  toFun t := (0,⟨lowerFraction*(1-t.val),by
    constructor
    · exact mul_nonneg fractions_order.1.le (sub_nonneg.mpr t.property.2)
    · nlinarith [fractions_order.1,fractions_order.2.1,fractions_order.2.2,t.property.1]⟩)
  continuous_toFun := by apply Continuous.prodMk; exact continuous_const; apply Continuous.subtype_mk; fun_prop

def normalizedUpperCentral : C(unitInterval,Square) where
  toFun t := (0,⟨upperFraction+t.val*(1-upperFraction),by
    have hb : 0 < upperFraction := fractions_order.1.trans fractions_order.2.1
    constructor
    · nlinarith [t.property.1,fractions_order.2.2]
    · nlinarith [t.property.2,fractions_order.2.2]⟩)
  continuous_toFun := by apply Continuous.prodMk; exact continuous_const; apply Continuous.subtype_mk; fun_prop

theorem inner_corner00 : normalizedInnerFloor 0=normalizedLowerCentral 0 := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedInnerFloor,normalizedLowerCentral,middleClock]

theorem inner_corner10 : normalizedInnerFloor 1=normalizedUpperCentral 0 := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedInnerFloor,normalizedUpperCentral,middleClock]

theorem inner_corner01 (s : Bool) : normalizedInnerCeiling s 0=normalizedLowerCentral 1 := by
  rw [normalizedInnerCeiling_zero]
  apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedLowerCentral]

theorem inner_corner11 (s : Bool) : normalizedInnerCeiling s 1=normalizedUpperCentral 1 := by
  rw [normalizedInnerCeiling_one]
  apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedUpperCentral]

def innerPerimeterMap (s : Bool) : C(boundary,Square) :=
  fourEdgesMap normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral
    inner_corner00 inner_corner10 (inner_corner01 s) (inner_corner11 s)

theorem inner_perim_floor (s : Bool) (p : boundary) (h : p.val.2=0) :
    innerPerimeterMap s p=normalizedInnerFloor p.val.1 :=
  fourEdges_floor normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral p h

theorem inner_perim_ceiling (s : Bool) (p : boundary) (h : p.val.2=1) :
    innerPerimeterMap s p=normalizedInnerCeiling s p.val.1 :=
  fourEdges_ceiling normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral p h

theorem inner_perim_lower (s : Bool) (p : boundary) (h : p.val.1=0) :
    innerPerimeterMap s p=normalizedLowerCentral p.val.2 :=
  fourEdges_central normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral
    inner_corner00 (inner_corner01 s) p h

theorem inner_perim_upper (s : Bool) (p : boundary) (h : p.val.1=1) :
    innerPerimeterMap s p=normalizedUpperCentral p.val.2 :=
  fourEdges_outer normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral
    inner_corner10 (inner_corner11 s) p h

theorem innerPerimeterMap_mem_boundary (s : Bool) (p : boundary) : innerPerimeterMap s p ∈ boundary := by
  change fourEdges normalizedInnerFloor normalizedUpperCentral (normalizedInnerCeiling s) normalizedLowerCentral p ∈ boundary
  unfold fourEdges
  split_ifs with ht0 ht1 hu0
  · exact Or.inl rfl
  · have hc : normalizedInnerCeiling s p.val.1 ∈ uBoundary := (range_normalizedInnerCeiling s) ▸ ⟨p.val.1,rfl⟩
    rcases hc with h | h | h
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · exact Or.inl rfl
  · exact Or.inl rfl

def innerBoundaryMap (s : Bool) : C(boundary,boundary) :=
  ⟨fun p => ⟨innerPerimeterMap s p,innerPerimeterMap_mem_boundary s p⟩,
    (innerPerimeterMap s).continuous.subtype_mk _⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
