import HandleCompactGeometry
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem compact_central_invariant (hA : AdmissibleDesign P θ) {x y : ClosedHandle}
    (h : compactHandleRel P θ x y) : x ∈ centralClosed ↔ y ∈ centralClosed := by
  rcases h with rfl | ⟨hx,hy⟩ | ⟨X,Y,h,rfl,rfl⟩
  · rfl
  · exact iff_of_true hx hy
  · rw [closedChart_central,closedChart_central]
    exact minus_end_invariant hA h (by simp)

theorem compact_rel_trans (hA : AdmissibleDesign P θ) {x y z : ClosedHandle}
    (hxy : compactHandleRel P θ x y) (hyz : compactHandleRel P θ y z) : compactHandleRel P θ x z := by
  rcases hxy with rfl | hc | ⟨X,Y,hXY,rfl,rfl⟩
  · exact hyz
  · exact Or.inr (Or.inl ⟨hc.1,(compact_central_invariant hA hyz).1 hc.2⟩)
  · rcases hyz with hz | hc | ⟨Y',Z,hYZ,he,rfl⟩
    · exact Or.inr (Or.inr ⟨X,Y,hXY,rfl,hz.symm⟩)
    · exact Or.inr (Or.inl ⟨(compact_central_invariant hA (Or.inr (Or.inr ⟨X,Y,hXY,rfl,rfl⟩))).2 hc.1,hc.2⟩)
    · have heq := closedChart_injective he
      subst Y'
      exact Or.inr (Or.inr ⟨X,Z,.trans _ _ _ hXY hYZ,rfl,rfl⟩)

theorem compact_rel_symm {x y : ClosedHandle} (h : compactHandleRel P θ x y) : compactHandleRel P θ y x := by
  rcases h with he | ⟨hx,hy⟩ | ⟨X,Y,h,hx,hy⟩
  · exact Or.inl he.symm
  · exact Or.inr (Or.inl ⟨hy,hx⟩)
  · exact Or.inr (Or.inr ⟨Y,X,.symm _ _ h,hy,hx⟩)

theorem compact_rel_eqvGen (hA : AdmissibleDesign P θ) (x y : ClosedHandle) :
    Relation.EqvGen (compactHandleRel P θ) x y ↔ compactHandleRel P θ x y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact h
    | refl x => exact Or.inl rfl
    | symm x y h ih => exact compact_rel_symm ih
    | trans x y z hxy hyz ihxy ihyz => exact compact_rel_trans hA ihxy ihyz
  · exact .rel _ _

theorem compact_retained_invariant (hA : AdmissibleDesign P θ) {x y : ClosedHandle}
    (h : compactHandleRel P θ x y) : x ∈ retainedClosed ↔ y ∈ retainedClosed := by
  rcases h with rfl | ⟨hx,hy⟩ | ⟨X,Y,h,rfl,rfl⟩
  · rfl
  · exact iff_of_true (hx.2.trans_lt (by norm_num)) (hy.2.trans_lt (by norm_num))
  · rw [closedChart_retained,closedChart_retained]
    have he : (X : Ambient).2.1 = 1 ↔ (Y : Ambient).2.1 = 1 := minus_end_invariant hA h (by simp)
    have hx := X.2.1.2
    have hy := Y.2.1.2
    constructor <;> intro hh <;> by_contra hc
    · have hY : (Y : Ambient).2.1 = 1 := by linarith
      have := he.2 hY; linarith
    · have hX : (X : Ambient).2.1 = 1 := by linarith
      have := he.1 hX; linarith

def intoClosed (x : Handle) : ClosedHandle := ⟨x,x.2.1,x.2.2.le⟩

theorem intoClosed_injective : Function.Injective intoClosed := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ClosedHandle => (z : ℂ × ℂ)) h)

theorem continuous_intoClosed : Continuous intoClosed := continuous_subtype_val.subtype_mk _

def retainedHomeo : Handle ≃ₜ ↥retainedClosed where
  toFun x := ⟨intoClosed x,x.2.2⟩
  invFun x := ⟨(x.1 : ℂ × ℂ),x.1.2.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_intoClosed.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem compact_rel_on_handle (hA : AdmissibleDesign P θ) (x y : Handle) :
    compactHandleRel P θ (intoClosed x) (intoClosed y) ↔ HandleAlphaRel P θ x y := by
  constructor
  · rintro (he | hc | ⟨X,Y,hXY,hx,hy⟩)
    · have he' := intoClosed_injective he; subst y; exact .refl _
    · exact .rel _ _ (Or.inr hc)
    · by_cases hz : (X : Ambient).2.1 = 0
      · have hz' := (minus_end_invariant hA hXY (t := 0) (by simp)).1 hz
        have hc : intoClosed x ∈ centralClosed := hx ▸ (closedChart_central X).2 hz
        have hc' : intoClosed y ∈ centralClosed := hy ▸ (closedChart_central Y).2 hz'
        exact .rel _ _ (Or.inr ⟨hc,hc'⟩)
      · have hX0 : 0 < (X : Ambient).2.1 := lt_of_le_of_ne X.2.1.1 (Ne.symm hz)
        have hX1 : (X : Ambient).2.1 < 1 := (closedChart_retained X).1 (hx ▸ x.2.2)
        have hY := (minus_inside_invariant hA hXY).1 ⟨hX0,hX1⟩
        let X' : Annular := ⟨X,hX0,hX1,X.2.2.trans_lt (by norm_num)⟩
        let Y' : Annular := ⟨Y,hY.1,hY.2,Y.2.2.trans_lt (by norm_num)⟩
        exact .rel _ _ (Or.inl ⟨X',Y',hXY,Subtype.ext (congrArg (fun z : ClosedHandle => (z : ℂ × ℂ)) hx),Subtype.ext (congrArg (fun z : ClosedHandle => (z : ℂ × ℂ)) hy)⟩)
  · intro h
    rcases class_shape P θ h with rfl | ⟨X,Y,hXY,rfl,rfl⟩ | hc
    · exact Or.inl rfl
    · by_cases he : (X : Ambient) = (Y : Ambient)
      · exact Or.inl (congrArg (intoClosed ∘ chart) (Subtype.ext he))
      · have hs := admissible_support hA hXY he
        let X' : EndCylinder := ⟨X,⟨X.2.1.le,X.2.2.1.le⟩,hs.1.2.le⟩
        let Y' : EndCylinder := ⟨Y,⟨Y.2.1.le,Y.2.2.1.le⟩,hs.2.2.le⟩
        exact Or.inr (Or.inr ⟨X',Y',hXY,rfl,rfl⟩)
    · exact Or.inr (Or.inl hc)

end Poincare4D.IdealHandleModel
