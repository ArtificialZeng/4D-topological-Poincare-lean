import B7TwoPointGroupoids
import B7OriginalPositiveFaceCover
import B7VerticalEndRelation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7Based

open B7PositiveRoot B7PositiveFaceCover
open B7Roof (sign positiveFace)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

private def markedObject {Y : Type} [TopologicalSpace Y] {A : Set Y}
    (x : Y) (hx : x ∈ A) : FundamentalGroupoidOn Y A :=
  ⟨FundamentalGroupoid.mk x, (Subgroupoid.mem_full_objs_iff _).mpr hx⟩

private def chosenMarks {Y : Type} [TopologicalSpace Y] (A : Set Y)
    (p : Bool → Y) (h : A = range p) (hi : Function.Injective p) :
    TwoPoints (FundamentalGroupoidOn Y A) where
  point e := markedObject (p e) (h.symm ▸ mem_range_self e)
  injective := by
    intro e d he
    apply hi
    exact congrArg (fun z : FundamentalGroupoidOn Y A => z.val.as) he
  surjective := by
    intro x
    have hx := (Subgroupoid.mem_full_objs_iff _).mp x.2
    change x.val.as ∈ A at hx
    have hr : x.val.as ∈ range p := h ▸ hx
    obtain ⟨e,he⟩ := hr
    exact ⟨e, Subtype.ext (congrArg FundamentalGroupoid.mk he)⟩

def selectedClass {Y : Type} [TopologicalSpace Y] {A : Set Y}
    {x y : FundamentalGroupoidOn Y A} (p : Path x.val.as y.val.as) : x ⟶ y :=
  ⟨markedPathClass p, (Subgroupoid.mem_full_iff _).mpr
    ⟨(Subgroupoid.mem_full_objs_iff _).mp x.2,(Subgroupoid.mem_full_objs_iff _).mp y.2⟩⟩

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

abbrev spaceX := ↥(positiveFace Q)
abbrev spaceU := ↥(roofU Q k)
abbrev spaceV := ↥(roofV Q k)
abbrev spaceW := ↥(roofU Q k ∩ roofV Q k)

abbrev X := FundamentalGroupoidOn (spaceX Q) (roofMarks Q k)
abbrev L := FundamentalGroupoidOn (spaceU Q k) (selectedIn (roofMarks Q k) (roofU Q k))
abbrev R := FundamentalGroupoidOn (spaceV Q k) (selectedIn (roofMarks Q k) (roofV Q k))
abbrev W := FundamentalGroupoidOn (spaceW Q k) (selectedIn (roofMarks Q k) (roofU Q k ∩ roofV Q k))

def uMark (e : Bool) : spaceU Q k := roofUHomeo Q k (objectU (sign Q) k e)
def vMark (e : Bool) : spaceV Q k := roofVHomeo Q k (objectV (sign Q) k e)
def wMark (e : Bool) : spaceW Q k := roofWHomeo Q k (objectW (sign Q) k e)

private theorem mark_injective : Function.Injective (roofObject Q k) := by
  intro e d h
  cases e <;> cases d
  · rfl
  · exact (roofObject_ne Q k h).elim
  · exact (roofObject_ne Q k h.symm).elim
  · rfl

private theorem selected_eq_range (B : Set (spaceX Q)) (p : Bool → B)
    (hp : ∀ e, (p e).val = roofObject Q k e) :
    selectedIn (roofMarks Q k) B = range p := by
  ext x
  change x.val ∈ roofMarks Q k ↔ _
  rw [roofMarks_eq]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e,Subtype.ext ((hp e).trans he)⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,(hp e).symm⟩

private theorem submarks_injective (B : Set (spaceX Q)) (p : Bool → B)
    (hp : ∀ e, (p e).val = roofObject Q k e) : Function.Injective p := by
  intro e d he
  apply mark_injective Q k
  exact (hp e).symm.trans ((congrArg Subtype.val he).trans (hp d))

def pointsX : TwoPoints (X Q k) := chosenMarks _ _ (roofMarks_eq Q k) (mark_injective Q k)
def pointsL : TwoPoints (L Q k) := chosenMarks _ (uMark Q k)
  (selected_eq_range Q k _ _ (fun _ => rfl)) (submarks_injective Q k _ _ (fun _ => rfl))
def pointsR : TwoPoints (R Q k) := chosenMarks _ (vMark Q k)
  (selected_eq_range Q k _ _ (fun _ => rfl)) (submarks_injective Q k _ _ (fun _ => rfl))
def pointsW : TwoPoints (W Q k) := chosenMarks _ (wMark Q k)
  (selected_eq_range Q k _ _ (fun _ => rfl)) (submarks_injective Q k _ _ (fun _ => rfl))

abbrev pX := (pointsX Q k).point
abbrev pL := (pointsL Q k).point
abbrev pR := (pointsR Q k).point
abbrev pW := (pointsW Q k).point

abbrev wL : W Q k ⥤ L Q k := selectedInterToLeft (roofMarks Q k) (roofU Q k) (roofV Q k)
abbrev wR : W Q k ⥤ R Q k := selectedInterToRight (roofMarks Q k) (roofU Q k) (roofV Q k)
abbrev lX : L Q k ⥤ X Q k := selectedLeftToAmbient (roofMarks Q k) (roofU Q k)
abbrev rX : R Q k ⥤ X Q k := selectedRightToAmbient (roofMarks Q k) (roofV Q k)

theorem wL_obj (e : Bool) : (wL Q k).obj (pW Q k e) = pL Q k e := rfl
theorem wR_obj (e : Bool) : (wR Q k).obj (pW Q k e) = pR Q k e := rfl
theorem lX_obj (e : Bool) : (lX Q k).obj (pL Q k e) = pX Q k e := rfl
theorem rX_obj (e : Bool) : (rX Q k).obj (pR Q k e) = pX Q k e := rfl

def uArrow : pL Q k false ⟶ pL Q k true := selectedClass (roofNativeUWhisker Q k)

theorem noCross (e d : Bool) (h : e ≠ d) (f : pW Q k e ⟶ pW Q k d) : False := by
  have hj : Joined (wMark Q k e) (wMark Q k d) := by
    obtain ⟨p,hp⟩ := Quotient.mk_surjective f.val
    exact ⟨p⟩
  cases e <;> cases d
  · exact h rfl
  · exact roofOverlap_marks_not_joined Q k hj
  · exact roofOverlap_marks_not_joined Q k hj.symm
  · exact h rfl

theorem single_ext_overlap {G : Type} [Group G] (F D : W Q k ⥤ SingleObj G)
    (h : ∀ e (f : End (pW Q k e)), readEnd F (pW Q k e) f = readEnd D (pW Q k e) f) :
    F = D := by
  apply singleFunctor_ext
  intro x y f
  obtain ⟨e,rfl⟩ := (pointsW Q k).surjective x
  obtain ⟨d,rfl⟩ := (pointsW Q k).surjective y
  by_cases he : e = d
  · subst d
    exact h e (End.of f)
  · exact (noCross Q k e d he f).elim

end Poincare4D.B7Based
