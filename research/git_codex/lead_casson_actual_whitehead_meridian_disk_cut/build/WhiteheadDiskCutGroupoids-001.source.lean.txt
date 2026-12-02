import WhiteheadDiskCutOverlap
import B7TwoPointGroupoids

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology CategoryTheory
open DifferentialGeometry.Topology.VanKampen
open Poincare4D.B7Based
open ActualSignedRamifiedDesignBridge (Parameters)

private def choosePoints {Y : Type} [TopologicalSpace Y] {A : Set Y}
    (p : Bool → Y) (h : A = range p) (hi : Function.Injective p) :
    TwoPoints (FundamentalGroupoidOn Y A) where
  point b := ⟨FundamentalGroupoid.mk (p b),
    (Subgroupoid.mem_full_objs_iff _).mpr (h.symm ▸ mem_range_self b)⟩
  injective := by
    intro b b' he
    apply hi
    exact congrArg (fun z : FundamentalGroupoidOn Y A => z.val.as) he
  surjective := by
    intro x
    have hx := (Subgroupoid.mem_full_objs_iff _).mp x.2
    change x.val.as ∈ A at hx
    have hr : x.val.as ∈ range p := h ▸ hx
    obtain ⟨b,hb⟩ := hr
    exact ⟨b, Subtype.ext (congrArg FundamentalGroupoid.mk hb)⟩

private def selectedClass {Y : Type} [TopologicalSpace Y] {A : Set Y}
    {x y : FundamentalGroupoidOn Y A} (p : Path x.val.as y.val.as) : x ⟶ y :=
  ⟨⟦p⟧, (Subgroupoid.mem_full_iff _).mpr
    ⟨(Subgroupoid.mem_full_objs_iff _).mp x.2,(Subgroupoid.mem_full_objs_iff _).mp y.2⟩⟩

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

def marks : Set Parameters := range (mark c)

private theorem selected_eq_range {B : Set Parameters} (p : Bool → B)
    (hp : ∀ b, (p b).val = mark c b) : selectedIn (marks c) B = range p := by
  ext x
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext ((hp b).trans hb)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,(hp b).symm⟩

private theorem submarks_injective {B : Set Parameters} (p : Bool → B)
    (hp : ∀ b, (p b).val = mark c b) : Function.Injective p := by
  intro b b' h
  exact mark_injective c ((hp b).symm.trans ((congrArg Subtype.val h).trans (hp b')))

abbrev X := FundamentalGroupoidOn Parameters (marks c)
abbrev L := FundamentalGroupoidOn (complement d) (selectedIn (marks c) (complement d))
abbrev R := FundamentalGroupoidOn (collar c) (selectedIn (marks c) (collar c))
abbrev W := FundamentalGroupoidOn (overlap c) (selectedIn (marks c) (overlap c))

def pointsX : TwoPoints (X c) := choosePoints _ rfl (mark_injective c)
def pointsL : TwoPoints (L c) := choosePoints _ (selected_eq_range c (markU c) (fun _ => rfl))
  (submarks_injective c (markU c) (fun _ => rfl))
def pointsR : TwoPoints (R c) := choosePoints _ (selected_eq_range c (markV c) (fun _ => rfl))
  (submarks_injective c (markV c) (fun _ => rfl))
def pointsW : TwoPoints (W c) := choosePoints _ (selected_eq_range c (markW c) (fun _ => rfl))
  (submarks_injective c (markW c) (fun _ => rfl))

abbrev pX := (pointsX c).point
abbrev pL := (pointsL c).point
abbrev pR := (pointsR c).point
abbrev pW := (pointsW c).point

abbrev wL : W c ⥤ L c := selectedInterToLeft (marks c) (complement d) (collar c)
abbrev wR : W c ⥤ R c := selectedInterToRight (marks c) (complement d) (collar c)
abbrev lX : L c ⥤ X c := selectedLeftToAmbient (marks c) (complement d)
abbrev rX : R c ⥤ X c := selectedRightToAmbient (marks c) (collar c)

theorem overlap_id_only (b : Bool) (f : pW c b ⟶ pW c b) : f = 𝟙 _ := by
  apply Subtype.ext
  change f.val = ⟦Path.refl (markW c b)⟧
  obtain ⟨p,hp⟩ := Quotient.mk_surjective f.val
  exact hp.symm.trans (Quotient.sound (overlap_loop_null c b p))

theorem overlap_no_arrow (b b' : Bool) (h : b ≠ b')
    (f : pW c b ⟶ pW c b') : False := by
  obtain ⟨p,_⟩ := Quotient.mk_surjective f.val
  exact no_cross c b b' h ⟨p⟩

theorem collar_id_only (b : Bool) (f : pR c b ⟶ pR c b) : f = 𝟙 _ := by
  let := collar_simplyConnected c
  apply Subtype.ext
  exact Subsingleton.elim (α := Path.Homotopic.Quotient (markV c b) (markV c b)) _ _

theorem markedPushout (h : Joined (markU c false) (markU c true)) :
    selectedGroupoidSquareIsPushoutStatement (marks c) (complement d) (collar c) := by
  let := complement_pathConnected c h
  let := collar_simplyConnected c
  apply seifertVanKampenOn _ _ _ complement_isOpen (collar_isOpen c) (cover c)
  · intro x
    exact ⟨markU c false,mem_range_self false,PathConnectedSpace.joined _ x⟩
  · intro x
    exact ⟨markV c false,mem_range_self false,PathConnectedSpace.joined _ x⟩
  · intro x
    obtain ⟨b,hb⟩ := side_joined c x
    exact ⟨markW c b,mem_range_self b,hb⟩

def uArrow (h : Joined (markU c false) (markU c true)) : pL c false ⟶ pL c true :=
  selectedClass h.somePath

def vArrow : pR c false ⟶ pR c true :=
  let _ := collar_simplyConnected c
  selectedClass (PathConnectedSpace.somePath (markV c false) (markV c true))

abbrev CutGroup := End (pL c false)
abbrev ParentGroup := End (pX c false)

def includeCut : CutGroup c →* ParentGroup c := (lX c).mapEnd (pL c false)

def crossingLoop (h : Joined (markU c false) (markU c true)) : ParentGroup c :=
  End.of ((rX c).map (vArrow c) ≫ Groupoid.inv ((lX c).map (uArrow c h)))

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
