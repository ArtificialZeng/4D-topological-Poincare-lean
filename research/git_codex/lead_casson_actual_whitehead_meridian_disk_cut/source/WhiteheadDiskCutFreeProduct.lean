import WhiteheadDiskCutGroupoids
import Mathlib.GroupTheory.CoprodI

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology CategoryTheory
open DifferentialGeometry.Topology.VanKampen
open Poincare4D.B7Based
open ActualSignedRamifiedDesignBridge (Parameters)

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)
variable (h : Joined (markU c false) (markU c true))

private abbrev leftTrack := (pointsL c).track (uArrow c h)
private abbrev rightTrack := (pointsR c).track (vArrow c)
private abbrev parentTrack := (pointsX c).track ((lX c).map (uArrow c h))

section Universal
variable {G : Type} [Group G]

private def leftFunctor (f : CutGroup c →* G) : L c ⥤ SingleObj G :=
  singleExtend (leftTrack c h) f (fun _ => 1)

private def rightFunctor (t : G) : R c ⥤ SingleObj G :=
  singleExtend (rightTrack c) 1 ((pointsR c).weight t)

private theorem readLeftBase (f : CutGroup c →* G) :
    readEnd (leftFunctor c h f) (pL c false) = f :=
  readEnd_extension _ _ _ (TwoPoints.track_false _ _) rfl

private theorem readLeftTrack (f : CutGroup c →* G) :
    readHom (leftFunctor c h f) (uArrow c h) = 1 := by
  simpa only [leftFunctor, TwoPoints.track_true] using read_track (leftTrack c h) f (fun _ => 1)
    (TwoPoints.track_false _ _) rfl (pL c true)

private theorem readRightTrack (t : G) : readHom (rightFunctor c t) (vArrow c) = t := by
  simpa only [rightFunctor, TwoPoints.track_true, TwoPoints.weight_true] using
    read_track (rightTrack c) (1 : End (pR c false) →* G) ((pointsR c).weight t)
      (TwoPoints.track_false _ _) (TwoPoints.weight_false _ _) (pR c true)

private theorem compatible (f : CutGroup c →* G) (t : G) :
    wL c ⋙ leftFunctor c h f = wR c ⋙ rightFunctor c t := by
  apply singleFunctor_ext
  intro x y g
  obtain ⟨b,rfl⟩ := (pointsW c).surjective x
  obtain ⟨b',rfl⟩ := (pointsW c).surjective y
  by_cases he : b = b'
  · subst b'
    rw [overlap_id_only c b g,readHom_id,readHom_id]
  · exact (overlap_no_arrow c b b' he g).elim

private def descend (f : CutGroup c →* G) (t : G) : X c ⥤ SingleObj G :=
  (markedPushout c h).desc (W := Grpd.of (SingleObj G))
    (leftFunctor c h f) (rightFunctor c t) (compatible c h f t)

private theorem descend_left (f : CutGroup c →* G) (t : G) :
    lX c ⋙ descend c h f t = leftFunctor c h f :=
  (markedPushout c h).inl_desc _ _ _

private theorem descend_right (f : CutGroup c →* G) (t : G) :
    rX c ⋙ descend c h f t = rightFunctor c t :=
  (markedPushout c h).inr_desc _ _ _

private theorem descend_base (f : CutGroup c →* G) (t : G) :
    (readEnd (descend c h f t) (pX c false)).comp (includeCut c) = f := by
  change readEnd (lX c ⋙ descend c h f t) (pL c false) = f
  rw [descend_left,readLeftBase]

private theorem descend_crossing (f : CutGroup c →* G) (t : G) :
    readEnd (descend c h f t) (pX c false) (crossingLoop c h) = t := by
  change readHom (descend c h f t) ((rX c).map (vArrow c) ≫
    Groupoid.inv ((lX c).map (uArrow c h))) = t
  rw [readHom_comp,Groupoid.inv_eq_inv,readHom_inv]
  change (readHom (lX c ⋙ descend c h f t) (uArrow c h))⁻¹ *
    readHom (rX c ⋙ descend c h f t) (vArrow c) = t
  rw [descend_left,descend_right,readLeftTrack,readRightTrack,inv_one,one_mul]

private def baseFunctor (f : ParentGroup c →* G) : X c ⥤ SingleObj G :=
  singleExtend (parentTrack c h) f (fun _ => 1)

private theorem baseFunctor_base (f : ParentGroup c →* G) :
    readEnd (baseFunctor c h f) (pX c false) = f :=
  readEnd_extension _ _ _ (TwoPoints.track_false _ _) rfl

private theorem baseFunctor_left (f : ParentGroup c →* G) :
    lX c ⋙ baseFunctor c h f = leftFunctor c h (f.comp (includeCut c)) := by
  apply singleFunctor_ext_two (pointsL c) (uArrow c h)
  · rw [readLeftBase]
    change (readEnd (baseFunctor c h f) (pX c false)).comp (includeCut c) = _
    rw [baseFunctor_base]
  · rw [readLeftTrack]
    change readHom (baseFunctor c h f) ((lX c).map (uArrow c h)) = 1
    simpa only [baseFunctor, TwoPoints.track_true] using read_track (parentTrack c h) f (fun _ => 1)
      (TwoPoints.track_false _ _) rfl (pX c true)

private theorem baseFunctor_right (f : ParentGroup c →* G) :
    rX c ⋙ baseFunctor c h f = rightFunctor c (f (crossingLoop c h)) := by
  apply singleFunctor_ext_two (pointsR c) (vArrow c)
  · ext g
    have hg : g = 1 := End.ext (collar_id_only c false g.asHom)
    rw [hg,map_one,map_one]
  · rw [readRightTrack]
    change 1 * f (normalized (parentTrack c h) ((rX c).map (vArrow c))) * (1 : G)⁻¹ = _
    simp only [one_mul, inv_one, mul_one]
    apply congrArg f
    apply End.ext
    change (parentTrack c h (pX c false)) ≫ (rX c).map (vArrow c) ≫
      inv (parentTrack c h (pX c true)) = _
    simp [crossingLoop,Groupoid.inv_eq_inv]

/-- The actual two-object pushout gives a freely chosen homomorphism on the cut
group and a freely chosen value for the loop crossing through the collar. -/
theorem parent_hom_ext (f g : ParentGroup c →* G)
    (hf : f.comp (includeCut c) = g.comp (includeCut c))
    (ht : f (crossingLoop c h) = g (crossingLoop c h)) : f = g := by
  have he : baseFunctor c h f = baseFunctor c h g := (markedPushout c h).hom_ext
    (W := Grpd.of (SingleObj G)) (k := baseFunctor c h f) (l := baseFunctor c h g)
    (by change lX c ⋙ baseFunctor c h f = lX c ⋙ baseFunctor c h g
        rw [baseFunctor_left,baseFunctor_left,hf])
    (by change rX c ⋙ baseFunctor c h f = rX c ⋙ baseFunctor c h g
        rw [baseFunctor_right,baseFunctor_right,ht])
  rw [← baseFunctor_base c h f,← baseFunctor_base c h g,he]

end Universal

abbrev Factors : Bool → Type
  | false => CutGroup c
  | true => Multiplicative ℤ

instance (i : Bool) : Group (Factors c i) :=
  match i with
  | false => inferInstanceAs (Group (CutGroup c))
  | true => inferInstanceAs (Group (Multiplicative ℤ))

abbrev FreeProduct := Monoid.CoprodI (Factors c)

def cutFactor : CutGroup c →* FreeProduct c := Monoid.CoprodI.of (M := Factors c) (i := false)
def integerFactor : Multiplicative ℤ →* FreeProduct c := Monoid.CoprodI.of (M := Factors c) (i := true)

private def zpowHom {G : Type} [Group G] (t : G) : Multiplicative ℤ →* G where
  toFun n := t ^ n.toAdd
  map_one' := zpow_zero _
  map_mul' x y := zpow_add _ x.toAdd y.toAdd

private def factorsToParent (i : Bool) : Factors c i →* ParentGroup c :=
  match i with
  | false => includeCut c
  | true => zpowHom (crossingLoop c h)

def freeToParent : FreeProduct c →* ParentGroup c :=
  Monoid.CoprodI.lift (factorsToParent c h)

def parentToFree : ParentGroup c →* FreeProduct c :=
  readEnd (descend c h (cutFactor c) (integerFactor c (Multiplicative.ofAdd 1))) (pX c false)

theorem parentToFree_inclusion :
    (parentToFree c h).comp (includeCut c) = cutFactor c := descend_base c h _ _

theorem parentToFree_crossing :
    parentToFree c h (crossingLoop c h) = integerFactor c (Multiplicative.ofAdd 1) :=
  descend_crossing c h _ _

theorem freeToParent_cut (x : CutGroup c) :
    freeToParent c h (cutFactor c x) = includeCut c x := Monoid.CoprodI.lift_of (factorsToParent c h) (i := false) x

theorem freeToParent_int (n : ℤ) :
    freeToParent c h (integerFactor c (Multiplicative.ofAdd n)) = crossingLoop c h ^ n :=
  Monoid.CoprodI.lift_of (factorsToParent c h) (i := true) (Multiplicative.ofAdd n)

private theorem orbit_one (n : ℤ) :
    Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
  apply Multiplicative.toAdd.injective
  change n = n * 1
  exact (mul_one n).symm

/-- The group read at the actual ambient basepoint is the free product of
the actual cut vertex group and one infinite cyclic factor. -/
def parentFreeProduct : ParentGroup c ≃* FreeProduct c where
  toFun := parentToFree c h
  invFun := freeToParent c h
  map_mul' := map_mul (parentToFree c h)
  left_inv x := by
    have he : (freeToParent c h).comp (parentToFree c h) = MonoidHom.id _ := by
      apply parent_hom_ext c h
      · apply MonoidHom.ext
        intro x
        change freeToParent c h (parentToFree c h (includeCut c x)) = includeCut c x
        rw [show parentToFree c h (includeCut c x) = cutFactor c x from
          DFunLike.congr_fun (parentToFree_inclusion c h) x, freeToParent_cut]
      · change freeToParent c h (parentToFree c h (crossingLoop c h)) = crossingLoop c h
        rw [parentToFree_crossing,freeToParent_int,zpow_one]
    exact DFunLike.congr_fun he x
  right_inv x := by
    have he : (parentToFree c h).comp (freeToParent c h) = MonoidHom.id _ := by
      apply Monoid.CoprodI.ext_hom
      intro i
      cases i
      · apply MonoidHom.ext
        intro x
        change parentToFree c h (freeToParent c h (cutFactor c x)) = cutFactor c x
        rw [freeToParent_cut]
        exact DFunLike.congr_fun (parentToFree_inclusion c h) x
      · apply MonoidHom.ext
        intro n
        change parentToFree c h (freeToParent c h (integerFactor c (Multiplicative.ofAdd n.toAdd))) =
          integerFactor c (Multiplicative.ofAdd n.toAdd)
        rw [freeToParent_int,map_zpow,parentToFree_crossing,← map_zpow,← orbit_one]
    exact DFunLike.congr_fun he x

/-- A nonidentity left letter and the positive generator produce distinct
reduced two-letter words in the two possible orders. -/
theorem factors_do_not_commute (x : CutGroup c) (hx : x ≠ 1) :
    cutFactor c x * integerFactor c (Multiplicative.ofAdd 1) ≠
      integerFactor c (Multiplicative.ofAdd 1) * cutFactor c x := by
  classical
  let z : Factors c true := Multiplicative.ofAdd 1
  have hz : z ≠ 1 := by
    intro he
    have h01 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd he
    norm_num at h01
  let wx := Monoid.CoprodI.Word.cons (M := Factors c) (i := false) x Monoid.CoprodI.Word.empty (by intro he; cases he) hx
  let wz := Monoid.CoprodI.Word.cons (M := Factors c) (i := true) z Monoid.CoprodI.Word.empty (by intro he; cases he) hz
  have hwx : wx.fstIdx = some false := Monoid.CoprodI.Word.fstIdx_cons _ _ _ _
  have hwz : wz.fstIdx = some true := Monoid.CoprodI.Word.fstIdx_cons _ _ _ _
  let wxz := Monoid.CoprodI.Word.cons (M := Factors c) (i := false) x wz (by rw [hwz]; decide) hx
  let wzx := Monoid.CoprodI.Word.cons (M := Factors c) (i := true) z wx (by rw [hwx]; decide) hz
  intro he
  have he' : wxz.prod = wzx.prod := by
    dsimp only [wxz,wzx,wx,wz]
    rw [Monoid.CoprodI.Word.prod_cons,Monoid.CoprodI.Word.prod_cons,
      Monoid.CoprodI.Word.prod_cons,Monoid.CoprodI.Word.prod_cons,
      Monoid.CoprodI.Word.prod_empty,mul_one,mul_one]
    exact he
  let _ : ∀ i, DecidableEq (Factors c i) := fun _ => Classical.decEq _
  have he'' : wxz = wzx := (Monoid.CoprodI.Word.equiv (M := Factors c)).symm.injective he'
  have hn := congrArg (fun w : Monoid.CoprodI.Word (Factors c) => w.fstIdx) he''
  change wxz.fstIdx = wzx.fstIdx at hn
  rw [show wxz.fstIdx = some false from Monoid.CoprodI.Word.fstIdx_cons _ _ _ _,
    show wzx.fstIdx = some true from Monoid.CoprodI.Word.fstIdx_cons _ _ _ _] at hn
  contradiction

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
