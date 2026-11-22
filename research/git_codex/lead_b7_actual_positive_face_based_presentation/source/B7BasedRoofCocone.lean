import B7BasedVerticalPaths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory
namespace Poincare4D.B7Based
open B7PositiveFaceCover
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

private theorem arrow_normalize {C : Type} [Groupoid C] (m : TwoPoints C)
    (a b : m.point false ⟶ m.point true) :
    normalized (m.track a) b = End.of (b ≫ Groupoid.inv a) := by
  apply End.ext
  change (m.track a (m.point false)) ≫ b ≫ inv (m.track a (m.point true)) =
    b ≫ Groupoid.inv a
  simp [Groupoid.inv_eq_inv]

private theorem readHom_ginv {C G : Type} [Groupoid C] [Group G] (F : C ⥤ SingleObj G)
    {x y : C} (f : x ⟶ y) : readHom F (Groupoid.inv f) = (readHom F f)⁻¹ := by
  rw [Groupoid.inv_eq_inv,readHom_inv]

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

abbrev leftTrack := (pointsL Q k).track (uArrow Q k)
abbrev rightTrack := (pointsR Q k).track (vArrow Q k)
abbrev ambientTrack := (pointsX Q k).track ((lX Q k).map (uArrow Q k))

abbrev A := End (pL Q k false)
abbrev B := End (pR Q k false)
abbrev P := End (pX Q k false)

def leftEndMap (e : Bool) : End (pW Q k e) →* A Q k where
  toFun f := normalized (leftTrack Q k) ((wL Q k).map f.asHom)
  map_one' := by change normalized _ ((wL Q k).map (𝟙 _)) = _; simp
  map_mul' f g := by change normalized _ ((wL Q k).map (g.asHom ≫ f.asHom)) = _; simp

def rightEndMap (e : Bool) : End (pW Q k e) →* B Q k where
  toFun f := normalized (rightTrack Q k) ((wR Q k).map f.asHom)
  map_one' := by change normalized _ ((wR Q k).map (𝟙 _)) = _; simp
  map_mul' f g := by change normalized _ ((wR Q k).map (g.asHom ≫ f.asHom)) = _; simp

def ambientLeft : A Q k →* P Q k :=
  (lX Q k).mapEnd (pL Q k false)

def ambientRight : B Q k →* P Q k :=
  (rX Q k).mapEnd (pR Q k false)

/-- Traverse the cut vertical path, then return by the original native left whisker. -/
def stableLoop : P Q k :=
  End.of ((rX Q k).map (vArrow Q k) ≫ Groupoid.inv ((lX Q k).map (uArrow Q k)))

variable {G : Type} [Group G]

def endWeight (t : G) (e : Bool) : G := if e then t else 1

def leftCocone (f : A Q k →* G) : L Q k ⥤ SingleObj G :=
  singleExtend (leftTrack Q k) f (fun _ => 1)

def rightCocone (g : B Q k →* G) (t : G) : R Q k ⥤ SingleObj G :=
  singleExtend (rightTrack Q k) g ((pointsR Q k).weight t)

def EndRelations (f : A Q k →* G) (g : B Q k →* G) (t : G) : Prop :=
  ∀ e (x : End (pW Q k e)),
    f (leftEndMap Q k e x) = endWeight t e * g (rightEndMap Q k e x) * (endWeight t e)⁻¹

theorem compatible_iff (f : A Q k →* G) (g : B Q k →* G) (t : G) :
    (wL Q k ⋙ leftCocone Q k f = wR Q k ⋙ rightCocone Q k g t) ↔ EndRelations Q k f g t := by
  have hl (e : Bool) (x : End (pW Q k e)) :
      readHom (wL Q k ⋙ leftCocone Q k f) x.asHom = f (leftEndMap Q k e x) := by
    change 1 * f (leftEndMap Q k e x) * (1 : G)⁻¹ = _
    simp
  have hr (e : Bool) (x : End (pW Q k e)) :
      readHom (wR Q k ⋙ rightCocone Q k g t) x.asHom =
        endWeight t e * g (rightEndMap Q k e x) * (endWeight t e)⁻¹ := by
    change (pointsR Q k).weight t (pR Q k e) * g (rightEndMap Q k e x) *
      ((pointsR Q k).weight t (pR Q k e))⁻¹ = _
    cases e <;> simp [endWeight]
  constructor
  · intro h e x
    rw [← hl,← hr,h]
  · intro h
    apply single_ext_overlap
    intro e x
    exact (hl e x).trans ((h e x).trans (hr e x).symm)

def descend (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) : X Q k ⥤ SingleObj G :=
  (roofMarkedPushout Q k).desc (W := Grpd.of (SingleObj G)) (leftCocone Q k f) (rightCocone Q k g t)
    ((compatible_iff Q k f g t).mpr h)

theorem descend_left (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) : lX Q k ⋙ descend Q k f g t h = leftCocone Q k f :=
  (roofMarkedPushout Q k).inl_desc _ _ _

theorem descend_right (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) : rX Q k ⋙ descend Q k f g t h = rightCocone Q k g t :=
  (roofMarkedPushout Q k).inr_desc _ _ _

theorem descend_unique (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) (F : X Q k ⥤ SingleObj G)
    (hl : lX Q k ⋙ F = leftCocone Q k f) (hr : rX Q k ⋙ F = rightCocone Q k g t) :
    F = descend Q k f g t h :=
  (roofMarkedPushout Q k).hom_ext (W := Grpd.of (SingleObj G))
    (k := F) (l := descend Q k f g t h)
    (hl.trans (descend_left Q k f g t h).symm)
    (hr.trans (descend_right Q k f g t h).symm)

theorem read_leftCocone (f : A Q k →* G) :
    readEnd (leftCocone Q k f) (pL Q k false) = f :=
  readEnd_extension _ _ _ (TwoPoints.track_false _ _) rfl

theorem read_rightCocone (g : B Q k →* G) (t : G) :
    readEnd (rightCocone Q k g t) (pR Q k false) = g :=
  readEnd_extension _ _ _ (TwoPoints.track_false _ _) (TwoPoints.weight_false _ _)

theorem read_uArrow (f : A Q k →* G) : readHom (leftCocone Q k f) (uArrow Q k) = 1 := by
  have h := read_track (leftTrack Q k) f (fun _ => 1) (TwoPoints.track_false _ _) rfl (pL Q k true)
  rw [show leftTrack Q k (pL Q k true) = uArrow Q k from TwoPoints.track_true _ _] at h
  exact h

theorem read_vArrow (g : B Q k →* G) (t : G) :
    readHom (rightCocone Q k g t) (vArrow Q k) = t := by
  have h := read_track (rightTrack Q k) g ((pointsR Q k).weight t)
    (TwoPoints.track_false _ _) (TwoPoints.weight_false _ _) (pR Q k true)
  rw [show rightTrack Q k (pR Q k true) = vArrow Q k from TwoPoints.track_true _ _,
    show (pointsR Q k).weight t (pR Q k true) = t from TwoPoints.weight_true _ _] at h
  exact h

theorem descend_base_left (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) :
    (readEnd (descend Q k f g t h) (pX Q k false)).comp (ambientLeft Q k) = f := by
  change readEnd (lX Q k ⋙ descend Q k f g t h) (pL Q k false) = f
  rw [descend_left,read_leftCocone]

theorem descend_base_right (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) :
    (readEnd (descend Q k f g t h) (pX Q k false)).comp (ambientRight Q k) = g := by
  change readEnd (rX Q k ⋙ descend Q k f g t h) (pR Q k false) = g
  rw [descend_right,read_rightCocone]

theorem descend_stable (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) :
    readEnd (descend Q k f g t h) (pX Q k false) (stableLoop Q k) = t := by
  change readHom (descend Q k f g t h) ((rX Q k).map (vArrow Q k) ≫ Groupoid.inv ((lX Q k).map (uArrow Q k))) = t
  rw [readHom_comp, readHom_ginv]
  change (readHom (lX Q k ⋙ descend Q k f g t h) (uArrow Q k))⁻¹ *
    readHom (rX Q k ⋙ descend Q k f g t h) (vArrow Q k) = t
  rw [descend_left,descend_right,read_uArrow,read_vArrow]
  simp

def baseFunctor (f : P Q k →* G) : X Q k ⥤ SingleObj G :=
  singleExtend (ambientTrack Q k) f (fun _ => 1)

theorem baseFunctor_base (f : P Q k →* G) :
    readEnd (baseFunctor Q k f) (pX Q k false) = f :=
  readEnd_extension _ _ _ (TwoPoints.track_false _ _) rfl

theorem baseFunctor_left (f : P Q k →* G) :
    lX Q k ⋙ baseFunctor Q k f = leftCocone Q k (f.comp (ambientLeft Q k)) := by
  apply singleFunctor_ext_two (pointsL Q k) (uArrow Q k)
  · rw [read_leftCocone]
    change (readEnd (baseFunctor Q k f) (pX Q k false)).comp (ambientLeft Q k) = _
    rw [baseFunctor_base]
  · rw [read_uArrow]
    change readHom (baseFunctor Q k f) ((lX Q k).map (uArrow Q k)) = 1
    have hh := read_track (ambientTrack Q k) f (fun _ => 1)
      (TwoPoints.track_false _ _) rfl (pX Q k true)
    rw [show ambientTrack Q k (pX Q k true) = (lX Q k).map (uArrow Q k)
      from TwoPoints.track_true _ _] at hh
    exact hh

theorem baseFunctor_right (f : P Q k →* G) :
    rX Q k ⋙ baseFunctor Q k f = rightCocone Q k (f.comp (ambientRight Q k)) (f (stableLoop Q k)) := by
  apply singleFunctor_ext_two (pointsR Q k) (vArrow Q k)
  · rw [read_rightCocone]
    change (readEnd (baseFunctor Q k f) (pX Q k false)).comp (ambientRight Q k) = _
    rw [baseFunctor_base]
  · rw [read_vArrow]
    change 1 * f (normalized (ambientTrack Q k) ((rX Q k).map (vArrow Q k))) * (1 : G)⁻¹ = _
    simp only [one_mul, inv_one, mul_one]
    apply congrArg f
    exact arrow_normalize (pointsX Q k) ((lX Q k).map (uArrow Q k)) ((rX Q k).map (vArrow Q k))

theorem based_end_relations (f : P Q k →* G) :
    EndRelations Q k (f.comp (ambientLeft Q k)) (f.comp (ambientRight Q k)) (f (stableLoop Q k)) := by
  apply (compatible_iff Q k _ _ _).mp
  rw [← baseFunctor_left,← baseFunctor_right,← Functor.assoc,← Functor.assoc]
  exact congrArg (fun F : W Q k ⥤ X Q k => F ⋙ baseFunctor Q k f) (roofMarkedPushout Q k).w

theorem based_hom_ext (f g : P Q k →* G)
    (hl : f.comp (ambientLeft Q k) = g.comp (ambientLeft Q k))
    (hr : f.comp (ambientRight Q k) = g.comp (ambientRight Q k))
    (ht : f (stableLoop Q k) = g (stableLoop Q k)) : f = g := by
  have h : baseFunctor Q k f = baseFunctor Q k g := (roofMarkedPushout Q k).hom_ext
    (W := Grpd.of (SingleObj G)) (k := baseFunctor Q k f) (l := baseFunctor Q k g)
    (by change lX Q k ⋙ baseFunctor Q k f = lX Q k ⋙ baseFunctor Q k g
        rw [baseFunctor_left,baseFunctor_left,hl])
    (by change rX Q k ⋙ baseFunctor Q k f = rX Q k ⋙ baseFunctor Q k g
        rw [baseFunctor_right,baseFunctor_right,hr,ht])
  rw [← baseFunctor_base Q k f, ← baseFunctor_base Q k g, h]

/-- Universal one-base read before eliminating the right vertex group by a marked end. -/
theorem based_universal (f : A Q k →* G) (g : B Q k →* G) (t : G)
    (h : EndRelations Q k f g t) :
    ∃! d : P Q k →* G,
      d.comp (ambientLeft Q k) = f ∧ d.comp (ambientRight Q k) = g ∧ d (stableLoop Q k) = t := by
  let d := readEnd (descend Q k f g t h) (pX Q k false)
  have hl : d.comp (ambientLeft Q k) = f := descend_base_left Q k f g t h
  have hr : d.comp (ambientRight Q k) = g := descend_base_right Q k f g t h
  have ht : d (stableLoop Q k) = t := descend_stable Q k f g t h
  refine ⟨d,⟨hl,hr,ht⟩,?_⟩
  rintro g' ⟨hl',hr',ht'⟩
  exact based_hom_ext Q k g' d (hl'.trans hl.symm) (hr'.trans hr.symm) (ht'.trans ht.symm)

end Poincare4D.B7Based
