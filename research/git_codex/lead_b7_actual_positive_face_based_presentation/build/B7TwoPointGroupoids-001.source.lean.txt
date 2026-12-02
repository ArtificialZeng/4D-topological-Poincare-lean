import Mathlib.CategoryTheory.SingleObj

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory
namespace Poincare4D.B7Based

structure TwoPoints (C : Type) where
  point : Bool → C
  injective : Function.Injective point
  surjective : Function.Surjective point

variable {C : Type} [Groupoid C]

def TwoPoints.track (m : TwoPoints C) (v : m.point false ⟶ m.point true) (x : C) :
    m.point false ⟶ x := by
  classical
  exact if h : m.point false = x then eqToHom h else
    v ≫ eqToHom (by
      obtain ⟨e,he⟩ := m.surjective x
      cases e
      · exact (h he).elim
      · exact he)

@[simp] theorem TwoPoints.track_false (m : TwoPoints C) (v : m.point false ⟶ m.point true) :
    m.track v (m.point false) = 𝟙 _ := by
  classical
  simp [track]

@[simp] theorem TwoPoints.track_true (m : TwoPoints C) (v : m.point false ⟶ m.point true) :
    m.track v (m.point true) = v := by
  classical
  have h : m.point false ≠ m.point true := fun he => Bool.noConfusion (m.injective he)
  simp [track,h]

def TwoPoints.weight (m : TwoPoints C) {G : Type} [Group G] (t : G) (x : C) : G := by
  classical
  exact if m.point false = x then 1 else t

omit [Groupoid C] in
@[simp] theorem TwoPoints.weight_false (m : TwoPoints C) {G : Type} [Group G] (t : G) :
    m.weight t (m.point false) = 1 := by
  classical
  simp [weight]

omit [Groupoid C] in
@[simp] theorem TwoPoints.weight_true (m : TwoPoints C) {G : Type} [Group G] (t : G) :
    m.weight t (m.point true) = t := by
  classical
  have h : m.point false ≠ m.point true := fun he => Bool.noConfusion (m.injective he)
  simp [weight,h]

variable {o : C} (a : ∀ x : C, o ⟶ x)

def normalized {x y : C} (f : x ⟶ y) : End o := End.of (a x ≫ f ≫ inv (a y))

@[simp] theorem normalized_id (x : C) : normalized a (𝟙 x) = 1 := by
  apply End.ext
  change (a x ≫ 𝟙 x ≫ inv (a x)) = 𝟙 o
  simp

@[simp] theorem normalized_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    normalized a (f ≫ g) = normalized a g * normalized a f := by
  apply End.ext
  change (a x ≫ (f ≫ g) ≫ inv (a z)) =
    (a x ≫ f ≫ inv (a y)) ≫ (a y ≫ g ≫ inv (a z))
  simp

theorem normalized_base (h : a o = 𝟙 _) (f : End o) : normalized a f.asHom = f := by
  apply End.ext
  change a o ≫ f.asHom ≫ inv (a o) = f.asHom
  simp [h]

theorem normalized_track (h : a o = 𝟙 _) (x : C) : normalized a (a x) = 1 := by
  apply End.ext
  change a o ≫ a x ≫ inv (a x) = 𝟙 _
  simp [h]

variable {G : Type} [Group G]

def singleExtend (φ : End o →* G) (w : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} f := w y * φ (normalized a f) * (w x)⁻¹
  map_id x := by
    change w x * φ (normalized a (𝟙 x)) * (w x)⁻¹ = 1
    simp
  map_comp {x y z} f g := by
    change w z * φ (normalized a (f ≫ g)) * (w x)⁻¹ =
      (w z * φ (normalized a g) * (w y)⁻¹) * (w y * φ (normalized a f) * (w x)⁻¹)
    simp only [normalized_comp,map_mul,mul_assoc,inv_mul_cancel_left]

def readHom (F : C ⥤ SingleObj G) {x y : C} (f : x ⟶ y) : G := F.map f

@[simp] theorem readHom_id (F : C ⥤ SingleObj G) (x : C) : readHom F (𝟙 x) = 1 :=
  F.map_id x

@[simp] theorem readHom_comp (F : C ⥤ SingleObj G) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    readHom F (f ≫ g) = readHom F g * readHom F f := F.map_comp f g

@[simp] theorem readHom_inv (F : C ⥤ SingleObj G) {x y : C} (f : x ⟶ y) :
    readHom F (inv f) = (readHom F f)⁻¹ := by
  have h := readHom_comp F f (inv f)
  have hh : f ≫ inv f = 𝟙 x := by simp
  rw [hh,readHom_id] at h
  exact (inv_eq_of_mul_eq_one_left h.symm).symm

def readEnd (F : C ⥤ SingleObj G) (x : C) : End x →* G where
  toFun f := readHom F f.asHom
  map_one' := readHom_id F x
  map_mul' f g := readHom_comp F g.asHom f.asHom

theorem readEnd_extension (φ : End o →* G) (w : C → G) (h : a o = 𝟙 _) (hw : w o = 1) :
    readEnd (singleExtend a φ w) o = φ := by
  ext g
  change w o * φ (normalized a g.asHom) * (w o)⁻¹ = _
  rw [normalized_base a h,hw]
  simp

theorem read_track (φ : End o →* G) (w : C → G) (h : a o = 𝟙 _) (hw : w o = 1) (x : C) :
    readHom (singleExtend a φ w) (a x) = w x := by
  change w x * φ (normalized a (a x)) * (w o)⁻¹ = _
  rw [normalized_track a h,hw]
  simp

theorem readHom_normalize (F : C ⥤ SingleObj G) {x y : C} (f : x ⟶ y) :
    readHom F f = readHom F (a y) * readEnd F o (normalized a f) * (readHom F (a x))⁻¹ := by
  change readHom F f =
    readHom F (a y) * readHom F (a x ≫ f ≫ inv (a y)) * (readHom F (a x))⁻¹
  simp [mul_assoc]

theorem singleFunctor_ext (F H : C ⥤ SingleObj G)
    (h : ∀ {x y : C} (f : x ⟶ y), readHom F f = readHom H f) : F = H := by
  have he {x y : SingleObj G} (hf : x = y) : (eqToHom hf : G) = 1 := by
    subst y
    rfl
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro x y f
  simp only [SingleObj.comp_as_mul, he, one_mul, mul_one]
  exact h f

theorem singleFunctor_ext_tracks (F H : C ⥤ SingleObj G)
    (hb : readEnd F o = readEnd H o)
    (ht : ∀ x, readHom F (a x) = readHom H (a x)) : F = H := by
  apply singleFunctor_ext
  intro x y f
  rw [readHom_normalize a F, readHom_normalize a H, hb,ht,ht]

theorem singleFunctor_ext_two (m : TwoPoints C) (v : m.point false ⟶ m.point true)
    (F H : C ⥤ SingleObj G) (hb : readEnd F (m.point false) = readEnd H (m.point false))
    (hv : readHom F v = readHom H v) : F = H := by
  apply singleFunctor_ext_tracks (m.track v) F H hb
  intro x
  obtain ⟨e,rfl⟩ := m.surjective x
  cases e <;> simp [hv]

end Poincare4D.B7Based
