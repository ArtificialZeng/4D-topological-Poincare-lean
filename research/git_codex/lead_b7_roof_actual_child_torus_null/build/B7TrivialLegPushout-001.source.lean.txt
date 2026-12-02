import DifferentialGeometry.Topology.VanKampen.FreeProduct
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
namespace Poincare4D.B7RoofCover

variable {A L R Z C : Type} [Group A] [Group L] [Group R] [Group Z] [Group C]

abbrev LeftQuotient (f : A →* L) := L ⧸ Subgroup.normalClosure (Set.range f)

abbrev QuotientFactors (f : A →* L) (C : Type) : Bool → Type
  | false => LeftQuotient f
  | true => C

instance quotientFactorsGroup (f : A →* L) (b : Bool) : Group (QuotientFactors f C b) := by
  cases b <;> dsimp only [QuotientFactors] <;> infer_instance

abbrev QuotientWords (f : A →* L) (C : Type) [Group C] :=
  Monoid.CoprodI (QuotientFactors f C)

def leftQuotientWord (f : A →* L) : L →* QuotientWords f C :=
  (Monoid.CoprodI.of (M := QuotientFactors f C) (i := false)).comp
    (QuotientGroup.mk' (Subgroup.normalClosure (Set.range f)))

def rightQuotientWord (f : A →* L) (e : R ≃* C) : R →* QuotientWords f C :=
  (Monoid.CoprodI.of (M := QuotientFactors f C) (i := true)).comp e.toMonoidHom

theorem leftQuotientWord_image (f : A →* L) (x : A) : leftQuotientWord (C := C) f (f x) = 1 := by
  change Monoid.CoprodI.of (M := QuotientFactors f C) (i := false)
    ((f x : L) : LeftQuotient f) = 1
  rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_range_self x)), map_one]

section Pushout
variable (f : A →* L) (g : A →* R) (i : L →* Z) (j : R →* Z)
variable (S : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g) (GrpCat.ofHom i) (GrpCat.ofHom j))
variable (hg : ∀ x, g x = 1) (e : R ≃* C)

include hg in
private theorem word_square :
    GrpCat.ofHom f ≫ GrpCat.ofHom (leftQuotientWord (C := C) f) =
      GrpCat.ofHom g ≫ GrpCat.ofHom (rightQuotientWord f e) := by
  apply GrpCat.ext
  intro x
  change leftQuotientWord (C := C) f (f x) = rightQuotientWord f e (g x)
  rw [leftQuotientWord_image, hg x, map_one]

def quotientWordRead : GrpCat.of Z ⟶ GrpCat.of (QuotientWords f C) :=
  S.desc (GrpCat.ofHom (leftQuotientWord f)) (GrpCat.ofHom (rightQuotientWord f e))
    (word_square f g hg e)

theorem quotientWordRead_left :
    GrpCat.ofHom i ≫ quotientWordRead f g i j S hg e = GrpCat.ofHom (leftQuotientWord (C := C) f) :=
  S.inl_desc _ _ _

theorem quotientWordRead_right :
    GrpCat.ofHom j ≫ quotientWordRead f g i j S hg e = GrpCat.ofHom (rightQuotientWord f e) :=
  S.inr_desc _ _ _

include S hg in
private theorem normalClosure_le_leftKer :
    Subgroup.normalClosure (Set.range f) ≤ i.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro y ⟨x,rfl⟩
  change i (f x) = 1
  have hx := DFunLike.congr_fun (congrArg GrpCat.Hom.hom S.w) x
  change i (f x) = j (g x) at hx
  rw [hx, hg x, map_one]

private def quotientFactorsWrite : ∀ b, QuotientFactors f C b →* Z
  | false => QuotientGroup.lift (Subgroup.normalClosure (Set.range f)) i
      (normalClosure_le_leftKer f g i j S hg)
  | true => j.comp e.symm.toMonoidHom

def quotientWordWrite : GrpCat.of (QuotientWords f C) ⟶ GrpCat.of Z :=
  GrpCat.ofHom (Monoid.CoprodI.lift (quotientFactorsWrite f g i j S hg e))

theorem quotientWordWrite_left :
    GrpCat.ofHom (leftQuotientWord (C := C) f) ≫ quotientWordWrite f g i j S hg e =
      GrpCat.ofHom i := by
  apply GrpCat.ext
  intro x
  change Monoid.CoprodI.lift (quotientFactorsWrite f g i j S hg e)
    (Monoid.CoprodI.of (M := QuotientFactors f C) (i := false) (x : LeftQuotient f)) = i x
  rw [Monoid.CoprodI.lift_of]
  exact QuotientGroup.lift_mk _ (normalClosure_le_leftKer f g i j S hg) x

theorem quotientWordWrite_right :
    GrpCat.ofHom (rightQuotientWord f e) ≫ quotientWordWrite f g i j S hg e = GrpCat.ofHom j := by
  apply GrpCat.ext
  intro x
  change Monoid.CoprodI.lift (quotientFactorsWrite f g i j S hg e)
    (Monoid.CoprodI.of (M := QuotientFactors f C) (i := true) (e x)) = j x
  rw [Monoid.CoprodI.lift_of]
  exact congrArg j (e.symm_apply_apply x)

private theorem quotientRead_write :
    quotientWordRead f g i j S hg e ≫ quotientWordWrite f g i j S hg e = 𝟙 (GrpCat.of Z) := by
  apply S.hom_ext
  · rw [← Category.assoc, quotientWordRead_left, quotientWordWrite_left, Category.comp_id]
  · rw [← Category.assoc, quotientWordRead_right, quotientWordWrite_right, Category.comp_id]

private theorem quotientWrite_read :
    quotientWordWrite f g i j S hg e ≫ quotientWordRead f g i j S hg e =
      𝟙 (GrpCat.of (QuotientWords f C)) := by
  apply GrpCat.hom_ext
  apply Monoid.CoprodI.ext_hom
  intro b
  cases b with
  | false =>
      ext y
      have hy := DFunLike.congr_fun (congrArg GrpCat.Hom.hom
        (quotientWordWrite_left f g i j S hg e)) y
      have hz := DFunLike.congr_fun (congrArg GrpCat.Hom.hom
        (quotientWordRead_left f g i j S hg e)) y
      change (quotientWordRead f g i j S hg e).hom
        ((quotientWordWrite f g i j S hg e).hom (leftQuotientWord (C := C) f y)) =
          leftQuotientWord (C := C) f y
      exact (congrArg (quotientWordRead f g i j S hg e).hom hy).trans hz
  | true =>
      ext x
      obtain ⟨y,rfl⟩ := e.surjective x
      have hy := DFunLike.congr_fun (congrArg GrpCat.Hom.hom
        (quotientWordWrite_right f g i j S hg e)) y
      have hz := DFunLike.congr_fun (congrArg GrpCat.Hom.hom
        (quotientWordRead_right f g i j S hg e)) y
      change (quotientWordRead f g i j S hg e).hom
        ((quotientWordWrite f g i j S hg e).hom (rightQuotientWord f e y)) =
          rightQuotientWord f e y
      exact (congrArg (quotientWordRead f g i j S hg e).hom hy).trans hz

/-- With a trivial right leg, the pushout reads as the free product of the left
quotient by the normal closure of the overlap image and the specified right factor. -/
def quotientFreeProductIso : GrpCat.of Z ≅ GrpCat.of (QuotientWords f C) where
  hom := quotientWordRead f g i j S hg e
  inv := quotientWordWrite f g i j S hg e
  hom_inv_id := quotientRead_write f g i j S hg e
  inv_hom_id := quotientWrite_read f g i j S hg e

end Pushout
end Poincare4D.B7RoofCover
