import Mathlib.GroupTheory.PushoutI
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualFrontier
open CategoryTheory

universe u

private def amalgamFactor (L R : GrpCat.{u}) : Bool → Type u
  | false => L
  | true => R

private instance amalgamFactorGroup (L R : GrpCat.{u}) : ∀ b, Group (amalgamFactor L R b)
  | false => L.str
  | true => R.str

private def amalgamLeg {A L R : GrpCat.{u}} (f : A ⟶ L) (g : A ⟶ R) :
    ∀ b, A →* amalgamFactor L R b
  | false => f.hom
  | true => g.hom

/-- The inclusions of both given group factors in an actual pushout are
injective when both of the displayed common subgroup maps are injective. -/
theorem injective_pushout_legs_of_injective
    {A L R X : GrpCat.{u}} {f : A ⟶ L} {g : A ⟶ R} {l : L ⟶ X} {r : R ⟶ X}
    (P : IsPushout f g l r) (hf : Function.Injective f.hom) (hg : Function.Injective g.hom) :
    Function.Injective l.hom ∧ Function.Injective r.hom := by
  let φ := amalgamLeg f g
  let G := GrpCat.of (Monoid.PushoutI φ)
  let il : L ⟶ G := GrpCat.ofHom (Monoid.PushoutI.of (φ := φ) false)
  let ir : R ⟶ G := GrpCat.ofHom (Monoid.PushoutI.of (φ := φ) true)
  have w : f ≫ il = g ≫ ir := by
    apply GrpCat.ext
    intro x
    exact (Monoid.PushoutI.of_apply_eq_base φ false x).trans
      (Monoid.PushoutI.of_apply_eq_base φ true x).symm
  let d : X ⟶ G := P.desc il ir w
  have hl : l ≫ d = il := P.inl_desc il ir w
  have hr : r ≫ d = ir := P.inr_desc il ir w
  have hφ (b : Bool) : Function.Injective (φ b) := by
    cases b
    · exact hf
    · exact hg
  constructor
  · intro x y h
    apply Monoid.PushoutI.of_injective hφ false
    change il.hom x = il.hom y
    rw [← DFunLike.congr_fun (congrArg GrpCat.Hom.hom hl) x,
      ← DFunLike.congr_fun (congrArg GrpCat.Hom.hom hl) y]
    exact congrArg d.hom h
  · intro x y h
    apply Monoid.PushoutI.of_injective hφ true
    change ir.hom x = ir.hom y
    rw [← DFunLike.congr_fun (congrArg GrpCat.Hom.hom hr) x,
      ← DFunLike.congr_fun (congrArg GrpCat.Hom.hom hr) y]
    exact congrArg d.hom h

end Poincare4D.ActualFrontier
