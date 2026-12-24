import Submission.P4D.Port436
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EqToHom

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The categorical core of the comparison argument in Lashof, printed p.306.

This file concerns groupoids of paths, not actual simplex representatives. It
does not claim the full Kan comparison lemma: realizing the groupoid lift by an
actual homotopy with the prescribed projection is a separate obligation.
The input is ordinary isomorphism lifting for one vertical functor, not the
desired comparison lift. Horizontal equivalences supply the comparison.
-/

noncomputable section
open CategoryTheory

namespace LashofComparison

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A₁ : Type u₁} {A₂ : Type u₂} {B₁ : Type u₃} {B₂ : Type u₄}
  [Category.{v₁} A₁] [Category.{v₂} A₂]
  [Category.{v₃} B₁] [Category.{v₄} B₂]

/-- Isomorphisms starting at an image object lift, with a literally prescribed
target object. This is the usual isofibration condition. -/
def HasIsoLifting (p : A₁ ⥤ A₂) : Prop :=
  ∀ (a : A₁) (b : A₂) (e : p.obj a ≅ b),
    ∃ (a' : A₁) (h : p.obj a' = b) (e' : a ≅ a'),
      p.mapIso e' ≪≫ eqToIso h = e

/-- In a commuting square, essential surjectivity at the top and full
faithfulness at the bottom, together with vertical isomorphism lifting,
produce a comparison lift over the specified bottom object and arrow.

The natural isomorphism `square` permits coherence without silently identifying
distinct object types. For a strictly commuting square use `eqToIso` of its
functor equality. -/
theorem exists_comparison_lift
    (p : A₁ ⥤ A₂) (q : B₁ ⥤ B₂)
    (d₁ : A₁ ⥤ B₁) (d₂ : A₂ ⥤ B₂)
    [d₁.EssSurj] [d₂.Full] [d₂.Faithful]
    (square : p ⋙ d₂ ≅ d₁ ⋙ q)
    (hp : HasIsoLifting p)
    (a₂ : A₂) (b₁ : B₁) (h₂ : d₂.obj a₂ ≅ q.obj b₁) :
    ∃ (a₁ : A₁) (ha : p.obj a₁ = a₂) (h₁ : d₁.obj a₁ ≅ b₁),
      square.app a₁ ≪≫ q.mapIso h₁ = d₂.mapIso (eqToIso ha) ≪≫ h₂ := by
  let a₀ := d₁.objPreimage b₁
  let beta : d₁.obj a₀ ≅ b₁ := d₁.objObjPreimageIso b₁
  let gamma : d₂.obj (p.obj a₀) ≅ d₂.obj a₂ :=
    square.app a₀ ≪≫ q.mapIso beta ≪≫ h₂.symm
  let alpha : p.obj a₀ ≅ a₂ := d₂.preimageIso gamma
  have halpha : d₂.mapIso alpha = gamma := by
    apply Iso.ext
    exact d₂.map_preimage gamma.hom
  obtain ⟨a₁, ha, v, hv⟩ := hp a₀ a₂ alpha
  let h₁ : d₁.obj a₁ ≅ b₁ := d₁.mapIso v.symm ≪≫ beta
  refine ⟨a₁, ha, h₁, ?_⟩
  have hnat := square.hom.naturality v.inv
  change d₂.map (p.map v.inv) ≫ (square.app a₀).hom =
    (square.app a₁).hom ≫ q.map (d₁.map v.inv) at hnat
  have hproj := congrArg (fun e => (d₂.mapIso e).hom) hv
  have heq : d₂.map (p.map v.hom) ≫ d₂.map (eqToHom ha) = gamma.hom := by
    simpa only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom, Functor.map_comp,
      halpha] using hproj
  apply Iso.ext
  change (square.app a₁).hom ≫ q.map (d₁.map v.inv ≫ beta.hom) =
    d₂.map (eqToHom ha) ≫ h₂.hom
  rw [q.map_comp, ← Category.assoc, ← hnat]
  rw [Category.assoc]
  have hgamma : gamma.hom ≫ h₂.hom =
      (square.app a₀).hom ≫ q.map beta.hom := by
    simp [gamma]
  rw [← hgamma, ← heq]
  have hcancel : d₂.map (p.map v.inv) ≫ d₂.map (p.map v.hom) = 𝟙 _ := by
    rw [← d₂.map_comp, ← p.map_comp]
    simp
  simp only [← Category.assoc]
  rw [hcancel]
  simp

end LashofComparison

#print axioms LashofComparison.exists_comparison_lift
