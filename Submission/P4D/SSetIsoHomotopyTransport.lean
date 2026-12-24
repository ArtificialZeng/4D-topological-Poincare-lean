import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Submission.P4D.KanHomotopyJoin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory Simplicial

namespace DS030

universe u

variable {A B A' B' : SSet.{u}}

/-- Postcompose a genuine interval homotopy. -/
def whiskerRight {X Y Z : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) (b : Y ⟶ Z) :
    SSet.Homotopy (f ≫ b) (g ≫ b) where
  h := H.h ≫ b
  h₀ := by rw [← Category.assoc, H.h₀]; rfl
  h₁ := by rw [← Category.assoc, H.h₁]; rfl
  rel := by
    ext n x
    exact (show False from x.1.property).elim

/-- Transport a homotopy between endomorphisms of `A'` along an isomorphism `a : A ≅ A'`. -/
def transportHomotopyA {A A' : SSet.{u}} (a : A ≅ A') {f g : A' ⟶ A'}
    (H : SSet.Homotopy f g) :
    SSet.Homotopy (a.hom ≫ f ≫ a.inv) (a.hom ≫ g ≫ a.inv) :=
  LashofKanHomotopyJoin.whiskerLeft a.hom (whiskerRight H a.inv)

/-- Transport a homotopy between endomorphisms of `B'` along an isomorphism `b : B ≅ B'`. -/
def transportHomotopyB {B B' : SSet.{u}} (b : B ≅ B') {f g : B' ⟶ B'}
    (H : SSet.Homotopy f g) :
    SSet.Homotopy (b.hom ≫ f ≫ b.inv) (b.hom ≫ g ≫ b.inv) :=
  LashofKanHomotopyJoin.whiskerLeft b.hom (whiskerRight H b.inv)

/-- The transported homotopy equivalence under an isomorphism commuting square. -/
theorem exists_transport {A B A' B' : SSet.{u}} (a : A ≅ A') (b : B ≅ B')
    (d : A ⟶ B) (d' : A' ⟶ B') (hsq : d ≫ b.hom = a.hom ≫ d')
    (r' : B' ⟶ A')
    (H0 : SSet.Homotopy (d' ≫ r') (𝟙 A')) (H1 : SSet.Homotopy (r' ≫ d') (𝟙 B')) :
    ∃ r : B ⟶ A,
      Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B)) := by
  refine ⟨b.hom ≫ r' ≫ a.inv, ?_, ?_⟩
  · -- the left triangle
    have key : d ≫ (b.hom ≫ r' ≫ a.inv) = a.hom ≫ (d' ≫ r') ≫ a.inv := by
      rw [← Category.assoc d b.hom, hsq]
      simp only [Category.assoc]
    have one : (𝟙 A) = a.hom ≫ 𝟙 A' ≫ a.inv := by
      simp
    exact ⟨key ▸ one ▸ transportHomotopyA a H0⟩
  · -- the right triangle
    have key : (b.hom ≫ r' ≫ a.inv) ≫ d = b.hom ≫ (r' ≫ d') ≫ b.inv := by
      have h1 : a.inv ≫ d = d' ≫ b.inv := by
        have h2 : a.inv ≫ d ≫ b.hom = d' := by
          rw [hsq, Iso.inv_hom_id_assoc]
        calc a.inv ≫ d = (a.inv ≫ d ≫ b.hom) ≫ b.inv := by simp
          _ = d' ≫ b.inv := by rw [h2]
      simp only [Category.assoc]
      rw [h1]
    have one : (𝟙 B) = b.hom ≫ 𝟙 B' ≫ b.inv := by
      simp
    exact ⟨key ▸ one ▸ transportHomotopyB b H1⟩

/-- The existence form: from nonempty input homotopies. -/
theorem nonempty_transport {A B A' B' : SSet.{u}} (a : A ≅ A') (b : B ≅ B')
    (d : A ⟶ B) (d' : A' ⟶ B') (hsq : d ≫ b.hom = a.hom ≫ d')
    (r' : B' ⟶ A')
    (H0 : Nonempty (SSet.Homotopy (d' ≫ r') (𝟙 A')))
    (H1 : Nonempty (SSet.Homotopy (r' ≫ d') (𝟙 B'))) :
    ∃ r : B ⟶ A,
      Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B)) :=
  exists_transport a b d d' hsq r' H0.some H1.some

end DS030
