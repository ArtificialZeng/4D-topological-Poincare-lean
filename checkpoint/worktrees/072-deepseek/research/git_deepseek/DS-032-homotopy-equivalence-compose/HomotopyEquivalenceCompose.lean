import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import KanHomotopyJoin

noncomputable section
open CategoryTheory Simplicial MonoidalCategory

namespace DS032

universe u

variable {A B C : SSet.{u}}

/-- Postcompose a genuine interval homotopy (the DS030 right whisker). -/
def whiskerRight {X Y Z : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) (b : Y ⟶ Z) :
    SSet.Homotopy (f ≫ b) (g ≫ b) where
  h := H.h ≫ b
  h₀ := by rw [← Category.assoc, H.h₀]; rfl
  h₁ := by rw [← Category.assoc, H.h₁]; rfl
  rel := by
    ext n x
    exact (show False from x.1.property).elim

/-- The trivial homotopy from a map to itself. -/
def reflHomotopy {X Y : SSet.{u}} (f : X ⟶ Y) : SSet.Homotopy f f where
  h := SemiCartesianMonoidalCategory.fst X Δ[1] ≫ f
  h₀ := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]; rfl
  h₁ := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]; rfl
  rel := by
    ext n x
    exact (show False from x.1.property).elim

/-- Reverse a genuine interval homotopy in a Kan target. -/
def reverse {X Y : SSet.{u}} [SSet.KanComplex Y] {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy g f :=
  LashofKanHomotopyJoin.join (reflHomotopy g) H

/-- Sequential composition of genuine interval homotopies in a Kan target. -/
def comp {X Y : SSet.{u}} [SSet.KanComplex Y] {f g h : X ⟶ Y}
    (H₁ : SSet.Homotopy f g) (H₂ : SSet.Homotopy g h) : SSet.Homotopy f h :=
  LashofKanHomotopyJoin.join H₁ (reverse H₂)



variable {A B C : SSet.{u}}

/-- The composite of two actual homotopy equivalences is an actual homotopy equivalence. -/
theorem exists_composite [SSet.KanComplex A] [SSet.KanComplex C]
    {f : A ⟶ B} {g : B ⟶ C} {r : B ⟶ A} {s : C ⟶ B}
    (Hfr : SSet.Homotopy (f ≫ r) (𝟙 A))
    (Hgs : SSet.Homotopy (g ≫ s) (𝟙 B))
    (Hrf : SSet.Homotopy (r ≫ f) (𝟙 B))
    (Hsg : SSet.Homotopy (s ≫ g) (𝟙 C)) :
    Nonempty (SSet.Homotopy ((f ≫ g) ≫ (s ≫ r)) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy ((s ≫ r) ≫ (f ≫ g)) (𝟙 C)) := by
  constructor
  · -- the left triangle
    have hW : SSet.Homotopy ((f ≫ g) ≫ (s ≫ r)) (f ≫ r) :=
      LashofKanHomotopyJoin.whiskerLeft f (whiskerRight Hgs r)
    exact ⟨comp hW Hfr⟩
  · -- the right triangle
    have hW : SSet.Homotopy ((s ≫ r) ≫ (f ≫ g)) (s ≫ g) :=
      whiskerRight (LashofKanHomotopyJoin.whiskerLeft s Hrf) g
    exact ⟨comp hW Hsg⟩

/-- The existence wrapper consuming nonempty input homotopies. -/
theorem nonempty_composite [SSet.KanComplex A] [SSet.KanComplex C]
    {f : A ⟶ B} {g : B ⟶ C} {r : B ⟶ A} {s : C ⟶ B}
    (Hfr : Nonempty (SSet.Homotopy (f ≫ r) (𝟙 A)))
    (Hgs : Nonempty (SSet.Homotopy (g ≫ s) (𝟙 B)))
    (Hrf : Nonempty (SSet.Homotopy (r ≫ f) (𝟙 B)))
    (Hsg : Nonempty (SSet.Homotopy (s ≫ g) (𝟙 C))) :
    Nonempty (SSet.Homotopy ((f ≫ g) ≫ (s ≫ r)) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy ((s ≫ r) ≫ (f ≫ g)) (𝟙 C)) :=
  exists_composite Hfr.some Hgs.some Hrf.some Hsg.some

end DS032
