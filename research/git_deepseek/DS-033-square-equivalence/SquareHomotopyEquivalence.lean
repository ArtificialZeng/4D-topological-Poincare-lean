import HomotopyEquivalenceCompose

noncomputable section
open CategoryTheory Simplicial

namespace DS033

universe u

variable {A B A' B' : SSet.{u}}

open DS032

/-- A homotopy between equal maps. -/
def reflEqH {X Y : SSet.{u}} (f g : X ⟶ Y) (h : f = g) (H : SSet.Homotopy g g) :
    SSet.Homotopy f g :=
  h ▸ H

/-- The square transport of an actual homotopy equivalence, left triangle. -/
theorem left_triangle [SSet.KanComplex A]
    (a : A ⟶ A') (b : B ⟶ B') (d : A ⟶ B) (d' : A' ⟶ B') (ra : A' ⟶ A) (q : B' ⟶ A')
    (hSq : d ≫ b = a ≫ d')
    (Har : SSet.Homotopy (a ≫ ra) (𝟙 A))
    (Hdq : SSet.Homotopy (d' ≫ q) (𝟙 A')) :
    Nonempty (SSet.Homotopy (d ≫ (b ≫ q ≫ ra)) (𝟙 A)) := by
  have hW : SSet.Homotopy (a ≫ ((d' ≫ q) ≫ ra)) (a ≫ ra) := by
    have h := LashofKanHomotopyJoin.whiskerLeft a (whiskerRight Hdq ra)
    simpa only [Category.comp_id, Category.id_comp] using h
  have hmain : SSet.Homotopy (a ≫ ((d' ≫ q) ≫ ra)) (𝟙 A) := comp hW Har
  have hsrc : a ≫ ((d' ≫ q) ≫ ra) = d ≫ (b ≫ q ≫ ra) := by
    calc a ≫ ((d' ≫ q) ≫ ra) = (a ≫ d') ≫ q ≫ ra := by simp only [Category.assoc]
      _ = (d ≫ b) ≫ q ≫ ra := by rw [← hSq]
      _ = d ≫ (b ≫ q ≫ ra) := by simp only [Category.assoc]
  exact ⟨hsrc ▸ hmain⟩

end DS033
