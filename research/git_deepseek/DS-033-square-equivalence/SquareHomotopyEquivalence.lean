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

/-- The square transport of an actual homotopy equivalence, right triangle. -/
theorem right_triangle [SSet.KanComplex B]
    (a : A ⟶ A') (b : B ⟶ B') (d : A ⟶ B) (d' : A' ⟶ B') (ra : A' ⟶ A) (q : B' ⟶ A')
    (rb : B' ⟶ B)
    (hSq : d ≫ b = a ≫ d')
    (Hra : SSet.Homotopy (ra ≫ a) (𝟙 A'))
    (Hbr : SSet.Homotopy (b ≫ rb) (𝟙 B))
    (Hq : SSet.Homotopy (q ≫ d') (𝟙 B')) :
    Nonempty (SSet.Homotopy ((b ≫ q ≫ ra) ≫ d) (𝟙 B)) := by
  have hIns : SSet.Homotopy ((b ≫ q ≫ ra) ≫ d) (((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb)) := by
    have h := LashofKanHomotopyJoin.whiskerLeft ((b ≫ q ≫ ra) ≫ d) (reverse Hbr)
    simpa only [Category.comp_id] using h
  have hSm : SSet.Homotopy (((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb)) (b ≫ q ≫ ra ≫ a ≫ d' ≫ rb) := by
    have heq : (((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb)) = (b ≫ q ≫ ra ≫ a ≫ d' ≫ rb) := by
      rw [show (((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb)) = ((b ≫ q ≫ ra) ≫ (d ≫ b) ≫ rb) from by
        simp only [Category.assoc]]
      rw [hSq]
      simp only [Category.assoc]
    exact reflEqH _ _ heq (reflHomotopy _)
  have hHra : SSet.Homotopy (b ≫ q ≫ ra ≫ a ≫ d' ≫ rb) (b ≫ q ≫ 𝟙 A' ≫ d' ≫ rb) := by
    have h1 := LashofKanHomotopyJoin.whiskerLeft (b ≫ q) Hra
    have h2 := whiskerRight h1 (d' ≫ rb)
    simpa only [Category.assoc] using h2
  have hMid : SSet.Homotopy (b ≫ q ≫ 𝟙 A' ≫ d' ≫ rb) (b ≫ q ≫ d' ≫ rb) :=
    reflEqH _ _ (by simp only [Category.assoc, Category.id_comp]) (reflHomotopy _)
  have hHq : SSet.Homotopy (b ≫ q ≫ d' ≫ rb) (b ≫ rb) := by
    have h1 := LashofKanHomotopyJoin.whiskerLeft b Hq
    have h2 := whiskerRight h1 rb
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h2
  have hchain : SSet.Homotopy (((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb)) (b ≫ rb) :=
    comp (comp (comp hSm hHra) hMid) hHq
  exact ⟨DS032.comp hIns (DS032.comp hchain Hbr)⟩

/-- The square transport: the composite inverse `b ≫ q ≫ ra` is a two-sided homotopy inverse of `d`. -/
theorem exists_square_transport [SSet.KanComplex A] [SSet.KanComplex B]
    (a : A ⟶ A') (b : B ⟶ B') (d : A ⟶ B) (d' : A' ⟶ B') (ra : A' ⟶ A) (q : B' ⟶ A')
    (rb : B' ⟶ B)
    (hSq : d ≫ b = a ≫ d')
    (Har : SSet.Homotopy (a ≫ ra) (𝟙 A))
    (Hra : SSet.Homotopy (ra ≫ a) (𝟙 A'))
    (Hbr : SSet.Homotopy (b ≫ rb) (𝟙 B))
    (Hdq : SSet.Homotopy (d' ≫ q) (𝟙 A'))
    (Hq : SSet.Homotopy (q ≫ d') (𝟙 B')) :
    ∃ r : B ⟶ A,
      Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B)) :=
  ⟨b ≫ q ≫ ra,
    left_triangle a b d d' ra q hSq Har Hdq,
    right_triangle a b d d' ra q rb hSq Hra Hbr Hq⟩

/-- The existence wrapper consuming nonempty input homotopies. -/
theorem nonempty_square_transport [SSet.KanComplex A] [SSet.KanComplex B]
    (a : A ⟶ A') (b : B ⟶ B') (d : A ⟶ B) (d' : A' ⟶ B') (ra : A' ⟶ A) (q : B' ⟶ A')
    (rb : B' ⟶ B)
    (hSq : d ≫ b = a ≫ d')
    (Har : Nonempty (SSet.Homotopy (a ≫ ra) (𝟙 A)))
    (Hra : Nonempty (SSet.Homotopy (ra ≫ a) (𝟙 A')))
    (Hbr : Nonempty (SSet.Homotopy (b ≫ rb) (𝟙 B)))
    (Hdq : Nonempty (SSet.Homotopy (d' ≫ q) (𝟙 A')))
    (Hq : Nonempty (SSet.Homotopy (q ≫ d') (𝟙 B'))) :
    ∃ r : B ⟶ A,
      Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B)) :=
  exists_square_transport a b d d' ra q rb hSq Har.some Hra.some Hbr.some Hdq.some Hq.some

end DS033
