import Submission.P4D.Port436
import Submission.P4D.SSetIsoHomotopyTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! An actual inverse for the fourth side of a commuting square, built from
three actual homotopy inverses. Only existing genuine simplicial interval
homotopies and Kan horn composition are used. -/
noncomputable section
open CategoryTheory
open LashofKanHomotopyJoin

namespace LashofHomotopySquareComparison
universe u
variable {X Y A B A' B' : SSet.{u}}

def reverse [SSet.KanComplex Y] {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy g f :=
  join (show SSet.Homotopy g g from SSet.RelativeMorphism.Homotopy.refl _) H

def concatenate [SSet.KanComplex Y] {f g h : X ⟶ Y}
    (H : SSet.Homotopy f g) (K : SSet.Homotopy g h) : SSet.Homotopy f h :=
  join H (reverse K)

/-- The inverse map is the literal threefold composite `b ≫ rp ≫ ra`.
The right vertical inverse is used to turn the second triangle into a genuine
homotopy of maps with the original target B. -/
theorem exists_inverse_of_square
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex B']
    (a : A ⟶ A') (b : B ⟶ B') (d : A ⟶ B) (d' : A' ⟶ B')
    (hsq : a ≫ d' = d ≫ b)
    (ra : A' ⟶ A) (rb : B' ⟶ B) (rp : B' ⟶ A')
    (Ha0 : SSet.Homotopy (a ≫ ra) (𝟙 A))
    (Ha1 : SSet.Homotopy (ra ≫ a) (𝟙 A'))
    (Hb0 : SSet.Homotopy (b ≫ rb) (𝟙 B))
    (Hp0 : SSet.Homotopy (d' ≫ rp) (𝟙 A'))
    (Hp1 : SSet.Homotopy (rp ≫ d') (𝟙 B')) :
    ∃ r : B ⟶ A,
      Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B)) := by
  let r := b ≫ rp ≫ ra
  have eL : d ≫ r = (a ≫ (d' ≫ rp)) ≫ ra := by
    dsimp [r]
    rw [← Category.assoc d b, ← hsq]
    simp only [Category.assoc]
  have HL : SSet.Homotopy (d ≫ r) (a ≫ ra) := by
    rw [eL]
    simpa only [Category.id_comp, Category.comp_id] using
      DS030.whiskerRight (whiskerLeft a Hp0) ra
  have eR : (r ≫ d) ≫ b = (b ≫ rp) ≫ ((ra ≫ a) ≫ d') := by
    simp only [r, Category.assoc, ← hsq]
  have HR1 : SSet.Homotopy ((r ≫ d) ≫ b) (b ≫ (rp ≫ d')) := by
    rw [eR]
    simpa only [Category.id_comp, Category.assoc] using
      whiskerLeft (b ≫ rp) (DS030.whiskerRight Ha1 d')
  have HR2 : SSet.Homotopy (b ≫ (rp ≫ d')) b := by
    simpa only [Category.comp_id] using whiskerLeft b Hp1
  have HR : SSet.Homotopy (((r ≫ d) ≫ b) ≫ rb) (b ≫ rb) :=
    DS030.whiskerRight (concatenate HR1 HR2) rb
  have Hinsert : SSet.Homotopy (((r ≫ d) ≫ b) ≫ rb) (r ≫ d) := by
    simpa only [Category.assoc, Category.comp_id] using whiskerLeft (r ≫ d) Hb0
  exact ⟨r, ⟨concatenate HL Ha0⟩,
    ⟨concatenate (reverse Hinsert) (concatenate HR Hb0)⟩⟩

end LashofHomotopySquareComparison
#print axioms LashofHomotopySquareComparison.reverse
#print axioms LashofHomotopySquareComparison.concatenate
#print axioms LashofHomotopySquareComparison.exists_inverse_of_square
