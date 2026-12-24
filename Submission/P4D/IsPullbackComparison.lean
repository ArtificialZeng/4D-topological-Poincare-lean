import Submission.P4D.Port436
import Submission.P4D.KanPullbackComparison
import Submission.P4D.SSetIsoHomotopyTransport
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace LashofKanPullbackComparison

/-- The genuine pullback comparison descends to any original pullback cones,
retaining their literal original total map and both full homotopies. -/
theorem exists_original_pullback_homotopy_equivalence
    {A B C A' B' C' P P' : SSet.{u}}
    [KanComplex A] [KanComplex B] [KanComplex C]
    [KanComplex A'] [KanComplex B'] [KanComplex C']
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p] [Fibration p']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : InverseData a) (hb : InverseData b) (hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g')
    (i : P ⟶ A) (j : P ⟶ B) (i' : P' ⟶ A') (j' : P' ⟶ B')
    (hP : IsPullback i j p g) (hP' : IsPullback i' j' p' g')
    (d : P ⟶ P') (sqi : i ≫ a = d ≫ i') (sqj : j ≫ b = d ≫ j') :
    ∃ r : P' ⟶ P,
      Nonempty (Homotopy (d ≫ r) (𝟙 P)) ∧
      Nonempty (Homotopy (r ≫ d) (𝟙 P')) := by
  let D := pullback.map p g p' g' a b c sqA sqB
  have hsq : d ≫ hP'.isoPullback.hom = hP.isoPullback.hom ≫ D := by
    apply pullback.hom_ext
    · simpa only [D, Category.assoc, IsPullback.isoPullback_hom_fst,
        pullback.map, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc] using sqi.symm
    · simpa only [D, Category.assoc, IsPullback.isoPullback_hom_snd,
        pullback.map, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc] using sqj.symm
  obtain ⟨r,h0,h1⟩ := exists_pullback_homotopy_equivalence
    p g p' g' a b c ha hb hc sqA sqB
  exact DS030.nonempty_transport hP.isoPullback hP'.isoPullback d D hsq r h0 h1

#print axioms exists_original_pullback_homotopy_equivalence
end LashofKanPullbackComparison
