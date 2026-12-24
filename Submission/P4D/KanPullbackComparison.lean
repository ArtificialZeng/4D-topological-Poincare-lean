import Submission.P4D.Port436
import Submission.P4D.PullbackRightInverse
import Submission.P4D.PullbackHomotopyReflection

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Strict pullback descent for actual simplicial homotopy equivalences.
This uses only the proved Kan comparison and exact edge-lifting machinery.
No Quillen ModelCategory instance or right-properness axiom is assumed. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
namespace LashofKanPullbackComparison

/-- A commuting map of two actual spans, with genuine inverse homotopies on
all three objects and fibrations on the same side, induces a genuine two-sided
simplicial homotopy inverse on their original strict pullbacks. -/
theorem exists_pullback_inverse
    {A B C A' B' C' : SSet.{u}}
    [KanComplex A] [KanComplex B] [KanComplex C]
    [KanComplex A'] [KanComplex B'] [KanComplex C']
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p] [Fibration p']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : InverseData a) (hb : InverseData b) (hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g') :
    Nonempty (InverseData (pullback.map p g p' g' a b c sqA sqB)) := by
  let F := pullback.map p g p' g' a b c sqA sqB
  obtain ⟨r,⟨Hr⟩⟩ := exists_right_inverse p g p' g' a b c ha hb hc sqA sqB
  have Himage : SSet.Homotopy ((F ≫ r) ≫ F) (𝟙 (pullback p g) ≫ F) := by
    simpa only [F,Category.assoc,Category.comp_id,Category.id_comp] using
      LashofKanHomotopyJoin.whiskerLeft F Hr
  obtain ⟨Hl⟩ := reflects_homotopy p g p' g' a b c ha hb hc sqA sqB
    (F ≫ r) (𝟙 (pullback p g)) Himage
  exact ⟨⟨r,Hl,Hr⟩⟩

/-- The original declared contract is proved, with all original hypotheses. -/
theorem comparisonGoal : ComparisonGoal := @exists_pullback_inverse

/-- Unpacked terminal for consumers using explicit inverse maps and both
original interval homotopies. The conclusion retains the literal pullback map. -/
theorem exists_pullback_homotopy_equivalence
    {A B C A' B' C' : SSet.{u}}
    [KanComplex A] [KanComplex B] [KanComplex C]
    [KanComplex A'] [KanComplex B'] [KanComplex C']
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p] [Fibration p']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : InverseData a) (hb : InverseData b) (hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g') :
    ∃ r : pullback p' g' ⟶ pullback p g,
      Nonempty (SSet.Homotopy
        (pullback.map p g p' g' a b c sqA sqB ≫ r) (𝟙 (pullback p g))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ pullback.map p g p' g' a b c sqA sqB) (𝟙 (pullback p' g'))) := by
  obtain ⟨D⟩ := exists_pullback_inverse p g p' g' a b c ha hb hc sqA sqB
  exact ⟨D.inv,⟨D.hom_inv⟩,⟨D.inv_hom⟩⟩

#print axioms exists_pullback_inverse
#print axioms comparisonGoal
#print axioms exists_pullback_homotopy_equivalence
end LashofKanPullbackComparison
