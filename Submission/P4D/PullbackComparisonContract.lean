import Submission.P4D.Port436
import Submission.P4D.GeneralComparison
import Submission.P4D.KanHomotopyJoin
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace LashofKanPullbackComparison

/-- Genuine inverse data using the original simplicial interval. -/
structure InverseData {X Y : SSet.{u}} (f : X ⟶ Y) where
  inv : Y ⟶ X
  hom_inv : SSet.Homotopy (f ≫ inv) (𝟙 X)
  inv_hom : SSet.Homotopy (inv ≫ f) (𝟙 Y)

/-- The precise pending goal; this definition is a statement, not its proof.
Only the same-side structure maps p and p' are required to be Kan fibrations.
The map in the conclusion is the actual strict categorical pullback map. -/
def ComparisonGoal : Prop :=
  ∀ {A B C A' B' C' : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p] [Fibration p']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (_ha : InverseData a) (_hb : InverseData b) (_hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g'),
    Nonempty (InverseData (pullback.map p g p' g' a b c sqA sqB))

#check ComparisonGoal
#check pullback.map
#check pullback.lift_fst
#check pullback.lift_snd
#check pullback.condition
#check pullback.hom_ext
#check LashofKanExactEdge.exists_exact_edge_lift
#check LashofKanRepresentatives.homMk_surjective
end LashofKanPullbackComparison
