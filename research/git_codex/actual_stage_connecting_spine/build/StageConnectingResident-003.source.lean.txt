import StageConnectingMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Topology FiniteBranchingPlumbingTower ActualCorrectedInfiniteCasson

/-- An actual all-positive single branch: Stage 1 contains exactly two original blocks. -/
def oneBranch : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun _ _ _ => false
  children := fun _ =>
    { toFun := fun _ => ⟨0,0⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by
        rintro ⟨a,b⟩
        have ha : a = 0 := Subsingleton.elim _ _
        subst a
        have hb : b = 0 := Subsingleton.elim _ _
        subst b
        rfl }

def oneChild : Vertex oneBranch 1 := ⟨0,by decide⟩

/-- Nonempty real two-block consumer of the complete original quotient embedding. -/
theorem oneBranch_two_block_spine :
    IsClosedEmbedding (stageTwoCoreIn oneBranch 1 0 (by decide) oneChild) :=
  (stageConnectingSpineTarget_holds oneBranch 1 0 (by decide) oneChild).2.1

end Poincare4D.ActualStageConnectingSpine
