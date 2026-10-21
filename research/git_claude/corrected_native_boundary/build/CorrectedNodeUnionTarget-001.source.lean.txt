import CorrectedNodeBoundaryTarget
import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, checkpoint 3 frozen target: the BlockUnion physical boundary

The EXISTING corrected infinite edge quotient `InfiniteCorrected.BlockUnion T` (no new tower is
built) carries the physical boundary assembled from the ORIGINAL node data:

  `correctedPhysicalBoundary T := ⋃ d, ⋃ v, blockIn T d v '' nodeKeptBoundary T d v`.

This set is defined independently of any homeomorphism. The frozen statement says it is exactly the
preimage, under the existing `InfiniteCorrected.homeomorph T : BlockUnion T ≃ₜ Complement T`, of the
literal boundary of the root compact handle. Codex-desk `casson_next_consumer/REPORT.md` §5,
dispatch `1c5c9ffcc`.

Not stated here:
- openness of the root residual complement, half-space charts, or the corrected retained space;
- any raw/corrected comparison.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedNativeBoundary

open Set
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn homeomorph Complement)

/-- The corrected physical boundary, assembled from the original node boundaries. -/
def correctedPhysicalBoundary (T : LevelTree) : Set (BlockUnion T) :=
  ⋃ d : ℕ, ⋃ v : Vertex T d, blockIn T d v '' nodeKeptBoundary T d v

/-- Frozen target of checkpoint 3. -/
def blockUnionBoundaryTarget : Prop :=
  ∀ T : LevelTree, correctedPhysicalBoundary T =
    homeomorph T ⁻¹'
      {x : Complement T | x.val ∈ compactBoundary (T.kinkCount 0 (rootVertex T))}

end Poincare4D.CorrectedNativeBoundary

#print Poincare4D.CorrectedNativeBoundary.blockUnionBoundaryTarget
#print Poincare4D.CorrectedNativeBoundary.correctedPhysicalBoundary
