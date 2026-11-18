import B7ChildRootCoreGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option quotPrecheck false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildRootCore
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open B7RestrictedPort (oldChildCoreComplement)
open ActualReembeddingContract (PositiveBoundary)
open ActualPlumbingMappingCylinder (PositiveTime)
open ActualKinkyBlockMappingCylinder (positiveRay)
open ActualLowSpinePi1Proof (rayHomeo oneTime rayHomeo_one)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)

theorem blockIntoComplement_embedding :
    IsEmbedding (blockIntoComplement G pin a) := by
  let f := blockIntoComplement G pin a
  have he := SmoothStageLead.isEmbedding_blockIn Q 3 1 (by decide)
    (B7A.vertex Q a 0 (rootVertex (B7A.tree Q a)))
  apply IsEmbedding.of_comp (g := Subtype.val) f.continuous continuous_subtype_val
  exact he.comp IsEmbedding.subtypeVal

def originalBlockRayChart :
    PositiveBoundary (ChildSign Q a) × PositiveTime ≃ₜ ↥(range (blockIntoComplement G pin a)) :=
  (rayHomeo (ChildSign Q a)).trans (blockIntoComplement_embedding G pin a).toHomeomorph

theorem originalBlockRayChart_val (p : PositiveBoundary (ChildSign Q a) × PositiveTime) :
    (originalBlockRayChart G pin a p).val.val =
      originalChildBlock Q a (positiveRay (ChildSign Q a) p) := rfl

theorem originalBlockRayChart_one (p : PositiveBoundary (ChildSign Q a)) :
    (originalBlockRayChart G pin a (p,oneTime)).val.val = originalChildBlock Q a p.val :=
  congrArg (originalChildBlock Q a) (rayHomeo_one (ChildSign Q a) p)

end Poincare4D.B7ChildRootCore
