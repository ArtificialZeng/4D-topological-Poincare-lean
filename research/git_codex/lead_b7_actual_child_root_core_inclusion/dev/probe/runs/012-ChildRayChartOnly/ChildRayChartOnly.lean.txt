import B7ChildRootCoreGeometry

/-! The actual signed root-block exterior and its interfaces with the higher child blocks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildRootCore

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open PlacementContractR3 (GeometricTower Stage blockIn)
open Thm51Rows34.R2 (BlockPin)
open B7RestrictedPort (oldChildCoreComplement)
open ActualReembeddingContract (PositiveBoundary positiveBoundary)
open ActualPlumbingMappingCylinder (PositiveTime)
open ActualKinkyBlockMappingCylinder (positiveRay)
open ActualLowSpinePi1Proof (rayHomeo oneTime rayHomeo_one root_overlap_mem_positiveBoundary)
open CassonDesignRealization.ArbitraryTree (nodeBlock block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet block_not_mem_two_levels)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "K" => oldChildCoreComplement G pin a
local notation "S" => ChildSign Q a

def originalBlockExterior : Set (Stage Q 3) :=
  range (originalChildBlock Q a) ∩ K

theorem originalBlockExterior_range :
    range (fun p : ↥((range (FiniteKinkCore.coreDisk S))ᶜ) => originalChildBlock Q a p.val) =
      originalBlockExterior G pin a := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨mem_range_self _,(originalChildBlock_mem_complement_iff G pin a p.val).mpr p.property⟩
  · rintro _ ⟨⟨p,rfl⟩, hp⟩
    exact ⟨⟨p,(originalChildBlock_mem_complement_iff G pin a p).mp hp⟩,rfl⟩

def originalBlockRayChart :
    PositiveBoundary S × PositiveTime ≃ₜ ↥(originalBlockExterior G pin a) := by
  let f : ↥((range (FiniteKinkCore.coreDisk S))ᶜ) → Stage Q 3 :=
    fun p => originalChildBlock Q a p.val
  have hf : IsEmbedding f :=
    (SmoothStageLead.isEmbedding_blockIn Q 3 1 (by decide)
      (B7A.vertex Q a 0 (rootVertex T))).comp IsEmbedding.subtypeVal
  exact (rayHomeo S).trans (hf.toHomeomorph.trans
    (Homeomorph.setCongr (originalBlockExterior_range G pin a)))

theorem originalBlockRayChart_val (p : PositiveBoundary S × PositiveTime) :
    (originalBlockRayChart G pin a p).val = originalChildBlock Q a (positiveRay S p) :=
  rfl

theorem originalBlockRayChart_one (p : PositiveBoundary S) :
    (originalBlockRayChart G pin a (p,oneTime)).val = originalChildBlock Q a p.val := by
  exact congrArg (originalChildBlock Q a) (rayHomeo_one S p)


end Poincare4D.B7ChildRootCore
