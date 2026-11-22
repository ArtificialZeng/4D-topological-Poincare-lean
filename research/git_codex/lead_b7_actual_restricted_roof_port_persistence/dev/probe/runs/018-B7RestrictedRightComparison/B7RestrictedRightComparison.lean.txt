import B7RestrictedPortCompare
import B7ActualStepQuotient

/-! The two actual child retractions locate the remaining right-side condition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage lowerSpine)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong branchSet theorem42Branches)
open B7RestrictedRoof (radii annularAnchor annulus childHomotopyEquiv childOpen)
open B7WholeExterior (childExterior)
open DifferentialGeometry.Topology.VanKampen (rightBasepoint)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "A" => childExterior h41 G pin a
local notation "B" => branchSet Q 2 a
local notation "U" => childOpen h41 G pin a
local notation "b" => stepAnchor h41 G pin F a
local notation "hb" => stepAnchor_mem h41 G pin F a
local notation "r" => rightBasepoint (stepRight h41 G pin F a) b (hb).2

def childExteriorAnchor : A :=
  ⟨(annularAnchor h41 G pin a).val,
    (B7AnnularAccess.annulusIntoChild h41 G pin a (annularAnchor h41 G pin a)).property⟩

def childExteriorInBranch : C(↥A, ↥B) :=
  ContinuousMap.inclusion sdiff_subset

def newChildIntoRight : ↥A ≃ₕ ↥(stepRight h41 G pin F a) :=
  (childHomotopyEquiv h41 G pin a).trans
    ((AdjunctionGroupGeneration.nestedHomeomorph
      (subset_union_right : U ⊆ stepSpace h41 G pin F a)).symm.toHomotopyEquiv)

def oldChildIntoRight : ↥B ≃ₕ ↥(B7RoofCover.stepRight D F a) :=
  (B7RoofCover.stepChildHomotopyEquiv D F a).symm

theorem rightChildInclusion_square :
    (toOldRight h41 G pin F a).comp (newChildIntoRight h41 G pin F a).toFun =
      (oldChildIntoRight h41 G pin F a).toFun.comp (childExteriorInBranch h41 G pin a) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (Subtype.ext rfl)

/-- After the two actual retractions, the right-side condition is the based inclusion
from the adjusted child's exterior into the full original child branch. -/
theorem compareRight_bijective_iff_child :
    Function.Bijective (compareRight h41 G pin F a) ↔
      Function.Bijective (FundamentalGroup.map (childExteriorInBranch h41 G pin a)
        (childExteriorAnchor h41 G pin a)) := by
  let x := childExteriorAnchor h41 G pin a
  let n := newChildIntoRight h41 G pin F a
  let o := oldChildIntoRight h41 G pin F a
  let k := childExteriorInBranch h41 G pin a
  let f := toOldRight h41 G pin F a
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (rightSlide h41 G pin F a)
  have hmap : (FundamentalGroup.map f r).comp (FundamentalGroup.map n.toFun x) =
      (FundamentalGroup.map o.toFun (k x)).comp (FundamentalGroup.map k x) :=
    (B7Exterior.pi1_map_comp n.toFun f x).symm.trans (B7Exterior.pi1_map_comp k o.toFun x)
  have h0 := (e.bijective.of_comp_iff' (FundamentalGroup.map f r))
  have hn := Function.Bijective.of_comp_iff (FundamentalGroup.map f r) (B7Exterior.equiv_pi1 n x)
  have ho := (B7Exterior.equiv_pi1 o (k x)).of_comp_iff' (FundamentalGroup.map k x)
  change Function.Bijective ((e : _ → _) ∘ (FundamentalGroup.map f r)) ↔
    Function.Bijective (FundamentalGroup.map k x)
  have heq : Function.Bijective ((FundamentalGroup.map f r).comp (FundamentalGroup.map n.toFun x)) ↔
      Function.Bijective ((FundamentalGroup.map o.toFun (k x)).comp (FundamentalGroup.map k x)) := by
    rw [hmap] <;> exact Iff.rfl
  exact h0.trans (hn.symm.trans (heq.trans ho))

abbrev oldChildCoreComplement : Set (Stage Q 3) :=
  B \ B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0

/-- Local negligibility supplies the first factor. The right comparison still
requires the indicated inclusion from the old root-core complement into the old branch. -/
theorem compareRight_core_condition :
    ∃ h : A ⊆ oldChildCoreComplement G pin a,
      Function.Bijective (compareRight h41 G pin F a) ↔
        Function.Bijective (FundamentalGroup.map
          (ContinuousMap.inclusion (sdiff_subset : oldChildCoreComplement G pin a ⊆ B))
          (Set.inclusion h (childExteriorAnchor h41 G pin a))) := by
  obtain ⟨h, _, hLocal⟩ := B7Exterior.theorem42_child_localNegligible h41 G pin a
  let x := childExteriorAnchor h41 G pin a
  let m : C(↥A, ↥(oldChildCoreComplement G pin a)) := ContinuousMap.inclusion h
  let k : C(↥(oldChildCoreComplement G pin a), ↥B) := ContinuousMap.inclusion sdiff_subset
  refine ⟨h, (compareRight_bijective_iff_child h41 G pin F a).trans ?_⟩
  have hmap : FundamentalGroup.map (childExteriorInBranch h41 G pin a) x =
      (FundamentalGroup.map k (m x)).comp (FundamentalGroup.map m x) :=
    B7Exterior.pi1_map_comp m k x
  rw [hmap]
  exact Function.Bijective.of_comp_iff (FundamentalGroup.map k (m x)) (hLocal x)

end Poincare4D.B7RestrictedPort
