import B7CylinderModel
import ActualLocalCylinder

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff ContinuousMap
namespace Poincare4D.B7CylinderRim

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower SmoothStage)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open GlobalSelfPlumbing (Ambient)
open BlockSpineConstruction
open ThreeStageSmoothAtlas (blockSrc blockMap)
open SmoothStageLead (stageBlockMap)
open DifferentialGeometry.Topology
open SSRimCharts (polar)

variable {Q : LevelTree}

abbrev Kinks (Q : LevelTree) := Q.kinkCount 0 (rootVertex Q)
abbrev CarrierLabel (Q : LevelTree) := Option (FiniteKinkPorts.Label (Kinks Q))

def outsideCoordinates (o : FiniteKinkPorts.Outside (Kinks Q)) : Ambient := (o.1.val,o.2.val)

theorem outside_flow (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) (o : FiniteKinkPorts.Outside (Kinks Q))
    (hp : p.val = FiniteKinkPlumbing.outsideInclusion (RootSign Q) o) :
    cylinderPoint G p t = FiniteKinkPlumbing.outsideInclusion (RootSign Q) (outsideRun t o) := by
  rw [pinned_cylinderPoint G pin,hp,homotopy_outsideRun]

private theorem smul_polar (t r α : ℝ) : t • polar r α = polar (t*r) α := by
  change t • (r • (Circle.exp α : ℂ)) = (t*r) • (Circle.exp α : ℂ)
  exact smul_smul t r (Circle.exp α : ℂ)

theorem outside_flow_coordinates (t : unitInterval) (o : FiniteKinkPorts.Outside (Kinks Q))
    (α : ℝ) (hα : (o.2 : ℂ) = polar N α) :
    outsideCoordinates (outsideRun t o) = outsideForward ((α,(o.1 : ℂ)),t.val) := by
  refine Prod.ext rfl ?_
  change t.val • (o.2 : ℂ) = polar (t.val*N) α
  rw [hα,smul_polar]

theorem outside_stage_read (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) (o : FiniteKinkPorts.Outside (Kinks Q))
    (hp : p.val = FiniteKinkPlumbing.outsideInclusion (RootSign Q) o)
    (α : ℝ) (hα : (o.2 : ℂ) = polar N α)
    (hz : outsideForward ((α,(o.1 : ℂ)),t.val) ∈ blockSrc (none : CarrierLabel Q)) :
    rootIn Q (cylinderPoint G p t) =
      stageBlockMap Q 3 0 (Nat.zero_le 3) (rootVertex Q) none
        ⟨outsideForward ((α,(o.1 : ℂ)),t.val),hz⟩ := by
  rw [outside_flow G pin p t o hp]
  have he := outside_flow_coordinates t o α hα
  refine congrArg (rootIn Q) ?_
  change FiniteKinkPlumbing.outsideInclusion (RootSign Q) (outsideRun t o) =
    (blockMap (RootSign Q) none ⟨outsideForward ((α,(o.1 : ℂ)),t.val),hz⟩).val
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (RootSign Q))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem local_flow (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) (u : FiniteKinkPlumbing.LocalPatches (RootSign Q))
    (hp : p.val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u) :
    cylinderPoint G p t = FiniteKinkPlumbing.localsInclusion (RootSign Q) (localRun (RootSign Q) t u) := by
  rw [pinned_cylinderPoint G pin,hp,homotopy_localRun]

/-- From the literal pinned local flow, read the first strict arm in the
original local plumbing coordinates. Swapping arms gives the second case. -/
theorem local_flow_coordinates (t : unitInterval) (u : FiniteKinkPlumbing.LocalPatches (RootSign Q))
    (α : ℝ) (hu : (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim)
    (hα : (localCoordinates (RootSign Q u.1) u.2 : Ambient).2 = polar N α)
    (hlarge : N < ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).1‖) :
    (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient) =
      armForward ((α,(localCoordinates (RootSign Q u.1) u.2 : Ambient).1),t.val) := by
  let z := (localCoordinates (RootSign Q u.1) u.2 : Ambient)
  have hn : ‖z.2‖ = N := by
    rw [show z.2 = polar N α from hα,SSRimCharts.norm_polar N_pos.le]
  have ho : ‖z.2‖ ≤ ‖z.1‖ := hn.trans_le hlarge.le
  change (localCoordinates (RootSign Q u.1)
    (GlobalPlumbingRetraction.localHomotopy (RootSign Q u.1) (unitInterval.symm t,u.2)) : Ambient) = _
  rw [localCoordinates_homotopy,localCylinder_arm t z hu ho]
  refine Prod.ext rfl ?_
  change t.val • z.2 = polar (t.val*N) α
  rw [show z.2 = polar N α from hα,smul_polar]

theorem local_flow_coordinates_swap (t : unitInterval) (u : FiniteKinkPlumbing.LocalPatches (RootSign Q))
    (α : ℝ) (hu : (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim)
    (hα : (localCoordinates (RootSign Q u.1) u.2 : Ambient).1 = polar N α)
    (hlarge : N < ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).2‖) :
    (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient).swap =
      armForward ((α,(localCoordinates (RootSign Q u.1) u.2 : Ambient).2),t.val) := by
  let z := (localCoordinates (RootSign Q u.1) u.2 : Ambient)
  have hn : ‖z.1‖ = N := by
    rw [show z.1 = polar N α from hα,SSRimCharts.norm_polar N_pos.le]
  have ho : ‖z.swap.2‖ ≤ ‖z.swap.1‖ := hn.trans_le hlarge.le
  change (localCoordinates (RootSign Q u.1)
    (GlobalPlumbingRetraction.localHomotopy (RootSign Q u.1) (unitInterval.symm t,u.2)) : Ambient).swap = _
  rw [localCoordinates_homotopy,← localCylinder_swap,localCylinder_arm t z.swap (localRim_swap z hu) ho]
  refine Prod.ext rfl ?_
  change t.val • z.1 = polar (t.val*N) α
  rw [show z.1 = polar N α from hα,smul_polar]

theorem local_height_read (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) :
    BlockSpineConstruction.height (RootSign Q) (FiniteKinkPlumbing.localsInclusion (RootSign Q) u) =
      min ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).1‖
          ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).2‖ / N := rfl

theorem local_tie_persists (t : unitInterval) (u : FiniteKinkPlumbing.LocalPatches (RootSign Q))
    (hu : (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim)
    (he : ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).1‖ =
      ‖(localCoordinates (RootSign Q u.1) u.2 : Ambient).2‖) :
    ‖(localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient).1‖ = t.val*N ∧
      ‖(localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient).2‖ = t.val*N := by
  let z := (localCoordinates (RootSign Q u.1) u.2 : Ambient)
  have hh : ‖z.1‖ = N ∧ ‖z.2‖ = N := by
    rcases hu.2.2 with h | h
    · exact ⟨he.trans h.2,h.2⟩
    · exact ⟨h.1,he.symm.trans h.1⟩
  change ‖(localCoordinates (RootSign Q u.1)
      (GlobalPlumbingRetraction.localHomotopy (RootSign Q u.1) (unitInterval.symm t,u.2)) : Ambient).1‖ = _ ∧
    ‖(localCoordinates (RootSign Q u.1)
      (GlobalPlumbingRetraction.localHomotopy (RootSign Q u.1) (unitInterval.symm t,u.2)) : Ambient).2‖ = _
  rw [localCoordinates_homotopy]
  have hn := localCylinder_norms t z hu
  rw [hh.1,hh.2] at hn
  exact ⟨hn.1.trans (by ring),hn.2.trans (by ring)⟩

end Poincare4D.B7CylinderRim
