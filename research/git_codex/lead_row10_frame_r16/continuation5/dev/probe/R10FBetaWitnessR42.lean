import R10FBetaSepR42
import RGCNonVacuity
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 ActualStableStage JointAssociation JointAssociationR4 ActualBetaDesignR4
open ActualBetaDesign (Disk)
open CoreCassonTarget (NoTerminalVertices)
open CorrectedPresentation (actualRetainedHomeomorph)
open ThreadingContract (OpenCollar)

open Lean in
private def witnessPrivateName (field : String) : Name :=
  ((Name.num `_private.RGCActualBetaWitness 0) ++ `Poincare4D.ActualBetaDesignR4).str field

open Lean in
local elab "witnessRawCoordinates" : term => pure (mkConst (witnessPrivateName "rawChartCC"))

open Lean in
local elab "witnessRawBounds" : term => pure (mkConst (witnessPrivateName "rawChartCC_bounds"))

variable (T : LevelTree) (hT : NoTerminalVertices T)

/-- The standalone R4 witness does not instantiate the selected meeting.
Its artificial disks lie inside its raw wide collar. The private constants
refer only to the formula for that frozen witness. -/
theorem explicit_disk_inside_collar (n : ℕ) :
    range ((actualBetaPresentationR4 T hT).disk n) ⊆
      range (actualBetaPresentationR4 T hT).collar := by
  rintro _ ⟨x,rfl⟩
  let v := planeEmb x
  let z := witnessRawCoordinates T hT n v
  have hz := witnessRawBounds T hT n v
  let u : OpenCollar T (actualBetaPresentationR4 T hT).cut :=
    ⟨(⟨z.1,mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
       ⟨z.2,mem_ball_zero_iff.mpr hz.2.2.1⟩),hz.1⟩
  refine ⟨u, ?_⟩
  rfl

theorem explicit_beta_not_sep : ¬ betaCollarSeparationTargetR4 (actualBetaPresentationR4 T hT) := by
  let x : Disk := ⟨0,mem_closedBall_self zero_le_one⟩
  let y := (actualBetaPresentationR4 T hT).disk 0 x
  intro h
  exact (disjoint_left.mp h) (explicit_disk_inside_collar T hT 0 (mem_range_self x))
    (Or.inr (mem_iUnion.mpr ⟨0,mem_range_self x⟩))

theorem no_meeting_with_explicit_beta {O : OrderedAssociation T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O (definingData T hT) Y) :
    M.B ≠ actualBetaPresentationR4 T hT := by
  intro h
  exact explicit_beta_not_sep T hT (h ▸ sep_of_meeting M)

end Poincare4D.R10F.R42
