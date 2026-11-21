import A9XPositiveStationary4
import A9XNegativeImageChange4
import A9XNegativePin4
import A9XNegativeBoundary4
import A9XPolarSource4
import A9XActualBendRegular4
import A9XCompatibleRoundedBends4
import A9XExactTaperSupport4
import A9XNegativeIncidence4
import A9XNegativeJoinObstruction4
import A9XPinnedCap4
import Lean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Topology Lean Elab Command
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped Manifold ContDiff

example {Q : LevelTree} {S : SmoothStage Q 2} {B : BendNeighborhoodR32 Q}
    (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B)
    (hc : CapInteriorSmoothingTargetR32 R E) (hw : ParallelCapWhitneyPairingTargetR32 R E) :
    Nonempty (Row3WhitneyDualR32 R E) := a9TargetR32_of_parts hc hw

example : BlockPin positivePinnedR32 := positivePinnedR32_pin
example : IsEmpty (Row3GeometryR32 unaryTower positivePinnedR32.smoothStage (fun _ => ∅)) :=
  positivePinned_empty_bend_R32

example : BlockPin negativePinnedR32 := negativePinnedR32_pin
example (a : PortIndex negativeUnaryTower 1) :
    IsProperMap (negativePinnedTrackR32 a) ∧ IsClosed (negativeBendNeighborhood a) ∧
      (∀ z, negativePinnedTrackR32 a (0,z) = actualExtendedCore negativeUnaryTower a z) ∧
      (∀ z, negativePinnedTrackR32 a (1,z) = negativePinnedCoreR32 a z) ∧
      (∀ m z, z ∉ negativeBendNeighborhood a →
        negativePinnedTrackR32 a (m,z) = actualExtendedCore negativeUnaryTower a z) ∧
      IsProperMap (negativePinnedCoreR32 a) := negativePinnedTrackR32_spec a

example : ∃ z : Plane,
    (negativePinnedCoreR32 negativeUnaryPort z).val ∉ extendedCoreSet negativeUnaryTower negativeUnaryPort :=
  negativeRoundedCore_has_new_point negativePinnedR32.smoothStage negativeUnaryPort rfl

example : IsEmpty
    (Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage negativeBendNeighborhood) :=
  negativePinned_bend_only_R32_empty

example : IsClosed (negativeBendTaperSupport negativeUnaryPort) :=
  negativeBendTaperSupport_closed negativeUnaryPort

example (m : unitInterval) (z : Plane) (hz : z ∉ negativeBendTaperSupport negativeUnaryPort) :
    negativePinnedTrackR32 negativeUnaryPort (m,z) =
      actualExtendedCore negativeUnaryTower negativeUnaryPort z :=
  negativeCoreTrack_fixed_off_taper negativeUnaryPort rfl m z hz

example : ∃ z : Plane,
    A9A.inwardTorus negativeUnaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds
      negativeUnaryPort (Circle.exp (3*Real.pi/2),Circle.exp (3*Real.pi/2)) =
      negativePinnedCoreR32 negativeUnaryPort z := negativePinnedInwardTorus_incidence

example (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : LeftBendParameter)
    (hs : |s.val| ≤ bendWidth u.val) (z : Plane)
    (hz : z ∈ ({bendSourcePoint (leftBendMark negativeUnaryPort s) u,
      bendSourcePoint (rightBendMark negativeUnaryPort s) u} : Set Plane)) :
    letI := negativePinnedR32.smoothStage.charts
    let f := fun w : Plane => (negativePinnedCoreR32 negativeUnaryPort w).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z) :=
  negativeRoundedCore_regular_at_bends negativePinnedR32.smoothStage negativeUnaryPort
    rfl u hu₀ hu₁ s hs z hz

example {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (m : unitInterval) (z : UnitDisk)
    (hz : 3/4 ≤ ‖(z : ℂ)‖) :
    unfoldedGluedCapTrack R a b r hr (m,z) =
      unfoldedCircleCollarPush R a b r hr (gluedCapCollarCoordinate ⟨(m,z),hz⟩) :=
  unfoldedGluedCapTrack_collar R a b r hr m z hz

example : OutputsR32 unaryTower := positivePinnedOutputR32
example : OutputsR32 negativeUnaryTower := negativePinnedOutputR32

example (b : Bool) :
    C(unitInterval × UnitDisk,Complement unaryTower) := positivePinnedGluedCapR32 b

example (b : Bool) :
    C(unitInterval × UnitDisk,Complement negativeUnaryTower) := negativePinnedGluedCapR32 b

run_cmd do
  let env ← getEnv
  let ns := `Poincare4D.A9X
  let modules := #[`A9XActualBendRegular4,`A9XBendProfile4,`A9XBendRank4,`A9XCapRimExtension4,
    `A9XCompatibleRoundedBends4,`A9XCoreTrack4,`A9XCornerDisarmed4,`A9XExactTaperSupport4,
    `A9XGluedCap4,`A9XLeftBend4,`A9XLeftBendSupport4,`A9XLeftCylinderTrack4,
    `A9XLeftProperTrack4,`A9XNativeSheet4,`A9XNegativeBendChart4,`A9XNegativeBoundary4,
    `A9XNegativeCylinderTrack4,`A9XNegativeImageChange4,`A9XNegativeIncidence4,`A9XNegativeJoinObstruction4,
    `A9XNegativePin4,`A9XNegativeProperTrack4,`A9XNegativeSeamGerm4,`A9XNegativeSeamRead4,
    `A9XNegativeTorusPreserved4,`A9XNegativeTrackLocality4,`A9XOutsideGenerator4,`A9XPolarSource4,
    `A9XPositiveGerm4,`A9XPositiveRank4,`A9XPositiveSeam4,`A9XPositiveStationary4,
    `A9XRawCoreStage4,`A9XRightBend4,`A9XRightBendSupport4,`A9XSeamCurvature4,
    `A9XStatementsR32,`A9XStrictCoreRank4]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
  for (n,m) in #[
    (ns ++ `Row3GeometryR32,`A9XStatementsR32),
    (ns ++ `a9TargetR32_of_parts,`A9XStatementsR32),
    (ns ++ `torusCompressionBridgeTargetR32_of_parts,`A9XStatementsR32),
    (ns ++ `positivePinned_empty_bend_R32,`A9XPositiveStationary4),
    (ns ++ `negativePinnedTrackR32_spec,`A9XNegativePin4),
    (ns ++ `negativeRoundedCore_left_read,`A9XNegativeBendChart4),
    (ns ++ `negativeRoundedCore_right_read,`A9XNegativeBendChart4),
    (ns ++ `negativeRoundedCore_has_new_point,`A9XNegativeImageChange4),
    (ns ++ `negativePinned_bend_only_R32_empty,`A9XNegativeJoinObstruction4),
    (ns ++ `negativeRoundedCore_regular_at_bends,`A9XActualBendRegular4),
    (ns ++ `negativeCoreTrack_fixed_off_taper,`A9XExactTaperSupport4),
    (ns ++ `negativePinnedInwardTorus_incidence,`A9XNegativeIncidence4),
    (ns ++ `unfoldedGluedCapTrack,`A9XGluedCap4),
    (ns ++ `negativePinnedGluedCapR32,`A9XPinnedCap4)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"
  for n in owned do
    let some c := env.find? n | throwError "Missing owned declaration {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut axs : Std.HashSet Name := {}
  for n in owned do
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected closure axiom {ax} in {n}"
      axs := axs.insert ax
  unless allowed.all axs.contains do throwError "Unexpected total closure axiom set {axs.toArray}"
  logInfo m!"A9X_AUDIT4_PASS OWNED {owned.size} CLOSURE_AXIOMS {axs.toArray}"
