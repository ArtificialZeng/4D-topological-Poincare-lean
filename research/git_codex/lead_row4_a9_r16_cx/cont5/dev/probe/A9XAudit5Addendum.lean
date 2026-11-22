import A9XAudit5
import A9XInteriorBalls5
import A9XGeometryStageReduction5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Topology Lean Elab Command
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped Manifold ContDiff

example : Nonempty (stageInteriorInHandle unaryTower) :=
  stageInteriorReference_actual positivePinnedR32.smoothStage unaryPort
example : Nonempty (stageInteriorInHandle negativeUnaryTower) :=
  stageInteriorReference_actual negativePinnedR32.smoothStage negativeUnaryPort

example :
    joinedCore unaryPort (rightArmSource unaryPort rightArmContactParam) =
      joinedTorus unaryPort (rightArmTorusParam unaryPort) := rightArmContact_actual unaryPort
example :
    joinedCore negativeUnaryPort (rightArmSource negativeUnaryPort rightArmContactParam) =
      joinedTorus negativeUnaryPort (rightArmTorusParam negativeUnaryPort) :=
  rightArmContact_actual negativeUnaryPort

example {Q : LevelTree} (S : SmoothStage Q 2) (C : OrientedCharts FourSpace (Handle Q))
    (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (h : JoinedCoreStageRegular S a) :
    TransverseSingle (joinedTorusImmersion S C hC hcover a)
      (joinedCoreImmersionOfStage S C hC hcover a h) := joinedSingleOfStage S C hC hcover a h

run_cmd do
  let env ← getEnv
  let ns := `Poincare4D.A9X
  let roots := #[
    (`A9XInteriorJacobian5,`interiorHandleChart_determinant_ne_zero),
    (`A9XInteriorBalls5,`stageInteriorReference_actual),
    (`A9XInteriorBalls5,`stageInteriorReference_source),
    (`A9XInteriorBalls5,`interiorBallChart_preconnected),
    (`A9XRightArmGerm5,`rightArmContact_actual),
    (`A9XRadialCriterion5,`coprod_det_of_radial_read),
    (`A9XContactRegular5,`joinedCore_regular_at_contact),
    (`A9XContactNativeDet5,`rightArmNative_determinant_ne_zero),
    (`A9XContactCommonDet5,`joinedCore_rootContact_determinant),
    (`A9XCoreImmersion5,`joinedCoreImmersionOfStage),
    (`A9XGeometryStageReduction5,`joinedSingleOfStage),
    (`A9XGeometryStageReduction5,`positivePinnedGeometryR32OfStage),
    (`A9XGeometryStageReduction5,`negativePinnedGeometryR32OfStage)]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut axs : Std.HashSet Name := {}
  for (m,k) in roots do
    let n := ns ++ k
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"
    for k in env.header.moduleData[i.toNat]!.constNames do
      let some c := env.find? k | throwError "Missing owned declaration {k}"
      if c.isAxiom || c.isUnsafe || c.isPartial || k.toString.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env k).isSome then
        throwError "Disallowed owned declaration {k}"
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected closure axiom {ax} in {n}"
      axs := axs.insert ax
  unless allowed.all axs.contains do throwError "Unexpected total closure axiom set {axs.toArray}"
  logInfo m!"A9X_AUDIT5_ADDENDUM_PASS ROOTS {roots.size} CLOSURE_AXIOMS {axs.toArray}"
