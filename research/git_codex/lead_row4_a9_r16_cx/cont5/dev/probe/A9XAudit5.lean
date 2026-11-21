import A9XGeometryAssembly5
import A9XJoinRetainsBends5
import A9XInteriorAtlas5
import A9XJoinNeighborhood5
import A9XContactGerm5
import Lean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Topology Lean Elab Command
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped Manifold ContDiff

example : BlockPin positivePinnedR32 := positivePinnedR32_pin
example : BlockPin negativePinnedR32 := negativePinnedR32_pin
example : IsProperMap positivePinnedJoinTrack := positivePinnedJoinTrack_proper
example : IsProperMap negativePinnedJoinTrack := negativePinnedJoinTrack_proper

example {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) :
    (∀ z, joinTrack a (0,z) = actualExtendedCore Q a z) ∧
    (∀ z, joinTrack a (1,z) = joinedCore a z) ∧
    IsClosed (joinSupport a) ∧
    (∀ (m : unitInterval) z, z ∉ joinSupport a →
      joinTrack a (m,z) = actualExtendedCore Q a z) ∧
    (∀ (m : unitInterval) z, (joinTrack a (m,z)).val ∉ physicalBoundary Q 2) :=
  ⟨joinTrack_zero a,joinTrack_one a,joinSupport_closed a,joinTrack_fixed a,
    joinTrack_off_physicalBoundary S a⟩

example {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1)
    (m : unitInterval) (z : Plane) (p : S1 × S1) :
    joinTrack a (m,z) = A9A.inwardTorus Q r hr a p ↔
      actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p :=
  joinTrack_torus_incidence_iff a r hr m z p

example : ∃! k : (S1 × S1) × Plane, joinedTorus unaryPort k.1 = joinedCore unaryPort k.2 :=
  joinedCoreContact_existsUnique unaryPort

example : ∃! k : (S1 × S1) × Plane, joinedTorus negativeUnaryPort k.1 = joinedCore negativeUnaryPort k.2 :=
  joinedCoreContact_existsUnique negativeUnaryPort

example {Q : LevelTree} (S : SmoothStage Q 2) (h : interiorOrientationTarget S) :
    RootChartsCompatible S (interiorOrientedChartsOfSigns S h) ∧
    ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 →
      x.val ∈ (interiorOrientedChartsOfSigns S h).regular :=
  ⟨interiorOrientedCharts_compatible S h,interiorOrientedCharts_cover S h⟩

example {Q : LevelTree} (S : SmoothStage Q 2) (C : OrientedCharts FourSpace (Handle Q))
    (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) :
    (joinedTorusImmersion S C hC hcover a).source.regular = univ := rfl

example (C : OrientedCharts FourSpace (Handle unaryTower))
    (hC : RootChartsCompatible positivePinnedR32.smoothStage C)
    (hcover : ∀ x : Stage unaryTower 2, x ∉ physicalBoundary unaryTower 2 → x.val ∈ C.regular)
    (I : JoinedCoreImmersions C) (hI : ∀ a, (I a).source.regular = univ)
    (hcross : ∀ a, Row4Design.NormalCrossings (I a)) (p : S1 × S1) (z : Plane)
    (h : TransverseAt (joinedTorusImmersion positivePinnedR32.smoothStage C hC hcover unaryPort)
      (I unaryPort) p z) : Row3GeometryR32 unaryTower positivePinnedR32.smoothStage joinSupport :=
  unaryGeometryR32OfParts positivePinnedR32.smoothStage unaryPort unaryPort_unique C hC hcover I hI hcross p z h

example (C : OrientedCharts FourSpace (Handle negativeUnaryTower))
    (hC : RootChartsCompatible negativePinnedR32.smoothStage C)
    (hcover : ∀ x : Stage negativeUnaryTower 2,
      x ∉ physicalBoundary negativeUnaryTower 2 → x.val ∈ C.regular)
    (I : JoinedCoreImmersions C) (hI : ∀ a, (I a).source.regular = univ)
    (hcross : ∀ a, Row4Design.NormalCrossings (I a)) (p : S1 × S1) (z : Plane)
    (h : TransverseAt (joinedTorusImmersion negativePinnedR32.smoothStage C hC hcover negativeUnaryPort)
      (I negativeUnaryPort) p z) : Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage joinSupport :=
  unaryGeometryR32OfParts negativePinnedR32.smoothStage negativeUnaryPort negativeUnaryPort_unique
    C hC hcover I hI hcross p z h

run_cmd do
  let env ← getEnv
  let ns := `Poincare4D.A9X
  let modules := #[`A9XAngularJoinPaste5,`A9XClosedPort5,`A9XCommonTorus5,
    `A9XGeometryAssembly5,`A9XInteriorAtlas5,`A9XInteriorTransitions5,`A9XJoinAvoidTorus5,
    `A9XJoinBaseline5,`A9XJoinBaselineDef5,`A9XJoinCylinder5,`A9XJoinDisjoint5,
    `A9XJoinFlow5,`A9XJoinHinge5,`A9XJoinMotion5,`A9XJoinProfile5,`A9XJoinRetainsBends5,
    `A9XJoinSource5,`A9XJoinSpec5,`A9XJoinStageRank5,`A9XJoinSupport5,`A9XJoinTrack5,
    `A9XLiteralAngles5,`A9XLiteralContact5,`A9XOrdinaryBounds5,`A9XOrdinaryMarks5,
    `A9XOrdinaryParameters5,`A9XOrdinaryProfile5,`A9XOrdinaryRank5,`A9XOrdinaryRoot5,
    `A9XPositiveLeftFlow5,`A9XRightArmContact5,`A9XRootInterior5,`A9XStageInteriorChart5,
    `A9XStagePort5,`A9XJoinNeighborhood5,`A9XContactGerm5]
  let roots := #[
    (ns ++ `Row3GeometryR32,`A9XStatementsR32),
    (ns ++ `joinSupport,`A9XJoinSupport5),
    (ns ++ `joinTrack,`A9XJoinTrack5),
    (ns ++ `joinTrack_spec,`A9XOrdinaryRoot5),
    (ns ++ `pinnedOrdinaryWindows_actual,`A9XOrdinaryRoot5),
    (ns ++ `joinedCore_ordinary_in_compatible_atlas,`A9XOrdinaryRoot5),
    (ns ++ `joinedCore_regular_at_negative_bends,`A9XJoinRetainsBends5),
    (ns ++ `interiorOrientedCharts_compatible,`A9XInteriorAtlas5),
    (ns ++ `interiorOrientedCharts_cover,`A9XInteriorAtlas5),
    (ns ++ `compatibleInwardTorusImmersion,`A9XCommonTorus5),
    (ns ++ `joinedCoreContact_existsUnique,`A9XRightArmContact5),
    (ns ++ `unaryGeometryR32OfParts,`A9XGeometryAssembly5),
    (ns ++ `ordinaryJoin_interior_joinSupport,`A9XJoinNeighborhood5),
    (ns ++ `negativeBends_interior_joinSupport,`A9XJoinNeighborhood5),
    (ns ++ `joinedCore_eq_literal_near_contact,`A9XContactGerm5)]
  let mut count : Nat := 0
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    for n in names do
      let some c := env.find? n | throwError "Missing owned declaration {n}"
      if c.isAxiom || c.isUnsafe || c.isPartial || n.toString.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
      count := count + 1
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut axs : Std.HashSet Name := {}
  for (n,m) in roots do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected closure axiom {ax} in {n}"
      axs := axs.insert ax
  unless allowed.all axs.contains do throwError "Unexpected total closure axiom set {axs.toArray}"
  logInfo m!"A9X_AUDIT5_PASS OWNED {count} ROOTS {roots.size} CLOSURE_AXIOMS {axs.toArray}"
