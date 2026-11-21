import A9XStagedAudit6
import A9XGeometryResidues6
import A9XPositiveSourceGauge6
import A9XCoreBlockSeparation6
import A9XExteriorArmRegular6
import A9XExteriorCoincidences6
import Lean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Topology Lean Elab Command
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteKinkPorts (center)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped Manifold ContDiff

example : RootChartsCompatible positivePinnedR32.smoothStage positivePinnedAtlas :=
  positivePinnedAtlas_compatible
example : RootChartsCompatible negativePinnedR32.smoothStage negativePinnedAtlas :=
  negativePinnedAtlas_compatible

example (x : Stage unaryTower 2) (h : x ∉ physicalBoundary unaryTower 2) :
    x.val ∈ positivePinnedAtlas.regular := positivePinnedAtlas_cover x h
example (x : Stage negativeUnaryTower 2) (h : x ∉ physicalBoundary negativeUnaryTower 2) :
    x.val ∈ negativePinnedAtlas.regular := negativePinnedAtlas_cover x h

example : ¬ JoinedCoreStageRegular positivePinnedR32.smoothStage unaryPort :=
  positivePinned_not_joinedCoreStageRegular

example : IsEmpty {E : Row3GeometryR32 unaryTower positivePinnedR32.smoothStage joinSupport //
    (E.core_immersion unaryPort).source = standardCharts Plane} :=
  positivePinned_standardSource_geometry_empty

example : (positivePinnedTorusImmersion unaryPort).source.regular = univ :=
  positivePinnedTorus_regular unaryPort
example : (negativePinnedTorusImmersion negativeUnaryPort).source.regular = univ :=
  negativePinnedTorus_regular negativeUnaryPort

example : joinedCore unaryPort (center (positiveChildKink,false)) =
    joinedCore unaryPort (center (positiveChildKink,true)) :=
  joinedCore_child_centres_meet unaryPort positiveChildKink
example : joinedCore negativeUnaryPort (center (negativeChildKink,false)) =
    joinedCore negativeUnaryPort (center (negativeChildKink,true)) :=
  joinedCore_child_centres_meet negativeUnaryPort negativeChildKink

example (hA : JoinedCoreAttachingRegular negativePinnedR32.smoothStage negativeUnaryPort)
    (hR : JoinedCoreStrictExteriorRegular negativePinnedR32.smoothStage negativeUnaryPort)
    (hE : JoinedCoreNoExteriorDoublePoints negativeUnaryPort) :
    Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage joinSupport :=
  negativePinnedGeometryOfResidues hA hR hE

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `Poincare4D.A9X
  let roots := #[
    (`A9XPinnedAtlas6,`positivePinnedAtlas_compatible),
    (`A9XPinnedAtlas6,`negativePinnedAtlas_compatible),
    (`A9XStandardCoreObstruction6,`positivePinned_not_joinedCoreStageRegular),
    (`A9XStandardCoreObstruction6,`positivePinned_standardSource_geometry_empty),
    (`A9XPositiveSourceGauge6,`positiveGaugeChart),
    (`A9XDiskRegular6,`joinedCore_regular_in_strict_disk),
    (`A9XExteriorArmRegular6,`joinedCore_regular_on_strict_right_arm),
    (`A9XAttachingResidue6,`joinedCoreStageRegular_iff_residues),
    (`A9XAttachingNeedsSeamChart6,`joinedCore_attaching_not_blockChart),
    (`A9XCoreBlockSeparation6,`noExteriorDoublePoints_of_closedExteriorInjective),
    (`A9XExteriorCoincidences6,`actualExtendedCore_closedExterior_injective),
    (`A9XExteriorCoincidences6,`joinedCore_exterior_coincidence_meets_taper),
    (`A9XChildDoublePoints6,`childDisk_coincidence_classification),
    (`A9XChildCrossingRead6,`joinedCore_child_centres_meet),
    (`A9XChildCrossingRank6,`joinedCore_child_crossing_det),
    (`A9XCrossingsReduction6,`joinedCoreNormalCrossingsOfNoExterior),
    (`A9XPinnedTori6,`positivePinnedTorus_regular),
    (`A9XPinnedTori6,`negativePinnedTorus_regular),
    (`A9XPinnedTori6,`joinedSingleOfStandardAtContact),
    (`A9XGeometryResidues6,`positivePinnedGeometryOfRechartedCore),
    (`A9XGeometryResidues6,`negativePinnedGeometryOfResidues)]
  let mut axs : Std.HashSet Name := {}
  let mut mods : Std.HashSet Name := {}
  for (m,k) in roots do
    let n := ns ++ k
    let some i := env.getModuleIdxFor? n | throwError "Missing root {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong module for {n}"
    unless mods.contains m do
      mods := mods.insert m
      for k in env.header.moduleData[i.toNat]!.constNames do
        let some ci := env.find? k | throwError "Missing owned declaration {k}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || k.toString.endsWith "_unsafe_rec" ||
            (Lean.Compiler.getImplementedBy? env k).isSome then
          throwError "Disallowed owned declaration {k}"
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected closure axiom {ax} in {n}"
      axs := axs.insert ax
  unless allowed.all axs.contains do throwError "Unexpected combined axiom set {axs.toArray}"
  for k in #[ns ++ `positivePinnedGeometryR32, ns ++ `negativePinnedGeometryR32] do
    if (env.find? k).isSome then throwError "Update this partial audit to check the closed type of {k}"
  logInfo m!"A9X_AUDIT6_PASS {roots.size} roots, axioms {axs.toArray}, zero requested closed terms"
