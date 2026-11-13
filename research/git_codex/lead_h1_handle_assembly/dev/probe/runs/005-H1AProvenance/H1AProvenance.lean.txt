import H1ASuppliers
import HMNeatR21
import HMRetract2
import HGMain
import H1HandleReduceR21
import H1I1Target
import Lean
open Poincare4D
#check @H1.improveTarget_zero_holds
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let names : Array Name := #[
    `Poincare4D.H1.Handle.handleCollarTarget,
    `Poincare4D.H1.Handle.handleTubularTarget,
    `Poincare4D.H1.Handle.handleNormalFormTarget,
    `Poincare4D.H1.Handle.ht_oneCoreTubularTarget,
    `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget,
    `Poincare4D.H1.Handle.handleCollarTarget_holds_of_compactLevelCollars,
    `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget_holds,
    `Poincare4D.H1.Handle.ha_flowRegularityTarget_holds,
    `Poincare4D.H1.Handle.ha_centerChartTarget_holds,
    `Poincare4D.H1.Handle.ha_radialFieldTarget_holds,
    `Poincare4D.H1.Handle.ha_shrinkTubeTarget_holds,
    `Poincare4D.H1.Handle.ha_adaptTubeTarget_holds,
    `Poincare4D.H1.Handle.ht_oneCoreTubularTarget_of_parts,
    `Poincare4D.H1.Handle.handleTubularTarget_iff_oneCore,
    `Poincare4D.H1.Handle.handleTubularTarget_holds,
    `Poincare4D.H1.Handle.handleNeatModelTargetR21_holds,
    `Poincare4D.H1.Handle.HM.modelRetractTarget_holds,
    `Poincare4D.H1.Handle.handleGlueTarget_holds,
    `Poincare4D.H1.Handle.handleModelExistsTargetR21_of_split,
    `Poincare4D.H1.Handle.handleNeatTargetR2_attach_of_splitR21,
    `Poincare4D.H1.Handle.improveTargets_of_splitR21,
    `Poincare4D.H1.improveTarget_zero_holds]
  for n in names do
    let some _ := env.find? n | throwError "Unknown constant {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Unknown module {n}"
    liftIO <| IO.println s!"PROVENANCE {n} {env.header.moduleNames[idx.toNat]!}"
  let targets : Array Name := #[`Poincare4D.H1.Handle.i2GeometryW,
    `Poincare4D.H1.Handle.i3GeometryW, `Poincare4D.H1.Handle.i4GeometryWR21,
    `Poincare4D.H1.Handle.i5GeometryW, `Poincare4D.H1.Handle.stagesMeetFrontier]
  for target in targets do
    let mut found : Array Name := #[]
    for (n, ci) in env.constants.toList do
      if ci.isTheorem && n.toString.endsWith "_holds" && ci.type.getUsedConstants.contains target then
        found := found.push n
    liftIO <| IO.println s!"AVAILABLE_HOLDS {target} {found}"
