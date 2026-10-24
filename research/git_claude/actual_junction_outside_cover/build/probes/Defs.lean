import CompactChartPiece
import TruncatedC3Incidence
open Poincare4D Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in [`Poincare4D.ThreeStageSmoothAtlas.jChart, `Poincare4D.ThreeStageSmoothAtlas.jChart_parent,
            `Poincare4D.ThreeStageSmoothAtlas.jWC_out, `Poincare4D.ThreeStageSmoothAtlas.jDisk_jOut,
            `Poincare4D.ThreeStageSmoothAtlas.cdisk_out, `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
            `Poincare4D.ThreeStageSmoothAtlas.jTau, `Poincare4D.ThreeStageSmoothAtlas.loop_lift] do
    match env.getModuleIdxFor? n with
    | some i => logInfo m!"{n} : module {env.header.moduleNames[i.toNat]!}"
    | none => logInfo m!"{n} : NOT FOUND"
