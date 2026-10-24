import NativeInteriorCharts
import ManifoldCompletionTarget
import CapPairingIncidence
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  if m.toString.contains "Completion" then liftIO <| IO.println s!"LOADED {m}"
 for m in #[`NativeInteriorCharts,`ManifoldCompletionTarget,`ManifoldRelativeFinal,`ManifoldCompletionConsumer] do
  liftIO <| IO.println s!"OBJECT {m}: {← findOLean m}"
 for n in #[`Poincare4D.ManifoldRelativeCompletion.finite_euclidean_chart_cover,`Poincare4D.ManifoldRelativeCompletion.rawTarget,`Poincare4D.ManifoldRelativeCompletion.rawTarget_holds,`Poincare4D.ManifoldRelativeCompletion.nativeChartTarget] do
  liftIO <| IO.println s!"CONSTANT {n}: {env.contains n} MODULE {env.getModuleIdxFor? n}"
