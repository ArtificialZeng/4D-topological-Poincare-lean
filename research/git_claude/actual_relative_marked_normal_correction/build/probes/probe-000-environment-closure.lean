import DifferentialGeometry.Analysis.Calculus.Interpolation.SmallPerturbation
import DifferentialGeometry.Analysis.Calculus.Cutoff.LipschitzCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Germ
import IsolationCore
open Lean in
run_cmd do
  let env ← getEnv
  IO.FS.writeFile "/private/tmp/claude-502/-Users-zeng--codex--chatgpt-projects-g-p-6ad1415d97d4819196422fe58fd19182/28dff9d2-837e-4a05-bbae-7d2de667d629/scratchpad/n4d3/mods.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map toString))
#check @DifferentialGeometry.Analysis.exists_diffeomorphs_of_small_lipschitz_displacement
#check @DifferentialGeometry.Analysis.lipschitzWith_cutoff_smul
#check @Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds
#check @ContDiff.lipschitzWith_of_hasCompactSupport
example : HasContDiffBump (Poincare4D.ActualSmoothMorseNormalProducts.E2 × Poincare4D.ActualSmoothMorseNormalProducts.E2) := inferInstance
