import PCEMain
import PCEInterpolation
import Lean
#check Poincare4D.ParentCollarLead.PCA2.core_local_formula
#check Poincare4D.ParentCollarLead.RevPC.jLocalR_core
#check Poincare4D.ParentCollarLead.jLocalR2_far
#check Poincare4D.ThreeStageSmoothAtlas.slice_diff_zero
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.startsWith "Poincare4D." &&
      ((s.contains "continuous" && (s.contains "jLocal" || s.contains "collar")) ||
       (s.contains "RevPC" && (s.contains "core" || s.contains "cone")) ||
       s.contains "jDisk_jLocal" || s.contains "jLocal_disk" || s.contains "cdisk_local") then
      if count < 35 then logInfo m!"{n}"
      count := count + 1
