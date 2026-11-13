import PCA2Formula
import PCollEstimate
import PCollHomeo
import Lean
open Poincare4D ThreeStageSmoothAtlas
#print parentCoord
#print FiniteKinkPorts.Outside
#print FiniteKinkPorts.Base
#check mem_closedBall_zero_iff
#check expI
#check norm_expI
#check smoothGraph_zero
#check collarRadius_bounds
#check ExplicitPeriodicTube.radius_lt_width
open Lean Elab Command in
run_cmd do
  for (n, _) in (← getEnv).constants.toList do
    if (`Poincare4D.BoundaryPeriodicOutside).isPrefixOf n &&
        (n.toString.contains "mem" || n.toString.contains "norm" || n.toString.contains "dist") then
      logInfo m!"{n}"
