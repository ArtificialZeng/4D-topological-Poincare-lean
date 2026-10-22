import CoorientedBoundaryConsumer

set_option pp.explicit false
set_option pp.universes false
#check @Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget
#check @Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget_holds
#check @Poincare4D.ActualCoorientedBoundaryPair.exact_raw_cooriented_boundary_consumer

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    for n in #[`Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget,
        `Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget_holds] do
      let ci ← getConstInfo n
      forallTelescope ci.type fun xs body => do
        logInfo m!"TELESCOPE {n}: {xs.size} binders"
        for x in xs do
          let d ← x.fvarId!.getDecl
          logInfo m!"BINDER {d.userName}: {d.type}"
        logInfo m!"BODY {body}"
