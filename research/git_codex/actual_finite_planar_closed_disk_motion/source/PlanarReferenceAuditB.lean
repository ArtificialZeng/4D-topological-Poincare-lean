import PlanarRefVectorParameterizedInverse
import PlanarRefSmallPerturbation
import PlanarRefIdentityTangentGerm
import PlanarRefEuclideanBoundaryCoordinates
import PlanarRefLocalDiffeomorphStraightening
import PlanarRefEmbeddedBallContraction
import PlanarRefEmbeddedBallStraightening
import PlanarRefBallChartPalaisTransport
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotionGate
theorem PlanarReferenceAuditB_packet : True := trivial
end Poincare4D.ActualFinitePlanarClosedDiskMotionGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`PlanarRefVectorParameterizedInverse,`PlanarRefSmallPerturbation,`PlanarRefIdentityTangentGerm,`PlanarRefEuclideanBoundaryCoordinates,`PlanarRefLocalDiffeomorphStraightening,`PlanarRefEmbeddedBallContraction,`PlanarRefEmbeddedBallStraightening,`PlanarRefBallChartPalaisTransport,`PlanarReferenceAuditB]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `PlanarReferenceAuditB
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
    liftIO <| IO.println s!"OWNED_MODULE {m} {moduleCounts.getD m 0}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} STD3 {allowed}"
