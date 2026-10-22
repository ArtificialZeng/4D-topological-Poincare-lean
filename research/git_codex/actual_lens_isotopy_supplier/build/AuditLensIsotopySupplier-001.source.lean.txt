import LensIsotopyConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`Mathlib.Analysis.CStarAlgebra.Classes,
    `Mathlib.Topology.UniformSpace.Matrix,
    `Mathlib.Analysis.CStarAlgebra.Matrix,
    `DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.SmoothGlobalFlow,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantOutsideCompactFlow,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.FlowSupport,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.CompactFlowGerm,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.CompactLinearGerm,
    `DifferentialGeometry.Analysis.Calculus.Cutoff.LipschitzCutoff,
    `DifferentialGeometry.Analysis.Calculus.Cutoff.SmallGermCutoff,
    `DifferentialGeometry.Analysis.Calculus.Inverse.VectorParameterizedInverse,
    `DifferentialGeometry.Analysis.Calculus.Interpolation.SmallPerturbation,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.IdentityTangentGerm,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.LinearGermRealization,
    `DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates,
    `DifferentialGeometry.Analysis.Calculus.Inverse.LocalDiffeomorphStraightening,
    `DifferentialGeometry.Analysis.Calculus.Interpolation.RadialContraction,
    `DifferentialGeometry.Analysis.ODE.Flow.Planar.CompactPointMotion,
    `DifferentialGeometry.Topology.Manifold.EmbeddedBallContraction,
    `DifferentialGeometry.Topology.Manifold.EmbeddedBallStraightening,
    `DifferentialGeometry.Topology.Manifold.BallChartPalaisTransport,
    `DifferentialGeometry.Topology.Manifold.SupportedBallTransport,
    `DifferentialGeometry.Topology.Manifold.AffineBallTransport,
    `DifferentialGeometry.Topology.Manifold.AffineBallIsotopy,
    `DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans,
    `LensIsotopySupplier,
    `LensIsotopyConsumer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut counts : NameMap Nat := {}
  for (n, ci) in env.constants.toList do
    let mn := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditLensIsotopySupplier
    if mn == `AuditLensIsotopySupplier then throwError "Audit introduced declaration {n}"
    if owned.contains mn then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/axiom/implementedBy owned declaration {n}"
      total := total + 1
      counts := counts.insert mn ((counts.find? mn).getD 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{mn}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for mn in owned do
    let count := (counts.find? mn).getD 0
    if count == 0 then throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftTermElabM do
    let target := mkConst `Poincare4D.ActualLensIsotopySupplier.actualCompactChartIsotopyTarget
    for n in #[`Poincare4D.ActualLensIsotopySupplier.exact_original_radius_consumer,
        `DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius] do
      let ty ← Lean.Meta.inferType (mkConst n)
      unless ← Lean.Meta.isDefEq ty target do throwError "Exact raw type mismatch {n}"
  liftIO <| IO.println "EXACT_ORIGINAL_GENERIC_RADIUS_TYPE_PASS"
  liftIO <| IO.println "ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS; AUDIT_ZERO_DECLARATIONS"
#print axioms DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
#print axioms Poincare4D.ActualLensIsotopySupplier.exact_original_radius_consumer
