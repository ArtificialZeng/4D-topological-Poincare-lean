import I5XCarrierRound
import Lean

set_option autoImplicit false

open Set Metric Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X.Audit4

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let elaborateExpected (stx : TSyntax `term) : TermElabM Expr := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved audit type: {stx}"
      return expected
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← elaborateExpected stx
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do
        throwError "Exact type mismatch for {n}\nActual: {info.type}\nExpected: {expected}"
    let carrier ← elaborateExpected (← `(
      ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f → IsCompact {x | f x ≤ 1/2} →
        (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) →
        ∀ F : Disk 2 ≃ₜ Disk 2,
          {x | f x ≤ 0} = F '' closedBall 0 1 → {x | f x = 0} = F '' sphere 0 1 →
          ∃ (r : ℝ) (e : Disk 2 → Disk 2), 1 < r ∧ ContDiffOn ℝ ∞ e (ball 0 r) ∧
            InjOn e (closedBall 0 1) ∧
            (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
            e '' sphere 0 1 ⊆ {x | f x = 0} ∧ e '' ball 0 1 ⊆ {x | f x < 0}))
    unless ← Meta.isDefEq (mkConst ``regularSublevelDiskCarrierLeaf) carrier do
      throwError "The frozen carrier proposition changed"
    check ``smoothPlaneSchoenfliesLeaf_holds (← `(smoothPlaneSchoenfliesLeaf))
    check ``regularSublevelDiskCarrierLeaf_holds (← `(regularSublevelDiskCarrierLeaf))
    check ``innermostContourLeaf_holds (← `(innermostContourLeaf))
    check ``regularSublevelDiskCarrier_round (← `(
      ∃ (r : ℝ) (e : Disk 2 → Disk 2), 1 < r ∧ ContDiffOn ℝ ∞ e (ball 0 r) ∧
        InjOn e (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
        e '' sphere 0 1 ⊆ {x | ‖x‖ ^ 2 - (1 : ℝ) = 0} ∧
        e '' ball 0 1 ⊆ {x | ‖x‖ ^ 2 - (1 : ℝ) < 0}))
    check ``i5GeometryW_of_disk_approximation (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        I5C.TransverseDiskApproximationLeaf U →
        improvementGeometry R 4 (seqProg (stepW i5Allowed))))
  liftIO <| IO.println "I5X_AUDIT4_TYPES PASS"

  let env ← getEnv
  let staged : Array Name := #[
    `DifferentialGeometry.Topology.Diffeomorph.CompactIsotopyComposition,
    `DifferentialGeometry.Analysis.Calculus.ProportionalTransport,
    `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Sign,
    `DifferentialGeometry.Analysis.Calculus.LevelPreservation,
    `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelTransport,
    `DifferentialGeometry.Topology.Diffeomorph.LevelTransport,
    `DifferentialGeometry.Topology.Diffeomorph.DisjointSupport,
    `DifferentialGeometry.Analysis.Calculus.SmoothTransition,
    `DifferentialGeometry.Analysis.Calculus.SmoothMax,
    `DifferentialGeometry.Topology.FiberwiseHomeomorph,
    `DifferentialGeometry.Topology.Diffeomorph.Fiberwise,
    `DifferentialGeometry.Topology.Diffeomorph.Perturbation,
    `DifferentialGeometry.Topology.Diffeomorph.LocalizedGraph,
    `DifferentialGeometry.Topology.Planar.CornerRounding,
    `DifferentialGeometry.Analysis.Calculus.SmoothCorner,
    `DifferentialGeometry.Topology.FiniteSubdivision,
    `DifferentialGeometry.Analysis.Calculus.CurveSubdivision,
    `DifferentialGeometry.Analysis.Calculus.PolygonalRounding,
    `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshCrosscut,
    `DifferentialGeometry.Topology.Planar.PolygonVertexCharts,
    `DifferentialGeometry.Topology.Planar.VertexRoundingProfile,
    `DifferentialGeometry.Topology.Planar.CornerNormalization,
    `DifferentialGeometry.Analysis.Convex.SegmentGerm,
    `DifferentialGeometry.Topology.Planar.PolygonCorners,
    `DifferentialGeometry.Topology.Planar.CornerReanchoring,
    `DifferentialGeometry.Topology.Compactness.FiniteReplacement,
    `DifferentialGeometry.Topology.Planar.VertexReplacement,
    `DifferentialGeometry.Analysis.Calculus.RegularRegion,
    `DifferentialGeometry.Analysis.Convex.AffineBasis,
    `DifferentialGeometry.Analysis.Convex.TriangleComplement,
    `DifferentialGeometry.Analysis.Convex.SegmentSigns,
    `DifferentialGeometry.Topology.Diffeomorph.Graph,
    `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonDeletion,
    `DifferentialGeometry.Topology.Planar.PolygonGraphCharts,
    `DifferentialGeometry.Topology.Planar.PolygonIsotopy,
    `DifferentialGeometry.Topology.Planar.PolygonRounding,
    `DifferentialGeometry.Topology.Diffeomorph.Radial,
    `DifferentialGeometry.Topology.Diffeomorph.Convex,
    `DifferentialGeometry.Topology.Planar.TriangleRounding,
    `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation,
    `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshGeometricFree,
    `DifferentialGeometry.Topology.Planar.PolygonDisk,
    `DifferentialGeometry.Topology.Embedding.PeriodicCurve,
    `DifferentialGeometry.Topology.Planar.InscribedPolygon,
    `DifferentialGeometry.Topology.Planar.CurveRounding,
    `DifferentialGeometry.Topology.Manifold.AddCircle.SmoothEmbedding,
    `DifferentialGeometry.Topology.Embedding.Diffeomorph,
    `DifferentialGeometry.Topology.Embedding.FiniteDimension,
    `DifferentialGeometry.Topology.Embedding.ParametricGraph,
    `DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpace,
    `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed,
    `DifferentialGeometry.Topology.Embedding.Extension,
    `DifferentialGeometry.Topology.Embedding.LocalDiffeomorph,
    `DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit,
    `DifferentialGeometry.Topology.Embedding.SmoothParametricGraph,
    `DifferentialGeometry.Topology.Embedding.ParametricVelocity,
    `DifferentialGeometry.Analysis.Calculus.SmoothExtension.ConvexOpen,
    `DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric,
    `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Quadrant,
    `DifferentialGeometry.Topology.Manifold.IntervalExtension,
    `DifferentialGeometry.Analysis.Calculus.LipschitzFamily,
    `DifferentialGeometry.Topology.Embedding.Stability,
    `DifferentialGeometry.Topology.Embedding.IntervalExtension,
    `DifferentialGeometry.Topology.Embedding.AmbientIsotopy,
    `DifferentialGeometry.Topology.Embedding.PeriodicCurveIsotopy,
    `DifferentialGeometry.Topology.Planar.RoundingIsotopy,
    `DifferentialGeometry.Topology.Planar.PolygonVertexArcs,
    `DifferentialGeometry.Topology.Planar.VertexRoundingFrontier,
    `DifferentialGeometry.Topology.Planar.CanonicalRounding,
    `DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies
  ]
  let mut stagedConstants : Array (Name × Array Name) := #[]
  for m in staged do
    let some i := env.header.moduleNames.idxOf? m
      | throwError "Staged module absent from the environment: {m}"
    let names := env.header.moduleData[i]!.constNames
    for n in names do
      let some ci := env.find? n | throwError "Unresolved staged declaration: {m}.{n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden staged declaration: {m}.{n}"
    stagedConstants := stagedConstants.push (m, names)

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let walk (roots : Array Name) (initialSeen initialAxioms : Std.HashSet Name) :
      CommandElabM (Std.HashSet Name × Std.HashSet Name) := do
    let mut seen := initialSeen
    let mut axioms := initialAxioms
    let mut pending := roots.toList
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      unless seen.contains name do
        let some ci := env.find? name | throwError "Unknown constant in the closure: {name}"
        if name == `sorryAx then throwError "Forbidden placeholder in the closure: {name}"
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
    return (seen, axioms)

  let (exportSeen, exportAxioms) ← walk #[``i5GeometryW_of_disk_approximation] {} {}
  unless exportSeen.contains ``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies do
    throwError "The I5 export does not reach the staged smooth Schoenflies declaration"
  unless exportSeen.contains ``extendSmoothNearClosedDisk do
    throwError "The I5 export does not reach the local smooth extension"
  let reached := stagedConstants.filter fun (_, cs) => cs.any exportSeen.contains
  liftIO <| IO.println s!"I5X_AUDIT4_EXPORT PASS: {exportSeen.size} constants, {reached.size}/{staged.size} staged modules, axioms {exportAxioms.toArray}"

  let (roundSeen, _) ← walk #[``regularSublevelDiskCarrier_round] {} {}
  unless roundSeen.contains ``regularSublevelDiskCarrierLeaf_holds do
    throwError "The round example does not exercise the proved carrier theorem"
  let stagedRoots := stagedConstants.foldl (fun roots (_, cs) => roots ++ cs) #[]
  let (closure, axioms) ← walk (stagedRoots.push ``regularSublevelDiskCarrier_round) exportSeen exportAxioms
  liftIO <| IO.println s!"I5X_AUDIT4_STAGED PASS: {staged.size} modules, {stagedRoots.size} staged roots, {closure.size} closure constants, axioms {axioms.toArray}"

end Poincare4D.H1.Handle.I5X.Audit4
