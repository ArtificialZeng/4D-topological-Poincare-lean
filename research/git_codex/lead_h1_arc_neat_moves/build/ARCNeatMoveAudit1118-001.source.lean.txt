import ARCNeatMoveConsumer
import Lean
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCNeatMoveAudit1118
open Poincare4D.H1.Handle.H1I2
open Poincare4D.H1.Handle.H1I2.ARCTransport
open Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq actual expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.neatMoveTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (x : St A),
          x ∈ exterior A → ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧ V ⊆ exterior A ∧
            ∀ y ∈ V, ∃ m : ChartMove A, m.homeo x = y))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.exterior_isOpen_of_neat
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
        (N : NeatFrontier U X) (A : ArcRequest X), IsOpen (exterior A)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.curve_immersion_of_inverse_germs
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X}
        (H : St A ≃ₜ St A), HasSmoothCurveGerms H → HasSmoothCurveGerms H.symm →
        ∀ (c : Disk 1 → St A) (t : Disk 1),
          Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t) →
          Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (H ∘ c)) t)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_of_joinedTips
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X}
        (N : NeatFrontier U X) (B : Seed N A) (C : TargetCollar N A),
        JoinedIn (exterior A) B.tip (C.axis (3*C.ε)) →
        ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.exactArcCoreTarget_of_neat_transport
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        JoinedTipsTarget U → EndTarget U → ConnectorTarget U → AssemblyTarget U → exactArcCoreTarget U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_neat_transport
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        JoinedTipsTarget U → EndTarget U → ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ARCNeatPatch, `ARCNeatCoordinates, `ARCNeatCurveAction,
    `ARCNeatMoves, `ARCNeatMoveConsumer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected declaration {n}"
        for ax in ← Lean.collectAxioms n do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
  for m in owned do
    unless counts.contains m do throwError "Missing module {m}"
    liftIO <| IO.println s!"NEAT MOVE MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println "ARC_NEAT_MOVE_20261118 EXACT_TYPES AND OWNED_AXIOMS PASS"

#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.neatMoveTarget_holds
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.exterior_isOpen_of_neat
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.curve_immersion_of_inverse_germs
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_of_joinedTips
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.exactArcCoreTarget_of_neat_transport
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_neat_transport
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.chartMove_of_supported
#print axioms ARC.extend_supported_conjugation
end Poincare4D.H1.Handle.H1I2.ARCNeatMoveAudit1118
