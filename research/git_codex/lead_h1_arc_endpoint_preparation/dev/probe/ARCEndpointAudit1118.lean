import ARCEndpointPreparation
import Lean
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCEndpointAudit1118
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
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.endTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
          (B : Seed N A) (C : TargetCollar N A) (ms : List (ChartMove A)),
          composite ms B.tip = C.axis (3*C.ε) →
          ∃ D : Prepared N A C, ∃ ns : List (ChartMove A),
            D.seed.core = composite ns ∘ composite ms ∘ B.core))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.Seed.afterMoves_core
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X} (B : Seed N A) (ms : List (ChartMove A)),
        (B.afterMoves ms).core = composite ms ∘ B.core))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.targetEndTrace_regular
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X} (C : TargetCollar N A),
        ∃ J : Set ℝ, IsOpen J ∧ (1:ℝ) ∈ J ∧
          ContMDiffOn 𝓘(ℝ) nativeModel ∞ (realAmbient (targetEndTrace C)) J ∧
          mfderiv 𝓘(ℝ) nativeModel (realAmbient (targetEndTrace C)) 1 ≠ 0))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.match_seed_endpoint
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X} (B : Seed N A) (C : TargetCollar N A),
        B.tip = C.axis (3*C.ε) →
        ∃ m : ChartMove A, m.homeo B.tip = C.axis (3*C.ε) ∧
          (∀ᶠ t in 𝓝 (1:ℝ), m.homeo (seedTrace B t) = targetEndTrace C t)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_end_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        EndTarget U → ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ARCEndpointMovedSeed, `ARCEndpointTraces, `ARCEndpointGerms,
    `ARCEndpointGermMatch, `ARCEndpointPreparation]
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
    liftIO <| IO.println s!"ENDPOINT MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println "ARC_ENDPOINT_20261118 EXACT_TYPES AND OWNED_AXIOMS PASS"

#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.endTarget_holds
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.Seed.afterMoves_core
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.targetEndTrace_regular
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.match_seed_endpoint
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_end_connector_assembly
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_connector_assembly
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.Seed.afterMoves
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.native_regular_end_germ
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.seedTrace_regular_end
#print axioms ARC.supported_match_endpoint_germs
end Poincare4D.H1.Handle.H1I2.ARCEndpointAudit1118
