import ARCSeedTarget
import Lean
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCSeedAudit1118
open Poincare4D.H1.Handle.H1I2
open Poincare4D.H1.Handle.H1I2.ARCTransport
open Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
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
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.seedTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, SeedTarget U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.global_seed_of_request
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X), Nonempty (Seed N A)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.target_collar_of_request
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X),
        Nonempty (TargetCollar N A)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.target_collar_on_supplied_axis
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) {R : Set (W U)}
        {ε : ℝ}, 0 < ε → (C : HCLevelCollars N R ε) → A.target ∈ R →
        ∃ B : TargetCollar N A,
          (∀ s ∈ Ioo (-B.ε) (5*B.ε), (B.axis s).val = C.fflow (A.target,-s)) ∧
          (∀ w ∈ B.chart.source, w.val ∈ A.support ∧
            (B.chart w).2 = N.c - N.ρ w.val)))
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ARCGlobalSeed, `ARCStratumSeedCharts, `ARCLevelProduct,
    `ARCLevelStraightening, `ARCTargetCollar, `ARCSeedTarget]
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
    liftIO <| IO.println s!"SEED MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println "ARC_SEED_20261118 EXACT_TYPES AND OWNED_AXIOMS PASS"

#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.seedTarget_holds
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.global_seed_of_request
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.target_collar_of_request
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.target_collar_on_supplied_axis
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.target_collar_of_stratum_chart
#print axioms ARC.level_product_chart
#print axioms ARC.level_product_chart_via_straightening
end Poincare4D.H1.Handle.H1I2.ARCSeedAudit1118
