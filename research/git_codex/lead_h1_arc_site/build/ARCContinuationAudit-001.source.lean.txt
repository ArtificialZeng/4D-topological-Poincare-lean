import ARCTransportReduction
import ARCConnectorLocal
import ARCTransportGlue
import ARCSeedAxis
import ARCEndParam
import ARCStraight
import Lean
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCContinuationAudit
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
    check `ARC.Final.embeddedArcTarget_holds
      (← `(∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], ARC.embeddedArcTarget E))
    check `Poincare4D.H1.Handle.H1I2.arcSiteLeaf_of_exactCore
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        exactArcCoreTarget U → ArcSiteLeaf U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.exactArcCoreTarget_of_transportTargets
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        MoveTarget U → SeedTarget U → JoinedTipsTarget U → EndTarget U →
        ConnectorTarget U → AssemblyTarget U → exactArcCoreTarget U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.reachTarget_of_joinedTips
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, JoinedTipsTarget U → ReachTarget U))
  liftIO <| IO.println "ARC_CONT2_EXACT_EUCLIDEAN_AND_NAMED_CONDITIONAL_TARGETS PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`ARCBump, `ARCConnectorAvoidance, `ARCConnectorLocal, `ARCCutoff, `ARCEnd, `ARCEndCoordinate, `ARCEndParam, `ARCEndStraight, `ARCFinal, `ARCJetExtension, `ARCMoves, `ARCReach, `ARCSeedAxis, `ARCSite, `ARCStart, `ARCStatements, `ARCStraight, `ARCTransportGlue, `ARCTransportMoves, `ARCTransportReach, `ARCTransportReduction, `ARCTransportStatements, `ARCTurn]
  let finalRoots : Array Name := #[`ARC.Final.embeddedArcTarget_holds,
    `ARC.endpoint_graph_straightening, `ARC.endpoint_parameter_straightening,
    `ARC.small_jet_extension, `ARC.connector_middle_avoidance_on,
    `Poincare4D.H1.Handle.H1I2.ARCTransport.collar_axis,
    `Poincare4D.H1.Handle.H1I2.ARCTransport.smooth_glue,
    `Poincare4D.H1.Handle.H1I2.ARCTransport.exactArcCoreTarget_of_transportTargets,
    `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_transportTargets]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  for n in finalRoots do
    unless roots.contains n do throwError "Missing final root: {n}"
  for n in #[`Poincare4D.H1.Handle.H1I2.arcSiteLeaf_holds,
      `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_holds] do
    if (env.find? n).isSome then throwError "Unexpected claimed open leaf: {n}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown dependency of {root}: {name}"
      unless seen.contains name do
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
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ARC_CONT2_ALL_OWNED_SAFE_STD3_CLOSURE_AND_OPEN_BOUNDARY PASS"
end Poincare4D.H1.Handle.H1I2.ARCContinuationAudit
