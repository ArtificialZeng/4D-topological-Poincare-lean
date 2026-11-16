import ARCFinal
import ARCStraight
import ARCSite
import Lean
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCAudit
open Poincare4D.H1.Handle.H1I2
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
  liftIO <| IO.println "ARC_EXACT_EUCLIDEAN_TARGET_AND_CONDITIONAL_SITE PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`ARCBump, `ARCMoves, `ARCReach, `ARCStatements,
    `ARCStart, `ARCTurn, `ARCEnd, `ARCStraight, `ARCFinal, `ARCSite]
  let finalRoots : Array Name := #[`ARC.Final.embeddedArcTarget_holds,
    `ARC.straight_segment_instance, `ARC.local_move, `ARC.reach_joined,
    `ARC.terminal_tangent_move,
    `Poincare4D.H1.Handle.H1I2.arcSiteLeaf_of_exactCore]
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
  for n in #[`Poincare4D.H1.Handle.H1I2.arcSiteLeaf_holds] do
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
  liftIO <| IO.println "ARC_ALL_OWNED_SAFE_STD3_CLOSURE_AND_OPEN_BOUNDARY PASS"
end Poincare4D.H1.Handle.H1I2.ARCAudit
