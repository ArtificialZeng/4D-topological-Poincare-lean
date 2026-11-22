import H1I2Nov18Main
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.FinalizeAudit
open OriginalCountableMorseDecomposition

open Lean Elab Command in
run_cmd do
  let finals : Array Name := #[
    `Poincare4D.H1.Handle.H1I2.disjointPaths_holds,
    `Poincare4D.H1.Handle.H1I2.disjointSmoothSideReplacement_holds,
    `Poincare4D.H1.Handle.H1I2.netInjectiveRouting_holds,
    `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc]
  let consumer := `Poincare4D.H1.Handle.H1I2.i2GeometryW_of_arc_disjointPaths
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      let ci ← getConstInfo n
      unless ← Meta.isDefEq ci.type expected do
        throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected a theorem declaration: {n}"
    check finals[0]! (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
      DisjointPaths U))
    check finals[1]! (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
      DisjointSmoothSideReplacement U))
    check finals[2]! (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
      {U : Opens P} (R : OriginalRealization U), NetInjectiveRouting R))
    check finals[3]! (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
      {U : Opens P} (R : OriginalRealization U), ArcSiteLeaf U → i2GeometryW R))
    check consumer (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
      {U : Opens P} (R : OriginalRealization U),
      ArcSiteLeaf U → DisjointPaths U → i2GeometryW R))
  let env := (← getEnv).setExporting false
  let some proof := (env.find? finals[3]!).bind (·.value? (allowOpaque := true))
    | throwError "Missing the I2 proof body"
  unless proof.getUsedConstants.contains consumer && proof.getUsedConstants.contains finals[0]! do
    throwError "The I2 proof does not directly use the original consumer with the closed path leaf"
  logInfo "H1I2Nov18FinalizeAudit: four exact types and original consumer application verified"

  let ownedModules : Array Name := #[
    `H1I2Nov18Gap, `H1I2Nov18Select, `H1I2Nov18Subpath, `H1I2Nov18Local,
    `H1I2Nov18Cut, `H1I2Nov18Batch, `H1I2Nov18Transverse, `H1I2Nov18FreshFeet,
    `H1I2Nov18GapDisjoint, `H1I2Nov18DisjointCuts, `H1I2Nov18SmoothReduce,
    `H1I2Nov18SideEmbedding, `H1I2Nov18Main]
  for excluded in #[`H1I2Nov18Audit, `H1I2Nov18PartialAudit,
      `H1I2Arc, `H1I2Network, `H1I2Transfer] do
    if env.header.moduleNames.contains excluded then
      throwError "Excluded module imported: {excluded}"
  let mut roots : Array Name := #[]
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains moduleName then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration: {n}"
      roots := roots.push n
      moduleCounts := moduleCounts.insert moduleName (moduleCounts.getD moduleName 0 + 1)
  for moduleName in ownedModules do
    let count := moduleCounts.getD moduleName 0
    if count == 0 then throwError "Missing owned module: {moduleName}"
    logInfo m!"OWNED_MODULE {moduleName} declarations={count}"
  for name in finals do
    unless roots.contains name do throwError "Missing owned theorem: {name}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      unless seen.contains name do
        let some ci := env.find? name
          | throwError "Unresolved dependency {name} of {root}"
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial dependency {name} of {root}"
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
          unless allowed.contains name do
            throwError "Nonstandard transitive axiom {name} of {root}"
          axioms := axioms.insert name
        | _ => pure ()
  logInfo m!"H1I2Nov18FinalizeAudit PASS roots={roots.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms disjointPaths_holds
#print axioms disjointSmoothSideReplacement_holds
#print axioms netInjectiveRouting_holds
#print axioms i2GeometryW_of_arc

end Poincare4D.H1.Handle.H1I2.FinalizeAudit
