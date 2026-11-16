import HNFCFinal
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HNFC.Audit

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.hnf_coordinatesTarget_holds
      (← `(Poincare4D.H1.Handle.hnf_coordinatesTarget))
    check `Poincare4D.H1.Handle.hnf_coordinatesTarget_holds
      (← `(∀ (p : Placement) (k : ℕ), 1 ≤ k → k ≤ 2 →
        ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → Nonempty (HNFCoordinates p k a b)))
    check `Poincare4D.H1.Handle.handleNormalFormTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, handleNormalFormTarget U))
    check `Poincare4D.H1.Handle.handleModelExistsTargetR21_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, handleModelExistsTargetR21 U))
    check `Poincare4D.H1.Handle.handleNeatTargetR2_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ∀ mode, handleNeatTargetR2 U mode))
  liftIO <| IO.println "EXACT_COORDINATES_AND_THREE_UNCONDITIONAL_H1_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`HNFCProfile, `HNFCMap, `HNFCInverse, `HNFCMain, `HNFCFinal]
  let finalRoots : Array Name := #[`Poincare4D.H1.Handle.hnf_coordinatesTarget_holds,
    `Poincare4D.H1.Handle.handleNormalFormTarget_holds,
    `Poincare4D.H1.Handle.handleModelExistsTargetR21_holds,
    `Poincare4D.H1.Handle.handleNeatTargetR2_holds]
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
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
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
  liftIO <| IO.println "ALL_OWNED_AND_FINAL_H1_SAFE_STD3_CLOSURE PASS"

#print axioms Poincare4D.H1.Handle.hnf_coordinatesTarget_holds
#print axioms Poincare4D.H1.Handle.handleNormalFormTarget_holds
#print axioms Poincare4D.H1.Handle.handleModelExistsTargetR21_holds
#print axioms Poincare4D.H1.Handle.handleNeatTargetR2_holds
end Poincare4D.H1.Handle.HNFC.Audit
