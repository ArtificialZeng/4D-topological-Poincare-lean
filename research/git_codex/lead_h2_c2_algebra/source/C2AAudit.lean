import C2AMain
import C2ASanity
import Lean

namespace Poincare4D.H2.C2Algebra.Audit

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
    check `Poincare4D.H2.C2Algebra.columnReductionTarget_holds
      (← `(Poincare4D.H2.C2Algebra.columnReductionTarget))
    check `Poincare4D.H2.C2Algebra.kernelBasisTarget_holds
      (← `(Poincare4D.H2.C2Algebra.kernelBasisTarget))
    check `Poincare4D.H2.C2Algebra.columnReductionTarget_holds
      (← `(∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ),
        ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
          (∀ (i : Fin n) (j : Fin m), j.val < r → (A * colOpsMatrix L) i j = 0) ∧
          LinearIndependent ℤ (fun j : {j : Fin m // r ≤ j.val} =>
            fun i : Fin n => (A * colOpsMatrix L) i j.val)))
    check `Poincare4D.H2.C2Algebra.kernelBasisTarget_holds
      (← `(∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ),
        ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
          (∃ V : Matrix (Fin m) (Fin m) ℤ,
            colOpsMatrix L * V = 1 ∧ V * colOpsMatrix L = 1) ∧
          ∀ v : Fin m → ℤ, A.mulVec v = 0 ↔ ∃ w : Fin m → ℤ,
            (∀ j : Fin m, r ≤ j.val → w j = 0) ∧ v = (colOpsMatrix L).mulVec w))
  liftIO <| IO.println "EXACT_FROZEN_TARGET_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`C2AStatements, `C2ASanity, `C2AOps, `C2ARow,
    `C2ALift, `C2AIndependent, `C2AReduce, `C2AMain]
  let finalRoots : Array Name := #[`Poincare4D.H2.C2Algebra.columnReductionTarget_holds,
    `Poincare4D.H2.C2Algebra.kernelBasisTarget_holds]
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
      let some ci := env.find? name | throwError "Unknown closure constant: {name}"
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
  liftIO <| IO.println s!"OWNED_CONSTANTS {roots.size}; CLOSURE_CONSTANTS {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_AND_BOTH_TARGETS_SAFE_STD3_CLOSURE PASS"

#print axioms Poincare4D.H2.C2Algebra.columnReductionTarget_holds
#print axioms Poincare4D.H2.C2Algebra.kernelBasisTarget_holds

end Poincare4D.H2.C2Algebra.Audit
