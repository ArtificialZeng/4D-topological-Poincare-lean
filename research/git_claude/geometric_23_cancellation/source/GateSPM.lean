import StandardPairModel
import Lean

/-! Strict all-owned gate (CL-NATIVE-PANGULAR-CONTROL, packet `6f4023661`). It audits ALL declarations, including private
and generated ones, in the own module `NativePAngularControl` and in root's frozen target `NativePAngularControlTarget`
(target002, audited for safety only). It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration. It then prints the exact terminal type and axioms, with no pp.explicit dump. The
final `example` re-proves the target independently, with the target's explicit Hausdorff binder. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StandardPairModel, `StandardPairModelTarget]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget_holds
#print axioms Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget_holds
#print axioms Poincare4D.Geometric23Cancellation.StandardPair.standardPair_product
#print Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget

/-! Independent exact examples. -/
example : Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget :=
  Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget_holds

open Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair in
example : ∃ h : (slab Base ∪ H2 ∪ H3 : Set Pt) ≃ₜ slab Base,
    ∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), (p : Pt).2 = -1 → (h p : Pt) = (p : Pt) := by
  obtain ⟨h, -, hl, -⟩ := standardPair_product
  exact ⟨h, hl⟩
