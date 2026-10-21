import NativeCancelPush
import Lean

noncomputable section
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushRecoveryAudit
open ProperCobordism
open scoped Manifold ContDiff
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
-- Exact original frozen target, with no extra data or certificate argument.
example : NativeCancelPushTargets.nativeCancelPushTarget
    (P := P) (U := U) (g := g) (a := a) (b := b) :=
  NativeCancelPushTargets.nativeCancelPushTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushRecoveryAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelPushTarget, `NativeCancelPush]
  let moduleNames := env.header.moduleNames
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
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count==0 then throwError "Empty owned declaration audit"
  liftIO <| IO.println s!"ALL_OWNED_COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets.nativeCancelPushTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets.nativeCancelPushTarget_proof
