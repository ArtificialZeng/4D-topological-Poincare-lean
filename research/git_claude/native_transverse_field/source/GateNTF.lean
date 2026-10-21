import NativeTransverseField
import Lean

/-! Strict all-owned gate (CL-NATIVE-TRANSVERSE-FIELD, dispatch `391ad82fc`). It THROWS on a nonstandard axiom
dependency, an owned axiom, or an unsafe/partial/implementedBy declaration in the two own modules
(`NativeTransverseField`, `NativeTransverseVelocity`) or in `NativeTransverseFieldTarget` (root's byte-identical
specification, audited for safety only). It then prints the exact terminal types and axioms, with no pp.explicit
dump. The final `example` re-proves root's target independently, for arbitrary `P`/`U`/`g`/`a`/`b`, with exactly the
target's own instance arguments (no `T2Space`). -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeTransverseField, `NativeTransverseVelocity, `NativeTransverseFieldTarget]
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

#check @Poincare4D.NativeRelativeCriticalSwap.TransverseField.nativeTransverseFieldTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.TransverseField.nativeTransverseFieldTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.TransverseVelocity.contMDiffAt_velocity_of_isInteriorPoint
#print axioms Poincare4D.NativeRelativeCriticalSwap.TransverseVelocity.contMDiffAt_velocity_of_isInteriorPoint
#print axioms Poincare4D.NativeRelativeCriticalSwap.TransverseField.contMDiffOn_Z
#print axioms Poincare4D.NativeRelativeCriticalSwap.TransverseField.ζ_flow

/-! Independent exact-target check. -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} :
    NativeTransverseFieldTargets.nativeTransverseFieldTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) :=
  TransverseField.nativeTransverseFieldTarget_holds
end Poincare4D.NativeRelativeCriticalSwap

end
