import NativeCancelHdB
import Lean

/-! Strict all-owned gate (CL-NATIVE-CANCEL-HDB, dispatch `8981d63d5`). It audits ALL declarations, including private
and generated ones, in the own module `NativeCancelHdB` and in `NativeCancelHdBTarget` (root's byte-identical
specification, audited for safety only). It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration. It then prints the exact terminal types and axioms, with no pp.explicit
dump. The final `example`s re-prove BOTH root targets independently, for arbitrary `P`/`U`/`g`/`a`/`b`, under the
ambient `[T2Space P]`. That premise is used by the actual native flow API (ODE uniqueness) and is declared in the
target file's `variable` list, but Lean drops it from the target Props because their bodies do not mention it.
This is flagged in the handoff. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelHdB, `NativeCancelHdBTarget]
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

#check @Poincare4D.NativeRelativeCriticalSwap.CancelHdB.nativePChartZRadialTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelHdB.nativePChartZRadialTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.CancelHdB.nativeCancelHdBTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelHdB.nativeCancelHdBTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelHdB.native_cancel_hdB
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelHdB.pChartZ_smul
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelHdB.pChartZ_orth

/-! Independent exact-target checks (under the ambient Hausdorff premise). -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} :
    NativeCancelHdBTargets.nativePChartZRadialTarget (P := P) (U := U) (g := g) (a := a) (b := b) :=
  CancelHdB.nativePChartZRadialTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} :
    NativeCancelHdBTargets.nativeCancelHdBTarget (P := P) (U := U) (g := g) (a := a) (b := b) :=
  CancelHdB.nativeCancelHdBTarget_holds
end Poincare4D.NativeRelativeCriticalSwap

end
