import NativeIndexZeroFlowRay
import Lean

/-! Strict all-owned gate (CL-NATIVE-INDEXZERO-FLOW-RAY, dispatch `9dc84d2b4`). It THROWS on a nonstandard axiom
dependency, an owned axiom, or an unsafe/partial/implementedBy declaration in `NativeIndexZeroFlowRay` (own) or
`NativeIndexZeroFlowRayTarget` (root's byte-identical specification, audited for safety only). It then prints the
exact terminal types and axioms. The final `example` re-proves root's target independently, for arbitrary
`P`/`U`/`g`/`a`/`b`/`crit`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeIndexZeroFlowRay, `NativeIndexZeroFlowRayTarget]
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

#check @Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay.native_flow_ray_of_index_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay.native_flow_ray_of_index_zero
#check @Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay.nativeIndexZeroFlowRayTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay.nativeIndexZeroFlowRayTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget

/-! Independent exact-target check. -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))} :
    NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  unfold NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget
  intro D F p hp hk y hy t ht
  exact IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hk hy ht
end Poincare4D.NativeRelativeCriticalSwap

end
