import NativeMiddleCarrierCharacterization
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeMiddleCarrierCharacterization, `NativeMiddleCarrierCharacterizationTarget]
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
  liftIO <| IO.println "DS191_ALL_OWNED_STD3_SAFETY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
#check @Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets.nativeMiddleCarrierCharacterizationTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets.nativeMiddleCarrierCharacterizationTarget_proof

noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} :
    NativeMiddleCarrierCharacterizationTargets.nativeMiddleCarrierCharacterizationTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeMiddleCarrierCharacterizationTargets.nativeMiddleCarrierCharacterizationTarget_proof
end Poincare4D.NativeRelativeCriticalSwap
open Lean Elab Command in
run_cmd do
  liftIO <| IO.println "DS191_EXACT_CARRIER_CHARACTERIZATION_PROOF"
end
