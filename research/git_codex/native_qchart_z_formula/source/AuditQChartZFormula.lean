import NativeQChartZFormula
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQChartTransport, `NativeQChartZFormula]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut hasProof := false
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
        if n == `Poincare4D.NativeRelativeCriticalSwap.QChartZFormula.nativeQChartZTarget_proof then
          hasProof := true
  unless hasProof do throwError "Missing exact original full DS187 target proof"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "ACTUAL_FULL_QCHART_Z_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap.QChartZFormulaAudit
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
/-- Independent exact-type consumer: the original frozen DS187 proposition,
not a replacement condition or a newly defined weaker target. -/
theorem exactOriginalTarget {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ} :
    NativeQChartZTargets.nativeQChartZTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  QChartZFormula.nativeQChartZTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.QChartZFormulaAudit
end

#print axioms Poincare4D.NativeRelativeCriticalSwap.QChartZFormula.nativeQChartZTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.QChartZFormulaAudit.exactOriginalTarget
#check @Poincare4D.NativeRelativeCriticalSwap.QChartZFormula.nativeQChartZTarget_proof
#print Poincare4D.NativeRelativeCriticalSwap.NativeQChartZTargets.nativeQChartZTarget

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.QChartZFormulaAudit.exactOriginalTarget
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact original target consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact target consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "ACTUAL_FULL_QCHART_Z_EXACT_ORIGINAL_TARGET_PROOF"
