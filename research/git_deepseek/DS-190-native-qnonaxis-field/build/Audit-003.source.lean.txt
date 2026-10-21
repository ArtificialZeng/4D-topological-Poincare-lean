import NativeQNonaxisField
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQNonaxisFieldTarget, `NativeQNonaxisField]
  let nsPrefix := "Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets."
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut nsCounts : Std.HashMap Name Nat := {}
  let mut generatedCounts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut hasTarget := false
  let mut hasTargetProof := false
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if n.toString.startsWith nsPrefix then
          nsCounts := nsCounts.insert moduleName (nsCounts.getD moduleName 0 + 1)
        else
          -- Generated equation/congruence lemmas for imported definitions can
          -- receive names outside this source namespace. Module ownership,
          -- not the textual name prefix, defines the ALL-owned gate.
          -- Every such declaration has already passed every check above.
          generatedCounts := generatedCounts.insert moduleName (generatedCounts.getD moduleName 0 + 1)
          liftIO <| IO.println s!"OWNED_OUTSIDE_DECL_NAMESPACE\t{n}"
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget then
          hasTarget := true
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget_proof then
          hasTargetProof := true
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless hasTarget do throwError "Missing owned exact target nativeQNonaxisFieldTarget"
  unless hasTargetProof do throwError "Missing owned exact-target theorem nativeQNonaxisFieldTarget_proof"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    if nsCounts.getD moduleName 0 + generatedCounts.getD moduleName 0 != moduleCount then
      throwError "Namespaced/orphan declaration mismatch in {moduleName}: \
        ns={nsCounts.getD moduleName 0} outsideNamespace={generatedCounts.getD moduleName 0} total={moduleCount}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
  liftIO <| IO.println "DS190_ALL_OWNED_STD3_SAFETY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget
#check Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget_proof

noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} :
    NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget_proof
end Poincare4D.NativeRelativeCriticalSwap
end
run_cmd Lean.Elab.Command.liftIO <| IO.println "DS190_EXACT_WHOLE_QNONAXIS_FIELD_PROOF"
