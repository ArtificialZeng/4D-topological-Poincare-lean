import FixedParameterSelectionRaw
import FixedParameterSelectionCore
import Lean

set_option autoImplicit false
universe u v w

namespace Poincare4D.CompactFixedParameterSelection

/-- The actual producer applied to the frozen, fully expanded raw consumer. -/
theorem actual_compact_fixed_parameter_selection
    (K : Type u) (B : Type v) (Z : Type w)
    [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace K]
    (h : C(K × B, B)) (b₀ : B) (hfix : ∀ k : K, h (k, b₀) = b₀)
    (g : Z → B) (z₀ : Z) (hg : ContinuousAt g z₀) (hg₀ : g z₀ = b₀)
    (a : Z → K) : ContinuousAt (fun z => h (a z, g z)) z₀ :=
  exactRaw compactFixedParameterSelectionTarget_holds K B Z h b₀ hfix g z₀ hg hg₀ a

end Poincare4D.CompactFixedParameterSelection

#print axioms Poincare4D.CompactFixedParameterSelection.continuousAt_arbitrary_compact_selection
#print axioms Poincare4D.CompactFixedParameterSelection.compactFixedParameterSelectionTarget_holds
#print axioms Poincare4D.CompactFixedParameterSelection.actual_compact_fixed_parameter_selection

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.CompactFixedParameterSelection.compactFixedParameterSelectionTarget_holds
    let raw ← getConstInfo `Poincare4D.CompactFixedParameterSelection.actual_compact_fixed_parameter_selection
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Literal raw consumer mismatch"
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.CompactFixedParameterSelection.compactFixedParameterSelectionTarget) do
      throwError "Frozen target changed or extra premise inserted"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`FixedParameterSelectionTarget, `FixedParameterSelectionRaw,
    `FixedParameterSelectionCore, `AuditFixedParameterSelection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditFixedParameterSelection
    if required.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 then throwError "Empty owned module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "COMPACT_FIXED_PARAMETER_SELECTION_STD3_SAFETY_EXACT_RAW_PASS"
