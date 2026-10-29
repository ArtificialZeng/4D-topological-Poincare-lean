import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom

/-- Operator-norm continuity of inverse real-linear equivalences follows from forward operator continuity. -/
theorem continuous_inverse_operators (C : Circle → ℂ ≃L[ℝ] ℂ)
    (hC : Continuous (fun u => (C u).toContinuousLinearMap)) :
    Continuous (fun u => (C u).symm.toContinuousLinearMap) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hInv : ContinuousAt (ContinuousLinearMap.inverse : (ℂ →L[ℝ] ℂ) → (ℂ →L[ℝ] ℂ))
      (C u).toContinuousLinearMap :=
    (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (C u)).continuousAt
  have hComp : ContinuousAt (fun v : Circle => ContinuousLinearMap.inverse (C v).toContinuousLinearMap) u :=
    hInv.comp (f := fun v : Circle => (C v).toContinuousLinearMap) (x := u) hC.continuousAt
  simpa only [ContinuousLinearMap.inverse_equiv] using hComp

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.continuous_inverse_operators

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut owned := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `MarkedComparisonInverseContinuity
    if m == `MarkedComparisonInverseContinuity then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe owned declaration {n}"
      owned := owned+1
      liftIO <| IO.println s!"AUDIT {n} {axs}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualMarkedComparisonPhysicalRoom.continuous_inverse_operators]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure declaration {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure declaration {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`contDiffAt_map_inverse,`ContinuousLinearMap.inverse_equiv] do
    unless seen.contains n do throwError "Missing actual primary inversion supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {owned} CLOSURE {seen.size} STD3 {allowed}"
