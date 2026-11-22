import B2SDiskCurveAvoidance
import B2SDiskReparam
import Lean

open Set
open scoped ContDiff Manifold

namespace Poincare4D.B2S

example (D : DiskInput E4) (F : ℂ → E4)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
    (htrack : F '' Metric.closedBall 0 1 ⊆ D.V)
    (hboundary : ∀ z : Circle, F z.val = D.F z.val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : ℂ → E4) (O : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
      IsOpen O ∧ Metric.sphere 0 1 ⊆ O ∧ EqOn G F O ∧
      (∀ z ∈ O, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z) ∧
      (∃ d < ε, ∀ z : ℂ, ‖G z - F z‖ ≤ d) ∧
      G '' Metric.closedBall 0 1 ⊆ D.V \ D.A :=
  euclidean_disk_curve_avoidance D F hF htrack hboundary hε

-- The original map in DiskInput itself is an instance of the arbitrarily supplied F.
example (D : DiskInput E4) (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : ℂ → E4) (O : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
      IsOpen O ∧ Metric.sphere 0 1 ⊆ O ∧ EqOn G D.F O ∧
      (∀ z : Circle, G z.val = D.F z.val) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖G z - D.F z‖ < ε) ∧
      G '' Metric.closedBall 0 1 ⊆ D.V \ D.A := by
  obtain ⟨G,O,hG,hO,hCircle,hEq,_,⟨d,hd,hbound⟩,himage⟩ :=
    euclidean_disk_curve_avoidance D D.F D.smooth D.track_in (fun _ => rfl) hε
  exact ⟨G,O,hG,hO,hCircle,hEq,fun z => hEq (hCircle z.property),
    fun z _ => (hbound z).trans_lt hd,himage⟩

#check exists_disk_avoiding_shift
#check euclidean_disk_curve_avoidance
#print EuclideanNormalFillingInput
#print axioms exists_disk_avoiding_shift
#print axioms euclidean_disk_curve_avoidance

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let jac := `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
  for (n,m) in #[
      (ns ++ `DiskInput,`B2SLocalStatements),
      (ns ++ `CurveObstacle,`B2SLocalStatements),
      (ns ++ `EuclideanNormalFillingInput,`B2SDiskReparam),
      (jac,`Mathlib.MeasureTheory.Function.Jacobian)] do
    let some idx := env.getModuleIdxFor? n | throwError "DISK_AVOIDANCE_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "DISK_AVOIDANCE_WRONG_BINDING {n}"
  if env.header.moduleNames.contains `GPLRegular then
    throwError "DISK_AVOIDANCE_UNEXPECTED_GPL_MODULE"
  let modules : Array Name := #[`B2SDiskCurveShift,`B2SDiskCurveAvoidance]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m
      | throwError "DISK_AVOIDANCE_MISSING_MODULE {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "DISK_AVOIDANCE_EMPTY_MODULE {m}"
    owned := owned ++ names
    logInfo m!"DISK_AVOIDANCE_MODULE {m} OWNED {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "DISK_AVOIDANCE_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISK_AVOIDANCE_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "DISK_AVOIDANCE_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "DISK_AVOIDANCE_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "DISK_AVOIDANCE_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless seen.contains jac && seen.contains (ns ++ `DiskInput.curve_cover) do
    throwError "DISK_AVOIDANCE_MISSING_JACOBIAN_OR_ORIGINAL_COVER_DEPENDENCY"
  logInfo "DISK_AVOIDANCE_FROZEN_BINDINGS_JACOBIAN_AND_ORIGINAL_COVER_PASS"
  logInfo m!"DISK_AVOIDANCE_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
