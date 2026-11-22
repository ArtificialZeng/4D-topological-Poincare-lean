import B2SFiniteSourceShift
import Lean

open Set
open scoped ContDiff Manifold
namespace Poincare4D.B2S

-- Check the proposition in its expanded form against the original type.
example : ∀ (n : ℕ) (p q : Fin n → ℂ),
    (∀ i, ‖p i‖ < 1) → (∀ i, ‖q i‖ < 1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℂ, ‖b‖ < δ →
      ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (K : Set ℂ),
        IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
        (∀ z ∉ K, ψ z = z) ∧
        (∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
        (∀ z : Circle, ψ z.val = z.val) ∧
        (∀ i, ψ (p i) = p i-b ∧ ψ (q i) = q i-b) :=
  finite_source_shift

example : ∀ {D : DiskInput E4} (N : EuclideanNormalDisk D), Nonempty (RadiusReparam N) :=
  radiusReparam_of_finite_sources

example : EuclideanNormalFillingInput → ∀ D : DiskInput E4, Nonempty (RadialDisk D) :=
  euclidean_radial_of_normal_filling

#print FiniteSourceShiftInput
#print EuclideanNormalFillingInput
#print EuclideanNormalDisk
#print radiusReparam_of_finite_sources
#print euclidean_radial_of_normal_filling
#print axioms finite_source_shift
#print axioms radiusReparam_of_finite_sources
#print axioms euclidean_radial_of_normal_filling

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  for (n,m) in #[
      (`ARC.bump_diffeomorphism,`ARCBump),
      (`ContDiff.lipschitzWith_of_hasCompactSupport,`Mathlib.Analysis.Calculus.ContDiff.RCLike),
      (ns ++ `FiniteSourceShiftInput,`B2SDiskReparam),
      (ns ++ `EuclideanNormalFillingInput,`B2SDiskReparam),
      (ns ++ `radiusReparam_of_source_shifts,`B2SDiskAssembly),
      (ns ++ `euclidean_radial_of_suppliers,`B2SDiskAssembly)] do
    let some idx := env.getModuleIdxFor? n | throwError "SOURCE_SHIFT_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SOURCE_SHIFT_WRONG_BINDING {n}"
  for (n,required) in #[
      (`finite_source_shift, #[`ARC.bump_diffeomorphism,
        `ContDiff.lipschitzWith_of_hasCompactSupport]),
      (`radiusReparam_of_finite_sources, #[ns ++ `finite_source_shift,
        ns ++ `radiusReparam_of_source_shifts]),
      (`euclidean_radial_of_normal_filling, #[ns ++ `finite_source_shift,
        ns ++ `euclidean_radial_of_suppliers])] do
    let some ci := env.find? (ns ++ n) | throwError "SOURCE_SHIFT_MISSING_PROOF {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "SOURCE_SHIFT_MISSING_TERM {n}"
    for dep in required do
      unless v.getUsedConstants.contains dep do
        throwError "SOURCE_SHIFT_UNUSED_REQUIRED_TERM {n} {dep}"
  logInfo "SOURCE_SHIFT_ORIGINAL_BINDINGS_AND_DIRECT_CONSUMERS_PASS"
  let some idx := env.header.moduleNames.idxOf? `B2SFiniteSourceShift
    | throwError "SOURCE_SHIFT_MISSING_OWNED_MODULE"
  let owned := env.header.moduleData[idx]!.constNames
  if owned.isEmpty then throwError "SOURCE_SHIFT_EMPTY_OWNED_MODULE"
  for n in owned do
    let some ci := env.find? n | throwError "SOURCE_SHIFT_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "SOURCE_SHIFT_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "SOURCE_SHIFT_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "SOURCE_SHIFT_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "SOURCE_SHIFT_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"SOURCE_SHIFT_ALL_OWNED_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
