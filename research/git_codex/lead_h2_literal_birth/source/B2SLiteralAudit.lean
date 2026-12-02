import B2SLiteralLocalBirth
import B2SStatements
import Lean

open Set
open scoped ContDiff Manifold
namespace Poincare4D.B2S

-- State the supported-height conclusion without relying on the new record's field types.
example (V : Set E5) (hV : IsOpen V) (h0 : (0 : E5) ∈ V) :
    ∃ (r : ℝ) (b : E5 → ℝ) (K : Set E5) (h : E5 → ℝ),
      0 < r ∧ ContDiff ℝ ∞ b ∧ (∀ x, b x ∈ Icc 0 1) ∧ range b = Icc 0 1 ∧
      IsCompact K ∧ K ⊆ V ∧ EqOn b 0 Kᶜ ∧
      (∃ O : Set E5, IsOpen O ∧ axis '' Icc (-r) r ⊆ O ∧ EqOn b 1 O) ∧
      (∀ x, h x = x 0+b x*(birth (3*r^2) x-x 0)) ∧
      ContDiff ℝ ∞ h ∧ EqOn h (fun x => x 0) Kᶜ ∧
      (∀ x, fderiv ℝ h x = 0 ↔ x = axis r ∨ x = axis (-r)) := by
  obtain ⟨D⟩ := literal_supported_height V hV h0
  exact ⟨D.r,D.bump,D.K,D.h,D.positive,D.bump_smooth,D.bump_range,D.bump_image,D.compact,D.inside,
    D.support,D.core,D.formula,D.smooth,D.outside,D.critical_exact⟩

example {V : Set E5} (D : LiteralSupportedHeight V) :
    D.toLocalBirth.r = D.r ∧ D.toLocalBirth.bump = D.bump ∧
      D.toLocalBirth.K = D.K ∧ D.toLocalBirth.h = D.h :=
  ⟨rfl,rfl,rfl,rfl⟩

example : ∀ V : Set E5, IsOpen V → (0 : E5) ∈ V → Nonempty (LocalBirth V) :=
  literal_b2s4

section
open Section10Skeleton ProperCobordism TopologicalSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U}

example (D : BoundaryData Z) (trade : B2S6 D) :
    B2S5 → B2S7 D → Pi1Data Z → ∀ S : MorseState D, Ordered S →
      Allowed S {k | 1 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
        countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
        (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k) :=
  trade literal_b2s4
end

#check literal_supported_height
#check LiteralSupportedHeight.toLocalBirth
#check literal_b2s4
#print B2S4
#print B2S6
#print axioms literal_supported_height
#print axioms LiteralSupportedHeight.toLocalBirth
#print axioms literal_b2s4

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`B2SLiteralCutoffs, `B2SLiteralProduct, `B2SLiteralHeight,
    `B2SLiteralOrbit, `B2SLiteralLocalBirth]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m
      | throwError "LITERAL_MISSING_MODULE {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "LITERAL_EMPTY_MODULE {m}"
    owned := owned ++ names
    logInfo m!"LITERAL_MODULE {m} OWNED {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "LITERAL_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "LITERAL_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let excluded : Array Name := #[
    `Poincare4D.B2S.productBirth, `Poincare4D.B2S.positiveBaseline,
    `Poincare4D.B2S.baselineChart, `Poincare4D.B2S.ProductCutoffs,
    `Poincare4D.B2S.WBirthNondegenerate, `Poincare4D.B2S.WBirthOrbit]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "LITERAL_EXCLUDED_DEPENDENCY {n}"
      let some ci := env.find? n | throwError "LITERAL_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "LITERAL_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "LITERAL_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"LITERAL_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
