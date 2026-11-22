import B2SDiskSelfFinite
import B2SFiniteSourceShift
import Lean

open Set Function Metric
open scoped ContDiff Manifold Topology
namespace Poincare4D.B2S

section
variable (D : DiskInput E4) (g : ℂ → E4) (r : ℝ)
  (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
  (hboundary : ∀ z : Circle, g z.val = D.F z.val)
  (htrack : g '' closedBall 0 1 ⊆ D.V \ D.A)
  (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
  (hr : 0 < r) (hr1 : r < 1)
  (hprotected : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1})

example : ∃ (N : EuclideanNormalDisk D) (C : Set ℂ),
    IsCompact C ∧ C ⊆ ball 0 r ∧ ∀ z ∉ C, N.F =ᶠ[𝓝 z] g :=
  euclidean_normal_disk_of_protected_annulus D g hg hboundary htrack himm hr hr1 hprotected

example : ∃ (N : EuclideanNormalDisk D) (O : Set ℂ),
    IsOpen O ∧ sphere 0 1 ⊆ O ∧ EqOn N.F g O := by
  obtain ⟨N,C,hC,hCU,hfix⟩ :=
    euclidean_normal_disk_of_protected_annulus D g hg hboundary htrack himm hr hr1 hprotected
  refine ⟨N,Cᶜ,hC.isClosed.isOpen_compl,?_,fun z hz => (hfix z hz).eq_of_nhds⟩
  intro z hz hzC
  have hnorm : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
  have hlt := mem_ball_zero_iff.mp (hCU hzC)
  rw [hnorm] at hlt
  exact (not_lt_of_ge hr1.le) hlt
end

-- The integrated supplier consumes this exact normal filling input.
example (prepare : ∀ D : DiskInput E4, ∃ (g : ℂ → E4) (r : ℝ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) ∧
      0 < r ∧ r < 1 ∧ InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    ∀ D : DiskInput E4, Nonempty (RadialDisk D) :=
  euclidean_radial_of_normal_filling (euclidean_normal_filling_of_protected_annuli prepare)

#check euclidean_normal_disk_of_protected_annulus
#print euclidean_normal_filling_of_protected_annuli
#print EuclideanNormalFillingInput
#print axioms euclidean_normal_disk_of_protected_annulus
#print axioms euclidean_normal_filling_of_protected_annuli
#print axioms euclidean_radial_of_normal_filling

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let raw := `Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversality_raw
  let pairs := `Poincare4D.ActualImmersionSelfPairs.selfPairs
  for (n,m) in #[
      (raw,`ControlledSelfMain), (pairs,`ActualSelfPairsTarget),
      (ns ++ `DiskInput,`B2SLocalStatements),
      (ns ++ `EuclideanNormalDisk,`B2SDiskReparam),
      (ns ++ `EuclideanNormalFillingInput,`B2SDiskReparam),
      (ns ++ `euclidean_radial_of_normal_filling,`B2SFiniteSourceShift)] do
    let some idx := env.getModuleIdxFor? n | throwError "SELF_FINITE_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SELF_FINITE_WRONG_BINDING {n}"
  let localProof := ns ++ `euclidean_normal_disk_of_protected_annulus
  let some ci := env.find? localProof | throwError "SELF_FINITE_MISSING_PROOF"
  let some v := ci.value? (allowOpaque := true) | throwError "SELF_FINITE_MISSING_TERM"
  unless v.getUsedConstants.contains raw && v.getUsedConstants.contains pairs do
    throwError "SELF_FINITE_MISSING_DIRECT_CONTROLLED_THEOREM_OR_PAIR_SET"
  logInfo "SELF_FINITE_EXACT_BINDINGS_AND_CONTROLLED_THEOREM_PASS"
  let modules : Array Name := #[`B2SDiskHalfSpace,`B2SDiskSelfFinite]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "SELF_FINITE_MISSING_MODULE {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "SELF_FINITE_EMPTY_MODULE {m}"
    owned := owned ++ names
    logInfo m!"SELF_FINITE_MODULE {m} OWNED {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "SELF_FINITE_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "SELF_FINITE_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "SELF_FINITE_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "SELF_FINITE_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "SELF_FINITE_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"SELF_FINITE_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
