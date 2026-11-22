import B2SGeneralRadialBridge
import Lean

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace Poincare4D.B2S

section ExactType
variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
  (D : DiskInput L) (g : ℂ → L)
  (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
  (hboundary : ∀ z : Circle, g z.val = D.F z.val)
  (himage : g '' closedBall 0 1 ⊆ D.V \ D.A)
  (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
  (hdoubles : {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧
    zw.1 ≠ zw.2 ∧ g zw.1 = g zw.2}.Finite)

example : Nonempty (RadialDisk D) :=
  radial_disk_of_finite_pairs D g hg hboundary himage himm hdoubles

example : ∃ (R : RadialDisk D) (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (K : Set ℂ),
    R.G = g ∘ ψ.symm ∧ IsCompact K ∧ K ⊆ ball 0 1 ∧ (∀ z ∉ K, ψ z = z) ∧
    (∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ (∀ z : Circle, ψ z.val = z.val) :=
  radial_disk_of_finite_pairs_with_source D g hg hboundary himage himm hdoubles

-- The supported source change also retains the old map on an open boundary neighbourhood.
example : ∃ (R : RadialDisk D) (O : Set ℂ),
    IsOpen O ∧ sphere 0 1 ⊆ O ∧ EqOn R.G g O := by
  obtain ⟨R,ψ,K,hformula,hK,hinside,hfix,_,_⟩ :=
    radial_disk_of_finite_pairs_with_source D g hg hboundary himage himm hdoubles
  refine ⟨R,Kᶜ,hK.isClosed.isOpen_compl,?_,?_⟩
  · intro z hz hzK
    have hz1 := mem_sphere_zero_iff_norm.mp hz
    have hlt := mem_ball_zero_iff.mp (hinside hzK)
    linarith
  · intro z hz
    have he : ψ.symm z = z := ψ.injective ((ψ.apply_symm_apply z).trans (hfix z hz).symm)
    rw [hformula,comp_apply,he]
end ExactType

-- The frozen Euclidean normal-disk fields can be used unchanged.
example {D : DiskInput E4} (N : EuclideanNormalDisk D) : Nonempty (RadialDisk D) :=
  radial_disk_of_finite_pairs D N.F N.smooth N.boundary N.image_in N.immersion N.doubles

-- Apply the composed theorem with the original boundaryless chart and disk fields.
example {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (g : ℂ → L)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (himage : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
    {r : ℝ} (hr : r < 1) (hannulus : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    Nonempty (RadialDisk D) :=
  radial_disk_of_protected_annulus D g hg hboundary himage himm hr hannulus

#check exists_general_radial_source_shift
#check radial_disk_of_finite_pairs
#check radial_disk_of_finite_pairs_with_source
#check radial_disk_of_protected_annulus
#print axioms exists_general_radial_source_shift
#print axioms radial_disk_of_finite_pairs_with_source
#print axioms radial_disk_of_finite_pairs
#print axioms radial_disk_of_protected_annulus

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let source := ns ++ `exists_general_radial_source_shift
  let terminal := ns ++ `radial_disk_of_finite_pairs_with_source
  let bridge := ns ++ `radial_disk_of_protected_annulus
  let bridgeSupplier := ns ++ `manifold_disk_self_finite_of_protected_annulus
  let wrapper := ns ++ `radial_disk_of_finite_pairs
  let raw := `Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversality_raw
  let finiteShift := ns ++ `finite_source_shift
  let center := ns ++ `exists_small_separating_center
  let derivative := ns ++ `disk_diffeo_derivative_injective
  for (n,m) in #[
      (finiteShift,`B2SFiniteSourceShift), (center,`B2SDiskCenters), (derivative,`B2SDiskReparam),
      (ns ++ `DiskInput,`B2SLocalStatements), (ns ++ `RadialDisk,`B2SLocalStatements),
      (bridgeSupplier,`B2SAtlasDiskSelfFinite), (raw,`ControlledSelfMain)] do
    let some idx := env.getModuleIdxFor? n | throwError "RADIAL_SOURCE_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "RADIAL_SOURCE_WRONG_BINDING {n}"
  for (n,deps) in #[(source, #[finiteShift]), (terminal, #[source,derivative,`mfderiv_comp]),
      (bridge, #[bridgeSupplier,wrapper])] do
    let some ci := env.find? n | throwError "RADIAL_SOURCE_MISSING_PROOF {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "RADIAL_SOURCE_MISSING_TERM {n}"
    for dep in deps do
      unless v.getUsedConstants.contains dep do throwError "RADIAL_SOURCE_MISSING_DIRECT_DEPENDENCY {n} {dep}"
  let modules : Array Name := #[`B2SGeneralRadialShift,`B2SGeneralRadialSource,`B2SGeneralRadialBridge]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "RADIAL_SOURCE_MISSING_OWNED_MODULE {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "RADIAL_SOURCE_EMPTY_OWNED_MODULE {m}"
    owned := owned ++ names
    logInfo m!"RADIAL_SOURCE_MODULE {m} OWNED {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "RADIAL_SOURCE_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "RADIAL_SOURCE_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "RADIAL_SOURCE_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "RADIAL_SOURCE_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "RADIAL_SOURCE_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless seen.contains center && seen.contains raw do
    throwError "RADIAL_SOURCE_MISSING_FROZEN_CENTER_OR_CONTROLLED_THEOREM"
  logInfo "RADIAL_SOURCE_EXACT_TYPES_AND_FROZEN_DEPENDENCIES_PASS"
  logInfo m!"RADIAL_SOURCE_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
