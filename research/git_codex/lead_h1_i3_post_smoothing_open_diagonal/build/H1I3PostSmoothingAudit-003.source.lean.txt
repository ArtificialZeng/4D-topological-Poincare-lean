import H1I3PostSmoothingAuxiliarySlice
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3SmoothMiddle

open I3Middle I3AuxiliaryModel DifferentialGeometry.Topology.IndexOnePartner

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Expected official Lean 4.35.0"
  let env := (← getEnv).setExporting false
  let diagonal := ``open_diagonal_for_read
  let embedded := ``embedded_slice_read_in_open_middle_window
  let auxiliary := ``embedded_five_dimensional_loop_read_in_open_middle_window

  let ownerCheck (n module : Name) : CommandElabM Unit := do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[ix.toNat]! == module do
      throwError "Wrong owner for {n}"
    logInfo m!"SUPPLIER_PASS {module} {n}"
  for (n, module) in #[
      (diagonal, `H1I3PostSmoothingOpenDiagonal),
      (embedded, `H1I3PostSmoothingOpenDiagonal),
      (auxiliary, `H1I3PostSmoothingAuxiliarySlice),
      (``MiddleWindows, `H1I3MiddleHomotopy),
      (``PathControl.domain, `H1I3MiddleControl),
      (``exists_embedded_slices, `ReferenceEmbeddedSlices),
      (``productModel, `H1I3AuxiliaryModel),
      (``snd_not_isCriticalPointAt, `H1I3AuxiliaryModel),
      (``lift_immersion, `H1I3AuxiliaryModel),
      (``descent_immersion, `H1I3AuxiliaryModel)] do
    ownerCheck n module

  for (n, deps) in #[
      (diagonal, #[``isClosedMap_snd_of_compactSpace, ``PathControl.open_domain]),
      (embedded, #[diagonal, ``exists_embedded_slices]),
      (auxiliary, #[embedded, ``snd_not_isCriticalPointAt, ``lift_immersion, ``descent_immersion])] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    for dep in deps do
      unless info.value.getUsedConstants.contains dep do
        throwError "{n} does not directly use {dep}"
    logInfo m!"DIRECT_USES_PASS {n}"

  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      let actual ← inferType (← mkConstWithFreshMVarLevels n)
      unless !expected.hasMVar && (← isDefEq actual expected) do
        throwError "Exact type mismatch at {n}: {actual}"
      logInfo m!"EXACT_TYPE_PASS {n}"
    check diagonal (← `(∀ {N : Type} [TopologicalSpace N] [T2Space N]
        {L : C(I,N)} {G : Set N} {J : Set I}, IsClosed J →
        ∀ (D : MiddleWindows L G J) (read : C(I,N)),
        (∀ t ∈ J, (t,read t) ∈ D.control.domain) →
        ∃ O : Set (N × N), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
          ∀ t ∈ J, ∀ y, (read t,y) ∈ O → (t,y) ∈ D.control.domain))
    check embedded (← `(∀ {N : Type} [TopologicalSpace N] [T2Space N] {L : C(I,N)}
        {G : Set N} {J : Set I} {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*}
        [TopologicalSpace M] [ChartedSpace H M] {IM : ModelWithCorners ℝ (Fin n → ℝ) H}
        [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M], IsClosed J →
        ∀ (D : MiddleWindows L G J) (j : M → N), Continuous j →
        ∀ (τ : I → ℝ), Continuous τ → ∀ (s₀ : ℝ), s₀ ∈ Icc 0 1 → 5 ≤ n →
        ∀ {f : M → ℝ}, ContMDiff IM 𝓘(ℝ) ∞ f → ∀ {c : ℝ},
        (∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt IM f x) →
        ∀ {h : ℝ → ℝ → M}, ContMDiff 𝓘(ℝ,ℝ × ℝ) IM ∞ (uncurry h) →
        (∀ θ s, h (θ+1) s = h θ s) → (∀ θ s, f (h θ s) = c) →
        ∀ {V P : Set (ℝ × ℝ)}, IsOpen V → (∀ θ s, (θ,s) ∈ V ↔ (θ+1,s) ∈ V) →
        IsClosed P → (∀ θ s, (θ,s) ∈ P ↔ (θ+1,s) ∈ P) → P ⊆ V →
        (∀ z ∈ V, mfderiv 𝓘(ℝ) IM (fun θ => h θ z.2) z.1 (1:ℝ) ≠ 0) →
        (∀ θ θ' s, (θ,s) ∈ V → (θ',s) ∈ V → h θ s = h θ' s → ∃ k : ℤ, θ' = θ+k) →
        (∀ t ∈ J, (t,j (h (τ t) s₀)) ∈ D.control.domain) →
        ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) IM ∞ (uncurry h') ∧
          (∀ θ s, h' (θ+1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
          (∀ θ s, (θ,s) ∈ P → h' θ s = h θ s) ∧ isEmbeddedSlice IM h' s₀ ∧
          ∀ t ∈ J, (t,j (h' (τ t) s₀)) ∈ D.control.domain))
    check auxiliary (← `(∀ {N : Type} [TopologicalSpace N] [T2Space N] {L : C(I,N)}
        {G : Set N} {J : Set I} {H : Type*} [TopologicalSpace H] {M : Type*}
        [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
        {I5 : ModelWithCorners ℝ E5 H} [IsManifold I5 ∞ M] [I5.Boundaryless],
        IsClosed J → ∀ (D : MiddleWindows L G J) (j : M → N), Continuous j →
        ∀ (τ : I → ℝ), Continuous τ → ∀ {g : ℝ → M}, ContMDiff 𝓘(ℝ) I5 ∞ g →
        Periodic g 1 → ∀ {V P : Set ℝ}, IsOpen V → (∀ θ, θ ∈ V ↔ θ+1 ∈ V) →
        IsClosed P → (∀ θ, θ ∈ P ↔ θ+1 ∈ P) → P ⊆ V →
        (∀ θ ∈ V, mfderiv 𝓘(ℝ) I5 g θ (1:ℝ) ≠ 0) →
        (∀ θ θ', θ ∈ V → θ' ∈ V → g θ = g θ' → ∃ k : ℤ, θ' = θ+k) →
        (∀ t ∈ J, (t,j (g (τ t))) ∈ D.control.domain) →
        ∃ g' : ℝ → M, ContMDiff 𝓘(ℝ) I5 ∞ g' ∧ Periodic g' 1 ∧
          (∀ θ ∈ P, g' θ = g θ) ∧
          (∀ θ, mfderiv 𝓘(ℝ) I5 g' θ (1:ℝ) ≠ 0) ∧
          (∀ θ θ', g' θ = g' θ' → ∃ k : ℤ, θ' = θ+k) ∧
          ∀ t ∈ J, (t,j (g' (τ t))) ∈ D.control.domain))

  let mut roots : Array Name := #[]
  for module in #[`H1I3PostSmoothingOpenDiagonal, `H1I3PostSmoothingAuxiliarySlice] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n,impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms open_diagonal_for_read
#print axioms embedded_slice_read_in_open_middle_window
#print axioms embedded_five_dimensional_loop_read_in_open_middle_window

end Poincare4D.H1.Handle.I3SmoothMiddle
