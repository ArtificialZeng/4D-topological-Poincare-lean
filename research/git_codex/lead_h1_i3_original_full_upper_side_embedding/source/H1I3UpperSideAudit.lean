import H1I3OriginalFullUpperSideEmbedding
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSideAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let windows := ``actual_upper_middle_windows
  let sampler := ``upperCurve_sample
  let approx := ``upperCurve_embedded_approx
  let upper := ``original_full_upper_embedding
  let pair := ``original_full_upper_side_embedding
  let terminal := ``original_embedded_pair_with_whiskers
  for (n,m) in #[
    (windows,`H1I3UpperSideNative), (sampler,`H1I3UpperSideSampler),
    (approx,`H1I3UpperSideApproximation), (upper,`H1I3UpperSideAssembly),
    (pair,`H1I3OriginalFullUpperSideEmbedding), (terminal,`H1I3OriginalFullUpperSideEmbedding),
    (``FullLowerEmbedding,`H1I3OriginalFullLowerEmbedding),
    (``EmbeddedLowerMiddle.lower_nonendpoint_interior,`H1I3EmbeddedLowerRange),
    (``exists_smooth_loop_approx,`ReferenceSmoothLoopApproximation),
    (``exists_embedded_slices,`ReferenceEmbeddedSlices)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing import identity at {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == m do throwError "Wrong owner for {n}: {owner} instead of {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let ty ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let ci ← getConstInfo n
      unless !ty.hasMVar && (← isDefEq ci.type ty) do
        throwError "Exact type mismatch at {n}: {ci.type}"
    check windows (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        Nonempty (MiddleWindows (upperSidePath T).toContinuousMap
          (sideIn U s ⁻¹' H1.band R m b) (Icc T.a T.d))))
    check sampler (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A)
        (t : I), sideIn U s (upperCurve T (T.sampleTime t)) = T.upper t))
    check upper (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        Nonempty (FullUpperEmbedding T)))
    check ``FullUpperEmbedding.embedded (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (K : FullUpperEmbedding T), IsEmbedding (K.upper : I → W U)))
    check ``FullUpperEmbedding.regular (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (K : FullUpperEmbedding T), ∀ t, mfderiv 𝓘(ℝ) nativeModel K.real_read t 1 ≠ 0))
    check pair (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A)
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D),
        ∃ K : FullUpperEmbedding T,
          range E.improved.lower ∩ range K.upper = range E.improved.lower ∩ range T.upper ∧
          (∀ z, (T.upperHom.trans K.homotopy) z ∈ sideSet U s ∩ H1.band R m b) ∧
          Disjoint (K.upper '' Icc T.a T.d) (T.upper '' shortTipParameters (T.ε/4))))
    check terminal (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L : Path p q} {p₀ q₀ : W U} {γ δ : Path p₀ q₀}
        (Δ : γ.Homotopy δ) (left : Path p p₀) (right : Path q₀ q)
        (ηL : ((left.trans γ).trans right).Homotopy L)
        (T : PreparedTipPair R m b N s L ((left.trans δ).trans right))
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D),
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ t, left t ∈ H1.band R m b) → (∀ t, right t ∈ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        ∃ K : FullUpperEmbedding T,
          range E.improved.lower ∩ range K.upper = {p,q} ∧
          (∀ z, (ηL.trans (T.lowerHom.trans E.improved.homotopy)) z ∈ X ∩ H1.band R m b) ∧
          (∀ z, (T.upperHom.trans K.homotopy) z ∈ sideSet U s ∩ H1.band R m b) ∧
          (∀ z, (((ηL.trans (T.lowerHom.trans E.improved.homotopy)).symm.trans
              (I3Collar.whiskerHomotopy left right Δ)).trans (T.upperHom.trans K.homotopy)) z ∈
                H1.band R m b)))
  for (n,deps) in #[
    (windows,#[``exists_middle_windows,``convex_window_from_chart]),
    (``sideIn_smooth,#[``haIb_smooth,``haIt_smooth]),
    (approx,#[``upperCurve_protected_inj,``actual_upper_graph,``exists_smooth_loop_approx,``exists_embedded_slices]),
    (upper,#[windows,approx,``MiddleWindows.relative_homotopy,``side_read_smooth_regular,
      ``PreparedTipPair.left_upper,``PreparedTipPair.right_upper]),
    (pair,#[upper,``EmbeddedLowerMiddle.lower_inter_upper,``FullUpperEmbedding.avoids_fixed_short_tips]),
    (terminal,#[pair,``middle_class_compositions,``I3Collar.trans_mem])] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    let used := v.getUsedConstants
    for d in deps do
      unless used.contains d do
        let mut pending := used.toList
        let mut visited : Std.HashSet Name := {}
        while let k :: rest := pending do
          if k == d then break
          pending := rest
          unless visited.contains k do
            visited := visited.insert k
            if let some body := (env.find? k).bind (·.value? (allowOpaque := true)) then
              pending := body.getUsedConstants.toList ++ pending
        unless pending.head? == some d do throwError "{n} does not use {d}"
  logInfo "H1 I3 true upper-side literal types, source identities and proof arcs PASS"

  let mut roots : Array Name := #[]
  for module in #[`H1I3UpperSideNative,`H1I3UpperSideAux,`H1I3UpperSideGerms,
    `H1I3UpperSideSampler,`H1I3UpperSideProtected,`H1I3UpperSideApproximation,
    `H1I3UpperSideAssembly,`H1I3OriginalFullUpperSideEmbedding] do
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

#print axioms actual_upper_middle_windows
#print axioms upperCurve_sample
#print axioms upperCurve_embedded_approx
#print axioms original_full_upper_embedding
#print axioms original_full_upper_side_embedding
#print axioms original_embedded_pair_with_whiskers
end Poincare4D.H1.Handle.I3UpperSideAudit
