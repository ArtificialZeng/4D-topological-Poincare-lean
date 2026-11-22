import H1I3OriginalSmoothAttachingCircle
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingCircleAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let leftSeam := ``left_signed_seam
  let rightSeam := ``right_signed_seam
  let tangent := ``seam_depth_hasDerivAt_zero
  let cert := ``original_smooth_marked_attaching_circle
  let terminal := ``original_marked_circle_with_whiskers
  for (n,m) in #[
    (leftSeam,`H1I3MarkedCircleSeams),(rightSeam,`H1I3MarkedCircleSeams),
    (tangent,`H1I3MarkedCircleSmooth),(cert,`H1I3OriginalSmoothAttachingCircle),
    (terminal,`H1I3OriginalSmoothAttachingCircle),
    (``FullUpperEmbedding,`H1I3UpperSideAssembly),
    (``FullLowerEmbedding,`H1I3OriginalFullLowerEmbedding),
    (``FullUpperEmbedding.same_full_lower_intersection,`H1I3OriginalFullUpperSideEmbedding),
    (``PreparedTipPair,`H1I3PreparedTipPair),
    (``tipGerm_smooth,`H1I3CommonTipGerm),
    (``insertedTipTime,`H1I3TipInsertion),
    (``regular_affine_germ,`H1I3NativePeriodicGerms),
    (``I3DiskSource.lowerSemicircle,`H1I3DiskSource),
    (``I3DiskSource.upperSemicircle,`H1I3DiskSource),
    (``AddCircle.mfderiv_comp_coe,`DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative),
    (``middle_class_compositions,`H1I3ControlledMiddlePaths)] do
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
    check leftSeam (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T) {θ : ℝ},
        θ ∈ Ioo (-T.ε/4) (T.ε/4) →
        angularRead E.improved.lower K.upper θ = tipGerm T.leftBox T.leftTangent true (θ/T.ε)))
    check rightSeam (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T) {θ : ℝ},
        θ ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4) →
        angularRead E.improved.lower K.upper θ = tipGerm T.rightBox T.rightTangent false ((θ-1/2)/T.ε)))
    check ``diskLowerSource_exact (← `(∀ t : I,
      (diskLowerSource t : ℂ) = (I3DiskSource.lowerSemicircle t : ℂ)))
    check ``diskUpperSource_exact (← `(∀ t : I,
      (diskUpperSource t : ℂ) = (I3DiskSource.upperSemicircle t : ℂ)))
    check cert (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
        SmoothMarkedAttachingCircle E K))
    check ``diskBoundaryRead_derivative_injective (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)
        (z : Circle), Injective (mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z)))
    check terminal (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L : Path p q} {p₀ q₀ : W U} {γ δ : Path p₀ q₀}
        (Δ : γ.Homotopy δ) (left : Path p p₀) (right : Path q₀ q)
        (ηL : ((left.trans γ).trans right).Homotopy L)
        (T : PreparedTipPair R m b N s L ((left.trans δ).trans right))
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ t, left t ∈ H1.band R m b) → (∀ t, right t ∈ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        SmoothMarkedAttachingCircle E K ∧
        (∀ z, ((ηL.trans (T.lowerHom.trans E.improved.homotopy)).trans
          (longitudeHom E.improved.lower)) z ∈ X ∩ H1.band R m b) ∧
        (∀ z, ((T.upperHom.trans K.homotopy).trans
          (longitudeHom K.upper)) z ∈ sideSet U s ∩ H1.band R m b) ∧
        (∀ z, ((longitudeHom E.improved.lower).symm.trans
          (((ηL.trans (T.lowerHom.trans E.improved.homotopy)).symm.trans
            (I3Collar.whiskerHomotopy left right Δ)).trans
            ((T.upperHom.trans K.homotopy).trans (longitudeHom K.upper)))) z ∈ H1.band R m b)))
  for (n,deps) in #[
    (leftSeam,#[``EmbeddedLowerMiddle.left_tip,``FullUpperEmbedding.left_tip,
      ``angularRead_lower,``angularRead_upper]),
    (rightSeam,#[``EmbeddedLowerMiddle.right_tip,``FullUpperEmbedding.right_tip]),
    (``angular_regular,#[leftSeam,rightSeam,``regular_affine_germ]),
    (``actualCircle_embedding,#[``FullUpperEmbedding.same_full_lower_intersection]),
    (``actualCircle_derivative_injective,#[``angular_regular,``AddCircle.mfderiv_comp_coe]),
    (cert,#[``actualCircle_embedding,tangent,``diskBoundaryRead_derivative_injective]),
    (terminal,#[cert,``middle_class_compositions,``Path.Homotopy.reparam,
      ``FullUpperEmbedding.original_upper_class])] do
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
  logInfo "H1 I3 marked attaching circle literal types, source identities and proof arcs PASS"

  let mut roots : Array Name := #[]
  for module in #[`H1I3MarkedCircleReads,`H1I3MarkedCircleSeams,`H1I3MarkedCircleSmooth,
    `H1I3MarkedDiskCircleSource,`H1I3OriginalSmoothAttachingCircle] do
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

#print axioms left_signed_seam
#print axioms right_signed_seam
#print axioms seam_depth_hasDerivAt_zero
#print axioms original_smooth_marked_attaching_circle
#print axioms original_marked_circle_with_whiskers
end Poincare4D.H1.Handle.I3AttachingCircleAudit
