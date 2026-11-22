import H1I3OriginalFullLowerEmbedding
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3FullLowerAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let widen := ``FullLowerWindows.exists_windows
  let sample := ``FullLowerWindows.doubledCurve_sample
  let protectedRoot := ``FullLowerWindows.doubledCurve_inj
  let approximation := ``FullLowerWindows.exists_embedded_read
  let paste := ``FullLowerWindows.paste_embedded_read
  let improve := ``EmbeddedLowerMiddle.original_full_lower_embedding
  let producer := ``PreparedTipPair.original_full_lower_embedding
  let terminal := ``original_full_lower_embedding_with_whiskers
  for (n,m) in #[
    (widen,`H1I3FullLowerWindows), (sample,`H1I3FullLowerResample),
    (protectedRoot,`H1I3FullLowerProtected), (approximation,`H1I3FullLowerApproximation),
    (paste,`H1I3OriginalFullLowerEmbedding), (improve,`H1I3OriginalFullLowerEmbedding),
    (producer,`H1I3OriginalFullLowerEmbedding), (terminal,`H1I3OriginalFullLowerEmbedding),
    (``EmbeddedLowerMiddle.full_injective_iff_central_avoids_fixed_outer,`H1I3EmbeddedLowerAvoidance),
    (``EmbeddedLowerMiddle.fixed_tip_union_injOn,`H1I3EmbeddedLowerAvoidance),
    (``EmbeddedLowerMiddle.compact_middle_avoids_short_outer_tips,`H1I3EmbeddedLowerAvoidance),
    (``EmbeddedLowerMiddle.lower_inter_upper,`H1I3EmbeddedLowerRange),
    (``PreparedTipPair.native_embedded_lower_middle,`H1I3ActualEmbeddedLowerMiddle),
    (``PreparedTipPair.lower_class_of_protected_read,`H1I3NativePeriodicClasses),
    (``PreparedTipPair.gluedLowerRead_smooth_regular,`H1I3EmbeddedLowerSeams),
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
    check sample (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (B : FullLowerWindows D) {t : I},
        B.η/2 ≤ (t:ℝ) → (t:ℝ) ≤ 1-B.η/2 → (B.doubledCurve (T.sampleTime t)).val = D.lower t))
    check improve (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T), Nonempty (FullLowerEmbedding D)))
    check producer (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        ∃ D : EmbeddedLowerMiddle T, Nonempty (FullLowerEmbedding D)))
    check ``FullLowerEmbedding.full_embedding (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D),
        IsEmbedding (E.improved.lower : I → W U)))
    check ``FullLowerEmbedding.same_upper_intersection (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D),
        range E.improved.lower ∩ range T.upper = range D.lower ∩ range T.upper))
    check terminal (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L : Path p q} {p₀ q₀ : W U} {γ δ : Path p₀ q₀}
        (Δ : γ.Homotopy δ) (left : Path p p₀) (right : Path q₀ q)
        (ηL : ((left.trans γ).trans right).Homotopy L)
        (T : PreparedTipPair R m b N s L ((left.trans δ).trans right))
        (D : EmbeddedLowerMiddle T),
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ t, left t ∈ H1.band R m b) → (∀ t, right t ∈ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        ∃ E : FullLowerEmbedding D,
          (∀ z, (ηL.trans (T.lowerHom.trans E.improved.homotopy)) z ∈ X ∩ H1.band R m b) ∧
          (∀ z, (((ηL.trans (T.lowerHom.trans E.improved.homotopy)).symm.trans
              (I3Collar.whiskerHomotopy left right Δ)).trans T.upperHom) z ∈ H1.band R m b)))
  for (n,deps) in #[
    (widen,#[``EmbeddedLowerMiddle.compact_middle_avoids_short_outer_tips,
      ``EmbeddedLowerMiddle.fixed_tip_union_injOn]),
    (approximation,#[sample,``FullLowerWindows.enlarged_actual_graph,``FullLowerWindows.graph_diagonal,
      ``exists_smooth_loop_approx,``exists_embedded_slices,protectedRoot]),
    (paste,#[approximation,``PreparedTipPair.lower_class_of_protected_read,
      ``PreparedTipPair.gluedLowerRead_smooth_regular,
      ``EmbeddedLowerMiddle.full_injective_iff_central_avoids_fixed_outer,
      ``FullLowerWindows.central_avoids_fixed_outer]),
    (improve,#[widen,paste,``EmbeddedLowerMiddle.lower_inter_upper]),
    (producer,#[improve,``PreparedTipPair.native_embedded_lower_middle]),
    (terminal,#[improve,``middle_class_compositions,``PreparedTipPair.upper_side])] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing kernel proof body for {n}"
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
  logInfo "H1 I3 original full lower literal types, source identities and proof arcs PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[widen,sample,protectedRoot,approximation,paste,improve,producer,terminal] do
    let before := seen.size
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      unless seen.contains name do
        let some ci := env.find? name | throwError "Missing kernel dependency {name} of {root}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {name} of {root}"
        if let some impl := Lean.Compiler.getImplementedBy? env name then
          let some idx := env.getModuleIdxFor? name
            | throwError "Unowned implementation override {name} → {impl}"
          let owner := env.header.moduleNames[idx.toNat]!
          unless owner.toString.startsWith "Init." do
            throwError "Non-Init implementation override {name} → {impl} in {owner}"
          overrides := overrides.push (name,impl)
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some e := ci.value? (allowOpaque := true) then
          pending := e.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Unexpected axiom {name} of {root}"
          axioms := axioms.insert name
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
          unless (ci.value? (allowOpaque := true)).isSome do throwError "Missing kernel value for {name}"
        | _ => pure ()
    logInfo m!"ROOT {root}: {seen.size-before} additional kernel dependencies"
  for (name,impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in kernel for {name}"
  unless axioms.size == allowed.size do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"Init runtime overrides outside the kernel closure: {overrides.size}"
  logInfo m!"H1 I3 ORIGINAL FULL LOWER SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms FullLowerWindows.doubledCurve_sample
#print axioms FullLowerWindows.exists_embedded_read
#print axioms FullLowerWindows.paste_embedded_read
#print axioms EmbeddedLowerMiddle.original_full_lower_embedding
#print axioms PreparedTipPair.original_full_lower_embedding
#print axioms original_full_lower_embedding_with_whiskers
end Poincare4D.H1.Handle.I3FullLowerAudit
