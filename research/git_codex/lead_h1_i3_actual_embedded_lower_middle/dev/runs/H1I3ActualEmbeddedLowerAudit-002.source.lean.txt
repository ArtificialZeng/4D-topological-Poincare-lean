import H1I3EmbeddedLowerRange
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3EmbeddedLowerAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let loop := ``PreparedTipPair.native_embedded_middle_loop
  let seam := ``PreparedTipPair.gluedLowerRead_smooth_regular
  let core := ``PreparedTipPair.native_embedded_lower_middle
  let terminal := ``PreparedTipPair.native_embedded_lower_middle_with_whiskers
  let avoidance := ``EmbeddedLowerMiddle.full_injective_iff_central_avoids_fixed_outer
  let compact := ``EmbeddedLowerMiddle.compact_middle_avoids_short_outer_tips
  let image := ``PreparedTipPair.sampleTime_middle_image
  let sides := ``EmbeddedLowerMiddle.lower_inter_upper
  for (n,m) in #[
    (loop,`H1I3ActualEmbeddedLoop), (seam,`H1I3EmbeddedLowerSeams),
    (core,`H1I3ActualEmbeddedLowerMiddle), (terminal,`H1I3ActualEmbeddedLowerMiddle),
    (avoidance,`H1I3EmbeddedLowerAvoidance), (compact,`H1I3EmbeddedLowerAvoidance),
    (image,`H1I3EmbeddedLowerRange), (sides,`H1I3EmbeddedLowerRange),
    (``PreparedTipPair.native_post_smoothing_slice_data,`H1I3NativePostSmoothing),
    (``PreparedTipPair.sampleTime,`H1I3NativePeriodicRead),
    (``PreparedTipPair.lower_class_of_protected_read,`H1I3NativePeriodicClasses),
    (``PreparedTipPair.protected_middle_replacement,`H1I3OriginalTipClasses),
    (``embedded_five_dimensional_loop_read_in_open_middle_window,`H1I3PostSmoothingAuxiliarySlice),
    (``embedded_slice_read_in_open_middle_window,`H1I3PostSmoothingOpenDiagonal),
    (``physicalAtlas,`H1I3NativePhysicalInterior),
    (``DifferentialGeometry.mfderiv_subtype_val_apply,`DifferentialGeometry.Topology.Manifold.OpenSubtype),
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
    check loop (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        let _ := physicalAtlas U
        ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
          EqOn g T.nativeCurve T.protectedClosed ∧
          (∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0) ∧
          (∀ u v, g u = g v → ∃ k : ℤ, v = u+k) ∧
          ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain))
    check core (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        Nonempty (EmbeddedLowerMiddle T)))
    check terminal (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L : Path p q} {p₀ q₀ : W U} {γ δ : Path p₀ q₀}
        (Δ : γ.Homotopy δ) (left : Path p p₀) (right : Path q₀ q)
        (ηL : ((left.trans γ).trans right).Homotopy L)
        (T : PreparedTipPair R m b N s L ((left.trans δ).trans right)),
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ t, left t ∈ H1.band R m b) → (∀ t, right t ∈ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        ∃ D : EmbeddedLowerMiddle T,
          (∀ z, (ηL.trans (T.lowerHom.trans D.homotopy)) z ∈ X ∩ H1.band R m b) ∧
          (∀ z, (((ηL.trans (T.lowerHom.trans D.homotopy)).symm.trans
              (I3Collar.whiskerHomotopy left right Δ)).trans T.upperHom) z ∈ H1.band R m b)))
    check ``EmbeddedLowerMiddle.middle_embedding (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T),
        IsEmbedding (fun t : Icc T.a T.d => D.lower t.val)))
    check ``EmbeddedLowerMiddle.middle_read (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T),
        ∀ t ∈ Icc T.a T.d,
          D.lower t = (D.loop ((↑t-T.ε/4)/(2*((1-T.ε/4)-T.ε/4)))).val))
    check ``EmbeddedLowerMiddle.real_read_smooth (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T),
        ContMDiffOn 𝓘(ℝ) nativeModel ∞ D.real_read (Ioo (-T.ε/2) (1+T.ε/2))))
    check ``EmbeddedLowerMiddle.real_read_regular (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T),
        ∀ t ∈ Ioo (-T.ε/2) (1+T.ε/2), mfderiv 𝓘(ℝ) nativeModel D.real_read t 1 ≠ 0))
    check avoidance (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T),
        Injective D.lower ↔ Disjoint
          (D.lower '' {t : I | (t:ℝ) ∈ Ioo (3*T.ε/4) (1-3*T.ε/4)})
          (T.lower '' (Icc T.a T.d)ᶜ)))
    check image (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        (fun t : I => T.sampleTime t) '' Icc T.a T.d =
          Icc (T.sampleTime T.a) (T.sampleTime T.d)))
    check sides (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        (D : EmbeddedLowerMiddle T), range D.lower ∩ range T.upper = {p,q}))
  for (n,deps) in #[
    (loop,#[``PreparedTipPair.native_post_smoothing_slice_data,
      ``embedded_five_dimensional_loop_read_in_open_middle_window,
      ``PreparedTipPair.sampleTime_continuous,``PreparedTipPair.protectedClosed_subset_sliceOpen]),
    (``PreparedTipPair.middle_read_smooth_regular,#[``PreparedTipPair.sampleTime_affine,
      ``regular_affine_germ,``physicalInterior_val_curve_regular]),
    (``PreparedTipPair.middle_read_injOn,#[``PreparedTipPair.sampleTime_single_turn,
      ``PreparedTipPair.sampleTime_mono]),
    (seam,#[``PreparedTipPair.gluedLowerRead_left,``PreparedTipPair.gluedLowerRead_right,
      ``PreparedTipPair.lowerLeftRead_regular,``PreparedTipPair.lowerRightRead_regular]),
    (core,#[loop,seam,``PreparedTipPair.lower_class_of_protected_read,
      ``PreparedTipPair.middle_read_injOn,``PreparedTipPair.middle_read_smooth_regular]),
    (terminal,#[core,``middle_class_compositions,``PreparedTipPair.upper_side]),
    (avoidance,#[``EmbeddedLowerMiddle.fixed_tip_union_injOn,``EmbeddedLowerMiddle.middle_injOn,
      ``EmbeddedLowerMiddle.fixed_outer])] do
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
  logInfo "H1 I3 actual embedded middle literal types, source identities and proof arcs PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[loop,seam,core,terminal,avoidance,compact,image,sides,
    ``PreparedTipPair.sampleTime_middle_width,``EmbeddedLowerMiddle.lower_in_strict_band] do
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
  logInfo m!"H1 I3 ACTUAL EMBEDDED LOWER FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms PreparedTipPair.native_embedded_middle_loop
#print axioms PreparedTipPair.gluedLowerRead_smooth_regular
#print axioms PreparedTipPair.native_embedded_lower_middle
#print axioms PreparedTipPair.native_embedded_lower_middle_with_whiskers
#print axioms EmbeddedLowerMiddle.full_injective_iff_central_avoids_fixed_outer
#print axioms EmbeddedLowerMiddle.compact_middle_avoids_short_outer_tips
#print axioms PreparedTipPair.sampleTime_middle_image
#print axioms EmbeddedLowerMiddle.lower_inter_upper
end Poincare4D.H1.Handle.I3EmbeddedLowerAudit
