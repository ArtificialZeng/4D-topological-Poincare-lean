import H1I3NativePostSmoothing
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3NativePeriodicAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let data := ``PreparedTipPair.native_periodic_data
  let smooth := ``PreparedTipPair.native_periodic_smoothing
  let terminal := ``PreparedTipPair.native_smooth_middle_with_whiskers
  let bridge := ``PreparedTipPair.lower_class_of_protected_read
  let slice := ``PreparedTipPair.native_post_smoothing_slice_data
  for (n,m) in #[
    (data,`H1I3NativePeriodicApproximation), (smooth,`H1I3NativePeriodicApproximation),
    (terminal,`H1I3NativePeriodicClasses), (bridge,`H1I3NativePeriodicClasses),
    (slice,`H1I3NativePostSmoothing),
    (``PreparedTipPair.post_smoothing_diagonal,`H1I3NativePostSmoothing),
    (``PreparedTipPair.nativeCurve_sample,`H1I3NativePeriodicRead),
    (``PreparedTipPair.nativeCurve_protected_regular,`H1I3NativePeriodicGerms),
    (``PreparedTipPair.nativeCurve_protected_inj,`H1I3NativePeriodicGerms),
    (``PreparedTipPair.protectedOpen,`H1I3NativePeriodicWindows),
    (``PreparedTipPair,`H1I3PreparedTipPair),
    (``finite_original_common_tip_preparation,`H1I3OriginalTipClasses),
    (``PreparedTipPair.protected_middle_replacement,`H1I3OriginalTipClasses),
    (``middle_class_compositions,`H1I3ControlledMiddlePaths),
    (``physical_interior_native,`H1I3NativeMiddle),
    (``DifferentialGeometry.Manifold.intrinsicInterior,`DifferentialGeometry.Topology.Manifold.InteriorAtlas),
    (``contMDiff_intrinsicInterior_val,`DifferentialGeometry.Topology.Manifold.InteriorAtlas),
    (``interiorIsManifold,`DifferentialGeometry.Topology.Manifold.InteriorAtlas),
    (``smooth_loop_read_in_middle_window,`H1I3ApproximationWindow),
    (``exists_smooth_loop_approx,`ReferenceSmoothLoopApproximation),
    (``embedded_five_dimensional_loop_read,`H1I3AuxiliarySlice),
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
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem {n}"
    check ``PreparedTipPair.nativeCurve_sample (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q}
        (T : PreparedTipPair R m b N s L A) {t : I},
        t ∈ Icc T.a T.d →
        (T.nativeCurve ((↑t-T.ε/4)/(2*((1-T.ε/4)-T.ε/4)))).val = T.lower t))
    check data (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        let _ := physicalAtlas U
        Continuous T.nativeCurve ∧ Periodic T.nativeCurve 1 ∧
        IsOpen T.protectedOpen ∧ (∀ u, u ∈ T.protectedOpen ↔ u+1 ∈ T.protectedOpen) ∧
        IsClosed T.protectedClosed ∧ (∀ u, u ∈ T.protectedClosed ↔ u+1 ∈ T.protectedClosed) ∧
        T.protectedClosed ⊆ T.protectedOpen ∧
        ContMDiffOn 𝓘(ℝ) physicalModel ∞ T.nativeCurve T.protectedOpen ∧
        (∀ u ∈ T.protectedOpen, mfderiv 𝓘(ℝ) physicalModel T.nativeCurve u 1 ≠ 0) ∧
        (∀ u v, u ∈ T.protectedOpen → v ∈ T.protectedOpen →
          T.nativeCurve u = T.nativeCurve v → ∃ k : ℤ, v = u+k) ∧
        (∀ t ∈ Icc T.a T.d, (T.nativeCurve (T.sampleTime t)).val = T.lower t)))
    check smooth (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        let _ := physicalAtlas U
        ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
        EqOn g T.nativeCurve T.protectedClosed ∧
        ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain))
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
        let _ := physicalAtlas U
        ∃ g : ℝ → PhysicalInterior U, ∃ K : Path p q, ∃ H : T.lower.Homotopy K,
          ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
          EqOn g T.nativeCurve T.protectedClosed ∧
          (∀ t ∈ Icc T.a T.d, K t = (g (T.sampleTime t)).val) ∧
          EqOn K T.lower (Icc T.a T.d)ᶜ ∧
          (∀ z, (ηL.trans (T.lowerHom.trans H)) z ∈ X ∩ H1.band R m b) ∧
          (∀ z, (((ηL.trans (T.lowerHom.trans H)).symm.trans
              (I3Collar.whiskerHomotopy left right Δ)).trans T.upperHom) z ∈ H1.band R m b) ∧
          (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K t =
            tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)) ∧
          (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K.symm t =
            tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t))))
    check slice (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
        {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A),
        let _ := physicalAtlas U
        ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
          EqOn g T.nativeCurve T.smoothingEnvelope ∧
          (∀ v ∈ T.sliceOpen, mfderiv 𝓘(ℝ) physicalModel g v 1 ≠ 0) ∧
          (∀ u v, u ∈ T.sliceOpen → v ∈ T.sliceOpen → g u = g v → ∃ k : ℤ, v = u+k) ∧
          (∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain) ∧
          ∃ O : Set (PhysicalInterior U × PhysicalInterior U), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
            ∀ t ∈ Icc T.a T.d, ∀ y, (g (T.sampleTime t),y) ∈ O →
              (t,y.val) ∈ T.middle.control.domain))
  for (n,deps) in #[
    (``physicalInterior_val_smooth,#[``contMDiff_intrinsicInterior_val]),
    (``physicalInterior_manifold,#[``interiorIsManifold]),
    (``PreparedTipPair.forwardLift,#[``physical_interior_native,``PreparedTipPair.lower_interior]),
    (``PreparedTipPair.nativeCurve_germ,#[``regular_affine_germ,
      ``PreparedTipPair.nativeCurve_left,``PreparedTipPair.nativeCurve_right,
      ``PreparedTipPair.left_regular,``PreparedTipPair.right_regular]),
    (data,#[``PreparedTipPair.nativeCurve_sample,``PreparedTipPair.nativeCurve_protected_regular,
      ``PreparedTipPair.nativeCurve_protected_inj]),
    (smooth,#[``smooth_loop_read_in_middle_window,``PreparedTipPair.nativeCurve_sample]),
    (slice,#[``smooth_loop_read_in_middle_window,``PreparedTipPair.post_smoothing_diagonal,
      ``PreparedTipPair.nativeCurve_protected_regular,``PreparedTipPair.nativeCurve_protected_inj]),
    (bridge,#[``PreparedTipPair.protected_middle_replacement,``PreparedTipPair.nativeCurve_sample]),
    (terminal,#[``PreparedTipPair.native_smooth_middle_in_original_class,``middle_class_compositions,
      ``I3Collar.trans_mem,``PreparedTipPair.upper_side])] do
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
  logInfo "H1 I3 native periodic literal types, source identities and proof arcs PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[data,smooth,bridge,terminal,slice,``physicalInterior_manifold,
    ``PreparedTipPair.nativeCurve_in_strict_band,``PreparedTipPair.nativeCurve_return_unprotected,
    ``finite_original_common_tip_preparation] do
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
    logInfo m!"ROOT {root} new dependency count={seen.size-before}"
  for (name,impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in kernel for {name}"
  unless axioms.size == allowed.size do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"Init-only runtime overrides outside the kernel closure: {overrides.size}"
  logInfo m!"H1 I3 NATIVE PERIODIC FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms PreparedTipPair.native_periodic_data
#print axioms PreparedTipPair.native_periodic_smoothing
#print axioms PreparedTipPair.lower_class_of_protected_read
#print axioms PreparedTipPair.native_smooth_middle_with_whiskers
#print axioms PreparedTipPair.native_post_smoothing_slice_data

end Poincare4D.H1.Handle.I3NativePeriodicAudit
