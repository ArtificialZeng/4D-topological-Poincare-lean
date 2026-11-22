import H1I3OriginalTipClasses
import H1I3AuxiliarySlice
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddleAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle
open DifferentialGeometry.Topology.IndexOnePartner
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let terminal := ``finite_original_common_tip_preparation
  let bridge := ``PreparedTipPair.middle_replacement
  for (n,m) in #[
    (terminal,`H1I3OriginalTipClasses), (bridge,`H1I3OriginalTipClasses),
    (``finite_strict_lower_middle_replacement,`H1I3ControlledMiddlePaths),
    (``finite_strict_separated_lower_paths,`H1I3StrictLowerPaths),
    (``controlled_middle_track,`H1I3NativeMiddle),
    (``native_middle_windows,`H1I3NativeMiddle),
    (``exists_smooth_loop_approx,`ReferenceSmoothLoopApproximation),
    (``exists_embedded_slices,`ReferenceEmbeddedSlices),
    (``haIb_smooth,`HA3Flow), (``haIt_smooth,`HA3Flow),
    (``I3Collar.whiskerHomotopy,`H1I3CollarTraces),
    (``I3DiskSource.finite_original_side_disks_in_band,`H1I3DiskSource),
    (``CappedCylinder,`Poincare4D.Freedman.Proper.StandardCappedCylinder)] do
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
    check terminal (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
      (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
      (s : Side) {ι : Type} [Finite ι] (p q : ι → W U)
      (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i)),
      (∀ i t, γ i t ∈ X ∩ H1.band R m b) →
      (∀ i t, δ i t ∈ sideSet U s ∩ H1.band R m b) →
      (∀ i z, Δ i z ∈ H1.band R m b) →
      ∃ F : TaggedStrictFeet (B := H1.band R m b) N s p q,
        ∃ lower : ∀ i, Path (F.foot (i,false)) (F.foot (i,true)),
        ∃ ηL : ∀ i, (((F.left i).trans (γ i)).trans (F.right i)).Homotopy (lower i),
        (∀ i z, ηL i z ∈ X ∩ H1.band R m b) ∧
        ∀ i, ∃ T : PreparedTipPair R m b N s (lower i) (((F.left i).trans (δ i)).trans (F.right i)),
          IsOpen T.middle.neighborhood ∧ T.lower.toContinuousMap ∈ T.middle.neighborhood ∧
          range T.lower ∩ range T.upper = {F.foot (i,false),F.foot (i,true)} ∧
          (∀ z, ((ηL i).trans T.lowerHom) z ∈ X ∩ H1.band R m b) ∧
          (∀ z, ((((ηL i).trans T.lowerHom).symm.trans
            (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))).trans T.upperHom) z ∈
              H1.band R m b)))
    check bridge (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
      {s : Side} {p q : W U} {L A : Path p q} (T : PreparedTipPair R m b N s L A)
      (L' : Path p q),
      L'.toContinuousMap ∈ T.middle.neighborhood → EqOn L' T.lower (Icc T.a T.d)ᶜ →
      ∃ H : T.lower.Homotopy L',
        (∀ u t, t ∉ Ioo T.a T.d → H (u,t) = T.lower t) ∧
        (∀ z, H z ∈ X ∩ H1.band R m b) ∧
        (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
        (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∉
          range (bottom (U : Set P)) ∪ range (top (U : Set P))) ∧
        (∀ z, (T.lowerHom.trans H) z ∈ X ∩ H1.band R m b)))
    check ``tipGerm_depth (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p : W U} {G : Set (W U)}
      (C : NativeTipBox U s p G) {v : Euclidean4}, ‖v‖ = C.radius/2 → ∀ (first : Bool) {t : ℝ},
      |t| < 2 → sideDepth U s (tipGerm C v first t) =
        (C.depth/2)*Real.smoothTransition (tipSigned first t)))
  for (n,deps) in #[
    (terminal,#[``finite_strict_lower_middle_replacement,``prepare_original_tip_pair,``middle_class_compositions]),
    (bridge,#[``controlled_middle_track,``I3Collar.trans_mem]),
    (``prepare_original_tip_pair,#[``native_tip_box_exists,``insert_both_tips,``tipGerm_regular,``native_middle_windows]),
    (``PreparedTipPair.protected_middle_replacement,#[bridge]),
    (``inserted_tip_smooth_overlap,#[``tipGerm_smooth]),
    (``smooth_loop_read_in_middle_window,#[``open_diagonal_for_middle_window,``exists_smooth_loop_approx]),
    (``embedded_slice_read_in_middle_window,#[``open_diagonal_for_middle_window,``exists_embedded_slices]),
    (``embedded_five_dimensional_loop_read,#[``embedded_slice_read_in_middle_window,
      ``I3AuxiliaryModel.snd_not_isCriticalPointAt,``I3AuxiliaryModel.descent_immersion]),
    (``native_side_write_exists,#[``haIb_smooth,``haIt_smooth]),
    (``tipGerm_regular,#[``mfderiv_comp]),
    (``insert_initial_tip,#[``continuous_if,``tipCoord_mem,``sideDepth_physical_interior])] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    let used := v.getUsedConstants
    for d in deps do
      unless used.contains d do throwError "{n} does not use {d}"
  logInfo "H1 I3 literal tip preparation, actual supplier owners and class application PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[terminal,bridge,``PreparedTipPair.protected_middle_replacement,
    ``inserted_tip_smooth_overlap,``tipGerm_depth,``smooth_loop_read_in_middle_window,
    ``embedded_slice_read_in_middle_window,``embedded_five_dimensional_loop_read] do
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
  logInfo m!"Init-only runtime overrides outside the kernel closure: {overrides}"
  logInfo m!"H1 I3 ORIGINAL TIP FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms finite_original_common_tip_preparation
#print axioms PreparedTipPair.middle_replacement
#print axioms tipGerm_regular
#print axioms smooth_loop_read_in_middle_window
#print axioms embedded_slice_read_in_middle_window
#print axioms embedded_five_dimensional_loop_read
end Poincare4D.H1.Handle.I3SmoothMiddleAudit
