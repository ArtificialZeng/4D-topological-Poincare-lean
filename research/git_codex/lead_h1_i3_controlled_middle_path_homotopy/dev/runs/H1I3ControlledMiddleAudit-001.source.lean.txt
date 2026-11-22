import H1I3ControlledMiddlePaths
import Lean

open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MiddleAudit
open I3Middle I3StrictLower Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let terminal := ``finite_strict_lower_middle_replacement
  let track := ``controlled_middle_track
  for (n, m) in #[
    (terminal, `H1I3ControlledMiddlePaths), (track, `H1I3NativeMiddle),
    (``finite_strict_separated_lower_paths, `H1I3StrictLowerPaths),
    (``I3Collar.whiskerHomotopy, `H1I3CollarTraces),
    (``I3DiskSource.finite_original_side_disks_in_band, `H1I3DiskSource),
    (``CappedCylinder, `Poincare4D.Freedman.Proper.StandardCappedCylinder),
    (``DifferentialGeometry.Topology.Manifold.exists_interior_coordinates,
      `DifferentialGeometry.Topology.Manifold.InteriorCoordinates)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing import identity for {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == m do throwError "Wrong import owner for {n}: {owner} instead of {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved signature for {n}"
      let ci ← getConstInfo n
      unless ← isDefEq ci.type expected do throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem {n}"
    check track (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) (m b : ℕ)
      {X : Set (W U)} (N : NeatFrontier U X) {p q : W U} (L L' : Path p q) {a d : unitInterval},
      0 < a → a < d → d < 1 →
      (∀ t, L t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) →
      (∀ t, t ≠ 0 → t ≠ 1 → L t ∉
        range (bottom (U : Set P)) ∪ range (top (U : Set P))) →
      ∀ D : MiddleWindows L.toContinuousMap
          ((range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ ∩
            ({w | N.c < N.ρ w} ∩ H1.band R m b)) (Icc a d),
        L'.toContinuousMap ∈ D.neighborhood → EqOn L' L (Icc a d)ᶜ →
        ∃ H : L.Homotopy L',
          (∀ u t, t ∉ Ioo a d → H (u,t) = L t) ∧
          (∀ z, H z ∈ X ∩ H1.band R m b) ∧
          (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
          (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∉
            range (bottom (U : Set P)) ∪ range (top (U : Set P)))))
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
          (∀ i t, lower i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
          (∀ i t, t ≠ 0 → t ≠ 1 → lower i t ∈ interiorStratum U) ∧
          (∀ i t, (((F.left i).trans (δ i)).trans (F.right i)) t ∈
            sideSet U s ∩ H1.band R m b) ∧
          (∀ i, range (lower i) ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
            {F.foot (i,false),F.foot (i,true)}) ∧
          (∀ i z, ((ηL i).symm.trans (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z
            ∈ H1.band R m b) ∧
          (∀ i (a d : unitInterval), 0 < a → a < d → d < 1 →
            ∃ D : MiddleWindows (lower i).toContinuousMap
              (interiorStratum U ∩ ({w | N.c < N.ρ w} ∩ H1.band R m b)) (Icc a d),
              IsOpen D.neighborhood ∧ (lower i).toContinuousMap ∈ D.neighborhood ∧
              ∀ L' : Path (F.foot (i,false)) (F.foot (i,true)),
                L'.toContinuousMap ∈ D.neighborhood → EqOn L' (lower i) (Icc a d)ᶜ →
                ∃ H : (lower i).Homotopy L',
                  (∀ u t, t ∉ Ioo a d → H (u,t) = lower i t) ∧
                  (∀ z, H z ∈ X ∩ H1.band R m b) ∧
                  (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
                  (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U) ∧
                  (range L' ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
                    {F.foot (i,false),F.foot (i,true)}) ∧
                  (∀ z, ((ηL i).trans H) z ∈ X ∩ H1.band R m b) ∧
                  (∀ z, (((ηL i).trans H).symm.trans
                    (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z ∈ H1.band R m b))))
  for (n, deps) in #[
    (terminal, #[``finite_strict_separated_lower_paths, ``native_middle_windows, track,
      ``middle_class_compositions, ``separated_path_ranges]),
    (``native_middle_windows, #[``DifferentialGeometry.Topology.Manifold.exists_interior_coordinates,
      ``convex_window_from_chart, ``exists_middle_windows]),
    (``exists_middle_windows, #[``finite_timed_windows, ``finset_path_control]),
    (``stageRead_continuous, #[``ContinuousOn.if, ``windowTime_mask_zero]),
    (``stageDomain_open, #[``IsCompact.eventually_forall_of_forall_eventually]),
    (``MiddleWindows.neighborhood_open, #[``IsCompact.eventually_forall_of_forall_eventually]),
    (``MiddleWindows.relative_homotopy, #[``middle_closed_seams]),
    (``middle_class_compositions, #[``I3Collar.trans_mem, ``I3Collar.hcomp_mem])] do
    let some value := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    let used := value.getUsedConstants
    for d in deps do
      unless used.contains d do throwError "{n} does not use {d}"
  logInfo "H1 I3 controlled middle literal types, exact suppliers, proof arcs PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[track,terminal] do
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
  logInfo m!"H1 I3 CONTROLLED MIDDLE FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms controlled_middle_track
#print axioms finite_strict_lower_middle_replacement
end Poincare4D.H1.Handle.I3MiddleAudit
