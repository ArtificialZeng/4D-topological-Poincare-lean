import H1I3StrictLowerPaths
import Lean

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3StrictLowerAudit
open I3StrictLower Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example {P : Type*} [TopologicalSpace P] {U : Set P} (r : ℝ) (w : CappedCylinder U) :
    (depthSqueeze (r,w)).val.1 = w.val.1 ∧
    ((depthSqueeze (r,w)).val.2 : ℝ) =
      (1-2*min |r| (1/4))*(w.val.2 : ℝ)+min |r| (1/4) := depthSqueeze_read r w

example (a : ℝ) (u t : unitInterval) :
    pathTime a (u,t) = (u:ℝ)*a*(t:ℝ)*(1-(t:ℝ)) := rfl

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let terminal := ``finite_strict_separated_lower_paths
  let squeeze := ``finite_squeeze_strict_prepared_paths
  let owners : Array (Name × Name) := #[
    (terminal, `H1I3StrictLowerPaths), (squeeze, `H1I3SqueezedFamily),
    (``depthSqueeze, `H1I3DepthSqueeze),
    (``CappedCylinder, `Poincare4D.Freedman.Proper.StandardCappedCylinder),
    (``ha_levelFieldTarget_holds, `HLFMain),
    (``ha_flowRegularityTarget_holds, `HTPFlow),
    (``ha_flow_affine, `HA3Flow),
    (``H1I2.infinite_strict_side_feet, `H1I2Nov18FreshFeet),
    (``H1I2.injective_choice_of_infinite, `H1I2Nov18FreshFeet),
    (``I3DiskSource.finite_original_side_disks_in_band, `H1I3DiskSource),
    (``I3Collar.whiskerHomotopy, `H1I3CollarTraces),
    (``I3Collar.original_path_relativePi1_clause_of_collaredDisk, `H1I3CollarRelative)]
  for (n,m) in owners do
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
    check squeeze (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
      (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
      {ι : Type} [Finite ι] (p q : ι → W U) (κ : ∀ i, Path (p i) (q i)),
      (∀ i t, κ i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) →
      ∃ ε > 0,
        (∀ i z, squeezeHomotopy (κ i) (ε/2) z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
        (∀ i t, squeezedPath (κ i) (ε/2) t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
        (∀ i t, t ≠ 0 → t ≠ 1 → squeezedPath (κ i) (ε/2) t ∉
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
          (∀ i t, t ≠ 0 → t ≠ 1 → lower i t ∉
            range (bottom (U : Set P)) ∪ range (top (U : Set P))) ∧
          (∀ i t, (((F.left i).trans (δ i)).trans (F.right i)) t ∈
            sideSet U s ∩ H1.band R m b) ∧
          (∀ i, range (lower i) ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
            {F.foot (i,false),F.foot (i,true)}) ∧
          (∀ i z, ((ηL i).symm.trans
            (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z ∈ H1.band R m b)))
  for (n,deps) in #[
    (terminal, #[``finite_tagged_strict_feet, ``strict_lower_representatives_interior,
      ``separated_path_ranges, ``I3Collar.hcomp_mem]),
    (``finite_tagged_strict_feet, #[``H1I2.injective_choice_of_infinite, ``JoinedIn.somePath]),
    (``infinite_actual_strict_feet, #[``H1I2.infinite_strict_side_feet, ``infinite_joined_in_side_chart]),
    (``strict_lower_representatives_interior, #[squeeze, ``strictify_original_lower_family]),
    (``finite_squeeze_in_open, #[``IsCompact.eventually_forall_of_forall_eventually]),
    (``actual_normalized_flow_push, #[``ha_levelFieldTarget_holds, ``ha_flowRegularityTarget_holds,
      ``uniform_nonstrict_candidate_localization, ``ha_flow_affine])] do
    let some value := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    let used := value.getUsedConstants
    for d in deps do
      unless used.contains d do throwError "{n} does not use {d}"
  logInfo "H1 I3 strict lower exact terminal types, supplier owners and proof arcs PASS"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[squeeze,terminal] do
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
  logInfo m!"H1 I3 STRICT LOWER FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms finite_squeeze_strict_prepared_paths
#print axioms finite_strict_separated_lower_paths
end Poincare4D.H1.Handle.I3StrictLowerAudit
