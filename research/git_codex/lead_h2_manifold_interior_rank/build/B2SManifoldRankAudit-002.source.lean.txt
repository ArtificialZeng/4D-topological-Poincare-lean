import B2SManifoldRankConsumer
import Lean

set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
open Poincare4D.B2S

section
variable {L : Type} [TopologicalSpace L] [T2Space L] [ChartedSpace E4 L]
  [IsManifold 𝓘(ℝ,E4) ∞ L]
variable (D : DiskInput L) (F : ℂ → L)
variable (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
variable (hb : ∀ z : Poincare4D.B2S.Circle, F z.val = D.F z.val)
variable (hi : F '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A)
variable (N : Set ℂ) (hN : IsOpen N) (hSN : sphere (0 : ℂ) 1 ⊆ N)
variable (hRank : ∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z))

#check (exists_manifold_rank_disk_with_protected_annulus D F hF hb hi N hN hSN hRank :
  ∃ (g : ℂ → L) (C W : Set ℂ) (s r : ℝ),
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
    g '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) ∧
    0 < s ∧ s < 1 ∧
    IsCompact C ∧ C ⊆ ball 0 s ∧
    (∀ z ∉ C, g =ᶠ[𝓝 z] F) ∧
    IsOpen W ∧ sphere (0 : ℂ) 1 ⊆ W ∧
    (∀ z ∈ W, g =ᶠ[𝓝 z] F) ∧ InjOn g W ∧
    (∀ z : Poincare4D.B2S.Circle, g z.val = D.F z.val) ∧
    0 < r ∧ r < 1 ∧
    IsCompact (closedBall (0 : ℂ) 1 \ ball 0 r) ∧
    closedBall (0 : ℂ) 1 \ ball 0 r ⊆ W ∧
    InjOn g (closedBall (0 : ℂ) 1 \ ball 0 r) ∧
    ∃ H : ContinuousMap (unitInterval × ℂ) L,
      (∀ z, H (0, z) = F z ∧ H (1, z) = g z) ∧
      (∀ t z, z ∉ ball 0 s → H (t, z) = F z) ∧
      ∀ t z, z ∈ closedBall (0 : ℂ) 1 → H (t, z) ∈ D.V \ D.A)

#check (radial_disk_of_manifold_rank_repair D F hF hb hi N hN hSN hRank :
  Nonempty (RadialDisk D))

end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SManifoldRankTarget, `B2SManifoldCircleTube, `B2SManifoldRank,
      `B2SManifoldRankConsumer] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let producer := ns ++ `exists_manifold_rank_disk_with_protected_annulus
  let consumer := ns ++ `radial_disk_of_manifold_rank_repair
  let shell := mkPrivateNameCore `B2SInteriorRank (ns ++ `exists_closed_annulus_subset)
  let solver := `Poincare4D.ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopy_raw
  let radial := ns ++ `radial_disk_of_protected_annulus
  let atlas := ns ++ `AtlasBridge.atlasIdentity
  let interior := ns ++ `AtlasBridge.halfSpaceInterior
  let circle := ns ++ `exists_open_injOn_of_manifold_circle
  let pinned := #[
    (ns ++ `DiskInput, `B2SLocalStatements), (ns ++ `RadialDisk, `B2SLocalStatements),
    (atlas, `B2SAtlasBridge), (interior, `B2SAtlasBridge),
    (shell, `B2SInteriorRank), (solver, `OpenHomotopyMain),
    (radial, `B2SGeneralRadialBridge), (circle, `B2SManifoldCircleTube),
    (producer, `B2SManifoldRank), (consumer, `B2SManifoldRankConsumer)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  for (n, needed) in #[(producer, #[atlas, interior, shell, solver, circle]),
      (consumer, #[producer, radial])] do
    let some (.thmInfo ci) := env.find? n | throwError "Missing exact theorem {n}"
    let direct := ci.value.getUsedConstants
    for dep in needed do
      unless direct.contains dep do throwError "{n} does not directly use {dep}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_MANIFOLD_RANK_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
