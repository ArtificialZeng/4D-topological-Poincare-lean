import B7ProtectedSpines
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open Poincare4D
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.PlacementContractR3 (Stage GeometricTower lowerSpine)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SmoothStageLead Poincare4D.SmoothStageLead.SeamCompression

#check (B7A.strip_child_core_normal_zero :
  ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h : ℝ}
    (C : SeamCollar B s), h < C.ε →
    ∀ {q : ℂ × ℂ}, q ∈ strip s.delta h →
    C.Γ q ∈ B7A.coreRange T m (s.d + 1) s.hd s.w → q.2 = 0)

#check (B7A.exists_strip_disjoint_seamChildCylinders :
  ∀ {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} (C : SeamCollar B s),
    ∃ h : ℝ, 0 < h ∧ h < C.ε ∧ Disjoint (C.Γ '' strip s.delta h) (B7A.seamChildCylinders s))

#check (B7A.exists_strip_protects_branch_spines :
  ∀ {T : LevelTree} {m : ℕ} {B : StageBase T (m + 1)} {s : SeamIndex T (m + 1)}
    (G : GeometricTower T (m + 1)), BlockPin G → ∀ C : SeamCollar B s, s.d = 0 →
    let a := Row4Design.rootPortOf T s.d s.w
    ∃ (h : ℝ) (hh : 0 < h) (hhε : h < C.ε),
      ∀ (j : Fin (m + 1)) (q : ℂ × ℂ) (hq : q ∈ strip s.delta h),
      C.Γ q ∈ range (B7A.into T a m) ∩ lowerSpine G.spines ⟨j.val + 1, by omega⟩ →
        q.2 = 0 ∧ ∀ (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
          compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q)

#check (B7A.exists_strip_protects_canonical_branch_images :
  ∀ {T : LevelTree} {m : ℕ} {B : StageBase T (m + 1)} {s : SeamIndex T (m + 1)}
    (G : GeometricTower T (m + 1)), BlockPin G → ∀ C : SeamCollar B s, s.d = 0 →
    let a := Row4Design.rootPortOf T s.d s.w
    ∃ (h : ℝ) (hh : 0 < h) (hhε : h < C.ε),
      ∀ (j : Fin (m + 1)) (q : ℂ × ℂ) (hq : q ∈ strip s.delta h),
      C.Γ q ∈ B7A.into T a m '' lowerSpine (SpinesR3Assembly.finiteSpines (B7A.tree T a) m) j →
        q.2 = 0 ∧ ∀ (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
          compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q)

#check @B7A.upper_block_eq_child_of_mem_strip
#check @B7A.exists_strip_disjoint_of_disjoint_closedSeam
#check @depthZero_read
#check @compressionMap_childMark

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7ProtectedCore, `B7StripAvoidance, `B7ProtectedSpines] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7A
  let targets := #[`strip_child_core_normal_zero, `exists_strip_disjoint_seamChildCylinders,
    `exists_strip_protects_branch_spines, `exists_strip_protects_canonical_branch_images].map (ns ++ ·)
  for n in targets do
    unless owned.contains n do throwError "Missing owned theorem {n}"
    let some (.thmInfo _) := env.find? n | throwError "Expected a theorem at {n}"
    pure ()
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  let provenance := #[
    (`Poincare4D.B7A.spine_eq, `B7ASpines),
    (`Poincare4D.B7A.image_coreRange, `B7ASpines),
    (`Poincare4D.B7A.image_cylinderRange, `B7ASpines),
    (`Poincare4D.B7A.modelSpine, `B7ASpines),
    (`Poincare4D.BlockSpineConstruction.outside_core_iff, `ActualCoreMembership),
    (`Poincare4D.BlockSpineConstruction.core_edge, `SpineRelative),
    (`Poincare4D.BlockSpineConstruction.candidate_product_negative_iff, `SpineRelative),
    (`Poincare4D.FiniteSpinesAssembly.actualMap_not_negative, `GeneratorPositive),
    (`Poincare4D.SSLeafCarrier.block_meet_seam, `SSLeafCarrier),
    (`Poincare4D.Thm51Rows34.lowerSpine_mono, `R34Carrier),
    (`Poincare4D.SmoothStageLead.SeamCompression.compressionMap_normal_zero, `B7BSeamCollarCompression)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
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
  for n in provenance.map Prod.fst |>.push `generalized_tube_lemma do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toArray}"
  logInfo m!"B7_PROTECTED_SPINES_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.size}"
