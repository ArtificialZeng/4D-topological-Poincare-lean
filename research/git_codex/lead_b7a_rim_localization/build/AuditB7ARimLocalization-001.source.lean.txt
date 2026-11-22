import B7ARimLocalization
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open Poincare4D Poincare4D.FiniteBranchingPlumbingTower
open Poincare4D.SmoothStageLead Poincare4D.SSRimCharts
open Poincare4D.GlobalSelfPlumbing (Ambient)

#check (B7A.seamRootPort :
  ∀ {T : LevelTree}, SeamIndex T 1 → PortIndex T 0)
#check (B7A.rim_mem_branchSet_iff :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (q : Ambient), q ∈ seamModel s.delta C.ε →
    (C.Γ q ∈ Row4Design.branchSet T 0 (Row4Design.rootPortOf T s.d s.w) ↔
      0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta))
#check (B7A.rim_mem_into_range_iff :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (q : Ambient), q ∈ seamModel s.delta C.ε →
    (C.Γ q ∈ range (B7A.into T (Row4Design.rootPortOf T s.d s.w) 0) ↔
      0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta))
#check (B7A.rimChart_branch_bounds :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (τ θ : ℝ) (q : Ambient), q ∈ rimSrc C τ θ →
    C.Γ q ∈ Row4Design.branchSet T 0 (Row4Design.rootPortOf T s.d s.w) →
    0 ≤ (rimChart C τ θ (C.Γ q)).val 0 ∧ (rimChart C τ θ (C.Γ q)).val 2 ≤ 0)
#check (B7A.rimChart_real_rim :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s),
    let q₀ : Ambient := (0, (s.delta : ℂ))
    q₀ ∈ rimSrc C 0 0 ∧
      C.Γ q₀ ∈ Row4Design.branchSet T 0 (Row4Design.rootPortOf T s.d s.w) ∧
      (rimChart C 0 0 (C.Γ q₀)).val 0 = 0 ∧ (rimChart C 0 0 (C.Γ q₀)).val 2 = 0)
#check @B7A.SubTowerSmoothInput.smooth

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mod := `B7ARimLocalization
  let some idx := env.header.moduleNames.idxOf? mod
    | throwError "Missing proof module {mod}"
  let owned := env.header.moduleData[idx]!.constNames
  let targets := #[`Poincare4D.B7A.rim_mem_branchSet_iff, `Poincare4D.B7A.rim_mem_into_range_iff,
    `Poincare4D.B7A.rimChart_branch_bounds, `Poincare4D.B7A.rimChart_real_rim]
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
    unless axioms.all allowed.contains do
      throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  logInfo m!"B7A_RIM_LOCALIZATION_AUDIT_PASS owned={owned.size} targets={targets.size}"
