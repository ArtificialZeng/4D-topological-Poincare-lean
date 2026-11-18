import B7ARimRank
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology Manifold ContDiff
open Poincare4D
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.SmoothStageLead Poincare4D.SSRimCharts
open Poincare4D.PlacementContractR3 (Stage SmoothStage)

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

#check (B7A.not_injective_of_halfSpace_bounds :
  ∀ {x : E}, x ∈ H → ∀ {f : E → E} {D : E →L[ℝ] E},
    HasFDerivWithinAt f D H x →
    f x 0 = 0 → f x 2 = 0 →
    (∀ᶠ y in 𝓝[H] x, 0 ≤ f y 0 ∧ f y 2 ≤ 0) →
    ¬ Function.Injective D)

#check (B7A.eventually_rimChart_into_bounds :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (x : Stage (B7A.tree T (B7A.seamRootPort s)) 0),
    B7A.into T (B7A.seamRootPort s) 0 x = C.Γ (0, (s.delta : ℂ)) →
    ∀ᶠ y in 𝓝 x,
      B7A.into T (B7A.seamRootPort s) 0 y ∈ (rimChart C 0 0).source ∧
        0 ≤ (rimChart C 0 0 (B7A.into T (B7A.seamRootPort s) 0 y)).val 0 ∧
        (rimChart C 0 0 (B7A.into T (B7A.seamRootPort s) 0 y)).val 2 ≤ 0)

#check (B7A.into_not_injective_mfderiv_at_real_rim :
  ∀ {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1} (C : SeamCollar B s)
    (S : SmoothStage (B7A.tree T (B7A.seamRootPort s)) 0) (P : SmoothStage T 1),
    rimChart C 0 0 ∈ P.charts.atlas →
    ∀ (x : Stage (B7A.tree T (B7A.seamRootPort s)) 0),
    B7A.into T (B7A.seamRootPort s) 0 x = C.Γ (0, (s.delta : ℂ)) →
    letI := S.charts
    letI := P.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (B7A.into T (B7A.seamRootPort s) 0) x →
      ¬ Function.Injective
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (B7A.into T (B7A.seamRootPort s) 0) x))

#check @B7A.SubTowerSmoothInput.smooth

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7ARimRankAnalytic, `B7ARimRank] do
    let some idx := env.header.moduleNames.idxOf? mod
      | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let targets := #[`Poincare4D.B7A.not_injective_of_halfSpace_bounds,
    `Poincare4D.B7A.eventually_rimChart_into_bounds,
    `Poincare4D.B7A.into_not_injective_mfderiv_at_real_rim]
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
  logInfo m!"B7A_RIM_RANK_AUDIT_PASS owned={owned.size} targets={targets.size}"
