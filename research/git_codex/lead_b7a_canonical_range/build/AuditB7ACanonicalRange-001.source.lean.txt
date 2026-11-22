import B7ACanonicalUnary
import R4DAssembly
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology Manifold ContDiff ContinuousMap
open Poincare4D
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.SmoothStageLead Poincare4D.SSRimCharts
open Poincare4D.PlacementContractR3 (Stage SmoothStage SmoothEmbedding4 GeometricTower)

#check (B7A.eventually_rimChart_branch_bounds_of_range_subset :
  ∀ {T U : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (f : C(Stage U 0, Stage T 1)),
    range f ⊆ Row4Design.branchSet T 0 (B7A.seamRootPort s) →
    ∀ x : Stage U 0, f x = C.Γ (0, (s.delta : ℂ)) →
      ∀ᶠ y in 𝓝 x, f y ∈ (rimChart C 0 0).source ∧
        0 ≤ (rimChart C 0 0 (f y)).val 0 ∧ (rimChart C 0 0 (f y)).val 2 ≤ 0)

#check (B7A.not_injective_mfderiv_at_real_rim_of_range_subset :
  ∀ {T U : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (S : SmoothStage U 0) (P : SmoothStage T 1),
    rimChart C 0 0 ∈ P.charts.atlas →
    ∀ f : C(Stage U 0, Stage T 1), range f ⊆ Row4Design.branchSet T 0 (B7A.seamRootPort s) →
    ∀ x : Stage U 0, f x = C.Γ (0, (s.delta : ℂ)) →
    letI := S.charts
    letI := P.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x →
      ¬ Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x))

#check (B7A.not_smoothEmbedding4_of_exact_branch_range :
  ∀ {T U : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}
    (C : SeamCollar B s) (S : SmoothStage U 0) (P : SmoothStage T 1),
    rimChart C 0 0 ∈ P.charts.atlas →
    ∀ f : C(Stage U 0, Stage T 1), range f = Row4Design.branchSet T 0 (B7A.seamRootPort s) →
    letI := S.charts
    letI := P.charts
    ¬ SmoothEmbedding4 f)

#check (B7A.rimChart_mem_canonical_stage_atlas :
  ∀ {T : LevelTree} {B : StageBase T 1}
    (C : ∀ t : SeamIndex T 1, SeamCollar B t) (s : SeamIndex T 1),
    rimChart (C s) 0 0 ∈
      (smoothStageOf B (fun t => SSRimRounding.roundedSeam (C t))).charts.atlas)

#check (B7A.not_nonempty_subTower_of_canonical_stage :
  ∀ {T : LevelTree} {B : StageBase T 1}
    (C : ∀ t : SeamIndex T 1, SeamCollar B t) (s : SeamIndex T 1) (G : GeometricTower T 1),
    G.smoothStage = smoothStageOf B (fun t => SSRimRounding.roundedSeam (C t)) →
    ¬ Nonempty (Row4Design.SubTower (m := 0) G (B7A.seamRootPort s)))

#check (B7A.unaryCanonicalStage : SmoothStage unaryTree 1)

#check (B7A.unary_not_smoothEmbedding4_of_exact_branch_range :
  ∀ {U : LevelTree} (S : SmoothStage U 0) (f : C(Stage U 0, Stage unaryTree 1)),
    range f = Row4Design.branchSet unaryTree 0 (B7A.seamRootPort unarySeam) →
    letI := S.charts
    letI := B7A.unaryCanonicalStage.charts
    ¬ SmoothEmbedding4 f)

#check (B7A.unary_into_not_smoothEmbedding4 :
  let S := (ParentCollarLead.smoothStageTarget_holds_nov18
    (B7A.tree unaryTree (B7A.seamRootPort unarySeam)) 0).some
  letI := S.charts
  letI := B7A.unaryCanonicalStage.charts
  ¬ SmoothEmbedding4 (B7A.into unaryTree (B7A.seamRootPort unarySeam) 0))

#check @Row4Design.SubTower.range_eq
#check @Row4Design.SubTower.smooth
#check @Row4Design.theorem42Strong_of
#check @Row4Design.theorem44Strong_of

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7ACanonicalRange, `B7ACanonicalUnary] do
    let some idx := env.header.moduleNames.idxOf? mod
      | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7A
  let targets := #[`eventually_rimChart_branch_bounds_of_range_subset,
    `not_injective_mfderiv_at_real_rim_of_range_subset,
    `not_smoothEmbedding4_of_exact_branch_range, `rimChart_mem_canonical_stage_atlas,
    `not_nonempty_subTower_of_canonical_stage, `unary_not_smoothEmbedding4_of_exact_branch_range,
    `unary_into_not_smoothEmbedding4].map (ns ++ ·)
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
  for n in #[`Poincare4D.Row4Design.theorem42Strong_of, `Poincare4D.Row4Design.theorem44Strong_of] do
    let some (.thmInfo v) := env.find? n | throwError "Missing downstream consumer {n}"
    let uses := v.value.getUsedConstants
    unless uses.contains `Poincare4D.Row4Design.SubTower.tower &&
        uses.contains `Poincare4D.Row4Design.SubTower.pin do
      throwError "Missing direct tower or pin projection in {n}"
    if uses.contains `Poincare4D.Row4Design.SubTower.smooth then
      throwError "Unexpected direct smooth-field projection in {n}"
    logInfo m!"{n}: direct tower and pin projections, no direct SubTower.smooth projection"
  logInfo m!"B7A_CANONICAL_RANGE_AUDIT_PASS owned={owned.size} targets={targets.size}"
