import CleanPhysicalArcsCore
import OriginalArcInputsCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Metric Function
open scoped ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly ActualOriginalUnitPlaneNative
open ActualOriginalImmersionCapPair ActualImmersionSelfPairs
open ActualTruncatedThirdCoreIncidence (t₁)

theorem checked_bounded_planar_arc_literal :
    (∀ (R : ℝ), 0 < R → ∀ (p q : ℂ),
      p ∈ ball (0:ℂ) R → q ∈ ball (0:ℂ) R → p ≠ q →
      ∀ (B : Set ℂ), B.Finite → p ∉ B → q ∉ B →
      ∃ γ : ℝ → ℂ, γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧
        ContDiff ℝ ∞ γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
        ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball (0:ℂ) R ∧ γ t ∉ B) :=
  boundedPlanarArc_exact.mp boundedPlanarArcTarget_holds

set_option synthInstance.maxSize 4096 in
theorem checked_original_unit_foot_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      OriginalUnitPlaneData T hT w g →
      (originalDiskGluing T w (originalHit T w) : ℂ) ∈
        ball (0 : ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) :=
  originalUnitFootInterior_exact.mp originalUnitFootInteriorTarget_holds

theorem checked_disk_self_pairs_literal :
  ∀ (X : Type) (g : ℂ → X) (R : ℝ),
    {p : ℂ × ℂ | p.1 ∈ closedBall (0 : ℂ) R ∧
      p.2 ∈ closedBall (0 : ℂ) R ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite →
    {p : closedBall (0 : ℂ) R × closedBall (0 : ℂ) R |
      p.1 ≠ p.2 ∧ g p.1.val = g p.2.val}.Finite :=
  diskSelfPairsSubtype_exact.mp diskSelfPairsSubtypeTarget_holds

theorem checked_finite_sheet_foot_literal : finiteSheetFootLiteralTarget :=
  actual_finite_sheet_foot_literal

end Poincare4D.ActualRepairedSphereCleanArcs

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`BoundedPlanarArcTarget, `BoundedPlanarArcLiteral, `BoundedPlanarArcCore,
    `FiniteSheetFootTarget, `FiniteSheetFootLiteral, `FiniteSheetFootCore,
    `CleanPhysicalArcsTarget, `CleanPhysicalArcsLiteral, `CleanPhysicalArcsCore,
    `OriginalArcInputsTarget, `OriginalArcInputsLiteral, `OriginalArcInputsCore, `AuditCleanPhysicalArcs]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCleanPhysicalArcs
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      modules := modules.insert m (modules.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let contracts : Array (Name × Name × Name × Name × Option Name) := #[
    (`Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget_holds,
      `Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget,
      `Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArc_exact,
      `Poincare4D.ActualRepairedSphereCleanArcs.checked_bounded_planar_arc_literal, none),
    (`Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot,
      `Poincare4D.ActualRepairedSphereCleanArcs.finiteSheetFootTarget,
      `Poincare4D.ActualRepairedSphereCleanArcs.finiteSheetFoot_exact,
      `Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot_literal,
      some `Poincare4D.ActualRepairedSphereCleanArcs.finiteSheetFootLiteralTarget),
    (`Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs,
      `Poincare4D.ActualRepairedSphereCleanArcs.cleanPhysicalArcsTarget,
      `Poincare4D.ActualRepairedSphereCleanArcs.cleanPhysicalArcs_exact,
      `Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs_literal,
      some `Poincare4D.ActualRepairedSphereCleanArcs.cleanPhysicalArcsLiteralTarget),
    (`Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget_holds,
      `Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget,
      `Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInterior_exact,
      `Poincare4D.ActualRepairedSphereCleanArcs.checked_original_unit_foot_literal, none),
    (`Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget_holds,
      `Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget,
      `Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtype_exact,
      `Poincare4D.ActualRepairedSphereCleanArcs.checked_disk_self_pairs_literal, none)]
  for (producer, raw, contract, literalProducer, literal) in contracts do
    let some (.thmInfo pi) := env.find? producer | throwError "Missing actual producer {producer}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
    let some (.thmInfo bi) := env.find? contract | throwError "Missing compiled contract {contract}"
    let some (.thmInfo li) := env.find? literalProducer | throwError "Missing complete literal {literalProducer}"
    unless pi.type == mkConst raw do throwError "Changed exact raw type {producer}"
    let args := bi.type.getAppArgs
    unless bi.type.getAppFn == mkConst `Iff && args.size == 2 && args[0]! == mkConst raw do
      throwError "Changed compiled raw/literal contract {contract}"
    let rhs := args[1]!
    let body ← match literal with
      | some name => do
        unless rhs == mkConst name do throwError "Changed named literal {name}"
        let some (.defnInfo literalInfo) := env.find? name | throwError "Missing named literal {name}"
        pure literalInfo.value
      | none => pure rhs
    unless body.isForall && (← liftTermElabM <| Meta.isDefEq ri.value body) do
      throwError "Changed complete raw literal body {contract}"
    unless li.type == rhs || (← liftTermElabM <| Meta.isDefEq li.type rhs) do
      throwError "Changed actual literal supplier type {literalProducer}"
    let marker := literal.map toString |>.getD "INLINE"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
    liftIO <| IO.println s!"LITERAL {literalProducer} {raw}"
    liftIO <| IO.println s!"CONTRACT {contract} {raw} {marker}"

  let cleanRoot := `Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs_literal
  let inputRoots : Array Name := #[
    `Poincare4D.ActualRepairedSphereCleanArcs.checked_original_unit_foot_literal,
    `Poincare4D.ActualRepairedSphereCleanArcs.checked_disk_self_pairs_literal]
  let footRoot := `Poincare4D.ActualRepairedSphereCleanArcs.checked_finite_sheet_foot_literal
  let cleanRequired : Array Name := #[
    `Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs,
    `Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget_holds,
    `Poincare4D.ActualRepairedSphereCleanArcs.original_ball_bending_window,
    `Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot,
    `Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset,
    `Poincare4D.RegularSphereArcsTakeover.contDiff_arc,
    `Poincare4D.RegularSphereArcsTakeover.deriv_arc_ne_zero,
    `WhitneyArcHints.arc,
    `WhitneyArcHints.badParameter,
    `WhitneyArcHints.bend_eq_bad_of_hit,
    `generalized_tube_lemma]
  let inputRequired : Array Name := #[
    `Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget_holds,
    `Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_norm,
    `Poincare4D.ActualImmersionSelfPairs.selfPairs]
  let inheritedCoreRuntime : Array Name := #[`Lean.Name.anonymous, `Lean.Name.str, `Nat.repr,
    `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:3] do
    -- The selected-sheet and original-input consumers are separate proof roots.
    let mut stack := if phase == 0 then #[cleanRoot]
      else if phase == 1 then inputRoots
      else (contracts.flatMap fun (p, r, b, lp, _) => #[p, r, b, lp]).push footRoot
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless inheritedCoreRuntime.contains n do
            throwError "Replaced mathematical closure {n} {imp}"
          liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
        if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for k in e.getUsedConstants do
            unless seen.contains k do stack := stack.push k
    let required := if phase == 0 then cleanRequired else if phase == 1 then inputRequired
      else #[`Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot_literal]
    for n in required do
      unless seen.contains n do throwError "Missing actual clean arc dependency {n}"
      let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
      liftIO <| IO.println s!"USES {n}"
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
    if phase == 0 then
      liftIO <| IO.println s!"SELECTED_CLOSURE {seen.size}"
    if phase == 1 then
      liftIO <| IO.println s!"WITH_ORIGINAL_INPUTS_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_SELECTED_SHEET_CLEAN_ARCS_AND_TWO_ORIGINAL_INPUT_LEAVES"
  liftIO <| IO.println "FULL_ORIGINAL_ARC_FAMILY_WHITNEY_DISKS_FRAMING_DET_AND_FULL_THEOREM_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {cleanRequired.size + inputRequired.size + 1} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
