import OriginalGroupLabelMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualGroupLabels

theorem checked_original_group_label_raw : originalGroupLabelPairTarget :=
  actual_original_group_label_ledger

end Poincare4D.ActualOriginalResidualGroupLabels

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[
    `GroupLabelAnchor,
    `NullMeridianLabelTarget,`NullMeridianLabelLiteral,`NullMeridianLabel,
    `TrackedWhiskerTarget,`TrackedWhiskerLiteral,`TrackedWhisker,
    `ResidualGroupClauseTarget,`ResidualGroupClauseLiteral,`ResidualGroupClause,
    `OriginalZeroWhiskerTarget,`OriginalZeroWhiskerLiteral,
    `OriginalZeroWhiskerCore,`OriginalZeroWhiskerMain,
    `OriginalGroupLabelFamilyTarget,`OriginalGroupLabelFamilyAdapterTarget,
    `OriginalGroupLabelFamilyAdapterLiteral,`OriginalGroupLabelFamilyAdapter,
    `OriginalGroupLabelTarget,`OriginalGroupLabelLiteral,`OriginalGroupLabelNormalization,
    `OriginalGroupLabelCore,`OriginalGroupLabelMain,`AuditOriginalGroupLabels]
  if env.header.moduleNames.contains `OriginalGroupLabelDiagnostic then
    throwError "Compiler diagnosis was imported into the mathematical environment"
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalGroupLabels
    if ownedSet.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let original : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_from_witness,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelFromWitnessTarget),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairTarget),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_forget,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelForgetTarget),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_pair_forget,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairForgetTarget)]
  let helpers : Array (Name × Name × Name) := #[
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_null_meridian_label,
      `Poincare4D.ActualOriginalResidualGroupLabels.nullMeridianLabelTarget,
      `Poincare4D.ActualOriginalResidualGroupLabels.actual_null_meridian_label_literal),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_tracked_whisker,
      `Poincare4D.ActualOriginalResidualGroupLabels.trackedWhiskerTarget,
      `Poincare4D.ActualOriginalResidualGroupLabels.actual_tracked_whisker_literal),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_residual_group_clause,
      `Poincare4D.ActualOriginalResidualGroupLabels.residualGroupClauseTarget,
      `Poincare4D.ActualOriginalResidualGroupLabels.actual_residual_group_clause_literal),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_central_residual_whisker_equality,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalCentralResidualWhiskerEqualityTarget,
      `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_central_residual_whisker_equality_literal),
    (`Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_family_adapter,
      `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelFamilyAdapterTarget,
      `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_family_adapter_literal)]
  for (producer,target) in original ++ helpers.map (fun (p,t,_) => (p,t)) do
    let some ci := env.find? producer | throwError "Missing actual producer {producer}"
    let some (.defnInfo ti) := env.find? target | throwError "Missing frozen raw {target}"
    let levels := ci.levelParams.map Level.param
    unless ci.levelParams.length == ti.levelParams.length && ci.type == mkConst target levels do
      throwError "Changed exact raw type {producer} {target}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  for (_,target,literal) in helpers do
    let some (.defnInfo ti) := env.find? target | throwError "Missing frozen helper raw {target}"
    let some li := env.find? literal | throwError "Missing complete helper literal {literal}"
    let expected := ti.value.instantiateLevelParams ti.levelParams (li.levelParams.map Level.param)
    unless li.levelParams.length == ti.levelParams.length && li.type.isForall do
      throwError "Expected complete inline helper literal {literal}"
    unless (← liftTermElabM <| Meta.isDefEq li.type expected) do
      throwError "Changed complete helper literal {literal}"
    liftIO <| IO.println s!"LITERAL {literal} {target}"

  let originalRaw := original[1]!.2
  let literalTarget := `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairLiteralTarget
  let contract := `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPair_contract_iff
  let originalLiteral := `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_literal
  let asLiteral := `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_as_literal
  let some (.defnInfo lt) := env.find? literalTarget | throwError "Missing full original literal target"
  let some (.thmInfo ct) := env.find? contract | throwError "Missing compiled original raw/literal iff"
  unless ct.type == mkApp2 (mkConst `Iff) (mkConst originalRaw) (mkConst literalTarget) do
    throwError "Changed compiled original raw/literal iff"
  let some (.thmInfo alt) := env.find? asLiteral | throwError "Missing supplied original literal target"
  unless alt.type == mkConst literalTarget do throwError "Changed supplied original literal target"
  let some (.thmInfo li) := env.find? originalLiteral | throwError "Missing complete original literal"
  unless li.type.isForall do throwError "Expected complete inline original literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type lt.value) do
    throwError "Changed complete original literal"
  liftIO <| IO.println s!"LITERAL {originalLiteral} {originalRaw}"
  liftIO <| IO.println s!"CONTRACT {contract} {originalRaw} {literalTarget}"

  let required : Array Name := #[
    `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairTarget_holds,
    `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelForgetTarget_holds,
    `Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairForgetTarget_holds,
    `Poincare4D.ActualOriginalResidualGroupLabels.normalizedRealizedWithGroupLabelLedger_of_common,
    `Poincare4D.ActualOriginalResidualGroupLabels.normalizedRealizedWithGroupLabelLedger_forget,
    `Poincare4D.ActualOriginalResidualGroupLabels.protectedGroupLabelSphereFamily_of_common,
    `Poincare4D.ActualOriginalResidualGroupLabels.protectedGroupLabelSphereFamily_forget,
    `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_central_residual_whisker_equality,
    `Poincare4D.ActualOriginalResidualGroupLabels.originalCentralResidualWhiskerEqualityTarget_holds,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_original_central_residual_phase_nullity,
    `Poincare4D.ActualOriginalResidualGroupLabels.actual_null_meridian_label,
    `Poincare4D.ActualOriginalResidualGroupLabels.actual_tracked_whisker,
    `Poincare4D.ActualOriginalResidualGroupLabels.actual_residual_group_clause,
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger,
    `DifferentialGeometry.Topology.square_boundary_homotopic,
    contract]
  let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,
    `List.attachWith,`Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    -- The first pass starts at the original consumers only, so required suppliers
    -- must be reached through real dependencies rather than included as extra roots.
    let mut stack := if phase == 0 then
      original.map Prod.fst |>.push originalLiteral |>.push
        `Poincare4D.ActualOriginalResidualGroupLabels.actual_original_group_label_ledger_old_pair
    else helpers.flatMap (fun (p,_,l) => #[p,l])
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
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
    if phase == 0 then
      for n in required do
        unless seen.contains n do throwError "Missing actual original group-label dependency {n}"
        liftIO <| IO.println s!"USES {n}"
        if let some i := env.getModuleIdxFor? n then
          liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      liftIO <| IO.println s!"ORIGINAL_CLOSURE {seen.size}"
  liftIO <| IO.println "SAME_ORIGINAL_WITNESSES_COMMON_UNIT_ANCHOR_AND_ALL_RESIDUAL_GROUP_LABELS"
  liftIO <| IO.println "ORIGINAL_GROUP_LABEL_LEDGER_ONLY_CLEAN_ARCS_WHITNEY_DISKS_FRAMING_DET_AND_FULL_THEOREM_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {original.size + helpers.size} LITERALS {helpers.size + 1} STD3 {allowed}"
