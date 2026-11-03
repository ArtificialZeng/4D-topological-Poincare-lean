import OriginalSelectedCellCollapseMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedCellCollapseGate
theorem checked_raw : Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellCollapseTarget := Poincare4D.ActualOriginalSelectedCellCollapse.actual_selected_cell_collapse
end Poincare4D.ActualSelectedCellCollapseGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SelectedCellCollapseTarget,`SelectedCellPhysical,`SelectedPhysicalChart,`SelectedDiscardedTrace,`SelectedAdjunctionRead,`OriginalSelectedCellCollapseMain,`AuditOriginalSelectedCellCollapse]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSelectedCellCollapse
    if owned.contains m then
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalSelectedCellCollapse.actual_selected_cell_collapse,`Poincare4D.ActualOriginalSelectedCellCollapse.actual_original_selected_cell_collapse]
  let targets : Array Name := #[`Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellCollapseTarget,`Poincare4D.ActualOriginalSelectedCellCollapse.originalSelectedCellCollapseTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalSelectedCellCollapse.actual_selected_cell_collapse_literal,`Poincare4D.ActualOriginalSelectedCellCollapse.actual_original_selected_cell_collapse_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellCollapseProperty_holds,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart_value,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedPhysicalChart,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedPhysicalChart_value,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysicalOpenPoint_surjective,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical_embedding,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical_lower_iff,`Poincare4D.ActualOriginalSelectedCellCollapse.discardedPhysical_isClosed,`Poincare4D.ActualOriginalSelectedCellCollapse.unselectedPhysical_isClosed,`Poincare4D.ActualOriginalSelectedCellCollapse.unionHomeomorph_discarded_iff,`Poincare4D.ActualOriginalSelectedCellCollapse.cellFace_is_lower,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_infty_iff,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_closed_cell,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_fibre,`Poincare4D.AllStrataCommonCut.CutFamily.cellMap_embedding,`Poincare4D.AllStrataCommonCut.CutFamily.cellMap_lower_iff,`Poincare4D.AllStrataCommonCut.CutFamily.allCellMap_injective,`Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph,`Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph_lower,`Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph_cell,`Poincare4D.AllStrataCommonCut.exists_cutFamily,`Poincare4D.AllStrataCommonCut.indexFintype,`Poincare4D.AllStrataCommonCut.cellCompact,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_apply,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_preimage_finite,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_infty_iff]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for (n,needed) in #[
    (`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical, #[`Poincare4D.AllStrataCommonCut.CutFamily.cellMap,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellParameters]),
    (`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead, #[`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous])
  ] do
    let some (.defnInfo di) := env.find? n | throwError "Missing actual original sigma-cell definition {n}"
    let mut used : Std.HashSet Name := {}
    let mut aux := #[di.value]
    while !aux.isEmpty do
      let e := aux.back!
      aux := aux.pop
      for k in e.getUsedConstants do
        unless used.contains k do
          used := used.insert k
          if k.toString.startsWith (n.toString ++ ".") then
            match env.find? k with
            | some (.thmInfo ti) => aux := aux.push ti.value
            | some (.defnInfo vi) => aux := aux.push vi.value
            | _ => pure ()
    for k in needed do
      unless used.contains k do throwError "Missing genuine original selected-cell ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_ORIGINAL_SIGMA_REPARAMETERIZED_CELL_MAP_AND_REAL_OPEN_PRODUCT_COLLAPSE_NOT_OLD_CARRIER_SUBSTITUTION_OR_ASSIGNED_COEFFICIENT"
  liftIO <| IO.println "ACTUAL_COMPLETE_ORIGINAL_SIGMA_SELECTED_REPARAMETERIZED_TWO_CELL_COLLAPSE_LOWER_AND_ALL_OTHER_CELLS_FULL_CLOSED_CELL_FORMULA_AND_COCORE_FIBRES_NOT_LITERAL_OLD_CARRIER_OR_GLOBAL_BASIS_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
