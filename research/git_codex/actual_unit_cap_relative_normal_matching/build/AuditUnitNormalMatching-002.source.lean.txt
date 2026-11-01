import UnitNormalMatchingConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRelativeNormalMatchingGate
theorem actual_same_L_sigma : ActualUnitCapRelativeNormalMatching.unitCapRelativeNormalMatchingTarget :=
  ActualUnitCapRelativeNormalMatching.actual_unit_cap_relative_normal_matching
end Poincare4D.ActualUnitCapRelativeNormalMatchingGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitNormalMatchingTarget,`UnitNormalMatchingGeometry,
    `UnitNormalMatchingCore,`UnitNormalMatchingMain,`UnitNormalMatchingConsumer,`AuditUnitNormalMatching]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitNormalMatching
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0==0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualUnitCapRelativeNormalMatching.actual_unit_cap_relative_normal_matching
  let target := `Poincare4D.ActualUnitCapRelativeNormalMatching.unitCapRelativeNormalMatchingTarget
  let some ci := env.find? producer | throwError "Missing actual producer"
  unless ci.type==mkConst target do throwError "Changed frozen raw type"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let literals : Array Name := #[
    `Poincare4D.ActualUnitCapRelativeNormalMatching.unit_cap_relative_normal_chosen_L_literal,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.unit_cap_relative_normal_prescribed_sigma_literal]
  let some (.defnInfo td) := env.find? target | throwError "Raw not definition"
  for n in literals do
    let some ci := env.find? n | throwError "Missing chosen-L literal {n}"
    unless (← liftTermElabM <| Meta.isDefEq ci.type td.value) do throwError "Changed expanded literal {n}"
    liftIO <| IO.println s!"LITERAL {n} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer] ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitCapRelativeNormalMatching.unitCapRelativeNormalMatchingTarget_holds,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.restrictedSource,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.restrictedSource_source,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.restrictedSource_rectangle,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.restrictedSource_side,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.unchanged_outside_footprint,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.unchanged_actual_germ,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.capNew_interior,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.genuine_transport_eq_cast,
    `Poincare4D.ActualSmoothNormalTrivialization.actualSmoothNormalCoordinatesTarget_holds,
    `Poincare4D.ActualRelativeNormalMatching.equalityRoom_contains,
    `Poincare4D.ActualRelativeNormalMatching.comparisonMatrix_smooth,
    `Poincare4D.ActualRelativeNormalMatching.comparisonMatrix_bijective,
    `Poincare4D.ActualRelativeNormalMatching.comparisonMatrix_coordinate,
    `Poincare4D.ActualRelativeNormalMatching.germQuotientEquiv,
    `Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_normal_matrix_on_compact,
    `Poincare4D.ActualRelativeNormalCoordinates.reframe_smooth_normal_coordinates,
    `Poincare4D.ActualRelativeNormalCoordinates.integer_data_with_coordinates,
    `Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_comparison_extension,
    `Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_unchanged_compact,
    `Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget_holds,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.outside_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.changed_in_U]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS {literals.size} STD3 {allowed}"
