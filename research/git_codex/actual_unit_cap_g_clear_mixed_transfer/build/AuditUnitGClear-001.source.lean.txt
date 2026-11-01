import UnitGClearMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGClearMixedTransferGate
open ManifoldRelativeImmersion
open scoped Manifold ContDiff
/-- Explicit full native context from the task, including separation and
manifold hypotheses used by the room producer. No geometric success input. -/
def checkedRoomType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    ActualUnitCapGClearMixedTransfer.unitGClearRoomTarget (X := X)
def checkedMixedType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    ActualUnitCapGClearMixedTransfer.unitGClearMixedTransferTarget (X := X)
end Poincare4D.ActualUnitCapGClearMixedTransferGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitGClearTarget,`UnitGClearRoom,`UnitGClearMixed,
    `UnitGClearMain,`AuditUnitGClear]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitGClear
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
  let producers : Array Name := #[
    `Poincare4D.ActualUnitCapGClearMixedTransfer.actual_unit_g_clear_room,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.actual_unit_g_clear_mixed_transfer]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearRoomTarget,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearMixedTransferTarget]
  let contextTypes : Array Name := #[
    `Poincare4D.ActualUnitCapGClearMixedTransferGate.checkedRoomType,
    `Poincare4D.ActualUnitCapGClearMixedTransferGate.checkedMixedType]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    let some (.defnInfo expectedInfo) := env.find? contextTypes[i]! | throwError "Missing explicit native-context type"
    let expected := expectedInfo.value
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literal := `Poincare4D.ActualUnitCapGClearMixedTransfer.unit_g_clear_mixed_literal
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some pi := env.find? producers[1]! | throwError "Missing actual mixed producer"
  unless (←liftTermElabM <| Meta.isDefEq li.type pi.type) do throwError "Changed literal raw type"
  liftIO <| IO.println s!"LITERAL {literal} {targets[1]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[literal,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_pair_set_eq,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_native_derivative]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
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
    `Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearRoomTarget_holds,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearMixedTransferTarget_holds,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.old_patch_mem,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.new_patch_mem,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_source_outside,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_source_germ,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_collision_iff,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_pair_set_eq,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_native_derivative,
    `Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_room,
    `Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget_holds,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.baseline,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.V_physical,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.values_U,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.paste_formula,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.V_source,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.cut_values_U,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.footprint_inside,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.outside_germ,
    `IsCompact.image_of_continuousOn,`IsCompact.isClosed]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_COMPACT_G_CLEAR_SHRUNK_ROOM_SAME_L_TRUE_MIXED_RELATION_AND_NATIVE_GERMS_NO_SELF_ZERO_WHITNEY_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
