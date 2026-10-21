import PrescribedSlabConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PrescribedEndSlabTarget, `PrescribedEndNeighborhood,
    `PrescribedFieldPatch, `PrescribedSlabFlow, `PrescribedSlabFinal,
    `PrescribedSlabConsumer, `AuditPrescribedEndSlab]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood.old_unit_open_neighborhood,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.exists_prescribed_field_near,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.nativePrescribedUnitFieldTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow.realization_flow_eq_old,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow.native_product_with_prescribed_ends,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabConsumer.exact_raw_prescribed_field,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabConsumer.exact_raw_prescribed_product,
    `Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabConsumer.exact_expanded_original_flow_product] do
    unless (env.find? n).isSome do throwError "Missing actual prescribed-end consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPrescribedEndSlab
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPrescribedEndSlab
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert modName (counts.getD modName 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditPrescribedEndSlab then
      throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.CountableMorseSupplier.OriginalMorseData, `ActualMorseInputs),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelTargets.RawCancelPair,
      `NativeFiniteDisjointCancelTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds,
      `NativeOpenEndPair),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds.physical_end_mem_unitRegion,
      `NativeCancelEndHeights),
    (`Poincare4D.ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field,
      `ActualStaticSlabField),
    (`Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family,
      `CappedNativeCompleteness),
    (`Poincare4D.NativeRegularSlabProduct.native_slab_product_of_complete_family,
      `NativeSlabHomeomorph)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original API: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original API replaced: {n}"
  for (n,c) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood.exists_relative_cancelled_height,
      `Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood.old_rate_on_end_band,
      `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds.physical_end_mem_unitRegion),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.exists_prescribed_field_near,
      `Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood.old_unit_open_neighborhood),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.exists_prescribed_field_near,
      `Poincare4D.ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.exists_prescribed_field_near,
      `Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow.curve_eq_old_on_closed_interval,
      `Poincare4D.NativeFlow.integralCurveOn_Ioo_eqOn),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow.realization_flow_eq_old,
      `Poincare4D.NativeRegularSlabProduct.native_integralCurve_slab_rate),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow.native_product_with_prescribed_ends,
      `Poincare4D.NativeRegularSlabProduct.native_slab_product_of_complete_family),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal.prescribed_original_slab_product,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_Icc),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal.prescribed_original_slab_product,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_singleton_left),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal.prescribed_original_slab_product,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_singleton_right),
    (`Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch.nativePrescribedUnitFieldTarget_holds)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual theorem: {n}"
    unless info.value.getUsedConstants.contains c do
      throwError "Proof does not consume required actual producer: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "PRESCRIBED_END_SLAB_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "PRESCRIBED_END_SLAB_EXACT_RAW_AND_EXPANDED_OLD_FLOW_CONSUMERS_PASS"
