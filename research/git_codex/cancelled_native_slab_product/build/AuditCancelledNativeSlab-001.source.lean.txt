import CancelledSlabConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CancelledNativeSlabTarget, `CancelledEndRegularity,
    `CancelledSlabData, `CancelledSlabGeometry, `CancelledSlabConsumer, `AuditCancelledNativeSlab]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.CancelledEndRegularity.nativeOriginalEndBandRegularTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData.nativeCancelledSlabDataTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabGeometry.nativeCancelledOriginalSlabProductTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabConsumer.exact_original_boundary_regular,
    `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabConsumer.exact_cancelled_native_data,
    `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabConsumer.exact_original_slab_product] do
    unless (env.find? n).isSome do throwError "Missing exact original-data consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCancelledNativeSlab
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCancelledNativeSlab
    if owned.contains modName then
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
    if count==0 && m != `AuditCancelledNativeSlab then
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
    (`Poincare4D.ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product,
      `ActualNativeSlabProductsSupplier),
    (`Poincare4D.NativeRegularSlabProduct.NativeSlabProductRealization, `NativeSlabHomeomorph)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original API: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original API replaced: {n}"
  for (n,c) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledEndRegularity.bottom_band_regular,
      `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds.physical_end_mem_unitRegion),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledEndRegularity.top_band_regular,
      `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds.physical_end_mem_unitRegion),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData.nativeCancelledSlabDataTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData.nativeCancelledSlabDataTarget_holds,
      `Poincare4D.ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabGeometry.original_slab_product_of_modified,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_Icc),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabGeometry.original_slab_product_of_modified,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_singleton_left),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabGeometry.original_slab_product_of_modified,
      `DifferentialGeometry.Topology.ModifiedWithin.preimage_singleton_right),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelledSlabGeometry.nativeCancelledOriginalSlabProductTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData.nativeCancelledSlabDataTarget_holds)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual theorem: {n}"
    unless info.value.getUsedConstants.contains c do
      throwError "Proof does not consume required actual producer: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "CANCELLED_NATIVE_SLAB_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "CANCELLED_NATIVE_SLAB_THREE_EXPANDED_ORIGINAL_DATA_CONSUMERS_PASS"
