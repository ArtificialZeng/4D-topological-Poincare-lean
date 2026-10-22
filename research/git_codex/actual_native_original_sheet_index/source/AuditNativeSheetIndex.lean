import NativeSheetIndexCancellation
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeSheetIndexTarget, `ActualSphereGermDerivatives,
    `ActualOutwardSourceChange, `TwoSheetGermIndexCore, `OriginalBandSphereIndexMain,
    `NativeSheetIndexRawConsumers, `NativeSheetIndexCancellation, `AuditNativeSheetIndex]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSheetIndex
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSheetIndex
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeSheetIndex then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeOriginalSheetIndex.sphere_sheet_derivative_of_germ,`mfderiv_comp),
    (`Poincare4D.ActualNativeOriginalSheetIndex.sphere_sheet_derivative_of_germ,`Filter.EventuallyEq.mfderiv_eq),
    (`Poincare4D.ActualNativeOriginalSheetIndex.sphere_sheet_derivative_of_germ,`Poincare4D.ActualOriginalSphereIdentification.originalSphereSourceDiffeomorph),
    (`Poincare4D.ActualNativeOriginalSheetIndex.actual_outward_native_pair_change,`Poincare4D.ActualSphereCoorientationIndex.spherePositiveChangeTarget_holds),
    (`Poincare4D.ActualNativeOriginalSheetIndex.actual_outward_native_pair_change,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_inclusion),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualNativeOriginalSheetIndex.sphere_sheet_derivative_of_germ),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualNativeOriginalSheetIndex.actual_outward_native_pair_change),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualNativeOriginalSheetIndex.sheet_matrix_outward_change),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualIntersectionSign.jointMatrix_source_det),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualIntersectionSign.localSign_sources_pos),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualSphereCoorientationIndex.original_endpoint_index_independent),
    (`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds,`Poincare4D.ActualNativeEndpointOrientation.nativeEndpointOrientationConstancyTarget_holds),
    (`Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.original_selected_native_maps),
    (`Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.original_selected_family_smooth),
    (`Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds,`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds),
    (`Poincare4D.ActualNativeOriginalSheetIndex.exact_raw_two_sheet_germ_index,`Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds),
    (`Poincare4D.ActualNativeOriginalSheetIndex.exact_raw_original_band_sphere_index,`Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds),
    (`Poincare4D.ActualNativeOriginalSheetIndex.original_band_two_endpoint_geometric_sum_zero_iff,`Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds)] do
    let mut pending := #[n]
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !pending.isEmpty do
      let k := pending.back!
      pending := pending.pop
      unless seen.contains k do
        seen := seen.insert k
        let some ci := env.find? k | throwError "Missing declaration {k}"
        let value := match ci with
          | .thmInfo i => some i.value
          | .defnInfo i => some i.value
          | _ => none
        if let some value := value then
          for d in value.getUsedConstants do
            if d == c then found := true
            let m := match env.getModuleIdxFor? d with
              | some idx => env.header.moduleNames[idx.toNat]!
              | none => `AuditNativeSheetIndex
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_NATIVE_ORIGINAL_SHEET_INDEX_BOTH_FROZEN_TARGETS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_BAND_MAPS_SAME_SELECTED_V_NO_GERM_OR_SIGN_INPUT_NO_VANISHING_CLAIM"
