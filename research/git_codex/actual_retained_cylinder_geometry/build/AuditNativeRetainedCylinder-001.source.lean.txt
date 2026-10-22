import NativeRetainedCylinderRawConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RetainedTorusTarget, `ActualCylinderInverse, `ActualCylinderSmooth,
    `ActualCylinderBandDiffeomorph, `NativeRetainedCylinderMain, `NativeRetainedCylinderRawConsumer,
    `AuditNativeRetainedCylinder]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeRetainedCylinder
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeRetainedCylinder
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeRetainedCylinder then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_direction,`Poincare4D.CompressionSphere.cylDir_eq),
    (`Poincare4D.ActualRetainedCylinderGeometry.bandPoint_bandInverse,`Poincare4D.CompressionSphere.cylinder_injective),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_smooth,`Poincare4D.ActualRetainedCylinderGeometry.cylinderVector_native_smooth),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_smooth,`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_set_eq_sphere),
    (`Poincare4D.ActualRetainedCylinderGeometry.band_cylDir_native_smooth,`Poincare4D.ActualCompressionHemisphereRank.original_sxy_smooth),
    (`Poincare4D.ActualRetainedCylinderGeometry.band_cylDir_native_smooth,`Poincare4D.CompressionSphere.sxy_ne_zero),
    (`Poincare4D.ActualRetainedCylinderGeometry.bandInverse_native_smooth,`Poincare4D.ActualCompressionHemisphereRank.original_sh_smooth),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderBandDiffeomorph,`Poincare4D.ActualRetainedCylinderGeometry.bandInverse_native_smooth),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderBandDiffeomorph,`Poincare4D.ActualRetainedCylinderGeometry.bandPoint_bandInverse),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_isEmbedding,`Poincare4D.ActualRetainedCylinderGeometry.cylinderBandDiffeomorph),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_rank,`Poincare4D.ActualRetainedCylinderGeometry.bandInverse_native_smooth),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_rank,`contMDiffAt_subtype_iff),
    (`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_rank,`mfderiv_comp),
    (`Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds,`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_rank),
    (`Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds,`Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_direction),
    (`Poincare4D.ActualRetainedCylinderGeometry.exact_raw_native_retained_cylinder,`Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds)] do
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
              | none => `AuditNativeRetainedCylinder
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_NATIVE_RETAINED_CYLINDER_GEOMETRY_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_ORIGINAL_CIRCLE_SPHERE_HEIGHT_DIRECTION_EMBEDDING_NATIVE_RANK_NO_CLOCK_TRIM_OR_DUAL_CLAIM"
