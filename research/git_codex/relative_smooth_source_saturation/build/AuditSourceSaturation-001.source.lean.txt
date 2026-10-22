import SourceSaturationRawConsumer
import SourceSaturationGerms
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SourceSaturationTarget, `SmoothRadialPrimitive,
    `RadialSaturationBounds, `SourceSaturationMain, `SourceSaturationRawConsumer,
    `SourceSaturationGerms, `AuditSourceSaturation]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditSourceSaturation
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditSourceSaturation
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditSourceSaturation then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.NativeInteriorWorkingRegion.radialCutoff_smooth, `Real.smoothTransition.contDiff),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_smooth, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_eq_id),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_smooth, `Poincare4D.NativeInteriorWorkingRegion.radialRadicand_pos),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_smooth, `Poincare4D.NativeInteriorWorkingRegion.radialCutoff_smooth),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_sq, `Poincare4D.NativeInteriorWorkingRegion.radialRadicand_mul),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_sq, `Poincare4D.NativeInteriorWorkingRegion.radialRadicand_pos),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_lt, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_sq),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_lt, `Poincare4D.NativeInteriorWorkingRegion.radialCutoff_one),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_lt, `Poincare4D.NativeInteriorWorkingRegion.radialCutoff_zero),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_gt_one, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_sq),
    (`Poincare4D.NativeInteriorWorkingRegion.radialSaturation_open_disk_fixed, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_eq_id),
    (`Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_smooth),
    (`Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_lt),
    (`Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_open_disk_fixed),
    (`Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds, `Poincare4D.NativeInteriorWorkingRegion.radialSaturation_norm_gt_one),
    (`Poincare4D.NativeInteriorWorkingRegion.sourceSaturation_closed_disk_consumer, `Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds),
    (`Poincare4D.NativeInteriorWorkingRegion.exact_raw_source_saturation, `Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds)] do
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
              | none => `AuditSourceSaturation
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "RELATIVE_SMOOTH_SOURCE_SATURATION_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "GLOBAL_SMOOTH_BOUNDED_SOURCE_OPEN_IDENTITY_DISK_OUTSIDE_UNIT_SEPARATION_EXACT_CORNER_PREIMAGES"
