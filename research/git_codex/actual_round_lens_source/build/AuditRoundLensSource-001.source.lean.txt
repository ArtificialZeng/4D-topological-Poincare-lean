import RoundLensRawConsumers
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RoundLensSourceTarget, `RoundLensGeometry,
    `RoundLensHomeomorph, `RoundLensGlobalAlpha, `RoundLensNativeRank,
    `RoundLensRawConsumers, `AuditRoundLensSource]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRoundLensSource
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRoundLensSource
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditRoundLensSource then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualRoundLensSource.roundLensHomeomorph, `Poincare4D.ActualRoundLensSource.roundLensFormula_surj),
    (`Poincare4D.ActualRoundLensSource.roundLensHomeomorph, `Poincare4D.ActualRoundLensSource.roundLensFormula_injOn),
    (`Poincare4D.ActualRoundLensSource.roundLensHomeomorph, `Continuous.homeoOfEquivCompactToT2),
    (`Poincare4D.ActualRoundLensSource.roundLensHomeomorphTarget_holds, `Poincare4D.ActualRoundLensSource.roundLensFormula_interior_iff),
    (`Poincare4D.ActualRoundLensSource.roundLensFormula_interior_iff, `Poincare4D.ActualRoundLensSource.lens_mem_interior_iff),
    (`Poincare4D.ActualRoundLensSource.sourceCutoff_smooth, `Real.smoothTransition.contDiff),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_continuous, `Poincare4D.ActualRoundLensSource.sourceAlpha_continuousAt_zero),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_continuousAt_zero, `Poincare4D.ActualRoundLensSource.sourceAlpha_second_bound),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_continuousAt_zero, `squeeze_zero_norm),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_smooth_at_noncorner, `Poincare4D.ActualRoundLensSource.sourceAlpha_smooth_at_strip),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_smooth_at_noncorner, `Poincare4D.ActualRoundLensSource.sourceAlpha_smooth_at_baseline),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_eq_baseline, `Poincare4D.ActualRoundLensSource.sourceCutoff_zero),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_eq_formula, `Poincare4D.ActualRoundLensSource.sourceCutoff_one),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_rank_on_disk, `Poincare4D.ActualRoundLensSource.roundLensFormula_fderiv_injective),
    (`Poincare4D.ActualRoundLensSource.sourceAlpha_rank_on_disk, `Poincare4D.ActualRoundLensSource.sourceAlpha_germ),
    (`Poincare4D.ActualRoundLensSource.roundLensFormula_fderiv_injective, `Complex.reCLM),
    (`Poincare4D.ActualRoundLensSource.roundLensFormula_fderiv_injective, `Complex.imCLM),
    (`Poincare4D.ActualRoundLensSource.roundLensSmoothSourceTarget_holds, `Poincare4D.ActualRoundLensSource.sourceAlpha_continuous),
    (`Poincare4D.ActualRoundLensSource.roundLensSmoothSourceTarget_holds, `Poincare4D.ActualRoundLensSource.sourceAlpha_rank_on_disk),
    (`Poincare4D.ActualRoundLensSource.roundLensSmoothSourceTarget_holds, `Poincare4D.ActualRoundLensSource.sourceAlpha_smooth_off_corners),
    (`Poincare4D.ActualRoundLensSource.roundLensSmoothSourceTarget_holds, `Poincare4D.ActualRoundLensSource.sourceAlpha_eqOn_disk),
    (`Poincare4D.ActualRoundLensSource.exact_raw_round_lens_homeomorph, `Poincare4D.ActualRoundLensSource.roundLensHomeomorphTarget_holds),
    (`Poincare4D.ActualRoundLensSource.exact_raw_round_lens_smooth_source, `Poincare4D.ActualRoundLensSource.roundLensSmoothSourceTarget_holds)] do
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
              | none => `AuditRoundLensSource
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_ROUND_LENS_SOURCE_BOTH_FULL_TARGETS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_UNIT_DISK_POLYNOMIAL_LENS_GLOBAL_ALPHA_ONLY_TWO_CORNERS_OPEN_GERMS_ACTUAL_FDERIV_RANK"
