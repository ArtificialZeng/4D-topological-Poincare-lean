import TwistedFraming
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTwistedLongitudeFraming
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `relativeFrame, `TwistedFramingTarget),
    (N ++ `relativeDegreeTwoTarget, `TwistedFramingTarget),
    (N ++ `noCollarRotationTarget, `TwistedFramingTarget),
    (N ++ `twistedLongitude_frameTarget, `TwistedFramingTarget),
    (`Poincare4D.ActualTwistedClaspDisk.twistedLongitude, `TwistedClaspDiskTarget),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `WI, `WhiteheadTube),
    (W ++ `AI, `WhiteheadTube),
    (W ++ `AIII, `WhiteheadTube),
    (W ++ `ΘI, `WhiteheadTube),
    (W ++ `ΘIII, `WhiteheadTube),
    (W ++ `sOf, `WhiteheadTube),
    (W ++ `frameInv, `TubeCharts),
    (W ++ `collarNormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `collarNormal_eq, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `normalG, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `arcINormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `arcIIINormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `unitWI, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `normalMid, `WhiteheadSpanningDiskTubeCollar)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TwistedFramingTarget, `TwistedFraming]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0 + 1)
        count := count + 1
  -- exact frozen target types
  for (p, t) in #[(N ++ `relativeDegreeTwo_holds, N ++ `relativeDegreeTwoTarget),
      (N ++ `noCollarRotation_holds, N ++ `noCollarRotationTarget),
      (N ++ `twistedLongitude_frame_holds, N ++ `twistedLongitude_frameTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- direct consumption, following generated auxiliary proofs
  let usedBy (p : Name) : CommandElabM (Array Name) := do
    let body (n : Name) : Option (Array Name) :=
      match env.find? n with
      | some (.thmInfo v) => some v.value.getUsedConstants
      | some (.defnInfo v) => some v.value.getUsedConstants
      | _ => none
    let some b := body p | throwError "Missing proof body {p}"
    let mut acc := b
    let mut todo := b.filter (fun c => p.isPrefixOf c && c != p)
    let mut done : Array Name := #[p]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => p.isPrefixOf d && !done.contains d)
    pure acc
  for (p, c) in #[
      (N ++ `WI_mem_slitPlane, W ++ `WI_re_add_im),
      (N ++ `continuous_omegaI, `Complex.continuousAt_arg),
      (N ++ `continuous_omegaI, N ++ `WI_mem_slitPlane),
      (N ++ `unitWI_eq_exp, `Complex.norm_mul_exp_arg_mul_I),
      (N ++ `continuous_corrCircle, `AddCircle.liftIco_continuous),
      (N ++ `corrCircle_eq, W ++ `coe_sOf),
      (N ++ `corrCircle_eq, W ++ `sOf_mem),
      (N ++ `conj_normalG, N ++ `unitWI_eq_exp),
      (N ++ `relativeFrame_coe, W ++ `collarNormal_eq),
      (N ++ `relativeFrame_coe, N ++ `conj_normalG),
      (N ++ `relativeFrame_coe, N ++ `corrCircle_eq),
      (N ++ `relativeDegreeTwo_holds, N ++ `relativeFrame_coe),
      (N ++ `relativeDegreeTwo_holds, N ++ `psi_add),
      (N ++ `rotation_lift, `Complex.exp_eq_exp_iff_exists_int),
      (N ++ `rotation_lift, N ++ `relativeFrame_coe),
      (N ++ `rotation_lift, W ++ `norm_collarNormal),
      (N ++ `noCollarRotation_holds, N ++ `rotation_lift),
      (N ++ `noCollarRotation_holds, `intermediate_value_Icc'),
      (N ++ `conj_mul_collarNormal, W ++ `norm_collarNormal),
      (N ++ `twistedLongitude_frame_holds, N ++ `conj_mul_collarNormal)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  -- direct supplier frontier of the owned proofs: no shrinking, reembedding, nullity or standardness module
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => `none
  let library := #["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph",
    "LeanSearchClient", "ProofWidgets"]
  let bad := #["Shrink", "Bing", "Reembed", "Mitosis", "Nullity", "Standardness"]
  let isBad (m : Name) : Bool := bad.any (fun b => (m.toString.splitOn b).length > 1)
  let isLib (m : Name) : Bool := library.any (fun l => m.toString.startsWith l)
  let mut frontier : Std.HashSet Name := {}
  for (n, ci) in env.constants.toList do
    if owned.contains (modOf n) then
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      for c in used do
        let m := modOf c
        unless owned.contains m || isLib m do
          if isBad m then throwError "Owned proof directly consumes {c} from excluded module {m}"
          frontier := frontier.insert m
  for m in frontier.toList do
    liftIO <| IO.println s!"DIRECT_SUPPLIER_MODULE\t{m}"
  -- full transitive closure, reported
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `relativeDegreeTwo_holds, N ++ `noCollarRotation_holds,
    N ++ `twistedLongitude_frame_holds]
  let mut mods : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    mods := mods.insert (modOf n)
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some val := ci.value? (allowOpaque := true) then
        for c in val.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let mut projectMods := 0
  for m in mods.toList do
    unless isLib m do
      projectMods := projectMods + 1
      if isBad m then liftIO <| IO.println s!"CLOSURE_SUPPLIER_INTERNAL_MODULE\t{m}"
  liftIO <| IO.println s!"CLOSURE_PROJECT_MODULES\t{projectMods}"
  liftIO <| IO.println s!"TRANSITIVE_CLOSURE\t{seen.size}"
  for modName in owned do
    let k := counts.getD modName 0
    if k == 0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "TWISTED_FRAMING_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TWISTED_FRAMING_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTwistedLongitudeFramingAudit

open Poincare4D.BingShrinking.Whitehead (tubeChart collarNormal)

/-- **Exact raw consumer: design v2's rotation family does not exist.** Design v2 (`fe0b8aa9b`) needed a continuous
`φ` on `S¹ × [0, 1]` whose end `φ (u, 1)` turns the ORIGINAL inward collar normal into the twisted direction
`u.toCircle²`. No continuous `φ` on `S¹ × ℝ` has that end, so in particular none on `S¹ × [0, 1]`. -/
theorem exact_raw_no_design_v2_rotation :
    ¬ ∃ φ : Real.Angle × ℝ → ℝ, Continuous φ ∧
      ∀ u : Real.Angle, Complex.exp ((φ (u, 1) : ℂ) * Complex.I) * collarNormal u = ((u.toCircle : ℂ) ^ 2) :=
  fun ⟨φ, hφ, h⟩ => Poincare4D.ActualTwistedLongitudeFraming.noCollarRotation_holds
    ⟨fun u => φ (u, 1), hφ.comp (continuous_id.prodMk continuous_const), h⟩

/-- **Exact raw consumer: the relative direction literally, with its degree.** -/
theorem exact_raw_relative_degree_two :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ σ : ℝ, ψ (σ + 2 * Real.pi) = ψ σ + 4 * Real.pi) ∧
      ∀ σ : ℝ, (((σ : Real.Angle).toCircle : ℂ) ^ 2) * (starRingEnd ℂ) (collarNormal (σ : Real.Angle)) =
        Complex.exp ((ψ σ : ℂ) * Complex.I) :=
  Poincare4D.ActualTwistedLongitudeFraming.relativeDegreeTwo_holds

end Poincare4D.ActualTwistedLongitudeFramingAudit

#print axioms Poincare4D.ActualTwistedLongitudeFraming.relativeDegreeTwo_holds
#print axioms Poincare4D.ActualTwistedLongitudeFraming.noCollarRotation_holds
#print axioms Poincare4D.ActualTwistedLongitudeFraming.twistedLongitude_frame_holds
#print axioms Poincare4D.ActualTwistedLongitudeFramingAudit.exact_raw_no_design_v2_rotation
#print axioms Poincare4D.ActualTwistedLongitudeFramingAudit.exact_raw_relative_degree_two
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTwistedLongitudeFramingAudit.exact_raw_no_design_v2_rotation,
        `Poincare4D.ActualTwistedLongitudeFraming.noCollarRotation_holds),
      (`Poincare4D.ActualTwistedLongitudeFramingAudit.exact_raw_relative_degree_two,
        `Poincare4D.ActualTwistedLongitudeFraming.relativeDegreeTwo_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "TWISTED_FRAMING_EXACT_RAW_CONSUMERS_PASS"
