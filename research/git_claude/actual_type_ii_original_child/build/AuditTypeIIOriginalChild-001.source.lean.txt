import TypeIIOriginalChild
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIOriginalChild
  let N2 := `Poincare4D.ActualTypeIIDiskFramed
  let Dd := `Poincare4D.ActualDesignDatum
  let P := `Poincare4D.ActualDepthDesign
  let Br := `Poincare4D.ActualSignedRamifiedDesignBridge
  let F := `Poincare4D.ActualTwistedLongitudeFraming
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `kappa, `TypeIIOriginalChildTarget),
    (N ++ `diskTwist, `TypeIIOriginalChildTarget),
    (N ++ `diskParam, `TypeIIOriginalChildTarget),
    (N ++ `nativeTypeIIDiskFramedOriginalChildTarget, `TypeIIOriginalChildTarget),
    (F ++ `relativeFrame, `TwistedFramingTarget),
    (N2 ++ `twisted_fiber, `TypeIIDiskFramed),
    (Dd ++ `childChart, `DesignDatum),
    (Dd ++ `stdPattern_eq_chart, `DesignDatum),
    (Dd ++ `parameterGauge_involutive, `DesignDatum),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `stdPath_succ, `DepthDesignContract),
    (P ++ `continuous_stdPath, `DepthDesignContract),
    (P ++ `injective_stdPath, `DepthDesignContract),
    (Br ++ `signedTubeParam₀, `ActualSignedCoface),
    (`Poincare4D.ActualBoundaryPsi.continuous_parameterGauge, `ActualBoundaryPsi),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `collarNormal, `WhiteheadSpanningDiskTubeCollar),
    (W ++ `continuous_collarNormal, `WhiteheadSpanningDiskTubeCollar)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIOriginalChildTarget, `TypeIIOriginalChild]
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
  for (p, t) in #[(N ++ `nativeTypeIIDiskFramedOriginalChild_holds, N ++ `nativeTypeIIDiskFramedOriginalChildTarget)] do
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
      (N ++ `continuous_relativeFrame, W ++ `continuous_collarNormal),
      (N ++ `signedTubeParam₀_diskTwist, N2 ++ `twisted_fiber),
      (N ++ `old_comp_transition, P ++ `stdPath_succ),
      (N ++ `old_comp_transition, Dd ++ `stdPattern_eq_chart),
      (N ++ `old_comp_transition, Dd ++ `parameterGauge_involutive),
      (N ++ `old_comp_transition, N ++ `signedTubeParam₀_diskTwist),
      (N ++ `gaugeHomeo, `Poincare4D.ActualBoundaryPsi.continuous_parameterGauge),
      (N ++ `gaugeHomeo, Dd ++ `parameterGauge_involutive),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, N ++ `old_comp_transition),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, N ++ `gaugeHomeo),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, N ++ `diskTwistHomeo),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, P ++ `continuous_stdPath),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, P ++ `injective_stdPath),
      (N ++ `nativeTypeIIDiskFramedOriginalChild_holds, N ++ `norm_gauge_diskTwist)] do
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
  let mut stack : Array Name := #[N ++ `nativeTypeIIDiskFramedOriginalChild_holds]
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
  liftIO <| IO.println "TYPE_II_ORIGINAL_CHILD_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_ORIGINAL_CHILD_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOriginalChildAudit

open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart collarNormal)

/-- **Exact raw consumer: the old marks and the disk-framed attaching circle on the SAME original child.** For the
original `T`, `D`, `w`, there is a closed embedding `Fdisk` of the original `Parameters` with the same range as
`stdPath T (D + 1) w`, together with an explicit homeomorphism `J`. Every old mark is recovered through `J.symm`.
The disk-framed attaching circle `u ↦ Fdisk (u, 2)` (full stage radius) is the old parametrization at
`J (u, 2) = G (u, conj (relativeFrame u) · 2)`. -/
theorem exact_raw_original_child_marks (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters),
      Topology.IsClosedEmbedding Fdisk ∧ Set.range Fdisk = Set.range (stdPath T (D + 1) w) ∧
      (∀ a, Fdisk (J.symm a) = stdPath T (D + 1) w a) ∧
      ∀ u : Real.Angle, Fdisk (u, ⟨2, by simp⟩) = stdPath T (D + 1) w (J (u, ⟨2, by simp⟩)) := by
  obtain ⟨J, Fdisk, -, hF, -, hc, hr, hs, -⟩ :=
    Poincare4D.ActualTypeIIOriginalChild.nativeTypeIIDiskFramedOriginalChild_holds T D w
  exact ⟨J, Fdisk, hc, hr, hs, fun u => hF _⟩

end Poincare4D.ActualTypeIIOriginalChildAudit

#print axioms Poincare4D.ActualTypeIIOriginalChild.nativeTypeIIDiskFramedOriginalChild_holds
#print axioms Poincare4D.ActualTypeIIOriginalChildAudit.exact_raw_original_child_marks
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIOriginalChildAudit.exact_raw_original_child_marks,
        `Poincare4D.ActualTypeIIOriginalChild.nativeTypeIIDiskFramedOriginalChild_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      let used := v.value.getUsedConstants
      let aux := used.filter (fun c => n.isPrefixOf c)
      let mut all := used
      for a in aux do
        if let some (.thmInfo av) := env.find? a then all := all ++ av.value.getUsedConstants
      unless all.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "TYPE_II_ORIGINAL_CHILD_EXACT_RAW_CONSUMER_PASS"
