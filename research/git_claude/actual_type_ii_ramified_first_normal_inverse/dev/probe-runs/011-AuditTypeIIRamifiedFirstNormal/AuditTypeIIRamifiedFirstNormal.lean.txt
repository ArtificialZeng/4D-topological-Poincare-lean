import TypeIIRamifiedFirstNormalLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRamifiedFirstNormal
  let SP := `Poincare4D.ActualTypeIISecondPort
  let CD := `Poincare4D.ActualTypeIIComponentDescendant
  let RH := `Poincare4D.ActualTypeIIRamifiedHatch
  let HM := `Poincare4D.ActualTypeIIHatchMeridian
  let W := `Poincare4D.BingShrinking.Whitehead
  let OC := `Poincare4D.ActualDesignOpenCharts
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalRamifiedFirstNormalInverseTarget, `TypeIIRamifiedFirstNormalTarget),
    (N ++ `B, `TypeIIRamifiedFirstNormalTarget),
    (N ++ `originalRamifiedFirstNormalInverseFullLiteralTarget, `TypeIIRamifiedFirstNormalFullLiteralTarget),
    (CD ++ `originalRamifiedComponentDescendantTraceTarget, `TypeIIComponentDescendantTarget),
    (CD ++ `componentDescendant_holds, `TypeIIComponentDescendantCore),
    (CD ++ `liftVertex, `TypeIIComponentDescendantTarget),
    (CD ++ `compW, `TypeIIComponentDescendantTarget),
    (SP ++ `secondInputAngle, `TypeIISecondPortTarget),
    (SP ++ `angle_secondInput, `TypeIISecondPortFirst),
    (SP ++ `frameInv_if, `TypeIISecondPortFirst),
    (SP ++ `dist_conjIf, `TypeIISecondPortFirst),
    (SP ++ `dist_compW, `TypeIISecondPortFirst),
    (SP ++ `J_N, `TypeIISecondPortFirst),
    (SP ++ `N_J, `TypeIISecondPortFirst),
    (SP ++ `norm_J, `TypeIISecondPortFirst),
    (SP ++ `conjIf_sub, `TypeIISecondPortFirst),
    (SP ++ `frameMap_sub, `TypeIISecondPortFirst),
    (RH ++ `phaseLift, `TypeIIRamifiedHatchTarget),
    (RH ++ `phaseBudget, `TypeIIRamifiedHatchTarget),
    (RH ++ `hatchAlpha, `TypeIIRamifiedHatchTarget),
    (RH ++ `dFac, `TypeIIRamifiedHatchTarget),
    (RH ++ `sigmaOf, `TypeIIRamifiedComponents),
    (RH ++ `budget_lt_one, `TypeIIRamifiedComponents),
    (RH ++ `norm_W, `TypeIIRamifiedComponents),
    (RH ++ `pi_gt_three'', `TypeIIRamifiedComponents),
    (RH ++ `abs_arctan_le, `TypeIIRamifiedPhase),
    (RH ++ `abs_coef, `TypeIIRamifiedPhase),
    (RH ++ `abs_coef_le, `TypeIIRamifiedPhase),
    (RH ++ `dFac_re, `TypeIIRamifiedPhase),
    (RH ++ `dFac_im, `TypeIIRamifiedPhase),
    (RH ++ `one_le_abs_sub, `TypeIIRamifiedPhase),
    (RH ++ `budget_den_pos, `TypeIIRamifiedPhase),
    (HM ++ `conjIf, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchMap, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchAngle, `TypeIIHatchMeridianTarget),
    (HM ++ `parentSign, `TypeIIHatchMeridianTarget),
    (HM ++ `diskUinv, `TypeIIHatchMeridianTarget),
    (HM ++ `norm_conjIf, `TypeIIHatchMeridian),
    (HM ++ `conjIf_conjIf, `TypeIIHatchMeridian),
    (W ++ `frameMap, `TubeCharts),
    (W ++ `frameInv, `TubeCharts),
    (W ++ `norm_frameMap, `TubeCharts),
    (W ++ `norm_frameInv, `TubeCharts),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `wtr, `WhiteheadTube),
    (W ++ `AI, `WhiteheadTube),
    (W ++ `AIII, `WhiteheadTube),
    (W ++ `AI_of_ge, `WhiteheadTube),
    (W ++ `lq, `LevelLoop),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (OC ++ `childPhase, `DesignOpenCharts),
    (OC ++ `childA, `DesignOpenCharts),
    (OC ++ `childC, `DesignOpenCharts),
    (OC ++ `angleH, `DesignOpenCharts),
    (OC ++ `toPair, `DesignOpenChartsTarget),
    (FH ++ `sourceRead, `TypeIIFirstHeightTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRamifiedFirstNormalTarget, `TypeIIRamifiedFirstNormalFullLiteralTarget,
    `TypeIIRamifiedNormalPhaseBounds, `TypeIIRamifiedNormalInverse, `TypeIIRamifiedFirstNormalCore,
    `TypeIIRamifiedFirstNormalLiteral]
  -- the owned declarations, enumerated from the owned modules' own constant tables (private/generated included)
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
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
  for (p, t) in #[(N ++ `ramifiedFirstNormal_holds, N ++ `originalRamifiedFirstNormalInverseTarget),
      (N ++ `ramifiedFirstNormalFullLiteral_holds, N ++ `originalRamifiedFirstNormalInverseFullLiteralTarget)] do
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
  let main := N ++ `ramifiedFirstNormal_holds
  for (p, c) in #[
      (main, CD ++ `componentDescendant_holds),
      (main, RH ++ `budget_lt_one),
      (main, N ++ `signed_disk),
      (main, N ++ `phaseLift_small),
      (main, N ++ `phaseLift_lip),
      (main, N ++ `hatchAlpha_gt),
      (main, N ++ `sigmaOf_sub),
      (main, N ++ `frame_const),
      (main, N ++ `normal_homeo),
      (main, N ++ `norm_normalMap),
      (main, SP ++ `frameInv_if),
      (main, SP ++ `dist_conjIf),
      (main, SP ++ `dist_compW),
      (main, SP ++ `angle_secondInput),
      (N ++ `hatchAlpha_gt, RH ++ `pi_gt_three''),
      (N ++ `frame_const, W ++ `AI_of_ge),
      (N ++ `signed_disk, RH ++ `norm_W),
      (N ++ `phaseLift_small, N ++ `term_small),
      (N ++ `phaseLift_lip, N ++ `term_lip),
      (N ++ `term_small, RH ++ `abs_arctan_le),
      (N ++ `term_small, N ++ `coef_le_two_budget),
      (N ++ `term_small, RH ++ `dFac_re),
      (N ++ `term_small, RH ++ `dFac_im),
      (N ++ `term_lip, N ++ `arctan_lip),
      (N ++ `term_lip, N ++ `ratio_lip),
      (N ++ `term_lip, N ++ `coef_le_two_budget),
      (N ++ `coef_le_two_budget, RH ++ `abs_coef),
      (N ++ `arctan_lip, `lipschitzWith_of_nnnorm_deriv_le),
      (N ++ `sqUnit_dist, N ++ `sqUnit_eq),
      (N ++ `invSqUnit_dist, N ++ `sqUnit_dist),
      (N ++ `normalMap_bilip, N ++ `invSqUnit_dist),
      (N ++ `normalMap_bilip, N ++ `frameInv_sub),
      (N ++ `normalMap_bilip, SP ++ `conjIf_sub),
      (N ++ `frozen_contract, N ++ `sqUnit_dist),
      (N ++ `frozen_contract, SP ++ `frameMap_sub),
      (N ++ `frozenInv_normalMap, SP ++ `J_N),
      (N ++ `normalMap_frozenInv, SP ++ `N_J),
      (N ++ `norm_frozenInv, SP ++ `norm_J),
      (N ++ `normal_homeo, N ++ `normalMap_bilip),
      (N ++ `normal_homeo, N ++ `frozen_contract),
      (N ++ `normal_homeo, N ++ `frozenInv_normalMap),
      (N ++ `normal_homeo, N ++ `normalMap_frozenInv),
      (N ++ `normal_homeo, `ContractingWith.fixedPoint),
      (N ++ `normal_homeo, `Continuous.homeoOfEquivCompactToT2),
      (N ++ `ramifiedFirstNormalFullLiteral_holds, main)] do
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
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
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
  let mut stack : Array Name := #[main, N ++ `ramifiedFirstNormalFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_RAMIFIED_FIRST_NORMAL_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_RAMIFIED_FIRST_NORMAL_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIRamifiedFirstNormalAudit

/-- Occurrences of a constant in an expression (audit helper, not an owned declaration). -/
def countConstIn (c : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => countConstIn c f + countConstIn c a
  | .lam _ t b _ => countConstIn c t + countConstIn c b
  | .forallE _ t b _ => countConstIn c t + countConstIn c b
  | .letE _ t v b _ => countConstIn c t + countConstIn c v + countConstIn c b
  | .mdata _ e => countConstIn c e
  | .proj _ _ e => countConstIn c e
  | _ => 0

theorem raw_iff_fullLiteral :
    Poincare4D.ActualTypeIIRamifiedFirstNormal.originalRamifiedFirstNormalInverseTarget ↔
      Poincare4D.ActualTypeIIRamifiedFirstNormal.originalRamifiedFirstNormalInverseFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIRamifiedFirstNormalAudit

#print axioms Poincare4D.ActualTypeIIRamifiedFirstNormal.ramifiedFirstNormal_holds
#print axioms Poincare4D.ActualTypeIIRamifiedFirstNormal.ramifiedFirstNormalFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRamifiedFirstNormal
  let parent := `Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  let withAux (p : Name) : Array Expr := Id.run do
    let some vb := valOf p | return #[]
    let mut out := #[vb]
    for c in vb.getUsedConstants do
      if p.isPrefixOf c && c != p then
        if let some v := valOf c then out := out.push v
    return out
  let cnt := Poincare4D.ActualTypeIIRamifiedFirstNormalAudit.countConstIn
  let occ (p c : Name) : Nat := (withAux p).foldl (fun s v => s + cnt c v) 0
  let A := N ++ `ramifiedFirstNormal_holds
  let L := N ++ `ramifiedFirstNormalFullLiteral_holds
  -- (1) the main proof uses the actual parent exactly once
  unless occ A parent == 1 do throwError "ramifiedFirstNormal_holds invokes componentDescendant_holds {occ A parent} times, expected once"
  -- (2) the literal uses the main proof exactly once and the parent never directly
  unless occ L A == 1 do throwError "The literal invokes the main proof {occ L A} times, expected once"
  unless occ L parent == 0 do throwError "The literal invokes the parent directly"
  -- (3) no other owned declaration uses the parent
  let owned : Array Name := #[`TypeIIRamifiedFirstNormalTarget, `TypeIIRamifiedFirstNormalFullLiteralTarget,
    `TypeIIRamifiedNormalPhaseBounds, `TypeIIRamifiedNormalInverse, `TypeIIRamifiedFirstNormalCore,
    `TypeIIRamifiedFirstNormalLiteral]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  unless ownedNames.contains A && ownedNames.contains L do throwError "Owned enumeration misses an entry"
  for n in ownedNames do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[idx.toNat]! && !(A.isPrefixOf n) then
        if let some v := valOf n then
          unless cnt parent v == 0 do throwError "Owned {n} uses the parent outside the main proof"
  -- (4) raw / full literal, definitional
  let n := `Poincare4D.ActualTypeIIRamifiedFirstNormalAudit.raw_iff_fullLiteral
  let some ci := env.find? n | throwError "Missing {n}"
  let axs ← collectAxioms ci.name
  unless axs.all allowed.contains do throwError "{n} uses nonstandard axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Iff.rfl do throwError "{n} is not definitional"
  | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_RAMIFIED_FIRST_NORMAL_ONE_ACTUAL_PARENT_USE_PASS"
  liftIO <| IO.println "TYPE_II_RAMIFIED_FIRST_NORMAL_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_RAMIFIED_FIRST_NORMAL_EXACT_LITERAL_CONSUMER_PASS"
