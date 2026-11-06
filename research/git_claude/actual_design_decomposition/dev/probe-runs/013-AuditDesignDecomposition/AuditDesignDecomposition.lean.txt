import DesignDecompositionRoot
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualDesignDecomposition
  let C := `Poincare4D.ActualDesignComplement
  let P := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `decompositionHomeomorphTarget, `DesignDecompositionTarget),
    (N ++ `rootDecompositionTarget, `DesignDecompositionTarget),
    (N ++ `parameterDecompositionTarget, `DesignDecompositionTarget),
    (N ++ `IsTubeData, `DesignDecompositionTarget),
    (N ++ `endRel, `DesignDecompositionTarget),
    (C ++ `SupportedFamily, `ExteriorStabilization),
    (C ++ `SupportedFamily.exteriorHomeomorph, `ExteriorStabilization),
    (C ++ `SupportedFamily.fwd_eq, `ExteriorStabilization),
    (C ++ `rootFamily, `DesignComplement),
    (C ++ `designFamily, `DesignComplement),
    (C ++ `rootExteriorHomeomorph, `DesignComplement),
    (C ++ `designExteriorHomeomorph, `DesignComplement),
    (C ++ `rootMap_comp, `DesignComplement),
    (C ++ `rootActualEnds, `DesignComplement),
    (C ++ `rootStdEnds, `DesignComplement),
    (P ++ `actPath, `DepthDesignContract),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `DepthDesign, `DepthDesignContract),
    (P ++ `disjoint_stdPath, `DepthTubes),
    (P ++ `designMap_design, `DepthPasting),
    (P ++ `actualPoint, `DepthRootLift),
    (P ++ `standardPoint, `DepthRootLift),
    (P ++ `actualPoint_eq, `DepthRootLift)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DesignDecompositionTarget, `DesignDecomposition, `DesignDecompositionRoot]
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
  for (p, t) in #[(N ++ `decompositionHomeomorph_holds, N ++ `decompositionHomeomorphTarget),
      (N ++ `rootDecomposition_holds, N ++ `rootDecompositionTarget),
      (N ++ `parameterDecomposition_holds, N ++ `parameterDecompositionTarget)] do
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
      (N ++ `decompositionHomeomorph_holds, N ++ `decompHomeomorph),
      (N ++ `decompHomeomorph, N ++ `liftQ_inv_liftQ),
      (N ++ `continuousAt_fwdQ_end, `exists_subset_nhds_of_isCompact'),
      (N ++ `stdTubes_inter_nonempty, `IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed),
      (N ++ `continuousAt_fwdQ_ext, C ++ `SupportedFamily.fwd_eq),
      (N ++ `root_isTubeData, N ++ `rootMap_image_tube),
      (N ++ `rootMap_image_tube, C ++ `rootMap_comp),
      (N ++ `rootMap_image_tube, P ++ `designMap_design),
      (N ++ `range_actualPoint, P ++ `actualPoint_eq),
      (N ++ `disjoint_actPath, P ++ `disjoint_stdPath),
      (N ++ `parameter_isTubeData, P ++ `designMap_design),
      (N ++ `rootDecomposition_holds, N ++ `decompositionHomeomorph_holds),
      (N ++ `rootDecomposition_holds, N ++ `root_isTubeData),
      (N ++ `parameterDecomposition_holds, N ++ `decompositionHomeomorph_holds),
      (N ++ `parameterDecomposition_holds, N ++ `parameter_isTubeData)] do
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
  -- full transitive closure, reported: excluded-name modules reached only through the frozen suppliers
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `rootDecomposition_holds, N ++ `parameterDecomposition_holds]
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
  liftIO <| IO.println "DESIGN_DECOMPOSITION_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "DESIGN_DECOMPOSITION_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDecompositionAudit

open Set
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (BoundarySphere)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **Exact raw consumer, literal decomposition.** On the ORIGINAL root boundary sphere, identify two points when both
lie in every finite union of ORIGINAL tubes `range (actualPoint T D w)` and in the same tube at every depth, and
likewise for the standard tubes. The two quotient spaces are homeomorphic. The homeomorphism is the proved exterior
homeomorphism off the residual set, and it matches residual classes with the same tube path. -/
theorem exact_raw_root_decomposition (T : LevelTree) :
    ∃ h : Quot (fun x y : BoundarySphere (rootN T) => x = y ∨
          (x ∈ ⋂ D, ⋃ w : Vertex T D, range (actualPoint T D w) ∧
           y ∈ ⋂ D, ⋃ w : Vertex T D, range (actualPoint T D w) ∧
           ∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (actualPoint T D w))) ≃ₜ
        Quot (fun x y : BoundarySphere (rootN T) => x = y ∨
          (x ∈ ⋂ D, ⋃ w : Vertex T D, range (standardPoint T D w) ∧
           y ∈ ⋂ D, ⋃ w : Vertex T D, range (standardPoint T D w) ∧
           ∀ D (w : Vertex T D), x ∈ range (standardPoint T D w) ↔ y ∈ range (standardPoint T D w))),
      (∀ (x : BoundarySphere (rootN T)) (hx : x ∉ ⋂ D, ⋃ w : Vertex T D, range (actualPoint T D w)),
        h (Quot.mk _ x) = Quot.mk _ (rootExteriorHomeomorph T ⟨x, hx⟩).val) ∧
      (∀ x ∈ ⋂ D, ⋃ w : Vertex T D, range (actualPoint T D w),
        ∀ y ∈ ⋂ D, ⋃ w : Vertex T D, range (standardPoint T D w),
        (∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (standardPoint T D w)) →
        h (Quot.mk _ x) = Quot.mk _ y) := by
  obtain ⟨-, h, hext, -, -, hend⟩ := Poincare4D.ActualDesignDecomposition.rootDecomposition_holds T
  exact ⟨h, fun x hx => hext ⟨x, hx⟩, hend⟩

end Poincare4D.ActualDesignDecompositionAudit

#print axioms Poincare4D.ActualDesignDecomposition.decompositionHomeomorph_holds
#print axioms Poincare4D.ActualDesignDecomposition.rootDecomposition_holds
#print axioms Poincare4D.ActualDesignDecomposition.parameterDecomposition_holds
#print axioms Poincare4D.ActualDesignDecompositionAudit.exact_raw_root_decomposition
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualDesignDecompositionAudit.exact_raw_root_decomposition
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualDesignDecomposition.rootDecomposition_holds do
      throwError "Consumer does not consume rootDecomposition_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "DESIGN_DECOMPOSITION_EXACT_RAW_CONSUMER_PASS"
