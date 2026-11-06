import DesignComponents
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualDesignComponents
  let S3 := `Poincare4D.ActualDesignDecomposition
  let C := `Poincare4D.ActualDesignComplement
  let P := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `componentsTarget, `DesignComponentsTarget),
    (N ++ `parameterWhiteheadStructureTarget, `DesignComponentsTarget),
    (N ++ `rootComponentsTarget, `DesignComponentsTarget),
    (N ++ `componentRel, `DesignComponentsTarget),
    (N ++ `IsNestedTubes, `DesignComponentsTarget),
    (S3 ++ `endRel, `DesignDecompositionTarget),
    (S3 ++ `rootDecomposition_holds, `DesignDecompositionRoot),
    (S3 ++ `parameterDecomposition_holds, `DesignDecompositionRoot),
    (S3 ++ `root_isTubeData, `DesignDecompositionRoot),
    (C ++ `designExteriorHomeomorph, `DesignComplement),
    (C ++ `rootExteriorHomeomorph, `DesignComplement),
    (C ++ `boundaryP_not_mem_actualTubes_one, `DesignComplement),
    (P ++ `actPath, `DepthDesignContract),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `injective_stdPath, `DepthDesignContract),
    (P ++ `injective_actPath, `DepthDesignContract),
    (P ++ `designMap_design, `DepthPasting),
    (P ++ `isOpen_image_interiorP, `DepthTubes),
    (P ++ `stdPath_interior, `DepthTubes),
    (P ++ `stdPattern_interior, `DepthTubes),
    (P ++ `interiorP, `DepthTubes),
    (P ++ `actualPoint, `DepthRootLift),
    (P ++ `standardPoint, `DepthRootLift)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DesignComponentsTarget, `DesignComponents]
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
  for (p, t) in #[(N ++ `components_holds, N ++ `componentsTarget),
      (N ++ `parameterWhiteheadStructure_holds, N ++ `parameterWhiteheadStructureTarget),
      (N ++ `rootComponents_holds, N ++ `rootComponentsTarget)] do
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
      (N ++ `isPreconnected_iInter_nested, `exists_subset_nhds_of_isCompact'),
      (N ++ `isPreconnected_iInter_nested, `SeparatedNhds.of_isCompact_isCompact),
      (N ++ `class_subset_component, N ++ `isPreconnected_iInter_nested),
      (N ++ `endRel_iff_componentRel, N ++ `component_subset_tube),
      (N ++ `components_holds, N ++ `endRel_iff_componentRel),
      (N ++ `std_child_interior, P ++ `isOpen_image_interiorP),
      (N ++ `act_child_interior, N ++ `act_eq_symm_image),
      (N ++ `act_eq_symm_image, P ++ `designMap_design),
      (N ++ `act_deep_interior, C ++ `boundaryP_not_mem_actualTubes_one),
      (N ++ `solidTorus_of, `Continuous.isClosedEmbedding),
      (N ++ `parameterWhiteheadStructure_holds, S3 ++ `parameterDecomposition_holds),
      (N ++ `parameterWhiteheadStructure_holds, N ++ `endRel_iff_componentRel),
      (N ++ `rootComponents_holds, S3 ++ `rootDecomposition_holds),
      (N ++ `rootComponents_holds, N ++ `endRel_iff_componentRel)] do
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
  let mut stack : Array Name := #[N ++ `rootComponents_holds, N ++ `parameterWhiteheadStructure_holds]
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
  liftIO <| IO.println "DESIGN_COMPONENTS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "DESIGN_COMPONENTS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignComponentsAudit

open Set
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **Exact raw consumer, Freedman p. 394 literally.** Work in the coattaching solid torus `Parameters`, with
`X_D = ⋃ w, range (stdPath T D w)`. Each standard tube is a closed solid torus, and each child lies in the interior of
its parent. The quotients by the connected components of `⋂ X_D`, for the ORIGINAL actual tubes and for the standard
tubes, are homeomorphic, extending the exterior homeomorphism. -/
theorem exact_raw_wh_components (T : LevelTree) :
    (∀ D (w : Vertex T D), Nonempty (range (stdPath T D w) ≃ₜ Parameters)) ∧
    (∀ D (w : Vertex T (D + 1)),
      range (stdPath T (D + 1) w) ⊆ interior (range (stdPath T D (T.children D w).1))) ∧
    ∃ h : Quot (fun x y : Parameters => x = y ∨
          (x ∈ ⋂ D, ⋃ w : Vertex T D, range (actPath T D w) ∧ y ∈ ⋂ D, ⋃ w : Vertex T D, range (actPath T D w) ∧
           connectedComponentIn (⋂ D, ⋃ w : Vertex T D, range (actPath T D w)) x =
             connectedComponentIn (⋂ D, ⋃ w : Vertex T D, range (actPath T D w)) y)) ≃ₜ
        Quot (fun x y : Parameters => x = y ∨
          (x ∈ ⋂ D, ⋃ w : Vertex T D, range (stdPath T D w) ∧ y ∈ ⋂ D, ⋃ w : Vertex T D, range (stdPath T D w) ∧
           connectedComponentIn (⋂ D, ⋃ w : Vertex T D, range (stdPath T D w)) x =
             connectedComponentIn (⋂ D, ⋃ w : Vertex T D, range (stdPath T D w)) y)),
      ∀ (x : Parameters) (hx : x ∉ ⋂ D, ⋃ w : Vertex T D, range (actPath T D w)),
        h (Quot.mk _ x) = Quot.mk _ (designExteriorHomeomorph T ⟨x, hx⟩).val := by
  obtain ⟨hs, -, hi, -, -, -, -, -, h, hext, -⟩ :=
    Poincare4D.ActualDesignComponents.parameterWhiteheadStructure_holds T
  exact ⟨hs, hi, h, fun x hx => hext ⟨x, hx⟩⟩

end Poincare4D.ActualDesignComponentsAudit

#print axioms Poincare4D.ActualDesignComponents.components_holds
#print axioms Poincare4D.ActualDesignComponents.parameterWhiteheadStructure_holds
#print axioms Poincare4D.ActualDesignComponents.rootComponents_holds
#print axioms Poincare4D.ActualDesignComponentsAudit.exact_raw_wh_components
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualDesignComponentsAudit.exact_raw_wh_components
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualDesignComponents.parameterWhiteheadStructure_holds do
      throwError "Consumer does not consume parameterWhiteheadStructure_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "DESIGN_COMPONENTS_EXACT_RAW_CONSUMER_PASS"
