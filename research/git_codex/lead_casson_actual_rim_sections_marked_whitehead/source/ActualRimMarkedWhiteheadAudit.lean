import ActualRimModelQuotient
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)
open CassonDesignRealization.ArbitraryTree
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDepthDesign
open ActualDesignComplement
open ActualDesignComponents (componentRel)
open ActualDesignDecomposition (endRel)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  check ``rimCoordinates_image_node `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d),
      rimCoordinates T '' range (actPath T d v) =
        (Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T d v))
  check ``rimDesignMap_outer `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (D : ℕ) (a : Parameters), ‖(a.2 : ℂ)‖ = 2 →
      rimDesignMap T D (rimCoordinates T a) = rimCoordinates T a))
  check ``rimDesignMap_image_node `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (D d : ℕ), d ≤ D → ∀ (v : Vertex T d),
      rimDesignMap T D '' ((Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T d v) =
        rimCoordinates T '' range (stdPath T d v)))
  check ``rimDesignMap_marking `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (D d : ℕ), d ≤ D → ∀ (v : Vertex T d)
      (a : Parameters), ‖(a.2 : ℂ)‖ = 2 →
      rimDesignMap T D (rimCoordinates T (actPath T d v a)) = rimCoordinates T (stdPath T d v a)))
  check ``rimDesignMap_deepest `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (D : ℕ) (v : Vertex T D) (a : Parameters),
      rimDesignMap T D (rimCoordinates T (actPath T D v a)) = rimCoordinates T (stdPath T D v a)))
  check ``rimDesignMap_support `ActualRimMarkedCoordinates (← `(
    ∀ (T : LevelTree) (D : ℕ) (x : normalRim T), x ∉ rimCoordinates T '' stdTubes T D →
      rimDesignMap T (D+1) ((rimDesignMap T D).symm x) = x))
  check ``rimRelation_iff_parameter `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (a b : Parameters),
      rimRelation hT (rimCoordinates T a) (rimCoordinates T b) ↔
        endRel (actualEnds T) (fun d v => range (actPath T d v)) a b))
  check ``standardPositiveFrontierHomeomorph `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      (definingData T hT).positiveFrontier ≃ₜ Quot (componentRel (standardEnds T))))
  check ``positiveFrontierPoint_read `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (a : Parameters),
      (positiveFrontierPoint hT a).val = (definingData T hT).q (rimCoordinates T a).val))
  check ``standardPositiveFrontierHomeomorph_exterior `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (a : actualExterior T),
      standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a.val) =
        Quot.mk _ (designExteriorHomeomorph T a).val))
  check ``standardPositiveFrontierHomeomorph_outer `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (a : Parameters), ‖(a.2 : ℂ)‖ = 2 →
      standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) = Quot.mk _ a))
  check ``standardPositiveFrontierHomeomorph_originalBranch `ActualRimModelQuotient (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T) (b : CassonGeometricControl.End T),
      ∃ (a y : Parameters), (positiveFrontierPoint hT a).val =
        (definingData T hT).q ((actualRegions T).branchPoint b) ∧ y ∈ standardEnds T ∧
        (∀ d, y ∈ range (stdPath T d (b.val d))) ∧
        standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) = Quot.mk _ y))

  let owned := #[`ActualRimMarkedCoordinates, `ActualRimModelQuotient]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`ActualFrontierRimSections, ``nodeRimSection),
      (`ActualFrontierRimSections, ``childRegion_inter_rim_subset_parentSection),
      (`ActualFrontierRimSections, ``originalBranchFiber_inter_rim_eq),
      (`ActualFrontierRimFiber, ``originalBranchFiber_meets_normalRim),
      (`ActualFrontierRimQuotient, ``rimFrontierHomeomorph),
      (`ActualFrontierRimQuotient, ``defining_q_branchFiber_iff),
      (`ActualMultiChildPattern, ``ActualMultiChildFramed.cofaceHomeomorph),
      (`DepthDesignContract, ``nodeEmbedding_cofaceParam),
      (`DepthPasting, ``designMap_design),
      (`DepthPasting, ``designMap_support),
      (`DesignComplement, ``designExteriorHomeomorph_outer),
      (`DesignDecompositionRoot, ``ActualDesignDecomposition.parameterDecomposition_holds),
      (`DesignComponents, ``ActualDesignComponents.parameterWhiteheadStructure_holds)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualRimMarkedWhiteheadAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms rimDesignMap_support
#print axioms rimRelation_iff_parameter
#print axioms standardPositiveFrontierHomeomorph
#print axioms standardPositiveFrontierHomeomorph_originalBranch

end Poincare4D.ActualFrontier
