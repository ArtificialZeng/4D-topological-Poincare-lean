import ActualMultiChildShellPeripheral
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDepthDesign (stdPath stdPath_succ disjoint_stdPath)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase wholeInnerBoundaryParameter
  prototypeExterior stdPattern_eq_chart actualInnerBoundary actualInnerBoundary_pi1_injective)
open ActualDesignOpenCharts (childHomeo_toPair clampB_of_le)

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
  check ``filledChildShell_eq_union_siblings `ActualMultiChildShellSets (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      filledChildShell T n v k =
        multiChildShell T n v ∪ ⋃ j : {j // j ≠ k}, portChildTube T n v j.val))
  check ``selectedHostPlacement_preimage_child_interior `ActualMultiChildShellHost (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      selectedHostPlacement T n v k ⁻¹' interior (portChildTube T n v k) =
        interior (range (signedTubeParam₀ (xor (T.sign n v k) true)))))
  check ``selectedParentHostClamp_placement `ActualMultiChildShellHost (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (p : Parameters),
      selectedParentHostClamp T n v k
        ⟨selectedHostPlacement T n v k p,⟨ActualDesignDatum.childChart (T.sign n v) k p,rfl⟩⟩ =
        selectedHostCoordinates T n v k p))
  check ``retractFilledChildShellToSelectedHost_read `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (x : filledChildShell T n v k),
      (retractFilledChildShellToSelectedHost T n v k x).val =
        (selectedParentHostClamp T n v k ⟨x.val,x.property.1⟩).val))
  check ``retractFilledChildShellToSelectedHost_leftInverse `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      LeftInverse (retractFilledChildShellToSelectedHost T n v k) (selectedHostExteriorIntoFilled T n v k)))
  check ``multiChildInnerMark `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (_ : Fin (T.kinkCount n v)),
      C(InnerBoundaryParameters,↥(range (stdPath T n v) \ ⋃ j : Fin (T.kinkCount n v),
        interior (range (stdPath T (n+1) ((T.children n).symm ⟨v,j⟩)))))))
  check ``multiChildInnerMark_read `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (p : InnerBoundaryParameters),
      (multiChildInnerMark T n v k p).val =
        stdPath T (n+1) ((T.children n).symm ⟨v,k⟩)
          (parameterGauge true (T.sign n v k) (wholeInnerBoundaryParameter p))))
  check ``multiChildInnerMark_range `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      range (fun p => (multiChildInnerMark T n v k p).val) = frontier (portChildTube T n v k)))
  check ``multiChildInnerMark_prototype_factor `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      (filledChildShellPrototypeRead T n v k).comp
        ((multiChildShellIntoFilled T n v k).comp (multiChildInnerMark T n v k)) =
          actualInnerBoundary (xor (T.sign n v k) true)))
  check ``multiChildInnerMark_pi1_injective `ActualMultiChildShellPeripheral (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      Injective (FundamentalGroup.map (multiChildInnerMark T n v k) innerPeripheralBase)))

  let owned := #[`ActualMultiChildShellSets, `ActualMultiChildShellHost, `ActualMultiChildShellPeripheral]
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
      (`DepthDesignContract, ``stdPath_succ),
      (`DepthTubes, ``disjoint_stdPath),
      (`DesignComponents, ``ActualDesignComponents.std_child_interior),
      (`DesignDatum, ``stdPattern_eq_chart),
      (`DesignOpenCharts, ``childHomeo_toPair),
      (`DesignOpenCharts, ``clampB_of_le),
      (`ActualUnaryShellRadialGuard, ``signedTubeParam₀_strict_ambient),
      (`ActualWhiteheadInnerPeripheralInjective, ``actualInnerBoundary_pi1_injective)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualMultiChildShellAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms filledChildShell_eq_union_siblings
#print axioms retractFilledChildShellToSelectedHost_leftInverse
#print axioms multiChildInnerMark_pi1_injective

end Poincare4D.ActualFrontier
