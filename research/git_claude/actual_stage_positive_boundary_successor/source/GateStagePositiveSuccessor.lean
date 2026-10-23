import StagePositiveSuccessor
import StagePositiveSuccessorRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StagePositiveSuccessorTarget` and `StagePositiveSuccessorRaw`, the proof `StagePositiveSuccessor`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES root's literal `positiveBoundary`, `nextAttach`, `stageMap` and the block positive boundary; my
  all-height corner and open root patch; root's block corner, retained-boundary laws and `surjective_fold`; the
  closed embeddings.
- It AVOIDS the MC presentation and target, and root's live MC/ray modules are not imported.
- Collaring-type names: exact upstream check (only via canonical `nodeBlock`).

NOT claimed: rays, full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET, the product. -/

#print axioms Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveSuccessorGate
open Poincare4D.ActualStagePositiveSuccessorNext
open Poincare4D.ActualStagePositiveSuccessorProof (stagePositiveSuccessorTarget_holds)

example : stagePositiveSuccessorTarget := stagePositiveSuccessorTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stagePositiveSuccessor : stagePositiveSuccessorTarget := stagePositiveSuccessorTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stagePositiveSuccessorTarget_holds

end Poincare4D.ActualStagePositiveSuccessorGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StagePositiveSuccessorTarget, `StagePositiveSuccessorRaw,
    `StagePositiveSuccessor, `GateStagePositiveSuccessor]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStagePositiveSuccessor
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let root := `Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds
  unless env.contains root do throwError "Missing producer"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        -- the kernel already rejects unsafe constants in theorems; `implemented_by` there is core compiler data
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- root's live, unfrozen MC / ray modules are NOT imported; no MC presentation is used
  for m in [`StageMappingCylinderGeometry, `StageMappingCylinderRays, `MappingCylinderTransport,
      `StageMappingCylinderCheckpoint, `StageMappingCylinderSuccessorSpine, `StageMappingCylinderZero,
      `StageMappingCylinderZeroGeometry] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let forbidden : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.StageMappingCylinderPresentation.corner_eq,
    `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualStageSuccessorAdjunction.nextAttach,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageMap,
    `Poincare4D.ActualReembeddingContract.positiveBoundary,
    `Poincare4D.ActualStageNegativeCornerProof.rootMark_mem_positiveBoundary_iff,
    `Poincare4D.ActualStageNegativeCornerProof.block_rim_iff,
    `Poincare4D.ActualStageNegativeCornerProof.rootMark_mem_offSeamSet,
    `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.ActualStageRetainedBoundary.isClosed_retainedStageBoundary,
    `Poincare4D.ActualStageRetainedBoundary.explicit_mem_keptParent_other_count_iff,
    `Poincare4D.ActualStageRetainedBoundary.explicit_ne_corrected,
    `Poincare4D.ActualStageSuccessorAdjunction.surjective_fold,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageMap,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- collaring-type names: allowed ONLY through the canonical original tree realization `nodeBlock`
  let suspicious (n : Name) : Bool :=
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1
  let closureOf (r : Name) : Std.HashSet Name := Id.run do
    let mut s : Std.HashSet Name := {}
    let mut st : Array Name := #[r]
    while !st.isEmpty do
      let n := st.back!
      st := st.pop
      unless s.contains n do
        s := s.insert n
        match env.find? n with
        | some ci =>
          let vals : Array Expr := match ci with
            | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
          for e in vals.push ci.type do
            for m in e.getUsedConstants do
              unless s.contains m do st := st.push m
        | none => pure ()
    return s
  for t in [`Poincare4D.ActualStagePositiveSuccessorNext.oldPositiveCut,
      `Poincare4D.ActualStagePositiveSuccessorNext.newOpenMarks] do
    for n in (closureOf t).toList do
      if suspicious n then throwError "Collaring-type name in an OWNED target definition closure: {n}"
  let viaStageMap := closureOf `Poincare4D.ActualCorrectedInfiniteCasson.stageMap
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStagePositiveSuccessorNext.stagePositiveSuccessorTarget).toList do
    if suspicious n then
      unless viaStageMap.contains n && viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via original stageMap/nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\t{tgtUp}\tall via original stageMap and canonical nodeBlock; owned defs: 0"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStagePositiveSuccessor
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
