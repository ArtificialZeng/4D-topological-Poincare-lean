import StageBlockIsotopy
import StageBlockIsotopyRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-BLOCK-ISOTOPY.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StageBlockIsotopyTarget` and `StageBlockIsotopyRaw`, the proof `StageBlockIsotopy` (with `exact_consumer` and
`expanded_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my `StageOffSeam` classification: `same_level`/`adjacent_level`/`far_levels`/`nodeBlock_eq_of_stage`,
    `exists_block` and `otherBlocks` with `isClosed_otherBlocks`/`mem_otherBlocks`;
  - the original seam law `adjacent_block_equal_iff`, with `explicitAttachMap_mem_boundary` and root's
    `corrected_mem_boundary`;
  - root's `stageBlock_mem_iff`, `isClosedEmbedding_stageBlock`/`injective_stageBlock`;
  - Mathlib `ContinuousOn.union_of_isClosed`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
changed `C_j`, Casson moves, framing, 4.3, DET. -/

#print axioms Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds
#print axioms Poincare4D.ActualStageBlockIsotopyProof.expanded_consumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBlockIsotopyGate
open Poincare4D.ActualStageBlockIsotopyNext
open Poincare4D.ActualStageBlockIsotopyProof (stageBlockIsotopyTarget_holds)

example : stageBlockIsotopyTarget := stageBlockIsotopyTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stageBlockIsotopy : stageBlockIsotopyTarget := stageBlockIsotopyTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stageBlockIsotopyTarget_holds

end Poincare4D.ActualStageBlockIsotopyGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StageBlockIsotopyTarget, `StageBlockIsotopyRaw,
    `StageBlockIsotopy, `GateStageBlockIsotopy]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStageBlockIsotopy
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
  let root := `Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds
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
  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[`Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.ActualFiniteStageOffSeam.exists_block,
    `Poincare4D.ActualFiniteStageOffSeam.otherBlocks,
    `Poincare4D.ActualFiniteStageOffSeam.isClosed_otherBlocks,
    `Poincare4D.ActualFiniteStageOffSeam.mem_otherBlocks,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap_mem_boundary,
    `Poincare4D.ActualStageRetainedBoundary.corrected_mem_boundary,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.ActualCorrectedInfiniteCasson.injective_stageBlock,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
    `ContinuousOn.union_of_isClosed]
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
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStageBlockIsotopyNext.stageBlockIsotopyTarget).toList do
    if suspicious n then
      unless viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\t{tgtUp}\tall via canonical nodeBlock"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStageBlockIsotopy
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
