import TerminalOpenTubes
import TerminalOpenTubesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-OPEN-TUBES.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalOpenTubesTarget` and `TerminalOpenTubesRaw`, the proof `TerminalOpenTubes`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
live positive-collar or boundary-layer scopes.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the canonical open boundary tube (`interiorBoundaryTube`, `isOpenEmbedding_interiorBoundaryTube`), `tube` and
    `disjoint_tubes`;
  - the original `stageBlock` (closed) and `originalTube_mem_positive`, and root's `localIn` and
    `originalTube_not_negative`;
  - my off-seam machinery (`offSeamSet`, `isOpen_offSeamSet`, `offSeam_subset_range`, `isOpenEmbedding_restrict`,
    `offSeam_boundary_iff`) and the level classification;
  - my `positiveBoundary_eq`, `tube_ne_rootMark` and `terminalCircle`;
  - the frozen `negativeFace` and `positiveBoundary`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: the positive Stage collar (root's), smooth/Kirby/prescribed framing, Casson moves, 4.3, CH, DET. -/

#print axioms Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalOpenTubesGate
open Poincare4D.ActualTerminalOpenTubesNext
open Poincare4D.ActualTerminalOpenTubesProof (terminalOpenTubesTarget_holds)

example : terminalOpenTubesTarget := terminalOpenTubesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalOpenTubes : terminalOpenTubesTarget := terminalOpenTubesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalOpenTubesTarget_holds

end Poincare4D.ActualTerminalOpenTubesGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TerminalOpenTubesTarget, `TerminalOpenTubesRaw,
    `TerminalOpenTubes, `GateTerminalOpenTubes]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTerminalOpenTubes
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
  let root := `Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds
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
  -- root's live positive Stage collar and its boundary-layer scope are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "PositiveStageCollar").length > 1 || (m.toString.splitOn "StageBoundaryLayers").length > 1 ||
        (m.toString.splitOn "StageLayerGeometry").length > 1 || (m.toString.splitOn "StageAnnularShadow").length > 1 then
      throwError "Unexpectedly imported live/boundary-layer module: {m}"
  for m in [`PositiveStageCollarTarget, `PositiveStageCollarMain, `StageBoundaryLayersMain, `StageAnnularShadow] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.interiorBoundaryTube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.tube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.disjoint_tubes,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.ActualAttachingCoreNDR.originalTube_mem_positive,
    `Poincare4D.ActualFiniteStageRays.localIn,
    `Poincare4D.ActualFiniteStageRays.originalTube_not_negative,
    `Poincare4D.ActualFiniteStageOffSeam.offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.isOpen_offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_subset_range,
    `Poincare4D.ActualFiniteStageOffSeam.isOpenEmbedding_restrict,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_boundary_iff,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualStagePositiveSuccessorProof.positiveBoundary_eq,
    `Poincare4D.ActualTerminalAttachingCirclesProof.tube_ne_rootMark,
    `Poincare4D.ActualTerminalAttachingCirclesProof.terminalCircle,
    `Poincare4D.ActualFiniteStageMappingCylinder.negativeFace,
    `Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary]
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
  for n in (closureOf `Poincare4D.ActualTerminalOpenTubesNext.terminalOpenTubesTarget).toList do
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
      | none => `GateTerminalOpenTubes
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
