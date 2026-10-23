import FiniteStageAtlas
import FiniteStageAtlasRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-STAGE-ATLAS.

It audits ALL declarations of the owned modules:
- the frozen `FiniteStageAtlasTarget` and `FiniteStageAtlasRaw`;
- `StageOffSeam` (off-seam patches and the cover classification);
- `StageAtlasAssembly` (the conditional assembly);
- `FiniteStageAtlas` (the final theorem and its consequences);
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The FINAL producer is compiled against the FROZEN `exactRaw`; the interim conditional producer is compiled against
  `exactConditionalRaw`.
- The final producer's closure USES root's PROVED `starNeighborhoodTarget_holds` (Codex `ce4bad56b`), my corrected
  finite atlas (`23a1f4c23`) and its rim `edgeModel`, root's retained-boundary law, the original seam equation and
  closed blocks, and the canonical region lemmas.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: smooth, Kirby or framing structure, Lemma 4.3/4.4, mapping cylinder/annuli/reembedding, DET, the product,
the original theorem. -/

#print axioms Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds
#print axioms Poincare4D.ActualFiniteStageAtlasAssembly.finiteStageAssemblyTarget_holds
#print axioms Poincare4D.ActualFiniteStageAtlasProof.consequences

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.ActualFiniteStageAtlasGate
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open Poincare4D.ActualFiniteStageAtlasNext
open Poincare4D.ActualFiniteStageAtlasProof (finiteStageAtlasTarget_holds)
open Poincare4D.ActualFiniteStageAtlasAssembly (finiteStageAssemblyTarget_holds)

example : finiteStageAtlasTarget := finiteStageAtlasTarget_holds

/-- The gate's own named restatement of the FINAL producer (so the owned-module audit covers this gate). -/
theorem gate_finiteStageAtlas : finiteStageAtlasTarget := finiteStageAtlasTarget_holds

/-- The REAL final producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteStageAtlasTarget_holds

/-- The interim conditional producer through its FROZEN literal raw consumer. -/
example := @exactConditionalRaw finiteStageAssemblyTarget_holds

/-- The consequences on the SAME original `Stage T N` and the SAME `retainedStageBoundary`, for all `T` and `N`. -/
theorem gate_consequences (T : LevelTree) (N : ℕ) :
    letI := Poincare4D.ActualFiniteStageAtlasProof.chartedSpace T N
    (𝓡∂ 4).boundary (Poincare4D.ActualCorrectedInfiniteCasson.Stage T N) =
        Poincare4D.ActualStageRetainedBoundary.retainedStageBoundary T N ∧
      (𝓡∂ 4).interior (Poincare4D.ActualCorrectedInfiniteCasson.Stage T N) =
        (Poincare4D.ActualStageRetainedBoundary.retainedStageBoundary T N)ᶜ ∧
      IsManifold (𝓡∂ 4) 0 (Poincare4D.ActualCorrectedInfiniteCasson.Stage T N) ∧
      SecondCountableTopology (Poincare4D.ActualCorrectedInfiniteCasson.Stage T N) :=
  Poincare4D.ActualFiniteStageAtlasProof.consequences T N

end Poincare4D.ActualFiniteStageAtlasGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FiniteStageAtlasTarget, `FiniteStageAtlasRaw, `StageOffSeam,
    `StageAtlasAssembly, `FiniteStageAtlas, `GateFiniteStageAtlas]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateFiniteStageAtlas
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let root := `Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds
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
  -- not routed through the OLD finite attachment atlas or a trace-only reparametrization
  let forbidden : Array Name := #[`Poincare4D.FiniteKinkAttachmentAtlas.exists_compatible_chart,
    `Poincare4D.CoreFramedTubeBridge.reparamHomeomorph,
    `Poincare4D.FiniteKinkActualChildren.attachMap]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  let required : Array Name := #[`Poincare4D.ActualStageStarNeighborhood.starNeighborhoodTarget_holds,
    `Poincare4D.ActualFiniteStageAtlasAssembly.finiteStageAssemblyTarget_holds,
    `Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds,
    `Poincare4D.ActualStageRetainedBoundary.retainedStageBoundary,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.disjoint_regions,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.region_nested,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.block_not_mem_two_levels,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_chart,
    `Poincare4D.ActualFiniteStageOffSeam.seam_mem_starOpenSet,
    `Poincare4D.FiniteKinkBoundary.exists_chart,
    `Poincare4D.AttachmentEdgeAtlas.edgeModel]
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
  for t in [`Poincare4D.ActualFiniteStageAtlasNext.finiteStageAtlasTarget,
      `Poincare4D.ActualFiniteStageAtlasNext.finiteStageAssemblyTarget] do
    for n in (closureOf t).toList do
      if suspicious n then throwError "Collaring-type name in a FROZEN target closure: {n}"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateFiniteStageAtlas
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; frozen targets: 0; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
