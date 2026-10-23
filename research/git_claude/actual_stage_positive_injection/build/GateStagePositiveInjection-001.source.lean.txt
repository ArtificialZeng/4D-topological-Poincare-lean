import StagePositiveInjection
import StagePositiveInjectionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-POSITIVE-INJECTION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StagePositiveInjectionTarget` and `StagePositiveInjectionRaw`, the proof `StagePositiveInjection`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported uncommitted
avoidance module (`StageSpineSeam*`, `StageRayAway*`).

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's sealed `actualRay`, `actualRay_local`, `piece_cover`, `localRay`, `cutLift`, `positiveLift`, `radii` and
    `globalRay_injOn_positive`;
  - my `parent_reconstruct`, `child_global_reconstruct`, `child_block_reconstruct`, `clock_unique` and
    `blockRay_inj_positive` (`71a2a46e9`);
  - the level classification (`same_level`, `adjacent_level`, `far_levels`, `nodeBlock_eq_of_stage`);
  - canonical `adjacent_block_equal_iff`, root's `complete_corrected_seam`, and closed `stageBlock`.
- Collaring-type names:
  - in the frozen target, only via root's sealed `actualRay` and canonical `nodeBlock`;
  - in the producer closure, only via `nodeBlock`;
  - no owned direct reference.

NOT claimed: avoidance, cover and negative fields (root's), the full Stage MC, infinite Casson, DET, the original
theorem. -/

#print axioms Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualStagePositiveInjectionGate
open Poincare4D.ActualStagePositiveInjectionNext
open Poincare4D.ActualStagePositiveInjectionProof (stagePositiveInjectionTarget_holds)

example : stagePositiveInjectionTarget := stagePositiveInjectionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stagePositiveInjection : stagePositiveInjectionTarget := stagePositiveInjectionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stagePositiveInjectionTarget_holds

end Poincare4D.ActualStagePositiveInjectionGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StagePositiveInjectionTarget, `StagePositiveInjectionRaw,
    `StagePositiveInjection, `GateStagePositiveInjection]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStagePositiveInjection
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
  let root := `Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds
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
  -- root's UNCOMMITTED avoidance modules are NOT imported (the sealed StageRay* modules of f6be9c053 are allowed)
  for m in moduleNames do
    if (m.toString.splitOn "StageSpineSeam").length > 1 || (m.toString.splitOn "StageRayAway").length > 1 then
      throwError "Unexpectedly imported uncommitted avoidance module: {m}"
  for m in [`StageSpineSeam, `StageRayAway] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  for m in [`StageRayPieces, `StageRayPasting, `StageRayOverlap, `StageRaySpine, `StageRaySeam] do
    unless moduleNames.contains m do throwError "Sealed root module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageRays.actualRay,
    `Poincare4D.ActualFiniteStageRays.actualRay_local,
    `Poincare4D.ActualFiniteStageRays.piece_cover,
    `Poincare4D.ActualFiniteStageRays.localRay,
    `Poincare4D.ActualFiniteStageRays.cutLift,
    `Poincare4D.ActualFiniteStageRays.positiveLift,
    `Poincare4D.ActualFiniteStageRays.radii,
    `Poincare4D.ActualGlobalPortRay.globalRay_injOn_positive,
    `Poincare4D.ActualPositiveSeamReconstructionProof.parent_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.child_global_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.child_block_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.clock_unique,
    `Poincare4D.ActualPositiveSeamReconstructionProof.blockRay_inj_positive,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock]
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
  let viaRay := closureOf `Poincare4D.ActualFiniteStageRays.actualRay
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStagePositiveInjectionNext.stagePositiveInjectionTarget).toList do
    if suspicious n then
      unless viaRay.contains n && viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via root's sealed actualRay/canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\t{tgtUp}\tall via root's sealed actualRay and canonical nodeBlock"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStagePositiveInjection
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
