import StageNegativeCorner
import StageNegativeCornerRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-NEGATIVE-CORNER.

It audits ALL declarations of the owned modules (the frozen `StageNegativeCornerTarget` and `StageNegativeCornerRaw`,
the proof `StageNegativeCorner`, this gate).

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The producer closure USES root's literal `positiveBoundary`/`negativeFace`/`stageRootMark`, root's PROVED block corner,
  my open off-seam patch and classification (`4f238add9`), `explicit_ne_corrected`, and the canonical adjacent-block
  relation.
- It AVOIDS the MC presentation's `corner_eq` field and the MC target; root's live `StageMappingCylinderGeometry` is
  not imported.
- Collaring-type names: exact upstream check (only via canonical `nodeBlock`; none in the frozen target; none
  referenced directly by owned declarations).

NOT claimed: full MC, smooth/Kirby structure, Lemma 4.3, DET, the product. -/

#print axioms Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageNegativeCornerGate
open Poincare4D.ActualStageNegativeCornerNext
open Poincare4D.ActualStageNegativeCornerProof (stageNegativeCornerTarget_holds)

example : stageNegativeCornerTarget := stageNegativeCornerTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stageNegativeCorner : stageNegativeCornerTarget := stageNegativeCornerTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stageNegativeCornerTarget_holds

end Poincare4D.ActualStageNegativeCornerGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`StageNegativeCornerTarget, `StageNegativeCornerRaw, `StageNegativeCorner,
    `GateStageNegativeCorner]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateStageNegativeCorner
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
  let root := `Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds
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
  -- root's live, unfrozen MC geometry module is NOT imported; the MC presentation is not used
  for m in [`StageMappingCylinderGeometry] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let forbidden : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.StageMappingCylinderPresentation.corner_eq,
    `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualFiniteStageMappingCylinder.negativeFace,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageRootMark,
    `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_boundary_iff,
    `Poincare4D.ActualFiniteStageOffSeam.isOpen_offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_subset_range,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualStageRetainedBoundary.explicit_ne_corrected,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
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
  for t in [`Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget] do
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
      | none => `GateStageNegativeCorner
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
