import PositiveSeamReconstruction
import PositiveSeamReconstructionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`PositiveSeamReconstructionTarget` and `PositiveSeamReconstructionRaw`, the proof `PositiveSeamReconstruction`, and
this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or ANY imported `StageRay*`
module.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my committed `radialMark` and the forward `parent_seam`/`child_block_seam`/`child_global_seam` (`29618909f`);
  - root's actual `globalRay`, `globalRay_injOn_positive` and `globalRay_time_zero_of_core`;
  - the block MC's `blockRay`, `blockRay_positive`, `positiveRay_injective` and `positiveRay_away`;
  - the original `coreBoundary_subset_core`, `allPortSpine`, `center`, `explicitAttachMap`, `correctedMark` and
    `torusBoundary`.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: the Stage positive-time injectivity (root's), the full Stage MC, framing, infinite Casson/DET/product, the
original theorem. -/

#print axioms Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPositiveSeamReconstructionGate
open Poincare4D.ActualPositiveSeamReconstructionNext
open Poincare4D.ActualPositiveSeamReconstructionProof (positiveSeamReconstructionTarget_holds)

example : positiveSeamReconstructionTarget := positiveSeamReconstructionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_positiveSeamReconstruction : positiveSeamReconstructionTarget := positiveSeamReconstructionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw positiveSeamReconstructionTarget_holds

end Poincare4D.ActualPositiveSeamReconstructionGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PositiveSeamReconstructionTarget, `PositiveSeamReconstructionRaw,
    `PositiveSeamReconstruction, `GatePositiveSeamReconstruction]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GatePositiveSeamReconstruction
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
  let root := `Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds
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
  -- root's UNCOMMITTED Stage ray drafts (actual_finite_stage_mapping_cylinder/StageRay*) are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "StageRay").length > 1 then throwError "Unexpectedly imported live draft: {m}"
  for m in [`StageRayCover, `StageRayNegative, `StageRayOverlap, `StageRayPasting, `StageRayPieces,
      `StageRaySeam, `StageRaySpine] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualParametricPortSeamNext.radialMark,
    `Poincare4D.ActualParametricPortSeamProof.parent_seam,
    `Poincare4D.ActualParametricPortSeamProof.child_block_seam,
    `Poincare4D.ActualParametricPortSeamProof.child_global_seam,
    `Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.globalRay_injOn_positive,
    `Poincare4D.ActualGlobalPortRay.globalRay_time_zero_of_core,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_positive,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away,
    `Poincare4D.ActualReembeddingContract.coreBoundary_subset_core,
    `Poincare4D.ActualMultiportCoreNDR.allPortSpine,
    `Poincare4D.ExplicitFiniteGeneratorTubes.center,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.FiniteCorrectedOuterMark.correctedMark,
    `Poincare4D.FiniteCorrectedOuterMark.torusBoundary]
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
  for t in [`Poincare4D.ActualPositiveSeamReconstructionNext.positiveSeamReconstructionTarget] do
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
      | none => `GatePositiveSeamReconstruction
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; frozen targets: 0; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
