import ClosedNormalSeam
import ClosedNormalSeamRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-NORMAL-SEAM.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedNormalSeamTarget` and `ClosedNormalSeamRaw`, the proof `ClosedNormalSeam`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an imported non-canonical module (root's concave, seam-rank, boundary-piece, interior-atlas, collar or
  boundary-layer scopes, or my other scopes);
- a STRICT openness result (`isOpen_source`, `isOpenMap_seamMap`, `isOpenEmbedding_seamMap`) in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen closed source and maps;
  - the canonical `tubeMap` and its realization and port lemmas;
  - the strict and boundary `seamMap`s;
  - the single-kink and finite boundary predicates;
  - the SAME `FiniteKinkGeneratorTubes` common quotient (`commonRangeHomeomorph`, `oldMap`/`actualMap` and their
    open embeddings and formulas);
  - `isOpen_induced_iff`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: full Stage PS, framing, DET, infinite Casson. -/

#print axioms Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedNormalSeamGate
open Poincare4D.ActualClosedNormalSeamNext
open Poincare4D.ActualClosedNormalSeamProof (closedNormalSeamTarget_holds)

example : closedNormalSeamTarget := closedNormalSeamTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedNormalSeam : closedNormalSeamTarget := closedNormalSeamTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedNormalSeamTarget_holds

end Poincare4D.ActualClosedNormalSeamGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedNormalSeamTarget, `ClosedNormalSeamRaw,
    `ClosedNormalSeam, `GateClosedNormalSeam]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateClosedNormalSeam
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
  let root := `Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds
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
  -- only canonical suppliers: root's concave, seam-rank, boundary-piece immersion, interior atlas, collar and
  -- boundary-layer scopes and my other scopes are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "SeamImmersion").length > 1 ||
        (m.toString.splitOn "SeamParameters").length > 1 || (m.toString.splitOn "SeamParentImmersion").length > 1 ||
        (m.toString.splitOn "SeamChildImmersion").length > 1 || (m.toString.splitOn "BoundaryPiece").length > 1 ||
        (m.toString.splitOn "CorrectedSeamSmoothPieces").length > 1 ||
        (m.toString.splitOn "ClosedPortTransitions").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported non-canonical module: {m}"
  for m in [`ConcaveCoverage, `FiniteConcaveCollarMain, `CorrectedSeamImmersionMain, `BoundaryPieceImmersionMain,
      `CorrectedSeamSmoothPieces, `ClosedPortTransitions, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  -- the STRICT openness results are not used: the relative openness is proved anew
  let forbidden : Array Name := #[`Poincare4D.GlobalPlumbingSeam.isOpen_source,
    `Poincare4D.GlobalPlumbingSeamOpen.isOpenMap_seamMap,
    `Poincare4D.GlobalPlumbingSeamOpen.isOpenEmbedding_seamMap]
  for r in forbidden do
    if seen.contains r then throwError "The producer uses the strict openness result {r}"
    liftIO <| IO.println s!"NOT-USED\t{r}"
  let required : Array Name := #[`Poincare4D.ActualClosedNormalSeamNext.closedSource,
    `Poincare4D.ActualClosedNormalSeamNext.closedSeamMap,
    `Poincare4D.ActualClosedNormalSeamNext.finiteClosedSeamMap,
    `Poincare4D.ActualClosedNormalSeamNext.lowTube,
    `Poincare4D.ActualClosedNormalSeamNext.highOutside,
    `Poincare4D.ActualClosedNormalSeamNext.highCorridor,
    `Poincare4D.GlobalPlumbingSeam.tubeMap,
    `Poincare4D.GlobalPlumbingSeam.tubeMap_realization,
    `Poincare4D.GlobalPlumbingSeam.tubeMap_eq_port,
    `Poincare4D.GlobalPlumbingSeam.injective_tubeMap,
    `Poincare4D.GlobalPlumbingSeam.localPorts_realization,
    `Poincare4D.GlobalPlumbingSeam.seamMap,
    `Poincare4D.GlobalPlumbingSeam.seamMap_low,
    `Poincare4D.GlobalPlumbingSeam.seamMap_high,
    `Poincare4D.GlobalPlumbingBoundarySeam.seamMap,
    `Poincare4D.GlobalPlumbingBoundarySeam.seamMap_low,
    `Poincare4D.GlobalPlumbingBoundarySeam.seamMap_high,
    `Poincare4D.GlobalPlumbingBoundarySeam.boundarySeamMap,
    `Poincare4D.GlobalSelfPlumbing.innerPort_coherence,
    `Poincare4D.GlobalSelfPlumbing.localInclusion,
    `Poincare4D.GlobalSelfPlumbing.outsideInclusion,
    `DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff,
    `DifferentialGeometry.Topology.isQuotientMap_adjunctionMk,
    `Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph,
    `Poincare4D.PlumbingOrientationTransitions.localChange,
    `Poincare4D.GlobalPlumbingBoundaryDefs.boundarySet,
    `Poincare4D.GlobalPlumbingBoundaryDefs.localInclusion_mem_iff,
    `Poincare4D.GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,
    `Poincare4D.FiniteKinkBoundary.boundarySet,
    `Poincare4D.FiniteKinkBoundary.localInclusion_mem_iff,
    `Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff,
    `Poincare4D.FiniteOrientationTransitions.commonRangeHomeomorph,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap,
    `Poincare4D.FiniteKinkGeneratorTubes.actualMap,
    `Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap,
    `Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap_local,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside,
    `Poincare4D.FiniteKinkGeneratorTubes.local_mem_oldMap,
    `Poincare4D.FiniteKinkGeneratorTubes.outside_mem_oldMap,
    `Poincare4D.FiniteKinkGeneratorTubes.translatedOutside,
    `Poincare4D.FiniteKinkGeneratorTubes.translation_hole,
    `Poincare4D.FiniteKinkPlumbing.localInclusion,
    `Poincare4D.FiniteKinkPlumbing.outsideInclusion,
    `Poincare4D.FiniteKinkPorts.outsidePort,
    `DifferentialGeometry.Topology.adjunction_coherence,
    `isOpen_induced_iff]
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
  for n in (closureOf `Poincare4D.ActualClosedNormalSeamNext.closedNormalSeamTarget).toList do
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
      | none => `GateClosedNormalSeam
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
