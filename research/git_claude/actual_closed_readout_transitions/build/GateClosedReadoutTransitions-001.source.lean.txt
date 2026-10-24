import ClosedReadoutTransitions
import ClosedReadoutTransitionsRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-READOUT-TRANSITIONS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedReadoutTransitionsTarget` and `ClosedReadoutTransitionsRaw`, the proof `ClosedReadoutTransitions`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a missing sealed supplier, or a non-canonical import outside the 51-module sealed whitelist.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `change`/`flip`;
  - root's `PhysicalReadout`;
  - my sealed `portTransition`/`portTransitionInv` and their `equality_clause`, smoothness, inverse and derivative
    laws;
  - the canonical `isClosedEmbedding_localsInclusion`/`outsideInclusion`;
  - `localChange` and `isClosed_eq`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: global smoothness across seams, chart-overlap regularity, Stage PS, K4, DET. -/

#print axioms Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedReadoutTransitionsGate
open Poincare4D.ActualClosedReadoutTransitionsNext
open Poincare4D.ActualClosedReadoutTransitionsProof (closedReadoutTransitionsTarget_holds)

example : closedReadoutTransitionsTarget.{0} := closedReadoutTransitionsTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedReadoutTransitions : closedReadoutTransitionsTarget.{0} := closedReadoutTransitionsTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw.{0} closedReadoutTransitionsTarget_holds

end Poincare4D.ActualClosedReadoutTransitionsGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedReadoutTransitionsTarget, `ClosedReadoutTransitionsRaw,
    `ClosedReadoutTransitions, `GateClosedReadoutTransitions]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateClosedReadoutTransitions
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
  let root := `Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds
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
  -- required sealed suppliers ARE imported
  for m in [`RegularBoundaryTarget, `ClosedPortTransitions, `ClosedPortTransitionsTarget] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\t{m}"
  -- EXACT whitelist of non-canonical imports (the sealed transitive closure), all pinned with matching receipts
  let canonRoots : Array Name := #[`Mathlib, `Poincare4D, `DifferentialGeometry, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  let whitelist : Array Name := #[`BoundaryInverse, `BoundaryInverseRaw, `BoundaryInverseTarget, `BoundaryPieceCoordinates, `BoundaryPieceImmersionMain, `BoundaryPieceImmersionTarget, `BoundaryPieceRadial, `BoundarySmoothPiecesCells, `BoundarySmoothPiecesMain, `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesTarget, `ClosedNormalSeamTarget, `ClosedPortTransitions, `ClosedPortTransitionsTarget, `ClosedSeamHalfspaceTarget, `ConcaveCoordinateRank, `ConcaveCoverage, `ConcaveCoverageTarget, `ConcaveExtensionRank, `ConcaveGeometry, `ConcaveParameters, `CornerExtensionRank, `CornerPLCoordinates, `CornerPolarRank, `CorrectedMarkSmoothLift, `CorrectedMarkSmoothLiftTarget, `CorrectedSeamImmersionMain, `CorrectedSeamImmersionTarget, `CorrectedSeamSmoothPieces, `CorrectedSeamSmoothPiecesTarget, `FiniteBoundaryRegularCover, `FiniteConcaveCollarMain, `FiniteConcaveCollarTarget, `FiniteOuterCornerGeometry, `FiniteOuterCornerMain, `FiniteOuterCornerTarget, `OutsideDifferential, `OutsideJacobian, `OutsideSheetGeometry, `OutsideSheetMain, `OutsideSheetParameters, `OutsideSheetRank, `OutsideSheetTarget, `OutsideStripMain, `OutsideStripTarget, `RegularBoundaryTarget, `SeamChildImmersion, `SeamCornerLocus, `SeamCornerLocusTarget, `SeamParameters, `SeamParentImmersion]
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      unless whitelist.contains m do throwError "Non-canonical import outside the sealed whitelist: {m}"
      noncanon := noncanon + 1
  liftIO <| IO.println s!"NONCANONICAL-IMPORTS\t{noncanon}\tall in the sealed whitelist"
  for m in [`RegularBoundaryMain, `RegularBoundaryCoordinates, `RegularBoundaryFamilies, `RegularBoundarySeam,
      `AuditRegularBoundary, `ClosedNormalSeam, `ClosedSeamHalfspace, `FiniteInteriorSmoothMain] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualClosedReadoutTransitionsNext.change,
    `Poincare4D.ActualClosedReadoutTransitionsNext.flip,
    `Poincare4D.ActualFiniteRegularBoundaryAtlas.PhysicalReadout,
    `Poincare4D.ActualClosedPortTransitionsNext.portTransition,
    `Poincare4D.ActualClosedPortTransitionsNext.portTransitionInv,
    `Poincare4D.ActualClosedPortTransitionsProof.equality_clause,
    `Poincare4D.ActualClosedPortTransitionsProof.contDiff_portTransition,
    `Poincare4D.ActualClosedPortTransitionsProof.contDiff_portTransitionInv,
    `Poincare4D.ActualClosedPortTransitionsProof.portTransition_leftInverse,
    `Poincare4D.ActualClosedPortTransitionsProof.portTransition_rightInverse,
    `Poincare4D.ActualClosedPortTransitionsProof.injective_fderiv_portTransition,
    `Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_localsInclusion,
    `Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion,
    `Poincare4D.PlumbingOrientationTransitions.localChange,
    `isClosed_eq]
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
  for n in (closureOf `Poincare4D.ActualClosedReadoutTransitionsNext.closedReadoutTransitionsTarget).toList do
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
      | none => `GateClosedReadoutTransitions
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
