import ClosedSeamHalfspace
import ClosedSeamHalfspaceRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedSeamHalfspaceTarget` and `ClosedSeamHalfspaceRaw`, the proof `ClosedSeamHalfspace`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a missing sealed supplier, or an excluded module.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen chart objects;
  - my sealed closed-normal seam laws;
  - root's sheet map `physical` with its `physical_contDiff` and GLOBAL `physical_derivative_kernel`;
  - the canonical `radialWindow`/`phaseWindow_coe`, `tubeMap_realization` and `localChange`;
  - the finite boundary set, the port inclusions, `comp_fderiv`, `fderiv_add_const` and
    `Complex.norm_mul_exp_arg_mul_I`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: quotient differentiability, Stage PS, framing, DET. -/

#print axioms Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedSeamHalfspaceGate
open Poincare4D.ActualClosedSeamHalfspaceNext
open Poincare4D.ActualClosedSeamHalfspaceProof (closedSeamHalfspaceTarget_holds)

example : closedSeamHalfspaceTarget := closedSeamHalfspaceTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedSeamHalfspace : closedSeamHalfspaceTarget := closedSeamHalfspaceTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedSeamHalfspaceTarget_holds

end Poincare4D.ActualClosedSeamHalfspaceGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedSeamHalfspaceTarget, `ClosedSeamHalfspaceRaw,
    `ClosedSeamHalfspace, `GateClosedSeamHalfspace]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateClosedSeamHalfspace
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
  let root := `Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds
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
  for m in [`ClosedNormalSeam, `ClosedNormalSeamTarget, `OutsideSheetTarget, `OutsideSheetRank] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\t{m}"
  -- EXACT whitelist of non-canonical imports: the sealed transitive closure of my closed-normal seam and root's
  -- OutsideSheetTarget/Rank (root's outer-corner -> seam-immersion chain and my earlier sealed scopes); every one is
  -- pinned with a matching receipt in SUPPLIER_PINS.json
  let canonRoots : Array Name := #[`Mathlib, `Poincare4D, `DifferentialGeometry, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  let whitelist : Array Name := #[`BoundaryPieceCoordinates, `BoundaryPieceImmersionMain, `BoundaryPieceImmersionTarget, `BoundaryPieceRadial, `BoundarySmoothPiecesCells, `BoundarySmoothPiecesMain, `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesTarget, `ClosedNormalSeam, `ClosedNormalSeamTarget, `CornerExtensionRank, `CornerPLCoordinates, `CornerPolarRank, `CorrectedMarkSmoothLift, `CorrectedMarkSmoothLiftTarget, `CorrectedSeamImmersionMain, `CorrectedSeamImmersionTarget, `CorrectedSeamSmoothPieces, `CorrectedSeamSmoothPiecesTarget, `FiniteOuterCornerGeometry, `FiniteOuterCornerMain, `FiniteOuterCornerTarget, `OutsideDifferential, `OutsideJacobian, `OutsideSheetRank, `OutsideSheetTarget, `OutsideStripMain, `OutsideStripTarget, `SeamChildImmersion, `SeamCornerLocus, `SeamCornerLocusTarget, `SeamParameters, `SeamParentImmersion]
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      unless whitelist.contains m do throwError "Non-canonical import outside the sealed whitelist: {m}"
      noncanon := noncanon + 1
    if (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "FiniteBoundaryRegularCover").length > 1 ||
        (m.toString.splitOn "OutsideSheetMain").length > 1 || (m.toString.splitOn "ClosedPortTransitions").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported module: {m}"
  liftIO <| IO.println s!"NONCANONICAL-IMPORTS\t{noncanon}\tall in the sealed whitelist"
  for m in [`ConcaveCoverage, `FiniteConcaveCollarMain, `FiniteBoundaryRegularCover, `OutsideSheetMain,
      `ClosedPortTransitions, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualClosedSeamHalfspaceNext.domain,
    `Poincare4D.ActualClosedSeamHalfspaceNext.zOf,
    `Poincare4D.ActualClosedSeamHalfspaceNext.wOf,
    `Poincare4D.ActualClosedSeamHalfspaceNext.seamPair,
    `Poincare4D.ActualClosedSeamHalfspaceNext.chartPoint,
    `Poincare4D.ActualClosedSeamHalfspaceNext.halfspaceChart,
    `Poincare4D.ActualClosedSeamHalfspaceNext.lowPhysical,
    `Poincare4D.ActualClosedSeamHalfspaceNext.highPhysical,
    `Poincare4D.ActualClosedNormalSeamNext.closedSource,
    `Poincare4D.ActualClosedNormalSeamNext.finiteClosedSeamMap,
    `Poincare4D.ActualClosedNormalSeamProof.isOpenEmbedding_finiteClosedSeamMap,
    `Poincare4D.ActualClosedNormalSeamProof.finite_mem_boundary_iff,
    `Poincare4D.ActualClosedNormalSeamProof.finite_port,
    `Poincare4D.ActualClosedNormalSeamProof.finite_low,
    `Poincare4D.ActualClosedNormalSeamProof.finite_high,
    `Poincare4D.ActualClosedNormalSeamProof.finite_high_coordinates,
    `Poincare4D.ActualClosedNormalSeamProof.portPoint,
    `Poincare4D.ActualFiniteOutsideSheetPS.raw,
    `Poincare4D.ActualFiniteOutsideSheetPS.physical,
    `Poincare4D.ActualFiniteOutsideSheetPS.physical_contDiff,
    `Poincare4D.ActualFiniteOutsideSheetPS.physical_derivative_kernel,
    `Poincare4D.PlumbingCorner.radialWindow,
    `Poincare4D.PlumbingCorner.isOpenEmbedding_radialWindow,
    `Poincare4D.BoundaryPhaseCoordinates.phaseWindow_coe,
    `Poincare4D.GlobalPlumbingSeam.tubeMap_realization,
    `Poincare4D.PlumbingOrientationTransitions.localChange,
    `Poincare4D.FiniteKinkBoundary.boundarySet,
    `Poincare4D.FiniteKinkPlumbing.localInclusion,
    `Poincare4D.FiniteKinkPlumbing.outsideInclusion,
    `Poincare4D.FiniteKinkPorts.outsidePort,
    `ContinuousLinearEquiv.comp_fderiv,
    `fderiv_add_const,
    `Complex.norm_mul_exp_arg_mul_I]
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
  for n in (closureOf `Poincare4D.ActualClosedSeamHalfspaceNext.closedSeamHalfspaceTarget).toList do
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
      | none => `GateClosedSeamHalfspace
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
