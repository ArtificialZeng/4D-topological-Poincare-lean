import TerminalRayBlockInterior
import TerminalRayBlockInteriorRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalRayBlockInteriorTarget` and `TerminalRayBlockInteriorRaw`, the proof `TerminalRayBlockInterior`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an import that is not canonical, owned, or on the EXACT whitelist of 141 sealed modules (root 7f21f0039's
  transitive chain);
- use of the Stage retained-boundary law of root 9d285a504.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's `original_halves`, `localPhysicalRay_formula`, `outsideExtension_agrees` and `original_stage_ray`;
  - the canonical `FiniteKinkBoundary` membership/boundary iff lemmas;
  - `translation_norm_lt_outer` and `exists_chartMap`;
  - the original `homotopyFun`, `coreCircle`, `actualRay` and `shadow`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: compact parameter / chart refinement (root), changed `C_j` arcs, localization, framing, Whitney, DET. -/

#print axioms Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalRayBlockInteriorGate
open Poincare4D.ActualTerminalRayBlockInteriorNext
open Poincare4D.ActualTerminalRayBlockInteriorProof (terminalRayBlockInteriorTarget_holds)

example : terminalRayBlockInteriorTarget := terminalRayBlockInteriorTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalRayBlockInterior : terminalRayBlockInteriorTarget := terminalRayBlockInteriorTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalRayBlockInteriorTarget_holds

end Poincare4D.ActualTerminalRayBlockInteriorGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TerminalRayBlockInteriorTarget, `TerminalRayBlockInteriorRaw,
    `TerminalRayBlockInterior, `GateTerminalRayBlockInterior]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTerminalRayBlockInterior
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
  let root := `Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds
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
  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core), the owned modules, and the EXACT sealed whitelist
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  -- the 141 sealed non-canonical modules of root 7f21f0039's transitive chain (incl. my own sealed scopes)
  let whitelist : Array Name := #[
    `ActualAttachingTubeChart, `ActualAttachingTubeConsumer, `ActualAttachingTubeMain, `ActualAttachingTubeRadial,
    `ActualAttachingTubeRadius, `ActualAttachingTubeTarget, `ActualKinkyCornerCore, `ActualKinkyCornerTarget,
    `AttachingCoreNDRChart, `AttachingCoreNDRConsumer, `AttachingCoreNDRCoordinates, `AttachingCoreNDRData,
    `AttachingCoreNDRGlobal, `AttachingCoreNDRMain, `AttachingCoreNDRTarget, `BlockPortCollapseTarget,
    `BoundarySmoothPiecesCells, `BoundarySmoothPiecesMain, `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesTarget,
    `CorrectedBoundaryCore, `CorrectedBoundaryTarget, `CorrectedColimit, `CorrectedFiniteConsumers,
    `CorrectedFiniteStagesCore, `CorrectedFiniteStagesTarget, `CorrectedStageSystem, `CorrectedWindowComparison,
    `ExteriorPortRays, `ExteriorPortRaysTarget, `FiberedCollapseCore, `FiberedCollapseMark,
    `FiberedCollapseTarget, `GlobalPortCylinder, `GlobalPortCylinderRaw, `GlobalPortCylinderTarget,
    `GlobalPortNegative, `GlobalPortNegativeTarget, `GlobalPortRayAnnulus, `GlobalPortRayGeometry,
    `GlobalPortRayGlue, `GlobalPortRayPositive, `GlobalPortRayTarget, `GlobalPortRelative,
    `GlobalPortRelativeTarget, `KinkyBlockCylinderBoundary, `KinkyBlockCylinderCoreSets, `KinkyBlockCylinderDescent,
    `KinkyBlockCylinderInjection, `KinkyBlockCylinderMain, `KinkyBlockCylinderMap, `KinkyBlockCylinderNegative,
    `KinkyBlockCylinderPositive, `KinkyBlockCylinderTarget, `MultiportAnnular, `MultiportAnnularTarget,
    `MultiportBlockTarget, `MultiportNDRAssembly, `MultiportNDRGeometry, `MultiportNDRPorts,
    `MultiportNDRTarget, `OriginalPortRay, `OriginalPortRayAllPorts, `OriginalPortRayAvoidance,
    `OriginalPortRayBoundary, `OriginalPortRayEnds, `OriginalPortRayNegative, `OriginalPortRayPositive,
    `OriginalPortRayRaw, `OutsideCylinderCore, `OutsideCylinderPorts, `OutsideCylinderTarget,
    `ParametricPortSeam, `ParametricPortSeamTarget, `ParentPortBoundary, `ParentPortCollarTarget,
    `PlumbingCylinderHomeomorph, `PlumbingCylinderModel, `PlumbingCylinderRadii, `PlumbingCylinderSigned,
    `PlumbingCylinderTarget, `PlumbingCylinderTrajectory, `PortPositiveRetiming, `PortPositiveRetimingTarget,
    `PortRaySquare, `PortRaySquareHomeomorph, `PositiveSeamReconstruction, `PositiveSeamReconstructionTarget,
    `ReembeddingCoreConsistency, `ReembeddingCoreTarget, `RelativeCylinderTarget, `StageAnnularShadow,
    `StageBoundaryLayersMain, `StageBoundaryLayersRaw, `StageBoundaryLayersTarget, `StageConnectingGeometry,
    `StageConnectingMain, `StageConnectingTarget, `StageConnectorEmbedding, `StageLayerGeometry,
    `StageMappingCylinderGeometry, `StageMappingCylinderMain, `StageMappingCylinderRaw, `StageMappingCylinderRays,
    `StageMappingCylinderTarget, `StageNegativeCorner, `StageNegativeCornerTarget, `StageOffSeam,
    `StagePositiveBlockCover, `StagePositiveBlockCoverTarget, `StagePositiveInjection, `StagePositiveInjectionTarget,
    `StagePositiveSuccessor, `StagePositiveSuccessorTarget, `StageRayAway, `StageRayCover,
    `StageRayNegative, `StageRayOverlap, `StageRayPasting, `StageRayPieces,
    `StageRaySeam, `StageRaySpine, `StageRetainedBoundaryCore, `StageRetainedBoundaryLocal,
    `StageRetainedBoundaryMain, `StageRetainedBoundaryRawType, `StageRetainedBoundaryTarget, `StageSpineSeam,
    `StageStarTarget, `StageSuccessorGeometry, `StageSuccessorTarget, `StageTwoCoreEmbedding,
    `TerminalAnnularShadowsMain, `TerminalAnnularShadowsTarget, `TerminalAttachingCircles, `TerminalAttachingCirclesTarget,
    `TerminalShadowSmoothGeometry, `TerminalShadowSmoothLocal, `TerminalShadowSmoothMain, `TerminalShadowSmoothRaw,
    `TerminalShadowSmoothTarget]
  for m in whitelist do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
  liftIO <| IO.println s!"IMPORTED-SEALED\t{whitelist.size}"
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot do
      noncanon := noncanon + 1
      unless owned.contains m || whitelist.contains m do
        throwError "Non-canonical import outside the exact whitelist: {m}"
  liftIO <| IO.println s!"IMPORTS\tcanonical + owned + exact sealed whitelist; noncanonical={noncanon}"
  for m in [`NormalProductBoundaryMain, `AuditTerminalShadowSmooth, `SupportedTranslationMain, `CutoffIsotopyMain, `FiniteChartAvoidanceMain, `GateTerminalAttachingCircles] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualTerminalShadowSmoothPieces.original_halves,
    `Poincare4D.ActualTerminalShadowSmoothPieces.localPhysicalRay_formula,
    `Poincare4D.ActualTerminalShadowSmoothPieces.outsideExtension_agrees,
    `Poincare4D.ActualTerminalShadowSmoothPieces.original_stage_ray,
    `Poincare4D.FiniteKinkBoundary.localInclusion_mem_iff,
    `Poincare4D.FiniteKinkBoundary.localBoundary_iff,
    `Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff,
    `Poincare4D.FiniteKinkBoundary.outsideBoundary_iff,
    `Poincare4D.FiniteKinkBoundary.boundarySet,
    `Poincare4D.FiniteKinkGeneratorTubes.translation_norm_lt_outer,
    `Poincare4D.FiniteOrientationTransitions.exists_chartMap,
    `Poincare4D.FiniteOrientationTransitions.chartMap,
    `Poincare4D.FiniteKinkRetraction.homotopyFun,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coreCircle,
    `Poincare4D.ActualFiniteStageRays.actualRay,
    `Poincare4D.ActualStageBoundaryLayers.shadow,
    `Set.Icc.coe_convexComb]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- the block law is NOT inferred from root 9d285a504's Stage retained-boundary law
  for r in [`Poincare4D.ActualNormalProductBoundary.ray_retained_iff,
      `Poincare4D.ActualNormalProductBoundary.originalProduct_retained_iff] do
    if seen.contains r then throwError "The producer uses the Stage retained-boundary law: {r}"
    liftIO <| IO.println s!"NOT-USED\t{r}"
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
  for n in (closureOf `Poincare4D.ActualTerminalRayBlockInteriorNext.terminalRayBlockInteriorTarget).toList do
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
      | none => `GateTerminalRayBlockInterior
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
