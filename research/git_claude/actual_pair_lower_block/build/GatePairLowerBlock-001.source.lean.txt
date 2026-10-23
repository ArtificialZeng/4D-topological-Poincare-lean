import PairLowerBlockRetains
import PairLowerBlockRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2).

It audits ALL declarations of the owned modules:
- the frozen `PairLowerBlockTarget` and `PairLowerBlockRaw`;
- the whole3⁺ replay `Whole3RetainedTarget` / `Whole3Retained`, and the tools `PairLowerBlockTools`;
- the proof `PairLowerBlock` and the expanded consumer `PairLowerBlockRetains`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_lower_attaching_configuration`: the LB-2 target projects back onto LB-1's frozen target by dropping ONLY
  the two retained `H₂` laws and the new conjunct, so LB-1 is extended, not weakened.
- The producer's closure USES the whole3⁺ replay, strong N3, DG invariance of domain and ONE original band transport.
  It AVOIDS every N5-discharging producer. The T1, whole3 and LB-1 theorems are ABSENT: all three are replayed.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: `cp3`, cancellation, the product. -/

#print axioms Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualPairLowerBlockGate
open Poincare4D.ActualPairLowerBlockNext
open Poincare4D.ActualPairLowerBlockProof (pairLowerBlockTarget_holds)

example : pairLowerBlockTarget := pairLowerBlockTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_pairLowerBlock : pairLowerBlockTarget := pairLowerBlockTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw pairLowerBlockTarget_holds

end Poincare4D.ActualPairLowerBlockGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PairLowerBlockTarget, `PairLowerBlockRaw, `Whole3RetainedTarget, `Whole3Retained,
    `PairLowerBlockTools, `PairLowerBlock, `PairLowerBlockRetains, `GatePairLowerBlock]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GatePairLowerBlock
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
  let root := `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds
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
  -- no N5-discharging original producer; T1 is replayed, never called as a black box
  let forbidden : Array Name := #[`Poincare4D.ActualOpenCollaredFootprint.kappa_package,
    `Poincare4D.ActualMarkedAnnularComparison.annularComparisonTarget_holds,
    `Poincare4D.ActualOriginalFiveDPullbackProof.originalFiveDPullbackTarget_holds,
    `Poincare4D.ActualOriginalTwoHandleOverlapProof.originalTwoHandleOverlapTarget_holds,
    `Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  -- the L0 calibration and the T1, whole3 and LB-1 theorems are not even in the import closure: all are REPLAYED
  let absent : Array Name := #[`Poincare4D.ActualTopologicalPairRebaseProof.rebaseAtRefl_holds,
    `Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds,
    `Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds,
    `Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds]
  for f in absent do
    if env.contains f then throwError "Unexpectedly imported: {f}"
    liftIO <| IO.println s!"ABSENT\t{f}"
  let required : Array Name := #[`Poincare4D.ActualPairLowerBlockReplay.whole3RetainedTarget_holds,
    `Poincare4D.ActualPairLowerBlockTools.level_eq_of_boundary_pullback,
    `Poincare4D.ActualPairLowerBlockTools.cut_face_level,
    `Poincare4D.ActualPairLowerBlockTools.exists_lower_collar,
    `Poincare4D.ActualPairLowerBlockTools.isOpen_range_of_pt,
    `Poincare4D.ActualPairLowerBlockTools.hasInvarianceOfDomain_nativeModelSpace,
    `DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective,
    `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq,
    `Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport,
    `Poincare4D.AllStrataCommonCut.CutFamily.interior_cell_avoids_ends,
    `Poincare4D.CappedBoundary.boundary_eq_ends,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunction_inclusions_cover,
    `Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph,
    `Poincare4D.ActualTopologicalPairRebaseProof.moved_kappa_package,
    `Poincare4D.ActualTopologicalPairRebaseProof.moved_overlap,
    `Poincare4D.ActualMovedWholeThreeHandleProof.originalThreeHandleData_of_laws,
    `Poincare4D.ActualMovedWholeThreeHandleProof.closed_union_of_adjunction,
    `Poincare4D.ActualTopologicalCollarExtension.actualFlowCollarExtensionTarget_holds,
    `DifferentialGeometry.Topology.adjunctionHomeoOfLowerEquiv,
    `Poincare4D.ActualStrongComposition.strongCompositionTarget_holds,
    `Poincare4D.ActualReferenceFaceUnionProof.exists_union_homeomorph,
    `Poincare4D.ActualTwoHandleIncidenceProof.whole_cell_incidence,
    `Poincare4D.ActualTwoHandleClosedGluingProof.closedWholeCellFace_of_incidence]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- no regular-neighbourhood / collaring / transversality THEOREM name anywhere in the producer closure
  for n in seen.toList do
    let str := n.toString
    for bad in ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"] do
      if (str.splitOn bad).length > 1 then throwError "Suspicious name in the producer closure: {n}"
  liftIO <| IO.println s!"NO-RNBHD\tregularNeighbo/collaring/BrownCollar/Transversality.exists"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
