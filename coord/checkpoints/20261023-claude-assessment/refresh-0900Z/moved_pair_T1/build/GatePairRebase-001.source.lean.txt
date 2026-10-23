import PairRebaseProof
import RebaseAtRefl
import TopologicalPairRebaseRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE (contract integration `cc5f4fbba`, frozen spec
`64d7909b5`, target sha256 `213d941d…`).

It audits ALL declarations, including private and generated ones, of the owned modules:
- the frozen spec modules `TopologicalPairRebaseTarget` and `TopologicalPairRebaseRaw`;
- the proofs `RebaseAtRefl`, `RebaseOverlap`, `RebasePackage` and `PairRebaseProof`;
- this gate.

Axiom collection is TRANSITIVE, so every supplier declaration used is covered. The audit runs at the END of this file
and THROWS on any of:
- a nonstandard axiom dependency, or an owned axiom;
- an unsafe/partial/implementedBy declaration, owned or in the transitive closure of the producer.

**The full target is proved, and the REAL producer is compiled against the FROZEN raw consumer**
(`@exactRaw topologicalPairRebaseTarget_holds`).

- `reflInstance_of_producer` is the expanded consumer: the NEW producer at `ψ = refl` gives the L0 statement
  `rebaseAtReflTarget`, through the spec's `refl_admissible`, with NO use of the N5-conditional `ff4e0a9bc` theorem.
- **No N5 for `Ts`.** The transitive constant closure of `topologicalPairRebaseTarget_holds` must avoid EVERY
  original producer that discharges the N5 implication: `kappa_package`, `annularComparisonTarget_holds`,
  `originalFiveDPullbackTarget_holds`, `originalTwoHandleOverlapTarget_holds`,
  `originalTwoHandleClosedGluingTarget_holds`, and the L0 `rebaseAtRefl_holds`. It must contain the moved producers
  and the root topological collar supplier.

NOT claimed: that an arbitrary `ψ` is isotopic to the identity, any realization of `ψ` in `W`, the lower block, the
whole 3-cell piece, the `cp3` transfer, DET, CH, cancellation, the product, or the original theorem. -/

#print axioms Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds
#print axioms Poincare4D.ActualTopologicalPairRebaseProof.moved_kappa_package
#print axioms Poincare4D.ActualTopologicalPairRebaseProof.moved_overlap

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

namespace Poincare4D.ActualTopologicalPairRebaseGate
open Poincare4D.ActualTopologicalPairRebaseNext
open Poincare4D.ActualTopologicalPairRebaseProof (topologicalPairRebaseTarget_holds rebaseAtReflTarget)

example : topologicalPairRebaseTarget := topologicalPairRebaseTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw topologicalPairRebaseTarget_holds

/-- **Expanded consumer.** The NEW producer at `ψ = refl` (admissible by the spec's `refl_admissible`) IS the L0
statement; no N5-conditional original theorem is used. -/
theorem reflInstance_of_producer : rebaseAtReflTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    topologicalPairRebaseTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨hK, hE, hO⟩ := refl_admissible (Ts (⟨0, h0⟩, m₀)).val
    {x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) |
      x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))}
  exact hmeet y₀ m₀ h₀ ht (Homeomorph.refl _) hK hE hO hU

end Poincare4D.ActualTopologicalPairRebaseGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TopologicalPairRebaseTarget, `TopologicalPairRebaseRaw, `RebaseAtRefl,
    `RebaseOverlap, `RebasePackage, `PairRebaseProof, `GatePairRebase]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GatePairRebase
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
  let root := `Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds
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
  -- no original producer that DISCHARGES the N5 implication for the ORIGINAL `Ts`
  let forbidden : Array Name := #[`Poincare4D.ActualOpenCollaredFootprint.kappa_package,
    `Poincare4D.ActualMarkedAnnularComparison.annularComparisonTarget_holds,
    `Poincare4D.ActualOriginalFiveDPullbackProof.originalFiveDPullbackTarget_holds,
    `Poincare4D.ActualOriginalTwoHandleOverlapProof.originalTwoHandleOverlapTarget_holds,
    `Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds,
    `Poincare4D.ActualTopologicalPairRebaseProof.rebaseAtRefl_holds]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "An N5-discharging producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  -- the moved producers, the root topological collar supplier and the reused original consumers
  let required : Array Name := #[`Poincare4D.ActualTopologicalPairRebaseProof.moved_kappa_package,
    `Poincare4D.ActualTopologicalPairRebaseProof.moved_overlap,
    `Poincare4D.ActualTopologicalCollarExtension.actualFlowCollarExtensionTarget_holds,
    `Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds,
    `Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionTarget_holds,
    `Poincare4D.ActualStrongComposition.strongCompositionTarget_holds,
    `Poincare4D.ActualReferenceFaceUnionProof.exists_union_homeomorph,
    `Poincare4D.ActualTwoHandleIncidenceProof.whole_cell_incidence,
    `Poincare4D.ActualTwoHandleClosedGluingProof.closedWholeCellFace_of_incidence]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
