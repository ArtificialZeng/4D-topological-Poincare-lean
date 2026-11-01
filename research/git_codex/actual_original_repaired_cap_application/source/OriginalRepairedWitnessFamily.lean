import OriginalRepairedWitnessFeeds
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalRepairedCapApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalProtectedFieldEuler
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming

/-- Generic repair on explicit old witnesses; all inputs are derived from the full old body. -/
theorem original_repaired_from_witnesses (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    ∀ (g d0 cap : ℂ → ieSet T v) (aOld : ℝ)
      (_hg : ContMDiff IPlane JFour ∞ g)
      (hOld : OriginalProtectedOldBody T hT w g d0 cap aOld)
      (caller : ℝ), 0<caller →
    let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
    let theta0 : Circle := 1
    let a : ℝ := aOld / 2
    let U : Set (ieSet T v) := JFour.interior (ieSet T v) \ (g '' C)
    IsOpen U ∧
    (∀ x ∈ U, JFour.IsInteriorPoint x) ∧
    Disjoint U (g '' C) ∧
    cap (theta0 : ℂ) ∈ U ∧
    NativeCapLedger cap g C ∧
    (∀ x ∈ disk, ∀ y ∈ C, cap x = g y →
      x ∈ interior disk ∧ y ∈ interior C) ∧
    ∃ (M : MarkedBoundaryFrame cap c beta)
      (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
      (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
      (∀ m : ℤ, RepairedNativeLedger R m) ∧
      (∀ (m : ℤ) (z : ℂ), z ∈ disk →
        JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z)) ∧
      let FF := R.repaired.F
      let m : ℤ := FF.common.s * Dold.winding.value
      ∃ A : UnitCapTorusAngularData (FF.L m) (FF.Sec m),
        (FF.Match m).integer.winding.value = 0 ∧
        HasNonzeroExtension A.sigmaAngular :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
  let C : Set ℂ := OriginalExpandedDisk T w
  fun g d0 cap aOld hg hOld caller hcaller =>
    let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
    let old : OriginalRepairedOldFeeds cap g C c beta aOld :=
      original_witness_old_feeds T hT w g d0 cap aOld hOld
    let hC : IsCompact C := isCompact_closedBall _ _
    let hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source := fun u =>
      ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
        (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u
          (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j)))
    let G := Classical.choice
      (original_repaired_geometry cap g C hc hg hC c beta aOld old hsource)
    ⟨G.openRoom,G.interiorRoom,G.clearRoom,G.anchorRoom 1,old.native,
      old.mixed_interior,G.M,G.Dold,
      original_repaired_family T hT w cap g hc hg hC aOld old G caller hcaller⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_from_witnesses
