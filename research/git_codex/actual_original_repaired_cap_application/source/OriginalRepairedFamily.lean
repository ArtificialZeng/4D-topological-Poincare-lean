import OriginalRepairedGeometry
import MarkedBoundaryFrameMain
import MixedSourceGeometry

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

/-- Only small typed OLD interfaces remain here; no enormous Ready elimination. -/
theorem original_repaired_family (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    ∀ (cap g : ℂ → ieSet T v) (hc : ContMDiff IPlane JFour ∞ cap)
      (hg : ContMDiff IPlane JFour ∞ g) (hC : IsCompact C) (aOld : ℝ)
      (old : OriginalRepairedOldFeeds cap g C c beta aOld)
      (G : OriginalRepairedGeometryData cap g C hc c beta) (caller : ℝ),0<caller →
      ∃ R : UnitSelfGClearRepairData G.M G.Dold g C (1 : Circle) (aOld/2)
          (originalRepairRoom g C) caller,
        (∀ m : ℤ,RepairedNativeLedger R m) ∧
        (∀ (m : ℤ) (z : ℂ),z∈disk →
          JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z)) ∧
        let FF := R.repaired.F
        let m : ℤ := FF.common.s*G.Dold.winding.value
        ∃ A : UnitCapTorusAngularData (FF.L m) (FF.Sec m),
          (FF.Match m).integer.winding.value=0 ∧ HasNonzeroExtension A.sigmaAngular := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
  let C : Set ℂ := OriginalExpandedDisk T w
  dsimp only
  intro cap g hc hg hC aOld old G caller hcaller
  have hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source := fun u =>
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u
        (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j)))
  obtain ⟨R,hall⟩ := actual_repaired_cap_native_ledger_primitive (ieSet T v) cap g C hC
    hg.continuous.continuousOn hc old.rank (fun z _ => old.physical_interior z)
    c (1 : Circle) beta (aOld/2) (originalRepairRoom g C) G.interiorRoom caller G.M G.Dold
    G.openRoom (G.anchorRoom 1) (old.anchor_clear 1) hcaller
    (half_pos old.positive) old.collar hsource old.native
  have hNewInt : ∀ (m : ℤ) (z : ℂ),z∈disk →
      JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z) := by
    intro m z hz
    by_cases heq : (R.repaired.F.L m).capNew z=cap z
    · rw [heq]
      exact old.physical_interior z
    · exact G.interiorRoom _ (R.room.subset_U (R.repaired.subset_U
        ((R.repaired.F.L m).changed_in_U z heq)))
  obtain ⟨_Repair,A,hExt⟩ := actual_unit_family_torus_angular_extension T hT w
    cap hc (1 : Circle) (aOld/2) R.repaired.O R.repaired.E caller G.M G.Dold R.repaired.F
  exact ⟨R,hall,hNewInt,A,R.repaired.repair.repair_integer_zero,hExt⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_family
