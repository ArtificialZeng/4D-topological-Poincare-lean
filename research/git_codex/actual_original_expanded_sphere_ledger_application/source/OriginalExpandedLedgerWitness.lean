import OriginalExpandedLedgerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalExpandedSphereLedgerApplication
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualOriginalImmersionCapPair ActualPhaseLiftCompression
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualCompressionCapPairing ActualTwoCapCompressionSphere
open ActualSelectedTwoCapNoncapLedger ActualIncomingNativeCutNextSpec

/-- Preserve the full original witness and extract only its genuine SAME-g
expanded torus singleton and continuity; no membership in the smaller cut. -/
theorem original_witness_expanded_singleton
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (F g : ℂ → ieSet T (T.children 1 w).1),
      OriginalImmersionWitness T hT w F g →
      OriginalImmersionWitness T hT w F g ∧ Continuous g ∧
      OriginalSingleTorusIncidence
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
        (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
        (fun y : OriginalExpandedDisk T w=>g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness
  have hshape := hWitness
  rcases hshape with ⟨_hF,_hFvalues,_hFimage,_hg,_hgRank,_hgInt,hgcont,hrest⟩
  obtain ⟨_r,_hr,_hrsub,_hgerm,_C,_hC,_hCsub,_hfar,_H,_hends,_hfix,_hout,
    _htorus,_hincH,hinc,_ψ,_hψsrc,_hψcross,_hψform,_hpos,_hgerm,_hmd,_hNative⟩ := hrest
  rw [←ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] at hinc
  exact ⟨hWitness,hgcont,hinc⟩

end Poincare4D.ActualOriginalExpandedSphereLedgerApplication
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.original_witness_expanded_singleton
