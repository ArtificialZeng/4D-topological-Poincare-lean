import OriginalRetainedUnitTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalRetainedUnitCoefficient
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualOriginalImmersionCapPair ActualPhaseLiftCompression
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualOriginalUnitPlaneNative ActualNativeSpherePlaneCoefficientUnit
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)


/-- Use the retained original source chart at the caller's SAME central point.
There is no additional selected-width cutoff or new point selection. -/
theorem originalRetainedUnitMixedTarget_holds : originalRetainedUnitMixedTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness hUnit S θ a p hS hRank hMid hp hHit
  have hg : ContMDiff IPlane JFour ∞ g := hWitness.2.2.2.1
  rcases hUnit with ⟨ψ,hψsrc,hψcross,hψform,_hpos,_hgerm,_hmd,hTorus,hi,_hSelected⟩
  have hphi := original_unit_source_mdiff T w ψ hψsrc hψform
  have hphiy := original_unit_source_value T w ψ hψcross
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hAnn := ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus
    T hT (T.children 1 w).1 (T.children 1 w).2
  have hNative := native_opposing_transverse_from_central 𝓘(ℝ,E2)
    (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) S
    (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
    nativeCrossing hR hAnn (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
    (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
    θ hMid p hp hS hRank (hHit.trans hi.1) hTorus
  exact native_mixed_surjective_of_reparametrized_sheet S g
    (fun x : E2=>(ψ (e2Prod x):ℂ)) p nativeCrossing
    (originalDiskGluing T w (originalHit T w):ℂ) hphi
    (hg.mdifferentiableAt (by simp)) hS hphiy hNative

/-- Actual globally oriented unit coefficient of this same original hit. -/
theorem originalRetainedUnitCoefficientTarget_holds :
    originalRetainedUnitCoefficientTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness hUnit oX S θ a p hS hRank hMid hp hHit u v hframe
  have hg : ContMDiff IPlane JFour ∞ g := hWitness.2.2.2.1
  have hmix := originalRetainedUnitMixedTarget_holds T hT w F g hWitness hUnit
    S θ a p hS hRank hMid hp hHit
  exact actual_native_sphere_plane_coefficient_unit _ oX S g p
    (originalDiskGluing T w (originalHit T w):ℂ) hHit hS
    (hg.mdifferentiableAt (by simp)) hmix u v hframe

end Poincare4D.ActualOriginalRetainedUnitCoefficient
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitMixedTarget_holds
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitCoefficientTarget_holds
