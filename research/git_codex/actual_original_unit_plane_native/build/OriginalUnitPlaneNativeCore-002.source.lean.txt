import OriginalUnitPlaneNativeSource
import OriginalUnitPlaneNativeTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUnitPlaneNative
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


open ActualOriginalTwoCapUnitNative ActualFixedSheetTransverseStep
open ActualOriginalExpandedSphereLedgerApplication ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- The same original witness supplies its actual smooth g and its retained
source-chart germ. The existing selected-unit producer is strengthened at
the very same sphere/source point through the actual differential transport. -/
theorem originalUnitPlaneFromWitnessTarget_holds : originalUnitPlaneFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness
  have hg : ContMDiff IPlane JFour ∞ g := hWitness.2.2.2.1
  obtain ⟨hw,ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNative,hinc,hsel⟩ :=
    actual_original_two_cap_unit_native T hT w F g hWitness
  refine ⟨hw,?_⟩
  unfold OriginalUnitPlaneData
  dsimp only
  refine ⟨ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNative,hinc,?_⟩
  have hphi := original_unit_source_mdiff T w ψ hψsrc hψform
  have hphiy := original_unit_source_value T w ψ hψcross
  obtain ⟨σ,hσ,hsel⟩ := hsel
  unfold selectedUnitPlaneNativeProperty
  dsimp only
  refine ⟨σ,hσ,?_⟩
  intro ε δ a b hε hεR hεσ hsmall hδ hδπ hP hleft hright dl du hdl hdu hrl hru hcl hcu
  obtain ⟨hs,hrank,hmid,p,hpa,hpn,hpg,hunique,hnative⟩ :=
    hsel ε δ a b hε hεR hεσ hsmall hδ hδπ hP hleft hright dl du hdl hdu hrl hru hcl hcu
  refine ⟨hs,hrank,hmid,p,hpa,hpn,hpg,hunique,hnative,?_⟩
  exact native_mixed_surjective_of_reparametrized_sheet _ g
    (fun x : E2=>(ψ (e2Prod x):ℂ)) p nativeCrossing
    (originalDiskGluing T w (originalHit T w):ℂ) hphi
    (hg.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) hphiy hnative

/-- Start from the original inputs only, retaining the entire already proved
expanded-sphere ledger and every old general-position field of the same g. -/
theorem originalUnitPlaneWithLedgerTarget_holds : originalUnitPlaneWithLedgerTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hWitness,hself,htriple,hpairs,hinvolution,himages,hReady⟩ :=
    actual_original_expanded_sphere_ledger T hT w
  obtain ⟨hw,hunit⟩ := originalUnitPlaneFromWitnessTarget_holds T hT w F g hWitness
  exact ⟨F,g,hw,hself,htriple,hpairs,hinvolution,himages,hReady,hunit⟩

/-- Exact forgetting returns the complete old expanded-ledger target. -/
theorem originalUnitPlaneWithLedger_forget :
    originalUnitPlaneWithLedgerTarget → originalExpandedLedgerPairTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hWitness,hself,htriple,hpairs,hinvolution,himages,hReady,_⟩ := h T hT w
  exact ⟨F,g,hWitness,hself,htriple,hpairs,hinvolution,himages,hReady⟩

end Poincare4D.ActualOriginalUnitPlaneNative
#print axioms Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneFromWitnessTarget_holds
#print axioms Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneWithLedgerTarget_holds
#print axioms Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneWithLedger_forget
