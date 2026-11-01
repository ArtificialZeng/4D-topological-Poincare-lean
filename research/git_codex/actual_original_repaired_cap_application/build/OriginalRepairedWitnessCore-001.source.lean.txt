import OriginalRepairedWitnessFamily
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

/-- Original-only producer: same F/g and complete old witnesses, with genuine angular repair. -/
theorem originalRepairedWitnessApplicationTarget_holds :
    originalRepairedWitnessApplicationTarget := by
  intro T hT w caller hcaller
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  obtain ⟨F,g,hFull,hSelf,hTriple,hFinite,hInvolution,hImages,hReady⟩ :=
    originalProtectedFieldEulerPairTarget_holds T hT w
  obtain ⟨d0,cap,aOld,hOld⟩ := (original_old_ready_iff_witnesses T hT w g).mp hReady
  exact ⟨F,g,hFull,hSelf,hTriple,hFinite,hInvolution,hImages,d0,cap,aOld,hOld,
    original_repaired_from_witnesses T hT w g d0 cap aOld hFull.2.2.2.1 hOld caller hcaller⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedWitnessApplicationTarget_holds
