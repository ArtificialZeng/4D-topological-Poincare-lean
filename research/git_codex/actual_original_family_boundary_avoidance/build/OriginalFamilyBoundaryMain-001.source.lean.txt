import OriginalFamilyBoundaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyBoundaryAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


/-- The genuine raw signed producer supplies the original boundary separation;
its SAME arcs then drive every compatible original protected disk family. -/
theorem signedOriginalFamilyBoundaryAvoidanceTarget_holds :
    signedOriginalFamilyBoundaryAvoidanceTarget := by
  classical
  intro X _ _ _ _ f g hf hg hfs hgs hfr hgr hfinite W sign hsign hzero
  obtain ⟨mate,hinv,hfixed,hlabel,hreverse,hrep,L,D,hfamily,hcircles⟩ :=
    smoothSignedBoundaryTarget_holds JFour X f g hf hg hfs hgs hfr hgr
      hfinite W sign hsign hzero
  refine ⟨mate,hinv,hfixed,hlabel,hreverse,hrep,L,D,hfamily,hcircles,?_⟩
  intro r s O T Q S₂ a b A hagree C F N B
  let _ : Fintype (ActualIntersection f g) := hfinite.fintype
  let _ : Fintype (PositiveIndex sign) := Fintype.ofFinite (PositiveIndex sign)
  apply originalFamilyBoundaryAvoidanceTarget_holds X (PositiveIndex sign)
    r s O T Q S₂ a b A C F N B
  intro i j hij
  simpa only [hagree i, hagree j] using hcircles hij

end Poincare4D.ActualOriginalFamilyBoundaryAvoidance
