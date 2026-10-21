import SmoothSignedBoundaries
import ActualCornerVelocities

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
open SmoothDisjointSphereArcs
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Append actual nonzero independent corner velocities at BOTH original
points, keeping the exact same matching, smooth arcs, and continuous disks. -/
theorem transverseSmoothSignedBoundaryTarget_holds : transverseSmoothSignedBoundaryTarget := by
  intro X _ _ _ _ f g hf hg hfs hgs hfr hgr htrans hfinite W sign hsign hzero
  obtain ⟨mate,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles⟩ :=
    smoothSignedBoundaryTarget_holds (𝓡∂ 4) X f g hf hg hfs hgs hfr hgr hfinite W sign hsign hzero
  refine ⟨mate,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles,?_⟩
  intro p
  have hA := (hfamily p).1
  constructor
  · apply selected_pair_corner f g hfs hgs htrans (A p) 0 (by norm_num) p.val.val
    · exact ((A p).smooth.left_agrees 0).symm.trans hA.1
    · exact ((A p).smooth.right_agrees 0).symm.trans hA.2.2.1
  · apply selected_pair_corner f g hfs hgs htrans (A p) 1 (by norm_num) (mate p.val).val
    · exact ((A p).smooth.left_agrees 1).symm.trans hA.2.1
    · exact ((A p).smooth.right_agrees 1).symm.trans hA.2.2.2.1

end Poincare4D.SmoothSignedWhitneyBoundaries

#print axioms Poincare4D.SmoothSignedWhitneyBoundaries.transverseSmoothSignedBoundaryTarget_holds
