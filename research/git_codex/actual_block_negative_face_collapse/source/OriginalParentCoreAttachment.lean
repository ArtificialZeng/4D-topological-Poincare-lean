import StageConnectingGeometry
import BlockPortCollapseMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockNegativeFaceCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR
open ActualStageConnectingSpine CoreFramedTubeBridge ActualBlockPortRelativeCollapse

/-- An original child seam point that belongs to the child's actual core lands in
the parent's already constructed port spine, with the original circle clock and
full corrected marking retained. This is the actual two-block overlap obligation. -/
theorem original_child_core_attaches_in_port_spine
    (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m)
    (ha : FiniteCorrectedOuterMark.correctedMark childSign a ∈
      range (FiniteKinkCore.coreDisk childSign)) :
    explicitAttachMap sign (fun _ => m) k a ∈ portSpine sign k := by
  have hz := (correctedMark_mem_core_iff childSign a).mp ha
  rcases a with ⟨z,w⟩
  dsimp only at hz
  subst w
  apply Or.inr
  refine ⟨(FiniteOuterCoordinates.circleCoordinate m z,1),?_⟩
  change blockRay sign (originalPositiveTube sign k
    (FiniteOuterCoordinates.circleCoordinate m z,ExplicitFiniteGeneratorTubes.center sign k),1) = _
  rw [blockRay_one]
  change ExplicitFiniteGeneratorTubes.tube sign k
      (FiniteOuterCoordinates.circleCoordinate m z,ExplicitFiniteGeneratorTubes.center sign k) =
    ExplicitFiniteGeneratorTubes.tube sign k
      (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (z,GlobalPlumbingCore.normalZero))
  rw [FiniteOuterCoordinates.torusCoordinates_core]
  rfl

#print axioms original_child_core_attaches_in_port_spine
end Poincare4D.ActualBlockNegativeFaceCollapse
