import ActualCircleComplementPi1
import ActualIndexTwoCircleTube

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
namespace Poincare4D.NativeAttachingCirclePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres
open ActualIndexTwoCircleTube CodimThreeCircleComplement
open ComplementMeridians.FiniteNormalChartSurjectivity
open DifferentialGeometry.Topology.VanKampen

variable {H : Type*} {X : Type} [TopologicalSpace H] [TopologicalSpace X]
  [T2Space X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}

/-- The actual original attaching circle has codimension THREE in its actual
four-level. Its literal inclusion-complement preserves the fundamental group,
with no assumed complement connectivity, nullhomotopy, or group isomorphism. -/
theorem attachingSphere_complement_inclusion_bijective
    (D : MorseChart 5 2 (by decide) c I f)
    [PathConnectedSpace (AttachingLevel D)]
    (x : ((range (attachingSphereAt D))ᶜ : Set (AttachingLevel D))) :
    Bijective (FundamentalGroup.map
      (subsetToAmbient ((range (attachingSphereAt D))ᶜ)) x) := by
  have h : ∀x : circleComplement (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D),
      Bijective (FundamentalGroup.map
        (subsetToAmbient (circleComplement (beltNormalRadius_pos D)
          (attachingCircleTubeOpen D) (attachingCircleTubeHomeomorph D) : Set (AttachingLevel D))) x) :=
    circleComplement_inclusion_bijective (beltNormalRadius_pos D)
      (attachingCircleTubeOpen D) (attachingCircleTubeHomeomorph D)
  change ∀x : ((circleSet (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D))ᶜ : Set (AttachingLevel D)),
    Bijective (FundamentalGroup.map (subsetToAmbient
      ((circleSet (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
        (attachingCircleTubeHomeomorph D))ᶜ)) x) at h
  rw [circleSet_eq_attachingSphere_range D] at h
  exact h x

/-- The working-space hypothesis is the ACTUAL incoming four-level's simple
connectivity. Simple connectivity of W is not substituted for it. -/
theorem simplyConnected_attachingSphere_complement
    (D : MorseChart 5 2 (by decide) c I f)
    [SimplyConnectedSpace (AttachingLevel D)] :
    SimplyConnectedSpace ((range (attachingSphereAt D))ᶜ : Set (AttachingLevel D)) := by
  have h := circleComplement_simplyConnected (beltNormalRadius_pos D)
    (attachingCircleTubeOpen D) (attachingCircleTubeHomeomorph D)
  change SimplyConnectedSpace ((circleSet (beltNormalRadius_pos D)
    (attachingCircleTubeOpen D) (attachingCircleTubeHomeomorph D))ᶜ : Set (AttachingLevel D)) at h
  rw [circleSet_eq_attachingSphere_range D] at h
  exact h

end Poincare4D.NativeAttachingCirclePi1
