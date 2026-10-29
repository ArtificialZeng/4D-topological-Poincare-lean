import OriginalSupportedKForget
import AttachingWindowRecognitionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedOverlap
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualOriginalOpenWindows ActualOriginalAttachingCollar ActualOriginalFootProduct
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalAnnularNormalTransition ActualFootProductIsotopy
open ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- The matching-window producer supplies these two POINTWISE laws. They are
not a setwise inverse assumption. The original parent must supply this link. -/
structure EndpointWindowLink (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube
      (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube
      (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (i : BranchIndex cap g S C) (c : BundleCollar (branchBundle D i (B i))) where
  domain : ∀ q : OpenWindowParameters c.room.eps c.room.eta,
    collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
      c.room.eps c.room.eta (strictToClosed q) ∈ branchEndpointDomain D B H Q P RC RO i
  endpoint : ∀ q : OpenWindowParameters c.room.eps c.room.eta,
    endpointPhysical D B H Q P i
      (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
        c.room.eps c.room.eta (strictToClosed q)) = strictWindowMap (branchBundle D i (B i)) c q

/-- True inverse source parameters on EVERY actual larger-endpoint-domain
point whose physical image meets the matching window. Generic LEAF only. -/
def supportedOverlapRecoveryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
    (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube
      (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube
      (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (i : BranchIndex cap g S C) (c : BundleCollar (branchBundle D i (B i))),
    EndpointWindowLink D B H Q P RC RO i c →
    ∀ p ∈ branchEndpointDomain D B H Q P RC RO i,
      endpointPhysical D B H Q P i p ∈ openAttachingWindow (branchBundle D i (B i)) c →
      ∃ q : OpenWindowParameters c.room.eps c.room.eta,
        p = collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
          c.room.eps c.room.eta (strictToClosed q) ∧
        endpointPhysical D B H Q P i p = strictWindowMap (branchBundle D i (B i)) c q ∧
        (branchBundle D i (B i)).P.plumbing.normalForm.chart (endpointPhysical D B H Q P i p) =
          (outputNormalization (branchBundle D i (B i)).side).symm
            (((branchBundle D i (B i)).P.plumbing.radius+(q.2.1:ℝ))*(q.1:ℂ),
              centerNormal (branchBundle D i (B i)).selected.foot q.2.2.val) ∧
        (endpointPhysical D B H Q P i p ∈ mixedCell (branchBundle D i (B i)).P ↔ (q.2.1:ℝ) ≤ 0) ∧
        (endpointPhysical D B H Q P i p ∈ frontier (mixedCell (branchBundle D i (B i)).P) ↔
          (q.2.1:ℝ) = 0)

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapRecoveryTarget
