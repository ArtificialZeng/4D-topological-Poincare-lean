import SupportedOverlapRecoveryTarget
import SupportedMatchingWindowsTarget
import SupportedTubeCallerRefinementCore
import WholeTubeLocalizationCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedOverlap
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalFiniteMixedPlumbing ActualOriginalAnnularNormalTransition
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualSupportedTubeCallerRefinement

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i, OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)

/-- Both new physical parametrizations restrict the SAME larger endpoint maps.
These are honest new room certificates, not old-frame SubcoreTubes. -/
structure SupportedOverlapRefinements where
  cap : SupportedTubeCallerRefinement D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius RC (capCaller D M.separated)
  opposing : SupportedTubeCallerRefinement D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius RO (opposingCaller D M.separated)

def overlapCommonRadius (L : SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M) : ℝ :=
  min L.cap.room.coordinate.radius L.opposing.room.coordinate.radius

def overlapFamilyDomain (L : SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M)
    (tag : Bool) : Set (ℂ × ℂ) :=
  (if tag = true then L.cap.room.coordinate.base else L.opposing.room.coordinate.base) ×ˢ
    ball (0:ℂ) (overlapCommonRadius D B H Q P RC RO E epsBound etaBound M L)

def supportedFamilyEndpoint (tag : Bool) (p : ℂ × ℂ) : X :=
  if tag = true then D.capFamily.H (taggedKAggregate D B H Q P.rooms P.single true (1,p))
  else D.opposingFamily.H (taggedKAggregate D B H Q P.rooms P.single false (1,p))

def SourceWindowRecovered (i : BranchIndex cap g S C)
    (c : BundleCollar (branchBundle D i (B i))) (p : ℂ × ℂ) : Prop :=
  ∃ q : OpenWindowParameters c.room.eps c.room.eta,
    p = collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
      c.room.eps c.room.eta (strictToClosed q) ∧
    endpointPhysical D B H Q P i p = strictWindowMap (branchBundle D i (B i)) c q ∧
    (branchBundle D i (B i)).P.plumbing.normalForm.chart (endpointPhysical D B H Q P i p) =
      (outputNormalization (branchBundle D i (B i)).side).symm
        (((branchBundle D i (B i)).P.plumbing.radius+(q.2.1:ℝ))*(q.1:ℂ),
          centerNormal (branchBundle D i (B i)).selected.foot q.2.2.val) ∧
    (endpointPhysical D B H Q P i p ∈ mixedCell (branchBundle D i (B i)).P ↔ (q.2.1:ℝ) ≤ 0) ∧
    (endpointPhysical D B H Q P i p ∈ frontier (mixedCell (branchBundle D i (B i)).P) ↔ (q.2.1:ℝ) = 0)

/-- EVERY actual new tube/cell intersection has the correct cell/family AND
actual original source parameters, in a retained larger embedding. -/
structure SupportedOverlapLocalization where
  refinements : SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M
  common_pos : 0 < overlapCommonRadius D B H Q P RC RO E epsBound etaBound M refinements
  common_old : overlapCommonRadius D B H Q P RC RO E epsBound etaBound M refinements <
    endpointCommonRadius D B H Q P RC RO
  matching : ∀ tag j,
    (supportedFamilyEndpoint D B H Q P tag ''
      overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M refinements tag) ∩
        jointCells J.mixed J.capSelf J.opposingSelf j ⊆ matchingWindows M.separated j tag
  recovered : ∀ tag j p,
    p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M refinements tag →
    supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j →
    ∃ b : Bool, branchIsCap (j,b) = tag ∧
      p ∈ branchEndpointDomain D B H Q P RC RO (j,b) ∧
      endpointPhysical D B H Q P (j,b) p = supportedFamilyEndpoint D B H Q P tag p ∧
      SourceWindowRecovered D B H Q P (j,b) (M.separated.shrink (j,b)).collar p

def supportedOverlapLocalizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube
      (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube
      (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i, OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (epsBound etaBound : BranchIndex cap g S C → ℝ)
    (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound),
    ResidualEmbedded J → ResidualSourceBoundary J →
    Nonempty (SupportedOverlapLocalization D B H Q P RC RO E epsBound etaBound M)

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget
