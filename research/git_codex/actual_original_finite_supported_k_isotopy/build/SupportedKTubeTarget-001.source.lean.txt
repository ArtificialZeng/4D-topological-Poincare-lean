import OriginalFiniteSupportedKMain
import ResidualFamilyPhysicalCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKIsotopy
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
open ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- Actual supported sums, with the correct cap/g tag, followed by the SAME old
normal maps. The new parametrizations are not old unchanged SubcoreTubes. -/
structure SupportedKTubePair (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))) where
  aggregate : OriginalFiniteSupportedKAggregate D B H Q
  capRoom : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q aggregate.rooms aggregate.single true) aggregate.radius
  opposingRoom : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q aggregate.rooms aggregate.single false) aggregate.radius
  physical_disjoint : ∀ t ∈ capRoom.coordinate.time ∩ opposingRoom.coordinate.time,
    Disjoint
      ((fun p => D.capFamily.H
        (taggedKAggregate D B H Q aggregate.rooms aggregate.single true (t,p))) ''
        (capRoom.coordinate.base ×ˢ ball (0:ℂ) capRoom.coordinate.radius))
      ((fun p => D.opposingFamily.H
        (taggedKAggregate D B H Q aggregate.rooms aggregate.single false (t,p))) ''
        (opposingRoom.coordinate.base ×ˢ ball (0:ℂ) opposingRoom.coordinate.radius))
  cap_start : ∀ p, D.capFamily.H
    (taggedKAggregate D B H Q aggregate.rooms aggregate.single true (0,p)) = D.capFamily.H p
  opposing_start : ∀ p, D.opposingFamily.H
    (taggedKAggregate D B H Q aggregate.rooms aggregate.single false (0,p)) = D.opposingFamily.H p

def supportedKTubePairTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
    (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))),
    ResidualEmbedded J → Nonempty (SupportedKTubePair D B H Q)

variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B)
  (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))

def supportedCommonTime (A : SupportedKTubePair D B H Q) : Set ℝ :=
  A.capRoom.coordinate.time ∩ A.opposingRoom.coordinate.time

def supportedCommonRadius (A : SupportedKTubePair D B H Q) : ℝ :=
  min A.capRoom.coordinate.radius A.opposingRoom.coordinate.radius

/-- One common positive normal width and ONE time neighborhood, with honest
transported native/physical maps already certified by the two actual rooms. -/
def commonSupportedKRoomTarget : Prop :=
  ∀ A : SupportedKTubePair D B H Q,
    IsOpen (supportedCommonTime D B H Q A) ∧
    Icc (0:ℝ) 1 ⊆ supportedCommonTime D B H Q A ∧
    0 < supportedCommonRadius D B H Q A ∧
    supportedCommonRadius D B H Q A < A.aggregate.radius ∧
    (∀ t ∈ supportedCommonTime D B H Q A,
      Disjoint
        ((fun p => D.capFamily.H (taggedKAggregate D B H Q
          A.aggregate.rooms A.aggregate.single true (t,p))) ''
          (A.capRoom.coordinate.base ×ˢ ball (0:ℂ) (supportedCommonRadius D B H Q A)))
        ((fun p => D.opposingFamily.H (taggedKAggregate D B H Q
          A.aggregate.rooms A.aggregate.single false (t,p))) ''
          (A.opposingRoom.coordinate.base ×ˢ ball (0:ℂ) (supportedCommonRadius D B H Q A))))

end Poincare4D.ActualOriginalFiniteSupportedKIsotopy
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.supportedKTubePairTarget
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.commonSupportedKRoomTarget
