import ExistingTubeRefinementTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalOpenWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- Source family, NOT local left/right. Both cap-self branches are cap. -/
def branchIsCap : BranchIndex cap g S C → Bool
  | (Sum.inl _,false) => true
  | (Sum.inl _,true) => false
  | (Sum.inr (Sum.inl _),_) => true
  | (Sum.inr (Sum.inr _),_) => false

def oldWindow {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) (i : BranchIndex cap g S C) : Set X :=
  openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar

def matchingWindows {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) (j : JointIndex cap g S C) (isCap : Bool) : Set X :=
  ⋃ b : Bool,if branchIsCap (j,b)=isCap then oldWindow H (j,b) else ∅

def jointClosedSupport (J : JointFinitePlumbing cap g S C) : Set X :=
  ⋃ j,jointCells J.mixed J.capSelf J.opposingSelf j

def oldWindowUnion {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) : Set X := ⋃ i,oldWindow H i

def capCaller (D : ResidualTubePair cap g S C J) {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) : Set X :=
  D.capAmbient ∩ ((jointClosedSupport J)ᶜ ∪ oldWindowUnion H)

def opposingCaller (D : ResidualTubePair cap g S C J) {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) : Set X :=
  D.opposingAmbient ∩ ((jointClosedSupport J)ᶜ ∪ oldWindowUnion H)

/-- Only the recorded old collar is replaced by the ALREADY selected c;
all P/F/T/A/E/native/loop/K/Q/O values and physical map stay literal. -/
def bundleWithCollar (B : CollarBundle X) (c : BundleCollar B) : CollarBundle X :=
  {B with selected := {B.selected with collar := c}}

def innerBundle (D : ResidualTubePair cap g S C J) {B : ∀ i,BranchPacket D i}
    (H : SeparatedOriginalCollars D B) (i : BranchIndex cap g S C) : CollarBundle X :=
  bundleWithCollar (branchBundle D i (B i)) (H.shrink i).collar

/-- ENTIRE refined tube/cell overlaps lie in MATCHING old windows. Smaller
INNER collars are supplied; no claim that old wide windows survive shrinking. -/
structure WindowLocalizedResidualTubes (D : ResidualTubePair cap g S C J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B) where
  cap_zero_caller : cap '' capResidual J⊆capCaller D H
  opposing_zero_caller : g '' opposingResidual J⊆opposingCaller D H
  capRef : ExistingTubeRefinement D.capTube (capCaller D H)
  opposingRef : ExistingTubeRefinement D.opposingTube (opposingCaller D H)
  cap_image_open : IsOpen (actualTubeImage capRef.tube)
  opposing_image_open : IsOpen (actualTubeImage opposingRef.tube)
  images_disjoint : Disjoint (actualTubeImage capRef.tube) (actualTubeImage opposingRef.tube)
  cap_localized : ∀ j,actualTubeImage capRef.tube ∩ jointCells J.mixed J.capSelf J.opposingSelf j⊆
    matchingWindows H j true
  opposing_localized : ∀ j,actualTubeImage opposingRef.tube ∩ jointCells J.mixed J.capSelf J.opposingSelf j⊆
    matchingWindows H j false
  inner : ∀ i,ControlledCollarShrink (innerBundle D H i)
    (oldWindow H i ∩ (if branchIsCap i=true then actualTubeImage capRef.tube else actualTubeImage opposingRef.tube))
  inner_disjoint : Pairwise (fun i j => Disjoint
    (range (bundleMap (innerBundle D H i) (inner i).collar.room.eps (inner i).collar.room.eta))
    (range (bundleMap (innerBundle D H j) (inner j).collar.room.eps (inner j).collar.room.eta)))
  inner_compact_support : IsCompact (⋃ i,range
    (bundleMap (innerBundle D H i) (inner i).collar.room.eps (inner i).collar.room.eta))

def residualTubeWindowTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B H),
    ResidualEmbedded J → ResidualSourceBoundary J → Nonempty (WindowLocalizedResidualTubes D B H)

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.residualTubeWindowTarget
