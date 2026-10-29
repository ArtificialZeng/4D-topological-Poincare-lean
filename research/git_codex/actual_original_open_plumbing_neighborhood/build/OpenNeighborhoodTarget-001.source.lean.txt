import JointCellInteriorTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def openPlumbingUnion {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i}
    {H : SeparatedOriginalCollars D B} (L : WindowLocalizedResidualTubes D B H) : Set X :=
  (actualTubeImage L.capRef.tube ∪ actualTubeImage L.opposingRef.tube) ∪
    ⋃ j,interior (jointCells J.mixed J.capSelf J.opposingSelf j)

/-- A REAL ambient OPEN neighborhood of the WHOLE two-disk image, with
actual finite cell charts and overlap control. No canonical kinky-handle or
regular-neighborhood uniqueness/retraction is asserted. -/
structure PhysicalOpenNeighborhood (D : ResidualTubePair cap g S C J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (L : WindowLocalizedResidualTubes D B H) where
  cells : JointCellInteriors J
  ambient_open : IsOpen (openPlumbingUnion L)
  image_covered : cap '' S ∪ g '' C⊆openPlumbingUnion L
  old_control : openPlumbingUnion L⊆
    (actualTubeImage D.capTube ∪ actualTubeImage D.opposingTube) ∪
      ⋃ j,jointNeighborhoods J.mixed J.capSelf J.opposingSelf j
  open_cells_disjoint : Pairwise (fun i j => Disjoint
    (interior (jointCells J.mixed J.capSelf J.opposingSelf i))
    (interior (jointCells J.mixed J.capSelf J.opposingSelf j)))
  cap_overlap : ∀ j,actualTubeImage L.capRef.tube ∩
    interior (jointCells J.mixed J.capSelf J.opposingSelf j)⊆matchingWindows H j true
  opposing_overlap : ∀ j,actualTubeImage L.opposingRef.tube ∩
    interior (jointCells J.mixed J.capSelf J.opposingSelf j)⊆matchingWindows H j false
  compact_image : IsCompact S → IsCompact C → ContinuousOn cap S → ContinuousOn g C →
    IsCompact (cap '' S ∪ g '' C)

def openPlumbingNeighborhoodTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H),
    WholeSourceRecognition J → Nonempty (PhysicalOpenNeighborhood D B H L)

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget
