import SupportedCrossOverlapScalingCore
import SupportedSourceCoreTarget
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOpenUnionHomotopy
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def callerSourceDomain (Oc Og : Set ℂ) (rho : ℝ) (tag : Bool) : Set (ℂ × ℂ) :=
  (if tag = true then Oc else Og) ×ˢ ball 0 rho

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)

def callerTubeImage (Oc Og : Set ℂ) (rho : ℝ) (tag : Bool) : Set X :=
  supportedFamilyEndpoint D B H Q P tag '' callerSourceDomain Oc Og rho tag

def supportedOpenUnion (Oc Og : Set ℂ) (rho : ℝ) : Set X :=
  (callerTubeImage D B H Q P Oc Og rho true ∪ callerTubeImage D B H Q P Oc Og rho false) ∪
    cellInteriors J

def extendedCore (cap g : ℂ → X) (S C Oc Og : Set ℂ)
    (J : JointFinitePlumbing cap g S C) : Set X :=
  (cap '' Oc ∪ g '' Og) ∪ (originalCore cap g S C ∩ cellInteriors J)

/-- Literal ambient open union and genuine joint homotopy. Endpoint control is
in the stated extended core, which may contain source zeros outside S and C. -/
structure SupportedOpenUnionHomotopy (Oc Og : Set ℂ) (rho : ℝ) where
  caller_in_new_domain : ∀ tag,callerSourceDomain Oc Og rho tag ⊆
    overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag
  caller_scale : ∀ tag (t : I),MapsTo (tubeNormalScale t)
    (callerSourceDomain Oc Og rho tag) (callerSourceDomain Oc Og rho tag)
  tube_open : ∀ tag,IsOpen (callerTubeImage D B H Q P Oc Og rho tag)
  union_open : IsOpen (supportedOpenUnion D B H Q P Oc Og rho)
  extended_subset : extendedCore cap g S C Oc Og J ⊆ supportedOpenUnion D B H Q P Oc Og rho
  core_subset_extended : originalCore cap g S C ⊆ extendedCore cap g S C Oc Og J
  core_subset : originalCore cap g S C ⊆ supportedOpenUnion D B H Q P Oc Og rho
  homotopy : I × supportedOpenUnion D B H Q P Oc Og rho → supportedOpenUnion D B H Q P Oc Og rho
  joint_continuous : Continuous homotopy
  start : ∀ x,homotopy (0,x) = x
  tube_formula : ∀ tag p,p ∈ callerSourceDomain Oc Og rho tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈ supportedOpenUnion D B H Q P Oc Og rho,
    ∀ t : I,(homotopy (t,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val =
      supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p)
  cell_formula : ∀ j x,∀ hxi : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j),
    ∀ hx : x ∈ supportedOpenUnion D B H Q P Oc Og rho,∀ t : I,
      (homotopy (t,⟨x,hx⟩)).val =
        (Cx.cells.homotopy j (t,⟨x,interior_subset hxi⟩)).val
  fixed_extended : ∀ x,x.val ∈ extendedCore cap g S C Oc Og J →∀ t : I,homotopy (t,x) = x
  endpoint : ∀ x,(homotopy (1,x)).val ∈ extendedCore cap g S C Oc Og J
  fixed_core : ∀ x,x.val ∈ originalCore cap g S C →∀ t : I,homotopy (t,x) = x

def supportedOpenUnionHomotopyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (Cx : AllOriginalCrossCollapses D B H Lold)
    (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)
    (Oc Og : Set ℂ) (rho : ℝ),
    WholeSourceRecognition J → IsOpen Oc → IsOpen Og → capResidual J ⊆ Oc → opposingResidual J ⊆ Og →
    Oc ⊆ Cs.localization.refinements.cap.room.coordinate.base →
    Og ⊆ Cs.localization.refinements.opposing.room.coordinate.base →
    0 < rho → rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements →
    Nonempty (SupportedOpenUnionHomotopy D B H Lold Cx Q P RC RO E Cs Oc Og rho)

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget
