import MixedTripleCoverTarget
import MixedTripleConsumer
import TripleMasterAlgebra
import FiniteTransverseChoice

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualLocalTripleExclusion ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open ActualMixedTripleFiniteCover ActualFiniteTripleExclusion FiniteNativePatchFamily

def mixedPacketCharts {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) := (D (packetIndex j)).chart

def mixedPacketBumps {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : ℂ → ℝ :=
  if j.val%2=0 then (D (packetIndex j)).leftBump else (D (packetIndex j)).rightBump

def mixedPacketBuffers {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : Set ℂ := (D (packetIndex j)).sourceBuffer

/-- The actual finite master family, not a freely chosen perturbation family. -/
def mixedMasterFamily {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i)) :=
  masterFamily (mixedPacketCharts D) (mixedPacketBumps D) d

/-- Intermediate finite selection layer: the genuine common ball and finite
geometric packets are explicit supplier inputs, not successful parameter or
avoidance inputs. The same original sphere is fixed throughout. -/
def mixedTripleFiniteChoiceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (n : ℕ) (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff SphereModel JFour ∞ g →
    ∀ (U : Set ℂ) (center : Fin n → MixedTriple)
      (D : ∀ i, MixedTripleCoverData d g U (center i)) (η : ℝ), 0<η →
    ∀ R : Set MixedTriple, IsCompact R → NoMixedTriplesOn d g R →
    (∀ v : Parameters (n*2), ‖v‖<η →
      ContMDiff IPlane JFour ∞ (mixedMasterFamily D v)) →
    (∀ v : Parameters (n*2), ‖v‖<η → ∀ i,
      MapsTo (mixedMasterFamily D v) (D i).sourceBuffer (D i).chart.source) →
    ∃ v : Parameters (n*2), ‖v‖<η ∧
      NoMixedTriplesOn (mixedMasterFamily D v) g (R ∪ ⋃ i,(D i).core)

end Poincare4D.ActualMixedTripleFiniteChoice
