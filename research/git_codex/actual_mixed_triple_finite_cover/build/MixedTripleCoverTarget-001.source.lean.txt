import MixedTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualLocalTripleExclusion ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Actual original two movable disk sheets against one FIXED sphere.
No permutation replaces the sphere by a third disk sheet. -/
structure MixedTripleCoverData {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (d : ℂ → X) (g : CellBoundary 3 → X) (U : Set ℂ) (q : MixedTriple) where
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  pairChart : PartialDiffeomorph MixedTripleModel 𝓘(ℝ,MixedTripleVector)
    MixedTriple MixedTripleVector ∞
  leftBump : ℂ → ℝ
  rightBump : ℂ → ℝ
  buffer : Set MixedTriple
  core : Set MixedTriple
  sourceBuffer : Set ℂ
  smooth_left : ContDiff ℝ ∞ leftBump
  smooth_right : ContDiff ℝ ∞ rightBump
  compact_left : HasCompactSupport leftBump
  compact_right : HasCompactSupport rightBump
  bounds : ∀ z, leftBump z∈Icc (0:ℝ) 1 ∧ rightBump z∈Icc (0:ℝ) 1
  disjoint : Disjoint (tsupport leftBump) (tsupport rightBump)
  support_left_permitted : tsupport leftBump⊆U
  support_right_permitted : tsupport rightBump⊆U
  compact_source : IsCompact sourceBuffer
  support_left_buffer : tsupport leftBump⊆sourceBuffer
  support_right_buffer : tsupport rightBump⊆sourceBuffer
  source_safe : MapsTo d sourceBuffer chart.source
  open_buffer : IsOpen buffer
  compact_core : IsCompact core
  center_core : q∈interior core
  core_buffer : core⊆buffer
  core_chart : core⊆pairChart.source
  first_buffer : MapsTo (fun r : MixedTriple => r.1) buffer sourceBuffer
  second_buffer : MapsTo (fun r : MixedTriple => r.2.1) buffer sourceBuffer
  fixed_sphere_safe : ∀ r∈buffer, g r.2.2∈chart.source
  plateau : ∀ r∈buffer, leftBump r.1=1 ∧ rightBump r.1=0 ∧
    leftBump r.2.1=0 ∧ rightBump r.2.1=1

def mixedTripleResidual {n : ℕ} (S : Set ℂ) (ε : ℝ)
    (K : Fin n → Set MixedTriple) : Set MixedTriple :=
  {q | q.1∈S ∧ q.2.1∈S ∧ ε≤dist q.1 q.2.1} \ ⋃ i,interior (K i)

/-- The entire cover is produced from actual original coincidences. Residual
compactness and old avoidance hold for every positive separation scale, so
that the genuine master ball can choose its scale after the cover. -/
def mixedTripleFiniteCoverTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    (∀ q∈mixedTriples d g S, q.1∈U ∧ q.2.1∈U) →
    ∃ (n : ℕ) (center : Fin n → MixedTriple)
      (data : ∀ i, MixedTripleCoverData d g U (center i)),
      (∀ i, center i∈mixedTriples d g S) ∧
      mixedTriples d g S⊆⋃ i,interior (data i).core ∧
      ∀ ε>0, IsCompact (mixedTripleResidual S ε (fun i => (data i).core)) ∧
        NoMixedTriplesOn d g (mixedTripleResidual S ε (fun i => (data i).core))
end Poincare4D.ActualMixedTripleFiniteCover
