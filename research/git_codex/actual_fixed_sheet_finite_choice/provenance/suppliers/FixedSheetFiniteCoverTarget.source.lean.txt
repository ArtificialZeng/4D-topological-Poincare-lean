import LocalFixedSheetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualFixedSheetTransverseStep CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology

/-- Literal original disk/fixed-sphere coincidence set over compact C. -/
def originalMixedCoincidences {X : Type} (d : ℂ → X) (g : CellBoundary 3 → X)
    (C : Set ℂ) : Set MixedSpace := (C ×ˢ univ) ∩ {q | d q.1 = g q.2}

/-- The residual is formed from the original compact source product, not from
an assumed finite hit list or an already transverse disk. -/
def mixedResidual {n : ℕ} (C : Set ℂ) (K : Fin n → Set MixedSpace) : Set MixedSpace :=
  (C ×ˢ univ) \ ⋃ i, interior (K i)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Real chart, source chart, bump, compact core and buffered support. No
transverse replacement or successful parameter is a field. -/
structure FixedSheetCoverData (d : ℂ → X) (g : CellBoundary 3 → X)
    (U : Set ℂ) (p : MixedSpace) where
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  pairChart : PartialDiffeomorph MixedModel (𝓘(ℝ,MixedVector)) MixedSpace MixedVector ∞
  bump : ℂ → ℝ
  pairBuffer : Set MixedSpace
  pairCore : Set MixedSpace
  sourceBuffer : Set ℂ
  smooth_bump : ContMDiff IPlane 𝓘(ℝ) ∞ bump
  compact_support : HasCompactSupport bump
  bump_bounds : ∀ z, bump z ∈ Icc (0:ℝ) 1
  support_permitted : tsupport bump ⊆ U
  open_pairBuffer : IsOpen pairBuffer
  center_in_buffer : p ∈ pairBuffer
  compact_closure : IsCompact (closure pairBuffer)
  compact_pairCore : IsCompact pairCore
  center_in_core : p ∈ interior pairCore
  core_subset_buffer : pairCore ⊆ pairBuffer
  pair_chart_safe : closure pairBuffer ⊆ pairChart.source
  compact_sourceBuffer : IsCompact sourceBuffer
  support_subset_source : tsupport bump ⊆ sourceBuffer
  fst_buffer : MapsTo Prod.fst (closure pairBuffer) sourceBuffer
  chart_safe : MapsTo d sourceBuffer chart.source
  snd_chart_safe : ∀ q ∈ closure pairBuffer, g q.2 ∈ chart.source
  left_one : ∀ q ∈ closure pairBuffer, bump q.1 = 1

/-- Original fixed-sheet raw producer. No finite cover, local perturbation,
compact residual transversality or successful parameter is an input. -/
def fixedSheetFiniteCoverTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (C U : Set ℂ), IsCompact C → IsOpen U →
    (∀ q ∈ originalMixedCoincidences d g C,
      q.1 ∈ U ∧ JFour.IsInteriorPoint (d q.1)) →
    ∃ (n : ℕ) (center : Fin n → MixedSpace)
      (data : ∀ i, FixedSheetCoverData d g U (center i)),
      (∀ i, center i ∈ originalMixedCoincidences d g C) ∧
      originalMixedCoincidences d g C ⊆ ⋃ i, interior (data i).pairCore ∧
      IsCompact (mixedResidual C (fun i => (data i).pairCore)) ∧
      (∀ q ∈ mixedResidual C (fun i => (data i).pairCore), d q.1 ≠ g q.2) ∧
      NativeMixedSurjectiveOn d g (mixedResidual C (fun i => (data i).pairCore))

#print axioms fixedSheetFiniteCoverTarget
end Poincare4D.ActualFixedSheetFiniteCover
