import ActualSelfPairsConsumer
import DifferentialGeometry.Topology.Compactness.FiniteRefinement

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativePairCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition

/-- Orientation permits exactly one endpoint to be movable. -/
def pairLeft (swapped : Bool) (p : ℂ × ℂ) : ℂ := if swapped then p.2 else p.1
def pairRight (swapped : Bool) (p : ℂ × ℂ) : ℂ := if swapped then p.1 else p.2

def coincidences {X : Type} (d : ℂ → X) (K : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {p | p∈K ∧ d p.1=d p.2}

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Concrete compact buffers for one original coincidence. The chart is the
canonical native interior chart at the ORIGINAL first image, independent of
orientation. The source buffer contains BOTH endpoint projections, but only
bump support must lie inside the permitted modification region. -/
structure PairCoverData (d : ℂ → X) (U : Set ℂ) (p : ℂ × ℂ) where
  swapped : Bool
  bump : ℂ → ℝ
  pairBuffer : Set (ℂ × ℂ)
  pairCore : Set (ℂ × ℂ)
  sourceBuffer : Set ℂ
  smooth_bump : ContMDiff IPlane 𝓘(ℝ) ∞ bump
  compact_support : HasCompactSupport bump
  bump_bounds : ∀ z, bump z∈Icc (0 : ℝ) 1
  support_permitted : tsupport bump ⊆ U
  open_pairBuffer : IsOpen pairBuffer
  center_in_buffer : p∈pairBuffer
  compact_closure : IsCompact (closure pairBuffer)
  compact_pairCore : IsCompact pairCore
  center_in_core : p∈interior pairCore
  core_subset_buffer : pairCore ⊆ pairBuffer
  compact_sourceBuffer : IsCompact sourceBuffer
  support_subset_source : tsupport bump ⊆ sourceBuffer
  fst_buffer : MapsTo Prod.fst (closure pairBuffer) sourceBuffer
  snd_buffer : MapsTo Prod.snd (closure pairBuffer) sourceBuffer
  chart_safe : sourceBuffer ⊆ d ⁻¹' (nativeInteriorChart (d p.1)).source
  left_one : ∀ q∈closure pairBuffer, bump (pairLeft swapped q)=1
  right_zero : ∀ q∈closure pairBuffer, bump (pairRight swapped q)=0

/-- RAW finite cover of ALL initial coincidences in the actual compact
pair region K. No chart, bump, finite cover or perturbation is an input. -/
def relativeFinitePairCoverTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (_hS : IsCompact S) (_hU : IsOpen U)
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (_hprotected : InjOn d (S \ U))
    (K : Set (ℂ × ℂ)) (_hK : IsCompact K)
    (_hKS : K ⊆ S ×ˢ S) (_hneq : ∀ p∈K, p.1≠p.2),
    ∃ (t : Finset (coincidences d K))
      (data : ∀ p : coincidences d K, PairCoverData d U p),
      coincidences d K ⊆ ⋃ i∈t, interior (data i).pairCore

end Poincare4D.ActualRelativePairCover
