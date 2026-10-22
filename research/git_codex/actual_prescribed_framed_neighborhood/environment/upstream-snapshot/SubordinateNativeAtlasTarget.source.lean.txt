import CompactFrameAtlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Concrete finite source atlas, partition and auxiliary cutoffs. None is
assumed by the original raw thickening target. -/
structure SubordinateNativeAtlas (d : ℂ → X) (S O : Set ℂ) where
  n : ℕ
  charts : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞
  weights : Fin n → ℂ → ℝ
  cutoffs : Fin n → ℂ → ℝ
  compactSets : Fin n → Set ℂ
  room : Set ℂ
  room_open : IsOpen room
  contains : S ⊆ room
  room_subset : room ⊆ O
  weights_smooth : ∀ i, ContDiff ℝ ∞ (weights i)
  cutoffs_smooth : ∀ i, ContDiff ℝ ∞ (cutoffs i)
  weight_support : ∀ i, tsupport (weights i) ⊆ O ∩ d ⁻¹' (charts i).source
  weight_sum : ∀ z ∈ room, ∑ i, weights i z = 1
  cutoff_one_near : ∀ i, ∀ᶠ z in 𝓝ˢ (tsupport (weights i)), cutoffs i z = 1
  compactSets_compact : ∀ i, IsCompact (compactSets i)
  cutoff_support : ∀ i, tsupport (cutoffs i) ⊆ compactSets i
  charts_contain : ∀ i, MapsTo d (compactSets i) (charts i).source

def subordinateNativeAtlasTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (O : Set ℂ) (hO : IsOpen O) (hSO : S ⊆ O)
    (hr : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z ∈ S, JFour.IsInteriorPoint (d z)),
    Nonempty (SubordinateNativeAtlas d S O)

end Poincare4D.ActualImmersedNormalThickening
