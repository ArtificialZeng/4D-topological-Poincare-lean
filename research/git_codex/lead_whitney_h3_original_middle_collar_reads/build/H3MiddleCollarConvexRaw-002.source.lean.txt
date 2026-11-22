import H3OriginalMiddleTubes
import NativeWhitneyPhysicalSeamTarget
import NativeWhitneyCompleteEdgeStripTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)

namespace Poincare4D.H3.OriginalMiddleEdge

abbrev StripPoint := ℝ × ℝ

def stripRoom (J : Set ℝ) (r : ℝ) : Set StripPoint := J ×ˢ Ioo (-r) r

/-- Real normal reading in the indicated direction of the selected tube chart. -/
def stripNormalProbe (n : ℂ) : ℂ →L[ℝ] ℝ :=
  n.re • Complex.reCLM + n.im • Complex.imCLM

def stripInwardJet (F : StripPoint → ℂ × ℂ) (p : StripPoint) : ℂ :=
  (fderiv ℝ F p (0,1)).2

def convexStripCoordinates (C M : StripPoint → ℂ × ℂ) (θ : ℝ → ℝ)
    (p : StripPoint) : ℂ × ℂ :=
  (1 - θ p.1) • C p + θ p.1 • M p

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The actual open overlap in a single, fixed native sheet tube. Inward jets
are computed in its inverse chart. The common positive direction is explicit. -/
structure PhysicalStripOverlap
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (A : ℝ → X)
    (J : Set ℝ) (r : ℝ) (C M : StripPoint → X) (θ : ℝ → ℝ) (n : ℝ → ℂ) : Prop where
  time_open : IsOpen J
  width_pos : 0 < r
  corner_smooth : ContMDiffOn 𝓘(ℝ, StripPoint) JFour ∞ C (stripRoom J r)
  middle_smooth : ContMDiffOn 𝓘(ℝ, StripPoint) JFour ∞ M (stripRoom J r)
  corner_maps : MapsTo C (stripRoom J r) Φ.target
  middle_maps : MapsTo M (stripRoom J r) Φ.target
  center : ∀ t ∈ J, C (t,0) = A t ∧ M (t,0) = A t
  cutoff_smooth : ContDiffOn ℝ ∞ θ J
  cutoff_bounds : ∀ t ∈ J, θ t ∈ Icc 0 1
  probe_continuous : ContinuousOn n J
  same_inward_side : ∀ t ∈ J,
    0 < stripNormalProbe (n t) (stripInwardJet (Φ.symm ∘ C) (t,0)) ∧
    0 < stripNormalProbe (n t) (stripInwardJet (Φ.symm ∘ M) (t,0))

/-- The completed seam keeps the two physical maps on their pure windows and
is strictly increasing in the declared normal read across the entire band. -/
def convexPhysicalStripResult
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (sheet : Set X)
    (γ : ℝ → ℂ) (A : ℝ → X) (a b : ℝ) (J : Set ℝ) (r : ℝ)
    (C M : StripPoint → X) (θ : ℝ → ℝ) (n : ℝ → ℂ) : Prop :=
  let coord := convexStripCoordinates (Φ.symm ∘ C) (Φ.symm ∘ M) θ
  let P := Φ ∘ coord
  ∃ c d η : ℝ, c < a ∧ b < d ∧ 0 < η ∧
    let band := edgeBand c d η
    band ⊆ stripRoom J r ∧
    ContMDiffOn 𝓘(ℝ, StripPoint) JFour ∞ P band ∧
    IsEmbedding (fun p : band => P p.val) ∧
    (∀ p ∈ band, Injective (mfderiv 𝓘(ℝ, StripPoint) JFour P p)) ∧
    (∀ p ∈ band, coord p ∈ Φ.source ∧ P p ∈ Φ.target ∧ Φ.symm (P p) = coord p) ∧
    (∀ p ∈ band, P p ∈ sheet ↔ p.2 = 0) ∧
    (∀ t ∈ Ioo c d, P (t,0) = A t ∧ Φ.symm (P (t,0)) = (γ t,0)) ∧
    (∀ p ∈ band, θ p.1 = 0 → P p = C p) ∧
    (∀ p ∈ band, θ p.1 = 1 → P p = M p) ∧
    (∀ t ∈ Ioo c d, StrictMonoOn
      (fun y => stripNormalProbe (n t) (Φ.symm (P (t,y))).2) (Ioo (-η) η)) ∧
    (∀ p ∈ band, 0 < stripNormalProbe (n p.1) (Φ.symm (P p)).2 ↔ 0 < p.2) ∧
    (∀ p ∈ band, stripNormalProbe (n p.1) (Φ.symm (P p)).2 < 0 ↔ p.2 < 0)

end Poincare4D.H3.OriginalMiddleEdge
