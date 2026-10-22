import ContinuousWhitneyFilling
import Mathlib.Geometry.Manifold.ImmersionDiff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
abbrev IPlane := 𝓘(ℝ,ℂ)
abbrev JFour := 𝓡∂ 4
abbrev ICoord := 𝓘(ℝ,Ambient)
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual manifold-valued replacement and homotopy, fixed outside U and
with genuine source germs outside a compact support strictly inside U. -/
def RelativeReplacement (δ d : ℂ→X) (U : Set ℂ) : Prop :=
  Continuous d ∧ ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧
    (∀ z, z∉C → d=ᶠ[𝓝 z] δ) ∧
    ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧
      ∀ t z, z∉U → H (t,z)=δ z

/-- FULL RAW TARGET. No chart containing the whole image or successful
replacement is an input. Only the ORIGINAL compact working-image is interior.
Rank-two immersion is not transverse-double-point genericity or DET. -/
def manifoldRelativeImmersionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ→X) (_hδ : Continuous δ)
    (S N U : Set ℂ) (_hS : IsCompact S) (_hN : IsCompact N) (_hU : IsOpen U)
    (_hNU : N⊆U) (_hUS : U⊆S)
    (_hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (_himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)),
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d U

/-- Local CP1 smoothing: a genuine chart controls only the selected source
patch V. Elsewhere δ may have image in arbitrarily many other charts. -/
def chartSupportedSmoothTarget : Prop :=
  ∀ (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (_hδ : Continuous δ) (V U B N : Set ℂ)
    (_hV : IsOpen V) (_hU : IsOpen U) (_hB : IsCompact B) (_hN : IsCompact N)
    (_hNU : N⊆U) (_hUB : U⊆B) (_hBV : B⊆V)
    (_hchart : MapsTo δ V e.source)
    (_hsmooth : ∀ z∈V, z∉N → ContMDiffAt IPlane JFour ∞ δ z),
    ∃ d : ℂ→X, (∀ z∈V, ContMDiffAt IPlane JFour ∞ d z) ∧ RelativeReplacement δ d U

/-- Local CP1 immersion: preserve an ARBITRARY old compact immersed locus A,
which need not lie in this chart. Actual coordinate stability is required
inside the patch; outside it the old map's germs are retained. -/
def chartSupportedImmersionTarget : Prop :=
  ∀ (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (_hδ : ContMDiff IPlane JFour ∞ δ) (V U B K A : Set ℂ)
    (_hV : IsOpen V) (_hU : IsOpen U) (_hB : IsCompact B)
    (_hK : IsCompact K) (_hA : IsCompact A) (_hKU : K⊆U) (_hUB : U⊆B) (_hBV : B⊆V)
    (_hchart : MapsTo δ V e.source)
    (_himmA : ∀ z∈A, Injective (mfderiv IPlane JFour δ z)),
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈K∪A, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d U

end Poincare4D.ManifoldRelativeImmersion
