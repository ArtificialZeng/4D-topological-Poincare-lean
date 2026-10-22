import SupportedNormalCoordinates

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {n : ℕ}

/-- Source-varying parameters built from the SAME actual native frame, with
the support weight applied once to each coordinate column. These parameters
are intended for auxiliary master cutoffs equal to one near these supports. -/
def weightedNormalParameters
    (d : ℂ → X) (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) : ℂ × ℂ → Parameters n :=
  fun p i => -(p.2.re • (show Ambient from φ i p.1 • (mfderiv JFour ICoord (e i) (d p.1) (v 0 p.1))) +
    p.2.im • (show Ambient from φ i p.1 • (mfderiv JFour ICoord (e i) (d p.1) (v 1 p.1))))

theorem weighted_normal_parameters_zero
    (d : ℂ → X) (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) (z : ℂ) : weightedNormalParameters d v e φ (z,0) = 0 := by
  funext i
  change -((0 : ℝ) • (show Ambient from φ i z • (mfderiv JFour ICoord (e i) (d z) (v 0 z))) +
    (0 : ℝ) • (show Ambient from φ i z • (mfderiv JFour ICoord (e i) (d z) (v 1 z)))) = 0
  simp only [zero_smul, add_zero, neg_zero, Pi.zero_apply]

/-- Genuine joint source/normal smoothness, proved from the native tangent
sections and subordinate scalar supports, rather than assumed as a desired
parameter lift. No globally smooth chart derivative is used. -/
theorem weighted_normal_parameters_joint_smooth
    (d : ℂ → X) (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hv : ∀ j, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z, v j z⟩ : TangentBundle JFour X)) Ω)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hsupp : ∀ i, tsupport (φ i) ⊆ Ω ∩ d ⁻¹' (e i).source) :
    ContDiff ℝ ∞ (weightedNormalParameters d v e φ) := by
  apply contDiff_pi.mpr
  intro i
  have hc (j : Fin 2) := supported_native_coordinate_smooth d (v j) Ω hΩ (hv j)
    (e i) (φ i) (hφ i) (hsupp i)
  have hre : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  exact ((hre.smul ((hc 0).comp contDiff_fst)).add
    (him.smul ((hc 1).comp contDiff_fst))).neg

end Poincare4D.ActualImmersedNormalThickening
