import ConstructedNormalFamily
import ChartMotionConsumers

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
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] {n : ℕ}

theorem rawConstructedNormalFamilyConsumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S)
    (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (O : Set ℂ) (hO : IsOpen O)
    (hv : ∀ j, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z, v j z⟩ : TangentBundle JFour X)) O)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφsupp : ∀ i, tsupport (φ i) ⊆ O ∩ d ⁻¹' (e i).source)
    (q : Fin n → ℂ → ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (K : Fin n → Set ℂ) (hK : ∀ i, IsCompact (K i))
    (hqsupp : ∀ i, tsupport (q i) ⊆ K i)
    (hchart : ∀ i, MapsTo d (K i) (e i).source) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ ∃ r : ℝ, 0 < r ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p => masterFamily e q d (weightedNormalParameters d v e φ p) p.1)
        (Ω ×ˢ ball (0 : ℂ) r) ∧
      (∀ z, masterFamily e q d (weightedNormalParameters d v e φ (z,0)) z = d z) :=
  constructed_normal_family_smooth d hd S hS v O hO hv e φ hφ hφsupp q hq K hK hqsupp hchart

end Poincare4D.ActualImmersedNormalThickening

#print axioms Poincare4D.ActualImmersedNormalThickening.rawConstructedNormalFamilyConsumer
