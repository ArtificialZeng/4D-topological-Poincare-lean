import SourceDiskCoordinates
import WeightedNormalJet
import SourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySameFreeCoordinates
open WholeWhitneyCollar ActualCollarImmersionBridge ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction

/-- Canonical smooth quotient coordinates from these literal free columns and
this thickening's actual vertical derivative, with the same compact lens. -/
def nativeWhitneySameFreeCoordinatesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (Ω : Opens ℂ)
    (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z)) (H : ℂ × ℂ → X)
    (hS : (planeCoordinates ⁻¹' lens) ⊆ Ω)
    (hrank : ∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ Ω, JFour.IsInteriorPoint (d z))
    (hv : ∀ i, ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,v i z⟩ : TangentBundle JFour X)) Ω),
    (∀ z ∈ Ω, H (z,0) = d z) →
    (∀ z ∈ Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      (∀ i, b i = (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
      ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
        mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap ∧
        ∀ w : ℂ, L (0,w) = frameColumn (fun i => v i z) w) →
    let S : Set ℂ := planeCoordinates ⁻¹' lens
    let R : RegularRoom d S := ⟨Ω,hS,hrank,hint⟩
    ∃ (b : ∀ z : Ω, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
      (hb : ∀ (z : Ω) i, b z i = (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z))
      (hs : smoothBasisCoordinates hd Ω (roomCharts hd R) b),
      let B : SmoothNormalCoordinateData d hd S := ⟨R,roomCharts hd R,v,hv,b,hb,hs⟩
      (globalTrivialization B).baseSet = univ ∧
      (globalTrivialization B).IsLinear ℝ ∧
      globalTrivializationSmooth B (globalTrivialization B) ∧
      (∀ (z : Ω) (q : DiskNormalQuotient d z),
        globalTrivialization B ⟨z,q⟩ = (z,basisCoordinate (b z) q)) ∧
      (∀ (z : Ω) i, basisCoordinate (b z)
        (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) = Complex.basisOneI i) ∧
      (∀ (z : Ω) (w : ℂ), (globalTrivialization B).toOpenPartialHomeomorph.symm (z,w) =
        (⟨z, Submodule.Quotient.mk (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w))⟩ :
          NormalTotal d (Ω : Set ℂ))) ∧
      (diskTrivialization B).baseSet = univ ∧ (diskTrivialization B).IsLinear ℝ ∧
      (∀ (z : S) (q : DiskNormalQuotient d z),
        (diskTrivialization B ⟨z,q⟩).2 =
          (globalTrivialization B ⟨⟨z,hS z.property⟩,q⟩).2) ∧
      (∀ (z : S) (w : ℂ), (diskTrivialization B ⟨z, Submodule.Quotient.mk
        (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w))⟩).2 = w) ∧
      ∀ z : S, H (z,0) = d z

end Poincare4D.ActualNativeWhitneySameFreeCoordinates
#print axioms Poincare4D.ActualNativeWhitneySameFreeCoordinates.nativeWhitneySameFreeCoordinatesTarget
