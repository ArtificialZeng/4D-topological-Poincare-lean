import SmoothNormalFrameFinal
import NativeLocalRateCutoff

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.RelativeNormalTargets
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle

/-- CP1: prescribed actual continuous nonzero quotient data is smoothed
relative to an independent original native lift, with no success input. -/
def relativeSmoothNonzeroOnCompactTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [ContractibleSpace S]
    (_himm : ∀z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ∀z:S,DiskNormalQuotient d z)
    (_hsigma : Continuous (fun z:S=>(⟨z,sigma z⟩ : NormalTotal d S)))
    (_hnonzero : ∀z:S,sigma z≠0)
    (a : ∀z:ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (_hO : IsOpen O)
    (_ha : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,a z⟩ : TangentBundle JFour X)) O)
    (_hagrees : ∀z:S,(z:ℂ)∈O→(Submodule.Quotient.mk (a z) : DiskNormalQuotient d z)=sigma z)
    (K : Set ℂ) (_hK : IsCompact K) (_hKS : K⊆S∩O),
    ∃v : ∀z:ℂ,TangentSpace JFour (d z),
      ContMDiff IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
        (fun z=>(⟨d z,v z⟩ : TangentBundle JFour X)) ∧
      (∀z∈S,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
      ∃N : Set ℂ,IsOpen N ∧ K⊆N ∧ N⊆O ∧ ∀z∈N,v z=a z

/-- Full open-neighborhood target. The continuous sigma is a legitimate
explicit topological input; no Whitney obstruction vanishing is asserted. -/
def relativeSmoothNonzeroNormalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [ContractibleSpace S]
    (_himm : ∀z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ∀z:S,DiskNormalQuotient d z)
    (_hsigma : Continuous (fun z:S=>(⟨z,sigma z⟩ : NormalTotal d S)))
    (_hnonzero : ∀z:S,sigma z≠0)
    (a : ∀z:ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (_hO : IsOpen O)
    (_ha : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,a z⟩ : TangentBundle JFour X)) O)
    (_hagrees : ∀z:S,(z:ℂ)∈O→(Submodule.Quotient.mk (a z) : DiskNormalQuotient d z)=sigma z)
    (K : Set ℂ) (_hK : IsCompact K) (_hKS : K⊆S∩O),
    ∃Omega : Set ℂ,IsOpen Omega ∧ S⊆Omega ∧
      (∀z∈Omega,Injective (mfderiv IPlane JFour d z)) ∧
      (∀z∈Omega,JFour.IsInteriorPoint (d z)) ∧
      ∃v : ∀z:ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=>(⟨d z,v z⟩ : TangentBundle JFour X)) Omega ∧
        (∀z∈Omega,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃N : Set ℂ,IsOpen N ∧ K⊆N ∧ N⊆O∩Omega ∧ ∀z∈N,v z=a z

#print relativeSmoothNonzeroOnCompactTarget
#print relativeSmoothNonzeroNormalTarget
end Poincare4D.RelativeNormalTargets
