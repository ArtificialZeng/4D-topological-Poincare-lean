import RelativeNormalMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.RelativeNormalConsumers
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open RelativeNormalTargets RelativeNormalMain

theorem exact_raw_compact_target : relativeSmoothNonzeroOnCompactTarget :=
  RelativeNormalCompact.relativeSmoothNonzeroOnCompactTarget_holds

theorem exact_raw_open_target : relativeSmoothNonzeroNormalTarget :=
  relativeSmoothNonzeroNormalTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Every input is original data. In particular a is smooth only on O and
the given continuous nonzero sigma is independent of any chosen basis. -/
theorem expanded_original_relative_consumer
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (himm : ∀z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ∀z:S,DiskNormalQuotient d z)
    (hsigma : Continuous (fun z:S=>(⟨z,sigma z⟩ : NormalTotal d S)))
    (hnonzero : ∀z:S,sigma z≠0)
    (a : ∀z:ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (hO : IsOpen O)
    (ha : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,a z⟩ : TangentBundle JFour X)) O)
    (hagrees : ∀z:S,(z:ℂ)∈O→(Submodule.Quotient.mk (a z) : DiskNormalQuotient d z)=sigma z)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K⊆S∩O) :
    ∃Omega : Set ℂ,IsOpen Omega ∧ S⊆Omega ∧
      (∀z∈Omega,Injective (mfderiv IPlane JFour d z)) ∧
      (∀z∈Omega,JFour.IsInteriorPoint (d z)) ∧
      ∃v : ∀z:ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=>(⟨d z,v z⟩ : TangentBundle JFour X)) Omega ∧
        (∀z∈Omega,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃N : Set ℂ,IsOpen N ∧ K⊆N ∧ N⊆O∩Omega ∧ ∀z∈N,v z=a z :=
  relativeSmoothNonzeroNormalTarget_holds X d hd S hS himm hint sigma hsigma hnonzero
    a O hO ha hagrees K hK hKS

/-- Empty prescription permits a completely arbitrary native a: no global
smoothness of a or nonempty K is silently required. -/
theorem empty_prescription_consumer
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (himm : ∀z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ∀z:S,DiskNormalQuotient d z)
    (hsigma : Continuous (fun z:S=>(⟨z,sigma z⟩ : NormalTotal d S)))
    (hnonzero : ∀z:S,sigma z≠0) (a : ∀z:ℂ,TangentSpace JFour (d z)) :
    ∃Omega : Set ℂ,IsOpen Omega ∧ S⊆Omega ∧
      (∀z∈Omega,Injective (mfderiv IPlane JFour d z)) ∧
      (∀z∈Omega,JFour.IsInteriorPoint (d z)) ∧
      ∃v : ∀z:ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=>(⟨d z,v z⟩ : TangentBundle JFour X)) Omega ∧
        (∀z∈Omega,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃N : Set ℂ,IsOpen N ∧ N=∅ ∧ ∀z∈N,v z=a z := by
  obtain ⟨Omega,hO,hSO,hi,hin,v,hv,hn,N,hN,_hKN,hNO,heq⟩ :=
    relativeSmoothNonzeroNormalTarget_holds X d hd S hS himm hint sigma hsigma hnonzero
      a ∅ isOpen_empty (by simp) (by simp) ∅ isCompact_empty (by simp)
  refine ⟨Omega,hO,hSO,hi,hin,v,hv,hn,N,hN,?_,heq⟩
  exact subset_empty_iff.mp (hNO.trans inter_subset_left)

#print axioms exact_raw_compact_target
#print axioms exact_raw_open_target
#print axioms expanded_original_relative_consumer
#print axioms empty_prescription_consumer
end Poincare4D.RelativeNormalConsumers
