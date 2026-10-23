import OriginalFamilyFibersTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFamilySheetFibers
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep

/-- Complementary native tangent ranges supply the exact mixed derivative
surjectivity needed by the existing protected mixed-triple producer. -/
theorem native_mixed_of_complementary
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (V : Set MixedSpace)
    (hc : ∀ q∈V, ∀ h : g q.2=d q.1,
      IsCompl (mfderiv IPlane JFour d q.1).range
        (((tangentTransport h).toContinuousLinearMap.comp
          (mfderiv SphereModel JFour g q.2)).range)) :
    NativeMixedSurjectiveOn d g V := by
  intro q hq heq
  have hcomp := hc q hq heq.symm
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d q.1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv SphereModel JFour g q.2
  have ht : (tangentTransport heq.symm).toContinuousLinearMap.comp B=B := by
    ext v
    exact ActualLocalPairTransversality.tangentTransport_apply_native heq.symm (B v)
  change IsCompl A.range (((tangentTransport heq.symm).toContinuousLinearMap.comp B).range) at hcomp
  rw [ht] at hcomp
  have hfst := mfderiv_comp q (hd.mdifferentiableAt (x:=q.1) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst q)
  have hsnd := mfderiv_comp q (hg.mdifferentiableAt (x:=q.2) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd q)
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd]
  intro y
  have hy : y∈A.range ⊔ B.range := by
    rw [codisjoint_iff.mp hcomp.codisjoint]
    trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  change A u=a at hu
  change B v=b at hv
  refine ⟨(u,-v),?_⟩
  change A u-B (-v)=y
  rw [map_neg,sub_neg_eq_add,hu,hv,hab]

end Poincare4D.ActualOriginalFamilySheetFibers
