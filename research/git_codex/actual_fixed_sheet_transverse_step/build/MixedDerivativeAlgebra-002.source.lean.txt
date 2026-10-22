import FixedSheetPatch
import NativePairDerivativeAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology

/-- The actual two DIFFERENT source tangent models have total dimension four. -/
theorem mixed_ranges_complementary
    (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hs : Surjective (A.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2))) -
      B.comp (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 2))))) :
    IsCompl A.range B.range := by
  let D : MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    A.comp (ContinuousLinearMap.fst ℝ ℂ _) - B.comp (ContinuousLinearMap.snd ℝ ℂ _)
  have hd : Module.finrank ℝ MixedVector=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [MixedVector,Module.finrank_prod]
  have hi : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  have hdis : Disjoint A.range B.range := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB
    obtain ⟨u,hu⟩:=hzA
    obtain ⟨v,hv⟩:=hzB
    change A u=z at hu
    change B v=z at hv
    have he : D (u,v)=D (0,0) := by
      change A u-B v=A 0-B 0
      rw [hu,hv,map_zero,map_zero,sub_self,sub_self]
    have hu0 : u=0 := congrArg Prod.fst (hi he)
    simpa only [hu0,map_zero] using hu.symm
  have hsup : A.range ⊔ B.range=⊤ := by
    apply top_unique
    intro z _
    obtain ⟨⟨u,v⟩,huv⟩:=hs z
    change A u-B v=z at huv
    rw [←huv]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show A u∈A.range from ⟨u,rfl⟩))
      (Submodule.mem_sup_right (show B v∈B.range from ⟨v,rfl⟩))
  exact ⟨hdis,codisjoint_iff.mpr hsup⟩

/-- Native complementary ranges after the explicit equality transport to the
same image point. No global trivialization of a tangent plane is chosen. -/
theorem native_mixed_complementary
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (β : ℂ → X) (g : CellBoundary 3 → X)
    (hβ : ContMDiff IPlane JFour ∞ β) (hg : ContMDiff SphereModel JFour ∞ g)
    (V : Set MixedSpace) (hV : NativeMixedSurjectiveOn β g V) :
    ∀ q∈V, ∀ h : g q.2=β q.1,
      IsCompl (mfderiv IPlane JFour β q.1).range
        (((tangentTransport h).toContinuousLinearMap.comp
          (mfderiv SphereModel JFour g q.2)).range) := by
  intro q hq h
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β q.1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv SphereModel JFour g q.2
  have hfst := mfderiv_comp q (hβ.mdifferentiableAt (x:=q.1) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst q)
  have hsnd := mfderiv_comp q (hg.mdifferentiableAt (x:=q.2) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd q)
  have hs := hV q hq h.symm
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd] at hs
  have ht : (tangentTransport h).toContinuousLinearMap.comp B=B := by
    ext v
    exact ActualLocalPairTransversality.tangentTransport_apply_native h (B v)
  change IsCompl A.range (((tangentTransport h).toContinuousLinearMap.comp B).range)
  rw [ht]
  exact mixed_ranges_complementary A B hs

/-- Actual mixed coincidences on a compact disk source against the entire
original compact sphere are finite once native transversality is supplied.
This consumes transversality; it does not pretend to produce it. -/
theorem finite_original_mixed_coincidences
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (g : CellBoundary 3 → X)
    (hβ : ContMDiff IPlane JFour ∞ β) (hg : ContMDiff SphereModel JFour ∞ g)
    (S : Set ℂ) (hS : IsCompact S)
    (hs : NativeMixedSurjectiveOn β g (S ×ˢ univ)) :
    {q : MixedSpace | q.1∈S ∧ β q.1=g q.2}.Finite := by
  have hf : ContMDiff MixedModel JFour ∞ (β ∘ (Prod.fst : MixedSpace → ℂ)) := hβ.comp contMDiff_fst
  have hgg : ContMDiff MixedModel JFour ∞ (g ∘ (Prod.snd : MixedSpace → CellBoundary 3)) := hg.comp contMDiff_snd
  have hd : Module.finrank ℝ MixedVector=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [MixedVector,Module.finrank_prod]
  have H := DifferentialGeometry.Topology.finite_coincidences_of_hasMFDerivWithinAt_sub_injective
    (I:=MixedModel) (J:=JFour) (hS.prod isCompact_univ)
    hf.continuous.continuousOn hgg.continuous.continuousOn
    (fun q hq heq=>⟨_,_,(hf.mdifferentiableAt (x:=q) (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      (hgg.mdifferentiableAt (x:=q) (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr (hs q hq heq)⟩)
  simpa only [mem_prod,mem_univ,and_true,Function.comp_apply] using H
end Poincare4D.ActualFixedSheetTransverseStep
