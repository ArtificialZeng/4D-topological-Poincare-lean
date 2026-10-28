import OriginalMixedPreparationTarget
import OriginalMixedTransportCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalMixedTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Real original-plane transversality implies finiteness of the ACTUAL pairs
on compact source disks, by local uniqueness of the four-dimensional mixed
coincidence equation. No global injectivity or self-transversality of g is used. -/
theorem finite_plane_mixed_coincidences
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d g : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff IPlane JFour ∞ g)
    (C K : Set ℂ) (hC : IsCompact C) (hK : IsCompact K)
    (hreg : PlaneMixedSurjectiveOn d g (C ×ˢ K)) :
    {p : ℂ × ℂ | p.1∈C ∧ p.2∈K ∧ d p.1=g p.2}.Finite := by
  have hf : ContMDiff (IPlane.prod IPlane) JFour ∞
      (d ∘ (Prod.fst : ℂ × ℂ → ℂ)) := hd.comp contMDiff_fst
  have hgg : ContMDiff (IPlane.prod IPlane) JFour ∞
      (g ∘ (Prod.snd : ℂ × ℂ → ℂ)) := hg.comp contMDiff_snd
  have hdim : Module.finrank ℝ (ℂ × ℂ)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Module.finrank_prod]
  have H := DifferentialGeometry.Topology.finite_coincidences_of_hasMFDerivWithinAt_sub_injective
    (I:=IPlane.prod IPlane) (J:=JFour) (hC.prod hK)
    hf.continuous.continuousOn hgg.continuous.continuousOn
    (fun p hp heq => ⟨_,_,(hf.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      (hgg.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hreg p hp heq)⟩)
  simpa only [mem_prod,Function.comp_apply,and_assoc] using H

/-- The existing finite Sard construction supplies ONE common replacement
for the whole finite family. We retain and transport its actual mixed
derivative information, rather than reducing the output to finite image hits. -/
theorem compactOriginalPlanesTransverseTarget_holds : compactOriginalPlanesTransverseTarget := by
  intro X _ _ _ _ κ _ ι _ e K d he hK hd S C U A B O hS hC hCS hCU hU hA hAS
    himm hint htrans htriple hclean hB hO hdBO
  choose R q _hR _hq hqs hKq using fun i =>
    ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds (K i) (hK i)
  let g : κ → CellBoundary 3 → X := fun i => e i ∘ q i
  have hg : ∀ i, ContMDiff SphereModel JFour ∞ (g i) := fun i => (he i).comp (hqs i)
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg,hBO⟩ :=
    ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds
      X κ ι g d hg hd S C U A B O hS hC hCS hCU hU hA hAS
      himm hint htrans htriple hclean hB hO hdBO
  have htransport (i : κ) := originalMixedTransportTarget_holds X β (e i) (q i)
    hβ (he i) (hqs i) C (K i) (hKq i) (hreg i)
  have hpair (i : κ) : {p : ℂ × ℂ | p.1∈C ∧ p.2∈K i ∧ β p.1=e i p.2}.Finite :=
    finite_plane_mixed_coincidences β (e i) hβ (he i) C (K i) hC (hK i) (htransport i).1
  have hhits (i : κ) : {z : ℂ | z∈C ∧ β z∈e i '' K i}.Finite := by
    apply ((hpair i).image Prod.fst).subset
    rintro z ⟨hz,y,hy,heq⟩
    exact ⟨(z,y),⟨hz,hy,heq.symm⟩,rfl⟩
  exact ⟨β,hβ,hr,hi,ht,hn,hb,hrel,(fun i => (htransport i).1),
    (fun i => (htransport i).2),hpair,hhits,hBO⟩

end Poincare4D.ActualOriginalMixedTransversality
#print axioms Poincare4D.ActualOriginalMixedTransversality.compactOriginalPlanesTransverseTarget_holds
