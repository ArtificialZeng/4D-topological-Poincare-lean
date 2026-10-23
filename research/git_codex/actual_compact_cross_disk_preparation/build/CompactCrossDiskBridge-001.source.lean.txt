import CompactCrossDiskTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactCrossDiskPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Finite actual sphere-source pairs control the original source parameters
hitting the compact second disk. No injectivity of the second disk is assumed. -/
theorem finite_hits_of_sphere_cover
    {X : Type} (β e : ℂ → X) (C K : Set ℂ)
    (q : CellBoundary 3 → ℂ) (hcover : K⊆range q)
    (hfinite : {p : MixedSpace | p.1∈C ∧ β p.1=e (q p.2)}.Finite) :
    {z : ℂ | z∈C ∧ β z∈e '' K}.Finite := by
  apply (hfinite.image Prod.fst).subset
  intro z hz
  obtain ⟨w,hw,heq⟩ := hz.2
  obtain ⟨s,hs⟩ := hcover hw
  refine ⟨(z,s),⟨hz.1,?_⟩,rfl⟩
  rw [hs]
  exact heq.symm

/-- This is an explicit bridge, not the final theorem: the smooth compact
sphere-cover producer is discharged in the final Core. -/
theorem compactCrossDiskPreparation_of_sphere_cover
    (hcover : ∀ K : Set ℂ, IsCompact K →
      ∃ q : CellBoundary 3 → ℂ, ContMDiff SphereModel IPlane ∞ q ∧ K⊆range q) :
    compactCrossDiskPreparationTarget := by
  intro X _ _ _ _ d e hd he S C U A K hS hC hCS hCU hU hA hAS hK
    himm hint htrans htriple hclean
  obtain ⟨q,hq,hKq⟩ := hcover K hK
  let g : CellBoundary 3 → X := e ∘ q
  have hg : ContMDiff SphereModel JFour ∞ g := he.comp hq
  obtain ⟨β,hβ,hrank,hinterior,hself,htrips,hboundary,hrelative,_hmixed,hfinite,_hcompl,hε⟩ :=
    fixedSheetProtectedPreparationTarget_holds X d g hd hg S C U A
      hS hC hCS hU hA hAS himm hint htrans htriple hclean
      (fun p hp => hCU hp.1.1)
  exact ⟨β,hβ,hrank,hinterior,hself,htrips,hboundary,hrelative,
    finite_hits_of_sphere_cover β e C K q hKq hfinite,hε⟩

end Poincare4D.ActualCompactCrossDiskPreparation
#print axioms Poincare4D.ActualCompactCrossDiskPreparation.finite_hits_of_sphere_cover
#print axioms Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskPreparation_of_sphere_cover
