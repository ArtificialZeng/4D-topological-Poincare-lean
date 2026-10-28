import SelfPhysicalFamilyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalInteriorSelfPlumbing ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}

/-- Whole-source axis coordinates supply actual injectivity over the entire
old mixed neighborhood; no global immersion embedding is assumed. -/
theorem mixed_left_injective (P : IsolatedMixedPlumbing f g S K x y q) :
    InjOn f (S∩f ⁻¹' P.neighborhood) := by
  intro u hu v hv heq
  have hcoords : (u-x,(0:ℂ))=(v-x,0) :=
    (P.left_entire_axis u hu.1 hu.2).symm.trans
      ((congrArg P.plumbing.normalForm.chart heq).trans (P.left_entire_axis v hv.1 hv.2))
  have h := congrArg Prod.fst hcoords
  simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z+x) h

/-- Actual physical self-images cannot enter any existing mixed neighborhood;
this follows from its certified original-source coordinates, without asking for
an extra self/mixed separation hypothesis or shrinking the existing mixed Q. -/
theorem self_image_not_mem_mixed_neighborhood
    (P : IsolatedMixedPlumbing f g S K x y q) (z : X)
    (hz : z∈doublePointImages f S) : z∉P.neighborhood := by
  rcases hz with ⟨u,⟨p,hp,rfl⟩,rfl⟩
  intro hN
  have hN' : f p.2∈P.neighborhood := hp.2.2.2 ▸ hN
  exact hp.2.2.1 (mixed_left_injective P ⟨hp.1,hN⟩ ⟨hp.2.1,hN'⟩ hp.2.2.2)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- Membership in physical self-images supplies a genuine distinct source pair.
No nonempty assumption on the whole finite center set is needed. -/
theorem self_center_representatives (z : SelfCenters f S) :
    ∃ x y : ℂ, x∈S ∧ y∈S ∧ x≠y ∧ f x=z.val ∧ f y=z.val := by
  rcases z.property with ⟨u,⟨p,hp,hpu⟩,huz⟩
  refine ⟨p.1,p.2,hp.1,hp.2.1,hp.2.2.1,?_,?_⟩
  · exact (congrArg f hpu).trans huz
  · exact hp.2.2.2.symm.trans ((congrArg f hpu).trans huz)

/-- The complement of the ENTIRE old compact mixed support is a genuine open
set containing every actual physical self-image. Q and all its cells stay fixed. -/
theorem existing_mixed_support_complement [T2Space X] [IsManifold JFour ∞ X]
    (Q : FiniteMixedPlumbingFamily f g S K) :
    IsOpen (⋃ p : MixedPairs f g S K, mixedCell (Q.localData p))ᶜ ∧
      ∀ z : SelfCenters f S, z.val∈(⋃ p : MixedPairs f g S K, mixedCell (Q.localData p))ᶜ := by
  refine ⟨Q.compact_support.isClosed.isOpen_compl,?_⟩
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  exact self_image_not_mem_mixed_neighborhood (Q.localData p) z.val z.property
    (mixedCell_subset_neighborhood (Q.localData p) hp)

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.existing_mixed_support_complement
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.self_center_representatives
