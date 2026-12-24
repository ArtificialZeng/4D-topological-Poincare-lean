import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.BoundaryEndAdapter

noncomputable section

/-! The original endpoint through the SAME actual U,W. The only open inputs
are compatible smoothing and the BARE unmarked proper-product theorem.
End matching is derived by the proved round-five topological adapter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProductConsumer
open Set Metric Topology DifferentialGeometry.Topology ProperCobordism
open scoped ContinuousMap Manifold ContDiff
universe u

/-- Conditional original endpoint through the SAME actual U,W, with ALL
known topological, proper, native-boundary and conditional smooth inputs
supplied from proved code. No abstract proper-recognition wrapper is used.

The selected atlas c is on the SAME puncture topology. No smoothness of its
original arbitrary topological atlas is asserted. The two missing inputs
are compatible smoothing existence and the unmarked proper 5D product
statement specialized to this literal capped construction. The two native
boundary ends are matched by a proved topological adapter, not an input. -/
theorem poincare_of_actual_smoothing_and_bare_proper_product
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (smoothing : ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M))
    (product : ∀ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
        (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) →
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ U →
      IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      CappedEndEquivalences U →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) =
        range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) →
      Disjoint (range (bottom (U : Set ({p}ᶜ : Set M)))) (range (top (U : Set ({p}ᶜ : Set M)))) →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) \
        (range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) = ∅) →
      (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) = 5) →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)) :
      Nonempty (M ≃ₜ Sphere4) := by
  obtain ⟨U,_,⟨eU⟩,hcontract,hsc,hsci,hends,_⟩ := exists_actual_W_package h p
  obtain ⟨c,hc⟩ := smoothing
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  let : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U)
  let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U
  have hcap : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U := inferInstance
  have hW : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.isManifold_capped U
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  have hcount : SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) := inferInstance
  obtain ⟨e⟩ := product U c hc hcap hW hcount hsc hsci hends
    (CappedBoundary.boundary_eq_ends U) (CappedBoundary.disjoint_ends U)
    (CappedBoundary.side_boundary_empty U) CappedBoundary.four_dimensional_model_finrank
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let : ConnectedSpace ({p}ᶜ : Set M) := inferInstance
  let : ConnectedSpace U := eU.connectedSpace_iff.mpr inferInstance
  obtain ⟨em,_,ht⟩ := endRespectingProduct_of_unmarked U e
  let eP : ({p}ᶜ : Set M) ≃ₜ Euclidean4 := (capToBaseOfProduct U em ht).symm.trans eU
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p eP

end Poincare4D.ActualProductConsumer
