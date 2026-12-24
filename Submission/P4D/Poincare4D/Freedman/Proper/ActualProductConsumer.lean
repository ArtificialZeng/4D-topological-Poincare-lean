import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ActualWPackage

noncomputable section

/-!
SINGLE ACTUAL CONSUMER for the literal W already constructed from h,p.
The smoothing and proper-product inputs below are explicit function
arguments, not theorems proved by this module and not new axioms.

The product output matches BOTH end images SETWISE. It does not impose a
pointwise parametrization of either end. This is an explicit end-respecting
version of the expected proper h-cobordism product theorem; it is stronger
than merely asserting a homeomorphism of unmarked total spaces. The printed
Theorem 10.3 does not spell out these setwise equations, and no implication
from its bare total-space wording is silently asserted here.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProductConsumer
open Set Metric Topology DifferentialGeometry.Topology
open ProperCobordism
open scoped ContinuousMap Manifold ContDiff
universe u

/-- The exact end specification needed by this actual product consumer.
Both range equations are setwise; no fixed boundary parametrization is added. -/
def EndRespectingProduct {P : Type u} [TopologicalSpace P]
    (U : TopologicalSpace.Opens P) : Prop :=
  ∃ e : CappedCylinder (U : Set P) ≃ₜ P × unitInterval,
    e '' range (bottom (U : Set P)) = (univ : Set P) ×ˢ ({0} : Set unitInterval) ∧
    e '' range (top (U : Set P)) = (univ : Set P) ×ˢ ({1} : Set unitInterval)

/-- Restrict a product homeomorphism at the ACTUAL top end, using its exact
range equality. A total-space homeomorphism alone is not used for this step. -/
def capToBaseOfProduct {P : Type u} [TopologicalSpace P]
    (U : TopologicalSpace.Opens P)
    (e : CappedCylinder (U : Set P) ≃ₜ P × unitInterval)
    (ht : e '' range (top (U : Set P)) = (univ : Set P) ×ˢ ({1} : Set unitInterval)) : U ≃ₜ P := by
  have hi : IsEmbedding (top (U : Set P)) := IsEmbedding.of_comp
    (top (U : Set P)).continuous (continuous_fst.comp continuous_subtype_val)
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U → P))
  let q : ((univ : Set P) ×ˢ ({1} : Set unitInterval)) ≃ₜ P := {
    toFun := fun z => z.val.1
    invFun := fun x => ⟨(x,1),mem_univ _,rfl⟩
    left_inv := by
      intro z
      exact Subtype.ext (Prod.ext rfl (mem_singleton_iff.mp z.property.2).symm)
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ((hi.toHomeomorph.trans (e.image (range (top (U : Set P))))).trans
    (Homeomorph.setCongr ht)).trans q

/-- Conditional original endpoint through the SAME actual U,W, with ALL
known topological, proper, native-boundary and conditional smooth inputs
supplied from proved code. No abstract proper-recognition wrapper is used.

The selected atlas c is on the SAME puncture topology. No smoothness of its
original arbitrary topological atlas is asserted. The two missing inputs
are compatible smoothing existence and the end-respecting proper 5D product
statement specialized to this literal capped construction. -/
theorem poincare_of_actual_smoothing_and_proper_product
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
      EndRespectingProduct U) : Nonempty (M ≃ₜ Sphere4) := by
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
  obtain ⟨e,_,ht⟩ := product U c hc hcap hW hcount hsc hsci hends
    (CappedBoundary.boundary_eq_ends U) (CappedBoundary.disjoint_ends U)
    (CappedBoundary.side_boundary_empty U) CappedBoundary.four_dimensional_model_finrank
  let eP : ({p}ᶜ : Set M) ≃ₜ Euclidean4 := (capToBaseOfProduct U e ht).symm.trans eU
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p eP

end Poincare4D.ActualProductConsumer
