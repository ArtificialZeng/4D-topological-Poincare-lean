import BoundaryCurves

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar CollarFillingInsertion ActualCollarImmersionBridge

/-- The actual compact source, admissible open support, protected injection
and finite smooth curve input are derived from the SAME embedded carrier. -/
theorem protected_boundary_preparation {X : Type} [TopologicalSpace X] [T2Space X]
    (d : ℂ→X) (c : Plane→X) (K : Set Plane) (hK : IsCompact K)
    (hKf : frontier lens⊆interior K)
    (hEmb : IsClosedEmbedding (fun z : K=>c z.val))
    (hEq : ∀ z∈K, d (planeCoordinates.symm z)=c z) :
    IsCompact (planeCoordinates⁻¹'lens) ∧
    IsOpen ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)) ∧
    ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))⊆planeCoordinates⁻¹'lens ∧
    InjOn d ((planeCoordinates⁻¹'lens) \ ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))) ∧
    (∀ i, ContDiff ℝ ∞ (boundaryCurves i)) ∧
    (∀ i, MapsTo (boundaryCurves i) (Icc (0:ℝ) 1)
      ((planeCoordinates⁻¹'lens) \ ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)))) ∧
    (∀ z∈planeCoordinates⁻¹'frontier lens, ∃ i : Fin 2, ∃ t∈Icc (0:ℝ) 1,
      z=boundaryCurves i t) := by
  let S : Set ℂ := planeCoordinates⁻¹'lens
  let P : Set ℂ := planeCoordinates⁻¹'K
  let U : Set ℂ := (planeCoordinates⁻¹'interior lens) \ P
  have hP : IsClosed P := hK.isClosed.preimage planeCoordinates.continuous
  have hU : IsOpen U := (isOpen_interior.preimage planeCoordinates.continuous).sdiff hP
  have hUS : U⊆S := by
    intro z hz
    change planeCoordinates z∈lens
    exact interior_subset hz.1
  have hprotectedP : S \ U⊆P := by
    intro z hz
    by_cases hi : planeCoordinates z∈interior lens
    · by_contra hn
      exact hz.2 ⟨hi,hn⟩
    · change planeCoordinates z∈K
      exact interior_subset (hKf ⟨subset_closure hz.1,hi⟩)
  have hdCP : ∀ z∈P, d z=c (planeCoordinates z) := by
    intro z hz
    simpa only [planeCoordinates.symm_apply_apply] using hEq (planeCoordinates z) hz
  have hprotected : InjOn d (S \ U) := by
    intro x hx y hy he
    apply planeCoordinates.injective
    exact congrArg Subtype.val (hEmb.isEmbedding.injective
      (a₁:=⟨planeCoordinates x,hprotectedP hx⟩) (a₂:=⟨planeCoordinates y,hprotectedP hy⟩)
      ((hdCP x (hprotectedP hx)).symm.trans (he.trans (hdCP y (hprotectedP hy)))))
  refine ⟨compact_coordinate_preimage isCompact_lens,hU,hUS,hprotected,
    boundaryCurves_contDiff,?_,boundaryCurves_cover⟩
  intro i t ht
  have hf := boundaryCurves_mem_frontier i t ht
  refine ⟨isClosed_lens.closure_eq ▸ hf.1,?_⟩
  intro hu
  apply hu.2
  change planeCoordinates (boundaryCurves i t)∈K
  exact interior_subset (hKf hf)

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
