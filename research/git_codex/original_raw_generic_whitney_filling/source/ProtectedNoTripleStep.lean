import OriginalRawNoTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

theorem no_three_preimages_of_empty_selfTriples {X : Type} (d : ℂ→X) (S : Set ℂ)
    (h : selfTriples d S=∅) :
    ∀ x∈S, ∀ y∈S, ∀ z∈S, d x=d y → d x=d z → x=y ∨ x=z ∨ y=z := by
  intro x hx y hy z hz hxy hxz
  by_cases h₁ : x=y
  · exact Or.inl h₁
  by_cases h₂ : x=z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : y=z
  · exact Or.inr (Or.inr h₃)
  have ht : (x,y,z)∈selfTriples d S := ⟨hx,hy,hz,h₁,h₂,h₃,hxy,hxz⟩
  simpa only [h,mem_empty_iff_false] using ht

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual supplied-geometry consumer. Protected injectivity is DERIVED
from the SAME embedded compact collar and the SAME map's collar equation;
no successful triple-free map, finite packet or protected-injectivity input. -/
theorem protected_collar_no_triple_step (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (hr : ∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (d z))
    (ht : NativeSelfTransverse d (planeCoordinates⁻¹'lens))
    (c : Plane→X) (K : Set Plane) (hK : IsCompact K) (hKf : frontier lens⊆interior K)
    (hEmb : IsClosedEmbedding (fun z : K=>c z.val))
    (hEq : ∀ z∈K, d (planeCoordinates.symm z)=c z) :
    ∃ γ : ℂ→X, ContMDiff IPlane JFour ∞ γ ∧
      (∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour γ z)) ∧
      (∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (γ z)) ∧
      NativeSelfTransverse γ (planeCoordinates⁻¹'lens) ∧
      RelativeReplacement d γ ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)) ∧
      selfTriples γ (planeCoordinates⁻¹'lens)=∅ ∧
      (selfPairs γ (planeCoordinates⁻¹'lens)).Finite ∧
      ActualPairInvolution γ (planeCoordinates⁻¹'lens) ∧
      (doublePointImages γ (planeCoordinates⁻¹'lens)).Finite := by
  let S : Set ℂ := planeCoordinates⁻¹'lens
  let P : Set ℂ := planeCoordinates⁻¹'K
  let U : Set ℂ := (planeCoordinates⁻¹'interior lens) \ P
  have hS : IsCompact S := compact_coordinate_preimage isCompact_lens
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
  exact finiteTripleExclusionTarget_holds X d hd S U hS hU hr hi ht hprotected

end Poincare4D.OriginalRawGenericWhitneyFilling
