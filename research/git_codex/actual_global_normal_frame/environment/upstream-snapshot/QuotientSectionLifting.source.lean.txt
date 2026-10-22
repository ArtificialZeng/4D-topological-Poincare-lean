import FiberwiseContinuousSums
import LocalQuotientSectionLifts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualQuotientSectionLifting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- An actual finite normal atlas yields a lift by constructing inverse-chart
local lifts and a subordinate partition of unity. No tangent lift is input. -/
theorem finite_atlas_quotient_section_lift (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (A : CompactImmersionNormalAtlas d S)
    (σ : ∀ z : S, DiskNormalQuotient d z)
    (hσ : ∀ i : A.centers,
      Continuous (fun z : chartPatch (A.chartAt i.val).toImmersionChart S =>
        chartQuotientCoordinates hd (A.chartAt i.val).toImmersionChart z.val z.property (σ z.val))) :
    ∃ v : ∀ z : S, TangentSpace JFour (d z),
      Continuous (fun z : S => (⟨z,v z⟩ : NativePullback d S)) ∧
      (∀ z : S, (Submodule.Quotient.mk (v z) : DiskNormalQuotient d z) = σ z) := by
  let U : A.centers → Set S := fun i => chartPatch (A.chartAt i.val).toImmersionChart S
  have hU : ∀ i, IsOpen (U i) := fun i => chartPatch_open _ _
  have hcover : (univ : Set S) ⊆ ⋃ i, U i := by
    intro z _
    obtain ⟨c,hc⟩ := mem_iUnion.mp (A.covers z.property)
    obtain ⟨hcF,hzc⟩ := mem_iUnion.mp hc
    refine mem_iUnion.mpr ⟨⟨c,hcF⟩,?_⟩
    simpa [U,chartPatch,mem_ball,dist_eq_norm] using hzc
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U hU (locallyFinite_of_finite _) hcover
  let f : C(S,X) := ⟨fun z => d z,hd.continuous.comp continuous_subtype_val⟩
  let _ : FiberBundle (EuclideanSpace ℝ (Fin 4)) (Bundle.Pullback f (TangentSpace JFour)) :=
    FiberBundle.pullback f
  let _ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) (Bundle.Pullback f (TangentSpace JFour)) :=
    VectorBundle.pullback ℝ f
  let l : A.centers → ∀ z : S, TangentSpace JFour (d z) :=
    fun i => localSection hd (A.chartAt i.val).toImmersionChart S σ
  let w : A.centers → ∀ z : S, TangentSpace JFour (d z) :=
    fun i z => ρ i z • l i z
  have hw : ∀ i, Continuous (fun z : S => (⟨z,w i z⟩ : NativePullback d S)) := by
    intro i
    exact continuous_weighted_local_section (E := Bundle.Pullback f (TangentSpace JFour))
      (F := EuclideanSpace ℝ (Fin 4)) (ρ i) (ρ i).continuous (U i) (hU i) (hρ i)
      (l i) (localSection_continuousOn hd (A.chartAt i.val).toImmersionChart S σ (hσ i))
  let v : ∀ z : S, TangentSpace JFour (d z) := fun z => ∑ i, w i z
  have hv : Continuous (fun z : S => (⟨z,v z⟩ : NativePullback d S)) :=
    continuous_finset_section_sum (E := Bundle.Pullback f (TangentSpace JFour))
      (F := EuclideanSpace ℝ (Fin 4)) Finset.univ w (fun i _ => hw i)
  refine ⟨v,hv,?_⟩
  intro z
  let q : TangentSpace JFour (d z) →ₗ[ℝ] DiskNormalQuotient d z :=
    (mfderiv IPlane JFour d z).range.mkQ
  change q (∑ i, w i z) = σ z
  rw [map_sum]
  have hterm : ∀ i : A.centers, q (w i z) = ρ i z • σ z := by
    intro i
    change q (ρ i z • l i z) = _
    rw [map_smul]
    by_cases hz : z∈U i
    · have hq : q (l i z)=σ z :=
        localSection_quotient hd (A.chartAt i.val).toImmersionChart S σ z hz
      rw [hq]
    · have hzero : ρ i z=0 := by
        by_contra hn
        exact hz (hρ i (subset_closure (show z∈support (ρ i) from hn)))
      rw [hzero,zero_smul,zero_smul]
  have hsum : ∑ i : A.centers, ρ i z=1 := by
    have hh := ρ.sum_finsupport' (mem_univ z) (I := Finset.univ) (Finset.subset_univ _)
    simpa using hh
  calc
    ∑ i : A.centers, q (w i z) = ∑ i : A.centers, ρ i z • σ z :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i : A.centers, ρ i z) • σ z := Finset.sum_smul.symm
    _ = σ z := by rw [hsum,one_smul]

/-- The original derivative rank and interiority produce the finite atlas
internally; the only section input is genuine local quotient-coordinate continuity. -/
theorem rawTarget_holds : rawTarget := by
  intro X _ _ _ _ d hd S hS himm hint σ hσ
  obtain ⟨A⟩ := compact_immersion_normal_atlas d hd S hS himm hint
  exact finite_atlas_quotient_section_lift d hd S A σ
    (fun i => hσ i.val (A.chartAt i.val).toImmersionChart)

end Poincare4D.ActualQuotientSectionLifting
