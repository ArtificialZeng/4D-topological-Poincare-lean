import NormalBundleAtlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

@[instance_reducible]
def normalFiberBundle {d : ℂ → X} (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (C : ∀ x : S, ImmersionChart d x) : FiberBundle ℂ (NormalFiber d S) where
  totalSpaceMk_isInducing' z := normalMk_isInducing hd (C z) S z (by simpa using (C z).radius_pos)
  trivializationAtlas' := range (fun x : S => normalTrivialization hd (C x) S)
  trivializationAt' x := normalTrivialization hd (C x) S
  mem_baseSet_trivializationAt' x := by
    change (x : ℂ)-(x : ℂ) ∈ ball 0 (C x).radius
    simpa using (C x).radius_pos
  trivialization_mem_atlas' x := mem_range_self x

theorem normalVectorBundle {d : ℂ → X} (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (C : ∀ x : S, ImmersionChart d x) :
    letI := normalFiberBundle hd S C; VectorBundle ℝ ℂ (NormalFiber d S) := by
  letI := normalFiberBundle hd S C
  have linear : ∀ (e : Trivialization ℂ (π ℂ (NormalFiber d S)))
      [MemTrivializationAtlas e], e.IsLinear ℝ := by
    intro e he
    obtain ⟨x,rfl⟩ := he.out
    infer_instance
  exact {
    trivialization_linear' := linear
    continuousOn_coordChange' := by
      intro e f he hf
      letI := linear e
      letI := linear f
      exact linear_coordChange_continuous d S e f }

def normalBundleFromCharts {d : ℂ → X} (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (C : ∀ x : S, ImmersionChart d x) : ActualNormalBundle d S where
  fiberBundle := normalFiberBundle hd S C
  vectorBundle := normalVectorBundle hd S C
  quotient_continuous := nativeQuotient_continuous d S
  quotient_open := nativeQuotient_open d hd S
  local_chart x := by
    refine ⟨C x,normalTrivialization hd (C x) S,rfl,inferInstance,?_,?_⟩
    · intro z hz v
      change (if h : (z : ℂ)-(x : ℂ) ∈ ball 0 (C x).radius then
        patchCoordinates hd (C x) z h (Submodule.Quotient.mk v) else 0)=_
      rw [dite_eq_left hz]
      rfl
    · intro z hz a
      change (z,if h : (z : ℂ)-(x : ℂ) ∈ ball 0 (C x).radius then
        patchCoordinates hd (C x) z h (Submodule.Quotient.mk
          (mfderiv ICoord JFour (C x).chart.symm ((C x).chart (d z)) (0,a))) else 0)=(z,a)
      rw [dite_eq_left hz]
      change (z,(patchCoordinates hd (C x) z hz)
        (Submodule.Quotient.mk (patchSplitting (C x) z hz (0,a))))=(z,a)
      let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
      let E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := patchSplitting (C x) z hz
      have hE : ∀ a : ℂ, E (a,0)=A a := patchSplitting_tangent hd (C x) z hz
      change (z,quotientCoordinates A E hE (Submodule.Quotient.mk (E (0,a))))=(z,a)
      apply congrArg (fun b : ℂ => (z,b))
      exact (quotientCoordinates_mk A E hE (E (0,a))).trans (by simp)

/-- Full frozen raw target: the actual normal charts and all continuity are PRODUCED. -/
theorem actualNormalBundleTarget_holds : actualNormalBundleTarget := by
  intro X _ _ _ _ d hd S hS himm hint
  obtain ⟨A⟩ := compact_immersion_normal_atlas d hd S hS himm hint
  exact ⟨normalBundleFromCharts hd S (fun x => (A.chartAt x).toImmersionChart)⟩

/-- Expanded original-map consumer, including a finite cover by actual linear quotient charts. -/
theorem exact_compact_native_quotient_bundle_consumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)) :
    ∃ A : CompactImmersionNormalAtlas d S, ∃ B : ActualNormalBundle d S,
      letI := B.fiberBundle;
      (∀ x : S, normalTrivialization hd (A.chartAt x).toImmersionChart S ∈
        trivializationAtlas ℂ (NormalFiber d S)) ∧
      (∀ (z : ℂ) (hz : z ∈ S), ∃ x ∈ A.centers,
        (⟨z,hz⟩ : S) ∈ (normalTrivialization hd (A.chartAt x).toImmersionChart S).baseSet) := by
  obtain ⟨A⟩ := compact_immersion_normal_atlas d hd S hS himm hint
  refine ⟨A,normalBundleFromCharts hd S (fun x => (A.chartAt x).toImmersionChart),?_,?_⟩
  · intro x
    exact mem_range_self x
  · intro z hz
    obtain ⟨x,hx,hball,-⟩ := atlas_original_point_coordinates A z hz
    refine ⟨x,hx,?_⟩
    change z-(x : ℂ) ∈ ball 0 (A.chartAt x).radius
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hball

end Poincare4D.ActualNormalQuotientBundle
#print axioms Poincare4D.ActualNormalQuotientBundle.actualNormalBundleTarget_holds
#print axioms Poincare4D.ActualNormalQuotientBundle.exact_compact_native_quotient_bundle_consumer
