import ActualImmersionFrame

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Finite local NORMAL atlas. Each patch has its own actual continuous lifts;
no agreement on overlaps or global prescribed frame is built into this record. -/
structure CompactImmersionNormalAtlas (d : ℂ → X) (S : Set ℂ) where
  chartAt : ∀ z : S, ImmersionNormalFrame d z.val
  centers : Finset S
  covers : S ⊆ ⋃ z∈centers, ball (z : ℂ) (chartAt z).radius

/-- Compactness produces a finite cover by the actual constructed local frame charts. -/
theorem compact_immersion_normal_atlas (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) :
    Nonempty (CompactImmersionNormalAtlas d S) := by
  have hloc : ∀ z : S, Nonempty (ImmersionNormalFrame d z.val) :=
    fun z => immersionNormalFrameTarget_holds X d hd z (himm z z.2) (hint z z.2)
  let C : ∀ z : S, ImmersionNormalFrame d z.val := fun z => Classical.choice (hloc z)
  obtain ⟨F,hF⟩ := hS.elim_finite_subcover
    (fun z : S => ball (z : ℂ) (C z).radius)
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (C ⟨z,hz⟩).radius_pos⟩)
  exact ⟨⟨C,F,hF⟩⟩

/-- The finite cover's coordinates refer to the SAME original disk and source point. -/
theorem atlas_original_point_coordinates {d : ℂ → X} {S : Set ℂ}
    (A : CompactImmersionNormalAtlas d S) (y : ℂ) (hy : y∈S) :
    ∃ z∈A.centers, y∈ball (z : ℂ) (A.chartAt z).radius ∧
      d y∈(A.chartAt z).chart.source ∧
      (A.chartAt z).chart (d y)=(y-(z : ℂ),0) ∧
      (y-(z : ℂ),0)∈(A.chartAt z).chart.target := by
  obtain ⟨z,hz⟩ := mem_iUnion.mp (A.covers hy)
  obtain ⟨hzF,hyz⟩ := mem_iUnion.mp hz
  have hu : y-(z : ℂ)∈ball (0 : ℂ) (A.chartAt z).radius := by
    simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hyz
  refine ⟨z,hzF,hyz,?_,?_,(A.chartAt z).target_mem _ hu⟩
  · simpa using (A.chartAt z).source_mem _ hu
  · simpa using (A.chartAt z).axis _ hu
end Poincare4D.ActualImmersionNormalFrame
