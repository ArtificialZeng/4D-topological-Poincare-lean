import SmoothNormalTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Only already-produced source-faithful immersion charts are used to enlarge S.
Compactness is unnecessary for this strengthening. -/
theorem regularRoom_of_native_rank
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)) : Nonempty (RegularRoom d S) := by
  let C : ∀ z : S, ImmersionNormalFrame d z := fun z =>
    Classical.choice (immersionNormalFrameTarget_holds X d hd z (himm z z.2) (hint z z.2))
  let Ω : Opens ℂ := ⟨⋃ z : S, ball (z : ℂ) (C z).radius,
    isOpen_iUnion (fun _ => isOpen_ball)⟩
  refine ⟨{ omega := Ω, contains := ?_, injective_derivative := ?_, native_interior := ?_ }⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (C ⟨z,hz⟩).radius_pos⟩
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    have hu : z-(x : ℂ) ∈ ball 0 (C x).radius := by
      simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
    have hi := (C x).frame.injective_derivative (z-(x : ℂ)) hu
    have heq : (x : ℂ)+(z-(x : ℂ))=z := by abel
    rw [heq] at hi
    exact hi
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    have hu : z-(x : ℂ) ∈ ball 0 (C x).radius := by
      simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
    have heq : (x : ℂ)+(z-(x : ℂ))=z := by abel
    simpa only [heq] using (C x).interior_on (z-(x : ℂ)) hu

/-- The open room may be noncompact: its actual local charts are selected pointwise,
using native rank/interiority on the WHOLE produced open set. -/
def roomCharts {d : ℂ → X} {S : Set ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (R : RegularRoom d S) (z : R.omega) : ImmersionChart d z :=
  Classical.choice (immersion_chart_of_native_rank d hd z
    (R.injective_derivative z z.2) (R.native_interior z z.2))

/-- CP1 raw consumer keeps the actual derivative, open source and canonical quotient topology. -/
theorem exact_open_regular_room_consumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)) :
    ∃ R : RegularRoom d S, Nonempty (ActualNormalBundle d (R.omega : Set ℂ)) := by
  obtain ⟨R⟩ := regularRoom_of_native_rank d hd S himm hint
  exact ⟨R,⟨normalBundleFromCharts hd (R.omega : Set ℂ) (roomCharts hd R)⟩⟩
end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.regularRoom_of_native_rank
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.exact_open_regular_room_consumer
