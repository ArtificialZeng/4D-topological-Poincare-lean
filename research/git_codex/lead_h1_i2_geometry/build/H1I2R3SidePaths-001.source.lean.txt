import H1I2NetRouting
import H1I2NetFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def sideRetract (R : OriginalRealization U) : Side → C(W U,W U)
  | .bottom => (bottom (U : Set P)).comp R.bottom_retraction
  | .top => (top (U : Set P)).comp R.top_retraction

theorem sideRetract_mem (R : OriginalRealization U) (s : Side) (w : W U) :
    sideRetract R s w ∈ sideSet U s := by
  cases s with
  | bottom => exact ⟨R.bottom_retraction w,rfl⟩
  | top => exact ⟨R.top_retraction w,rfl⟩

theorem sideRetract_fix (R : OriginalRealization U) (s : Side) {w : W U}
    (hw : w ∈ sideSet U s) : sideRetract R s w = w := by
  cases s with
  | bottom =>
    obtain ⟨p,rfl⟩ := hw
    change bottom (U : Set P) (R.bottom_retraction (bottom (U : Set P) p)) = _
    exact congrArg (bottom (U : Set P)) (DFunLike.congr_fun R.bottom_retracts p)
  | top =>
    obtain ⟨p,rfl⟩ := hw
    change top (U : Set P) (R.top_retraction (top (U : Set P) p)) = _
    exact congrArg (top (U : Set P)) (DFunLike.congr_fun R.top_retracts p)

theorem sideRetract_control (R : OriginalRealization U) (m : ℕ) (s : Side)
    {w : W U} (hw : w ∉ R.exhaustion (m+1)) :
    R.inputs.level m < R.function (sideRetract R s w) := by
  cases s with
  | bottom =>
    have hc := (R.control m).1 1 w hw
    have he : R.bottom_deformation (1,w) = sideRetract R .bottom w :=
      R.bottom_deformation.map_one_left w
    change R.bottom_deformation (1,w) ∉ R.exhaustion m at hc
    rw [he,R.exhaustion_eq m] at hc
    exact not_le.mp hc
  | top =>
    have hc := (R.control m).2.1 1 w hw
    have he : R.top_deformation (1,w) = sideRetract R .top w :=
      R.top_deformation.map_one_left w
    change R.top_deformation (1,w) ∉ R.exhaustion m at hc
    rw [he,R.exhaustion_eq m] at hc
    exact not_le.mp hc

/-- Uniform depth one suffices for projecting OLD ambient-component paths to
one physical side. Projection must precede cutting at the old tail. -/
theorem joined_side_above_level (R : OriginalRealization U) {X : Set (W U)}
    (m : ℕ) (hdeep : X ⊆ {w | R.inputs.level (m+1) < R.function w})
    (s : Side) (x y : {w : X | w.val ∈ sideSet U s}) (hxy : Joined x.val y.val) :
    JoinedIn ({w | R.inputs.level m < R.function w} ∩ sideSet U s) x.val.val y.val.val := by
  have hj : JoinedIn X x.val.val y.val.val :=
    (joinedIn_iff_joined x.val.property y.val.property).mpr hxy
  have hm := hj.map (sideRetract R s).continuous.continuousOn
  rw [sideRetract_fix R s x.property,sideRetract_fix R s y.property] at hm
  apply hm.mono
  rintro z ⟨w,hw,rfl⟩
  refine ⟨sideRetract_control R m s ?_,sideRetract_mem R s w⟩
  rw [R.exhaustion_eq (m+1)]
  change ¬ R.function w ≤ R.inputs.level (m+1)
  exact not_le.mpr (show R.inputs.level (m+1) < R.function w from hdeep hw)
end Poincare4D.H1.Handle.H1I2
