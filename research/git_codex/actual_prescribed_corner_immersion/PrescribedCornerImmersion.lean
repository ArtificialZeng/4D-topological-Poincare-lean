import ActualTwoTubeCornerPatch
import MixedCoordinateDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch

namespace Poincare4D.PrescribedCornerImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Differentiability of the genuine partial chart and inverse on their true domains. -/
theorem actual_chart_mdifferentiable {p : X}
    (C : ActualCornerChart O T Q S a b p) :
    C.chart.MDifferentiable (𝓡∂ 4) 𝓘(ℝ,E2×E2) := by
  constructor
  · intro x hx
    exact (C.smooth x hx).mdifferentiableWithinAt (by simp)
  · intro y hy
    exact (C.inverse_smooth y hy).mdifferentiableWithinAt (by simp)

/-- The actual chart has injective derivative at every point in its source. -/
theorem actual_chart_mfderiv_injective {p : X}
    (C : ActualCornerChart O T Q S a b p) {x : X}
    (hx : x∈C.chart.source) :
    Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart x) := by
  exact (actual_chart_mdifferentiable O T Q S a b C).mfderiv_injective hx

/-- The full coordinate velocity is nonzero, by the genuine manifold chain rule. -/
theorem chart_curve_velocity_ne_zero {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (τ : ℝ) (hτ : A τ∈C.chart.source)
    (hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1:ℝ)≠0) :
    fderiv ℝ (fun t : ℝ=>C.chart (A t)) τ (1:ℝ)≠0 := by
  have hc := ((C.smooth (A τ) hτ).contMDiffAt
    (C.chart.open_source.mem_nhds hτ)).mdifferentiableAt (by simp)
  have ha := hA.mdifferentiableAt (by simp) (x:=τ)
  have hd := mfderiv_comp τ hc ha
  have hi := actual_chart_mfderiv_injective O T Q S a b C hτ
  have hn : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2×E2) (C.chart∘A) τ (1:ℝ)≠0 := by
    rw [hd]
    intro hz
    apply hv
    apply hi
    change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (A τ))
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1:ℝ)) = 0 at hz
    exact hz.trans (map_zero _).symm
  intro hz
  apply hn
  rw [mfderiv_eq_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace, Function.comp_def, hz, map_zero]

/-- Smooth coordinate curve at an actual source point. -/
theorem chart_curve_differentiableAt {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (τ : ℝ) (hτ : A τ∈C.chart.source) :
    DifferentiableAt ℝ (fun t : ℝ=>C.chart (A t)) τ := by
  have hc := (C.smooth (A τ) hτ).contMDiffAt
    (C.chart.open_source.mem_nhds hτ)
  exact (hc.comp τ (hA τ)).contDiffAt.differentiableAt (by simp)

/-- On the first original slice the surviving second coordinate has nonzero
velocity. The vanishing first coordinate is used on a whole neighborhood. -/
theorem first_curve_coordinate_velocity_ne_zero {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    {J : Set ℝ} (hJ : IsOpen J)
    (hsrc : ∀t∈J,A t∈C.chart.source)
    {τ : ℝ} (hτ : τ∈J)
    (hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1:ℝ)≠0) :
    fderiv ℝ (fun t : ℝ=>(C.chart (A t)).2) τ (1:ℝ)≠0 := by
  have hc := chart_curve_differentiableAt O T Q S a b C A hA τ (hsrc τ hτ)
  have hn := chart_curve_velocity_ne_zero O T Q S a b C A hA τ (hsrc τ hτ) hv
  have heq : (fun t : ℝ=>C.chart (A t)) =ᶠ[𝓝 τ]
      (fun t : ℝ=>((0:E2),(C.chart (A t)).2)) := by
    filter_upwards [hJ.mem_nhds hτ] with t ht
    exact Prod.ext ((C.first_zero_iff (A t) (hsrc t ht)).mpr (hAfirst t)) rfl
  have hp := (hasFDerivAt_const (0:E2) τ).prodMk hc.snd.hasFDerivAt
  intro hz
  apply hn
  rw [heq.fderiv_eq, hp.fderiv]
  change ((0:E2),fderiv ℝ (fun t : ℝ=>(C.chart (A t)).2) τ (1:ℝ)) = (0,0)
  exact Prod.ext rfl hz

/-- On the second original slice the surviving first coordinate has nonzero
velocity, using the actual local identity of the second coordinate with zero. -/
theorem second_curve_coordinate_velocity_ne_zero {p : X}
    (C : ActualCornerChart O T Q S a b p) (B : ℝ→X)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    {J : Set ℝ} (hJ : IsOpen J)
    (hsrc : ∀t∈J,B t∈C.chart.source)
    {τ : ℝ} (hτ : τ∈J)
    (hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B τ (1:ℝ)≠0) :
    fderiv ℝ (fun t : ℝ=>(C.chart (B t)).1) τ (1:ℝ)≠0 := by
  have hc := chart_curve_differentiableAt O T Q S a b C B hB τ (hsrc τ hτ)
  have hn := chart_curve_velocity_ne_zero O T Q S a b C B hB τ (hsrc τ hτ) hv
  have heq : (fun t : ℝ=>C.chart (B t)) =ᶠ[𝓝 τ]
      (fun t : ℝ=>((C.chart (B t)).1,(0:E2))) := by
    filter_upwards [hJ.mem_nhds hτ] with t ht
    exact Prod.ext rfl ((C.second_zero_iff (B t) (hsrc t ht)).mpr (hBsecond t))
  have hp := hc.fst.hasFDerivAt.prodMk (hasFDerivAt_const (0:E2) τ)
  intro hz
  apply hn
  rw [heq.fderiv_eq, hp.fderiv]
  change (fderiv ℝ (fun t : ℝ=>(C.chart (B t)).1) τ (1:ℝ),(0:E2)) = (0,0)
  exact Prod.ext hz rfl

/-- The normed and manifold derivatives have the same injectivity, via the
canonical tangent identifications of normed vector spaces. -/
theorem normed_mfderiv_injective_of_fderiv_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (x : E) (hf : Injective (fderiv ℝ f x)) :
    Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) := by
  intro v w hvw
  rw [mfderiv_eq_fderiv] at hvw
  change (NormedSpace.fromTangentSpace (f x)).symm
      (fderiv ℝ f x (NormedSpace.fromTangentSpace x v)) =
    (NormedSpace.fromTangentSpace (f x)).symm
      (fderiv ℝ f x (NormedSpace.fromTangentSpace x w)) at hvw
  exact (NormedSpace.fromTangentSpace x).injective
    (hf ((NormedSpace.fromTangentSpace (f x)).symm.injective hvw))

/-- The inverse-chart formula on the entire true open square gives the genuine
chart-composition chain rule at each point of that same square. -/
theorem patch_mfderiv_injective_of_mixed {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    {z : ℝ×ℝ} (hz : z∈openSquare ε)
    (hmix : Injective (fderiv ℝ (mixedCornerCoordinates O T Q S a b C A B) z)) :
    Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z) := by
  have hW : IsOpen (openSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have heq : (C.chart∘H) =ᶠ[𝓝 z] mixedCornerCoordinates O T Q S a b C A B := by
    filter_upwards [hW.mem_nhds hz] with w hw
    change C.chart (H w) = mixedCornerCoordinates O T Q S a b C A B w
    rw [hH.formula w]
    exact C.chart.right_inv (hH.coordinates_target w hw)
  have hfinj : Injective (fderiv ℝ (C.chart∘H) z) := by
    rw [heq.fderiv_eq]
    exact hmix
  have hminj := normed_mfderiv_injective_of_fderiv_injective (C.chart∘H) z hfinj
  have hsrc := hH.image_source z hz
  have hc := ((C.smooth (H z) hsrc).contMDiffAt
    (C.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hh := ((hH.smooth_open z hz).contMDiffAt
    (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hc hh
  intro v w hvw
  apply hminj
  rw [hd]
  change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (H z))
      (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z v) =
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (H z))
      (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z w)
  rw [hvw]

/-- Every actual regular prescribed pair gives an injective derivative of the
SAME DS102 patch at EVERY point of its original open square. -/
theorem prescribed_patch_mfderiv_injective {p : X}
    (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b))
    (hAvel : ∀τ : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1:ℝ)≠0)
    (hBvel : ∀τ : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B τ (1:ℝ)≠0)
    {ε : ℝ} (_hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) :
    ∀z∈openSquare ε,
      Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z) := by
  intro z hz
  apply patch_mfderiv_injective_of_mixed O T Q S a b C A B H hH hz
  have ha := chart_curve_differentiableAt O T Q S a b C A hA z.1
    (hH.curves_source z.1 hz.1).1
  have hb := chart_curve_differentiableAt O T Q S a b C B hB z.2
    (hH.curves_source z.2 hz.2).2
  have hav := first_curve_coordinate_velocity_ne_zero O T Q S a b C A hA hAfirst
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).1) hz.1 (hAvel z.1)
  have hbv := second_curve_coordinate_velocity_ne_zero O T Q S a b C B hB hBsecond
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).2) hz.2 (hBvel z.2)
  exact Poincare4D.MixedCoordinateDerivative.mixed_fderiv_injective
    (fun t : ℝ=>(C.chart (A t)).2) (fun t : ℝ=>(C.chart (B t)).1) z
    ha.snd hb.fst hav hbv

end Poincare4D.PrescribedCornerImmersion
