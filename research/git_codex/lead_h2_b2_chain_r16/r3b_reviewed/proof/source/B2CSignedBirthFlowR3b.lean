import B2CProductConnectingConfinementR3b
import B2CBirthMiddleGraphsR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

def birthTimeSignR3b (backward : Bool) : ℝ := if backward then -1 else 1

theorem birthTimeSign_sqR3b (b : Bool) : birthTimeSignR3b b ^ 2 = 1 := by
  cases b <;> norm_num [birthTimeSignR3b]

theorem birthTimeSign_normR3b (b : Bool) : ‖birthTimeSignR3b b‖ = 1 := by
  cases b <;> norm_num [birthTimeSignR3b]

def expandingInTimeR3b (b : Bool) (i : Fin 5) : Prop :=
  if b then i = 3 ∨ i = 4 else i = 1 ∨ i = 2

theorem signed_transverse_nonposR3b (b : Bool) {i : Fin 5} (hi : i ≠ 0) (h : ¬ expandingInTimeR3b b i) :
    birthTimeSignR3b b * birthTransverseSign i ≤ 0 := by
  cases b <;> fin_cases i <;>
    norm_num [birthTimeSignR3b,expandingInTimeR3b,birthTransverseSign] at *

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B) (b : Bool)
  (x : ProductNativeR3b)

abbrev signedFlow (t : ℝ) := C.flow.flow (birthTimeSignR3b b * t) x
abbrev signedRead (t : ℝ) := C.read x (birthTimeSignR3b b * t)
abbrev signedAxial (t : ℝ) := birthTimeSignR3b b * C.signedRead b x t 0

def signedHeight (t : ℝ) :=
  birthTimeSignR3b b * (B.T.val.f (C.signedFlow b x t) - 1/2)

theorem signedFlow_zero : C.signedFlow b x 0 = x := by
  simp only [signedFlow,mul_zero,C.flow.initial]

theorem signedFlow_continuous : Continuous (C.signedFlow b x) := by
  have h : Continuous (fun t => C.flow.flow t x) :=
    (C.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  exact h.comp (continuous_const.mul continuous_id)

theorem signedHeight_antitone : Antitone (C.signedHeight b x) := by
  have hs : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.T.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr B.T.val.smooth
  have h := C.flow.f_flow_antitone hs x
  intro t s hts
  cases b
  · have he := h hts
    simpa [signedHeight,signedFlow,birthTimeSignR3b] using sub_le_sub_right he (1/2:ℝ)
  · have hle : -s ≤ -t := neg_le_neg hts
    have he := h hle
    simpa [signedHeight,signedFlow,birthTimeSignR3b] using neg_le_neg (sub_le_sub_right he (1/2:ℝ))

theorem signed_coord_deriv {t : ℝ} (ht : C.signedFlow b x t ∈ B.e '' B.box) (i : Fin 5) :
    HasDerivAt (fun t => C.signedRead b x t i)
      (birthTimeSignR3b b * C.fieldInChart (C.signedRead b x t) i) t := by
  let σ := birthTimeSignR3b b
  have he := (C.coord_deriv ht i).comp t ((hasDerivAt_id t).const_mul σ)
  change HasDerivAt (fun t => C.signedRead b x t i)
    (C.fieldInChart (C.signedRead b x t) i * (σ * 1)) t at he
  simpa [σ,mul_comm] using he

theorem signed_axial_deriv {t : ℝ} (ht : C.signedFlow b x t ∈ B.e '' B.box) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (C.signedAxial b x)
      (k * (B.r^2 - (C.signedAxial b x t)^2)) t := by
  obtain ⟨k,hk,h⟩ := (C.velocity _ (B.read_image_box ht)).1
  change C.fieldInChart (C.signedRead b x t) 0 = k*(B.r^2-(C.signedRead b x t 0)^2) at h
  refine ⟨k,hk,?_⟩
  have he := (C.signed_coord_deriv b x ht 0).const_mul (birthTimeSignR3b b)
  change HasDerivAt (C.signedAxial b x) _ t at he
  rw [h] at he
  convert he using 1
  unfold signedAxial
  ring_nf
  simp [birthTimeSign_sqR3b]

theorem signedRead_continuousOn {J : Set ℝ}
    (hmem : MapsTo (C.signedFlow b x) J (B.e '' B.box)) :
    ContinuousOn (C.signedRead b x) J :=
  B.e5.symm.contMDiffOn.continuousOn.comp (C.signedFlow_continuous b x).continuousOn
    (fun _ ht => B.image_box_mem_target (hmem ht))

theorem signedHeight_polynomial {t : ℝ} (ht : C.signedFlow b x t ∈ B.e '' B.box)
    (hzero : ∀ i, expandingInTimeR3b b i → C.signedRead b x t i = 0) :
    C.signedHeight b x t =
      middleCubicR3b B.r (C.signedAxial b x t) + ‖(literalCoordinates (C.signedRead b x t)).2‖^2 := by
  let y := C.signedRead b x t
  have hy : y ∈ B.box := B.read_image_box ht
  have he : C.signedFlow b x t = B.e y := (B.write_read_box ht).symm
  unfold signedHeight
  rw [he,B.box_height hy,birth_transverse_norm_sqR3b]
  change birthTimeSignR3b b * (1/2 + birth (3*B.r^2) y - 1/2) =
    middleCubicR3b B.r (birthTimeSignR3b b * y 0) + (y 1^2 + y 2^2 + y 3^2 + y 4^2)
  cases b
  · have h1 : y 1 = 0 := hzero 1 (show expandingInTimeR3b false 1 from Or.inl rfl)
    have h2 : y 2 = 0 := hzero 2 (show expandingInTimeR3b false 2 from Or.inr rfl)
    simp [birthTimeSignR3b,middleCubicR3b,birth,h1,h2]
    ring
  · have h3 : y 3 = 0 := hzero 3 (show expandingInTimeR3b true 3 from Or.inl rfl)
    have h4 : y 4 = 0 := hzero 4 (show expandingInTimeR3b true 4 from Or.inr rfl)
    simp [birthTimeSignR3b,middleCubicR3b,birth,h3,h4]
    ring

end B2CProductCubicStripR3b
end Poincare4D.B2S
