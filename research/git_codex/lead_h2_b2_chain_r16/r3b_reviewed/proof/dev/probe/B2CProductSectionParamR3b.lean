import B2CMiddleCubicChartR3b
import B2CSignedBirthLimitR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def birthSectionAxesR3b (backward : Bool) : B2CSectionPlaneR3b →L[ℝ] E5 :=
  if backward then birthExpandingAxesR3b else birthContractingAxesR3b

private def axisLinear : ℝ →L[ℝ] E5 :=
  ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0

private theorem axisLinear_eq : (axisLinear : ℝ → E5) = axis := by
  funext t i
  by_cases hi : i = 0 <;> simp [axisLinear,axis,hi]

private theorem axis_zero : axis 0 = (0 : E5) := by
  rw [← axisLinear_eq,map_zero]

private theorem birth_graph_eq (b : Bool) (r t : ℝ) (z : B2CSectionPlaneR3b) :
    birth (3*r^2) (axis t + birthSectionAxesR3b b z) =
      middleCubicR3b r t + birthTimeSignR3b b * sectionSquaresR3b z := by
  cases b <;> simp [birthSectionAxesR3b,birthExpandingAxesR3b,birthContractingAxesR3b,
    axis,birth,middleCubicR3b,birthTimeSignR3b,sectionSquaresR3b] <;> ring

private theorem signed_axial_of_level (b : Bool) {r t : ℝ}
    (ht : t ∈ Ioo (-r) r) {q : ℝ} (hq : 0 ≤ q)
    (he : middleCubicR3b r t = -(birthTimeSignR3b b*q)) :
    birthTimeSignR3b b*t ∈ Icc 0 r := by
  have hneg : t^2-3*r^2 < 0 :=
    sub_neg.mpr ((sq_lt_sq' ht.1 ht.2).trans_le (by nlinarith [sq_nonneg r]))
  change t^3-3*r^2*t = _ at he
  have hm : t*(t^2-3*r^2) = -(birthTimeSignR3b b*q) := by linarith only [he]
  cases b
  · simp [birthTimeSignR3b]
    refine ⟨?_,ht.2.le⟩
    by_contra! hh
    simp [birthTimeSignR3b] at hm
    linarith only [mul_pos_of_neg_of_neg hh hneg,hm,hq]
  · simp [birthTimeSignR3b]
    refine ⟨?_,by linarith [ht.1]⟩
    by_contra! hh
    simp [birthTimeSignR3b] at hm
    linarith only [mul_neg_of_pos_of_neg hh hneg,hm,hq]

variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

/-- Globally smooth native middle-level sections, normalized on a
squeezed two-plane so their derivatives at zero retain the full planes. -/
theorem exists_product_section_paramR3b (b : Bool) :
    ∃ (s : B2CSectionPlaneR3b → ProductNativeR3b) (ρ : ℝ), 0 < ρ ∧
      ContMDiff 𝓘(ℝ,B2CSectionPlaneR3b) nativeModel ∞ s ∧ s 0 = C.gamma 0 ∧
      (∀ z, C.SectionStart b (s z)) ∧
      (∀ z, B.T.val.f (s z) = B.T.val.f (C.gamma 0)) ∧
      mfderiv 𝓘(ℝ,B2CSectionPlaneR3b) nativeModel s 0 =
        ρ • ((mfderiv 𝓘(ℝ,E5) nativeModel B.e 0) ∘L birthSectionAxesR3b b) := by
  obtain ⟨e,he,heSource,h0t,h0sym,hSmooth⟩ := exists_middle_cubic_chartR3b B.r_pos
  let y := fun z => -(birthTimeSignR3b b * sectionSquaresR3b z)
  have hy0 : y 0 = 0 := by simp [y,sectionSquaresR3b]
  have hy : ContDiff ℝ ∞ y := (contDiff_const.mul sectionSquares_smoothR3b).neg
  have hyD : HasFDerivAt y (0 : B2CSectionPlaneR3b →L[ℝ] ℝ) 0 := by
    convert (sectionSquares_deriv_zeroR3b.const_mul (birthTimeSignR3b b)).neg using 1
    simp
  let w := fun z => axis (e.symm (y z)) + birthSectionAxesR3b b z
  have hw0 : w 0 = 0 := by simp [w,hy0,h0sym,axis_zero]
  have hSym : ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) (y 0) := by
    rw [hy0]
    exact (hSmooth 0 h0t).contDiffAt (e.open_target.mem_nhds h0t)
  have hwD : HasFDerivAt w (birthSectionAxesR3b b) 0 := by
    have hs := (hSym.differentiableAt (by simp)).hasFDerivAt.comp 0 hyD
    have ha := axisLinear.hasFDerivAt.comp 0 hs
    simp only [ContinuousLinearMap.comp_zero] at ha
    rw [axisLinear_eq] at ha
    simpa [w,Function.comp_def] using ha.add (birthSectionAxesR3b b).hasFDerivAt
  have ho : (0 : E5) ∈ B.openBox := axis_zero ▸ B.center_in
    ⟨by linarith [B.r_pos],B.r_pos.le⟩
  have hN : ∀ᶠ z in 𝓝 0, y z ∈ e.target ∧ w z ∈ B.openBox := by
    have hyN := hy.continuous.continuousAt.eventually
      (e.open_target.mem_nhds (show y 0 ∈ e.target from hy0 ▸ h0t))
    have hwN := hwD.continuousAt.eventually
      (B.openBox_open.mem_nhds (show w 0 ∈ B.openBox from hw0 ▸ ho))
    exact hyN.and hwN
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
  let ρ := ε/2
  have hρ : 0 < ρ := half_pos hε
  let k := sectionCompressionR3b ρ
  have hk0 : k 0 = 0 := sectionCompression_zeroR3b ρ
  have hk (z : B2CSectionPlaneR3b) : y (k z) ∈ e.target ∧ w (k z) ∈ B.openBox :=
    hball (by
      simp only [Metric.mem_ball,dist_zero_right]
      exact (sectionCompression_norm_leR3b hρ.le z).trans_lt (half_lt_self hε))
  let s := B.e ∘ w ∘ k
  have hwk : ContDiff ℝ ∞ (w ∘ k) := by
    have hyk := hy.comp (sectionCompression_smoothR3b ρ)
    have heyk : ContDiff ℝ ∞ (e.symm ∘ y ∘ k) :=
      contDiffOn_univ.mp (hSmooth.comp hyk.contDiffOn (fun z _ => (hk z).1))
    have ha := axisLinear.contDiff.comp heyk
    rw [axisLinear_eq] at ha
    exact ha.add ((birthSectionAxesR3b b).contDiff.comp (sectionCompression_smoothR3b ρ))
  have hs : ContMDiff 𝓘(ℝ,B2CSectionPlaneR3b) nativeModel ∞ s :=
    contMDiffOn_univ.mp (B.e.contMDiffOn.comp hwk.contMDiff.contMDiffOn
      (fun z _ => B.box_source (B.openBox_sub (hk z).2)))
  have hs0 : s 0 = C.gamma 0 := by
    change B.e (w (k 0)) = C.flow.flow 0 (B.e (axis 0))
    rw [hk0,hw0,C.flow.initial,axis_zero]
  have ht (z : B2CSectionPlaneR3b) : middleCubicR3b B.r (e.symm (y (k z))) = y (k z) := by
    have h := e.right_inv (hk z).1
    rwa [he] at h
  have hf (z : B2CSectionPlaneR3b) : B.T.val.f (s z) = 1/2 := by
    change B.T.val.f (B.e (w (k z))) = _
    rw [B.box_height (B.openBox_sub (hk z).2)]
    change 1/2 + birth (3*B.r^2) (axis (e.symm (y (k z))) + birthSectionAxesR3b b (k z)) = _
    rw [birth_graph_eq,ht]
    simp [y]
  refine ⟨s,ρ,hρ,hs,hs0,?_,fun z => (hf z).trans ((congrArg B.T.val.f hs0).symm.trans (hf 0)).symm,?_⟩
  · intro z
    have hz := B.box_source5 (B.openBox_sub (hk z).2)
    have hread : C.signedRead b (s z) 0 = w (k z) := by
      change B.e5.symm (C.flow.flow (birthTimeSignR3b b*0) (B.e5 (w (k z)))) = _
      rw [mul_zero,C.flow.initial]
      exact B.e5.toOpenPartialHomeomorph.left_inv hz
    refine ⟨⟨w (k z),(hk z).2,rfl⟩,?_,?_,?_⟩
    · change birthTimeSignR3b b * C.signedRead b (s z) 0 0 ∈ _
      rw [hread]
      have hwa : w (k z) 0 = e.symm (y (k z)) := by
        cases b <;> simp [w,birthSectionAxesR3b,birthExpandingAxesR3b,birthContractingAxesR3b,axis]
      rw [hwa]
      apply signed_axial_of_level b (heSource (e.map_target (hk z).1)) _ (ht z)
      unfold sectionSquaresR3b
      positivity
    · rw [B2CProductCubicStripR3b.signedHeight,C.signedFlow_zero,hf]
      ring
    · intro i hi
      rw [hread]
      cases b <;> rcases (show _ ∨ _ from hi) with rfl | rfl <;>
        simp [w,birthSectionAxesR3b,birthExpandingAxesR3b,birthContractingAxesR3b,axis]
  · have hDw : HasFDerivAt w (birthSectionAxesR3b b) (k 0) := by rwa [hk0]
    have hD := hDw.comp 0 (sectionCompression_derivR3b ρ)
    have he0 : (w ∘ k) 0 = 0 := by simp [hk0,hw0]
    have hE : MDifferentiableAt 𝓘(ℝ,E5) nativeModel B.e ((w ∘ k) 0) := by
      rw [he0]
      exact B.e.mdifferentiableAt (by simp) (B.box_source (B.openBox_sub ho))
    have hS := mfderiv_comp (0 : B2CSectionPlaneR3b) hE
      ((hwk.contMDiff).mdifferentiableAt (by simp))
    change mfderiv _ _ (B.e ∘ w ∘ k) 0 =
      mfderiv _ _ B.e ((w ∘ k) 0) ∘L mfderiv _ _ (w ∘ k) 0 at hS
    rw [hS,he0,mfderiv_eq_fderiv,hD.fderiv]
    ext z
    change (mfderiv 𝓘(ℝ,E5) nativeModel B.e 0)
      (birthSectionAxesR3b b (ρ • z)) =
      ρ • (mfderiv 𝓘(ℝ,E5) nativeModel B.e 0) (birthSectionAxesR3b b z)
    rw [map_smul,map_smul]

end Poincare4D.B2S
