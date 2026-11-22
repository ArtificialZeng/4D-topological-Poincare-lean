import B2CSignedBirthFlowR3b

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

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B) {b : Bool}
  {x : ProductNativeR3b}

/-- At a point of the middle level the vanishing expanding coordinates
and the axial sign select a half-orbit in the old product flow. -/
structure SectionStart (b : Bool) (x : ProductNativeR3b) : Prop where
  inside : x ∈ B.e '' B.openBox
  axial : C.signedAxial b x 0 ∈ Icc 0 B.r
  height : C.signedHeight b x 0 = 0
  expanding_zero : ∀ i, expandingInTimeR3b b i → C.signedRead b x 0 i = 0

variable {C}

theorem signed_expanding_zero {t : ℝ}
    (hs : C.SectionStart b x) (ht : 0 ≤ t)
    (hmem : MapsTo (C.signedFlow b x) (Icc 0 t) (B.e '' B.box)) :
    ∀ i, expandingInTimeR3b b i → C.signedRead b x t i = 0 := by
  intro i hi
  have hn : i ≠ 0 := by
    intro h
    subst i
    cases b <;> norm_num [expandingInTimeR3b] at hi
  obtain ⟨L,_,hL⟩ := C.uniform_coord_bound
  refine b2c_zero_on_segmentR3b (L := L) ht
    ((continuous_apply i).comp_continuousOn (C.signedRead_continuousOn b x hmem))
    (fun u hu => (C.signed_coord_deriv b x (hmem (Ico_subset_Icc_self hu)) i).hasDerivWithinAt)
    (fun u hu => ?_) (hs.expanding_zero i hi)
  rw [norm_mul,birthTimeSign_normR3b,one_mul]
  exact hL _ (B.read_image_box (hmem (Ico_subset_Icc_self hu))) i hn

private theorem signed_coord_sq_le {t : ℝ}
    (hs : C.SectionStart b x) (ht : 0 ≤ t)
    (hmem : MapsTo (C.signedFlow b x) (Icc 0 t) (B.e '' B.box))
    {i : Fin 5} (hi : i ≠ 0) :
    (C.signedRead b x t i)^2 ≤ (C.signedRead b x 0 i)^2 := by
  by_cases he : expandingInTimeR3b b i
  · rw [C.signed_expanding_zero hs ht hmem _ he,hs.expanding_zero _ he]
  · let f := fun t => (C.signedRead b x t i)^2
    have hD (u : ℝ) (hu : u ∈ Icc 0 t) :=
      (C.signed_coord_deriv b x (hmem hu) i).pow 2
    have hAnti : AntitoneOn f (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun u hu => (hD u hu).continuousAt.continuousWithinAt)
      · intro u hu
        rw [interior_Icc] at hu
        exact (hD u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        let y := C.signedRead b x u
        obtain ⟨k,hk,hv⟩ := (C.velocity y (B.read_image_box (hmem (Ioo_subset_Icc_self hu)))).2 i hi
        have hd := hD u (Ioo_subset_Icc_self hu)
        change HasDerivAt f _ u at hd
        change C.fieldInChart y i = k*birthTransverseSign i*y i at hv
        change deriv f u ≤ 0
        rw [hd.deriv,hv]
        norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
        change 2*y i*(birthTimeSignR3b b*(k*birthTransverseSign i*y i)) ≤ 0
        calc
          _ = (2*k*(y i)^2) * (birthTimeSignR3b b*birthTransverseSign i) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (signed_transverse_nonposR3b b hi he)
    exact hAnti ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

theorem signed_transverse_radius_le {t : ℝ}
    (hs : C.SectionStart b x) (ht : 0 ≤ t)
    (hmem : MapsTo (C.signedFlow b x) (Icc 0 t) (B.e '' B.box)) :
    ‖(literalCoordinates (C.signedRead b x t)).2‖ ≤ ‖(literalCoordinates (C.signedRead b x 0)).2‖ := by
  have h1 := C.signed_coord_sq_le hs ht hmem (show (1:Fin 5) ≠ 0 by decide)
  have h2 := C.signed_coord_sq_le hs ht hmem (show (2:Fin 5) ≠ 0 by decide)
  have h3 := C.signed_coord_sq_le hs ht hmem (show (3:Fin 5) ≠ 0 by decide)
  have h4 := C.signed_coord_sq_le hs ht hmem (show (4:Fin 5) ≠ 0 by decide)
  have h : ‖(literalCoordinates (C.signedRead b x t)).2‖^2 ≤
      ‖(literalCoordinates (C.signedRead b x 0)).2‖^2 := by
    rw [birth_transverse_norm_sqR3b,birth_transverse_norm_sqR3b]
    linarith
  have hh := sq_le_sq.mp h
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

theorem signed_axial_bounds {t : ℝ}
    (hs : C.SectionStart b x) (ht : 0 ≤ t)
    (hmem : MapsTo (C.signedFlow b x) (Icc 0 t) (B.e '' B.box)) :
    C.signedAxial b x t ∈ Icc 0 B.r := by
  have hCont : ContinuousOn (C.signedAxial b x) (Icc 0 t) :=
    continuousOn_const.mul ((continuous_apply 0).comp_continuousOn (C.signedRead_continuousOn b x hmem))
  constructor
  · by_contra! hneg
    let z := min (B.r/2) (-(C.signedAxial b x t))
    have hzpos : 0 < z := lt_min (half_pos B.r_pos) (neg_pos.mpr hneg)
    have hMid : z ∈ Icc (-(C.signedAxial b x 0)) (-(C.signedAxial b x t)) :=
      ⟨(neg_nonpos.mpr hs.axial.1).trans hzpos.le,min_le_right _ _⟩
    obtain ⟨u,hu,hzu⟩ := intermediate_value_Icc ht hCont.neg hMid
    have he : C.signedAxial b x u = -z := neg_eq_iff_eq_neg.mp hzu
    have hu' : MapsTo (C.signedFlow b x) (Icc 0 u) (B.e '' B.box) :=
      hmem.mono_left (Icc_subset_Icc le_rfl hu.2)
    have hpoly := C.signedHeight_polynomial b x (hmem hu) (C.signed_expanding_zero hs hu.1 hu')
    have hHeight := C.signedHeight_antitone b x hu.1
    rw [hs.height,hpoly,he] at hHeight
    have hzle : z ≤ B.r/2 := min_le_left _ _
    have hsquare : z^2 < B.r^2 :=
      sq_lt_sq' (by linarith [B.r_pos]) (by linarith [B.r_pos])
    have hc : 0 < middleCubicR3b B.r (-z) := by
      unfold middleCubicR3b
      have heq : (-z)^3 - 3*B.r^2*(-z) = z*(3*B.r^2-z^2) := by ring
      rw [heq]
      exact mul_pos hzpos (by nlinarith [sq_nonneg B.r])
    exact (not_le_of_gt (add_pos_of_pos_of_nonneg hc (sq_nonneg _))) hHeight
  · apply b2c_scalar_upper_barrierR3b hCont hs.axial.2 ht
    intro u hu h
    obtain ⟨k,hk,hd⟩ := C.signed_axial_deriv b x (hmem (Ioo_subset_Icc_self hu))
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le
      (sub_nonpos.mpr (sq_le_sq' (by linarith [B.r_pos]) h.le))

theorem signed_section_confined {t : ℝ} (hs : C.SectionStart b x) (ht : 0 ≤ t) :
    C.signedFlow b x t ∈ B.e '' B.openBox := by
  by_contra bad
  obtain ⟨k,hk,hFront,hPre⟩ := b2c_first_exitR3b B.image_openBox_open
    (C.signedFlow_continuous b x) (by rw [C.signedFlow_zero]; exact hs.inside) ht bad
  have hmem : MapsTo (C.signedFlow b x) (Icc 0 k) (B.e '' B.box) :=
    fun _ hu => closure_minimal (image_mono B.openBox_sub) B.compact_box_patch.isClosed (hPre hu)
  have ha := C.signed_axial_bounds hs hk.1.le hmem
  have hv := C.signed_transverse_radius_le hs hk.1.le hmem
  have hStart : C.signedRead b x 0 ∈ B.openBox := by
    apply B.read_image_openBox
    rw [mul_zero,C.flow.initial]
    exact hs.inside
  have hnorm : ‖(literalCoordinates (C.signedRead b x k)).2‖ < B.d :=
    hv.trans_lt (by simpa only [mem_ball,dist_zero_right] using hStart.2)
  have hAx : C.signedRead b x k 0 ∈ Ioo (-2*B.r) (2*B.r) := by
    cases b
    · simp [signedAxial,birthTimeSignR3b] at ha
      exact ⟨by linarith [ha.1,B.r_pos],by linarith [ha.2,B.r_pos]⟩
    · simp [signedAxial,birthTimeSignR3b] at ha
      exact ⟨by linarith [ha.2,B.r_pos],by linarith [ha.1,B.r_pos]⟩
  apply hFront.2
  rw [B.image_openBox_open.interior_eq]
  exact ⟨C.signedRead b x k,⟨hAx,by simpa only [mem_ball,dist_zero_right] using hnorm⟩,
    B.write_read_box (hmem ⟨hk.1.le,le_rfl⟩)⟩

end B2CProductCubicStripR3b
end Poincare4D.B2S
