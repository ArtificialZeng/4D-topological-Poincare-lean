import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- On the negative semicircle the narrow pinch acts by its scalar angle map. -/
theorem cdx24_pinch_rotAnti (lam t : ℝ) (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    swarmNarrowPinchMap lam (rotAngle2D t torusAntiE0) =
      rotAngle2D (swarmNarrowPinchAngle lam t) torusAntiE0 := by
  have hn : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  unfold swarmNarrowPinchMap
  split_ifs with h
  · dsimp only
    rw [hn, one_smul, div_one, rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
    have he : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
    rw [he, neg_neg, Real.arcsin_sin ht.1 ht.2]
  · have hge : (3 / 8 : ℝ) ≤ |t| := by
      by_contra! hlt
      have hp : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_lt.mp hlt).1, Real.two_le_pi],
          by linarith [(abs_lt.mp hlt).2, Real.two_le_pi]⟩
      have hs : |Real.sin t| < 7 / 8 := (show |Real.sin t| ≤ |t| from Real.abs_sin_le_abs).trans_lt (by linarith)
      apply h
      rw [hn, mul_one, rotAngle2D_torusAntiE0]
      simpa using And.intro (neg_lt_zero.mpr hp) hs
    rw [swarmNarrowPinchAngle_eq_self hge]

theorem cdx24_narrowPinch_surj_unit (lam : ℝ) {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ v : Euc 2, ‖v‖ = 1 ∧ swarmNarrowPinchMap lam v = u := by
  by_cases h : 0 ≤ u 0
  · exact ⟨u,hu,swarmNarrowPinchMap_eq_id_of_nonneg h⟩
  have hu0 : u 0 < 0 := lt_of_not_ge h
  have hu1 : |u 1| ≤ 1 := by simpa [Real.norm_eq_abs,hu] using PiLp.norm_apply_le u (1 : Fin 2)
  let s := Real.arcsin (-u 1)
  have hs : s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
  have hsin : Real.sin s = -u 1 :=
    Real.sin_arcsin (by linarith [(abs_le.mp hu1).2]) (by linarith [(abs_le.mp hu1).1])
  have hcos : Real.cos s = -u 0 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [hu,Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs,sq_abs] at hsq
    have hcs := Real.cos_sq_add_sin_sq s
    rw [hsin] at hcs
    nlinarith [Real.cos_nonneg_of_mem_Icc hs]
  have hu_eq : rotAngle2D s torusAntiE0 = u := by
    rw [rotAngle2D_torusAntiE0]
    ext i; fin_cases i <;> simp [hcos,hsin]
  have hc : Continuous (swarmNarrowPinchAngle lam) :=
    contDiff_swarmNarrowPinchAngle.continuous.comp (continuous_const.prodMk continuous_id)
  have hleft : swarmNarrowPinchAngle lam (-(Real.pi / 2)) = -(Real.pi / 2) :=
    swarmNarrowPinchAngle_eq_self (by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith [Real.two_le_pi])
  have hright : swarmNarrowPinchAngle lam (Real.pi / 2) = Real.pi / 2 :=
    swarmNarrowPinchAngle_eq_self (by rw [abs_of_nonneg (by positivity)]; linarith [Real.two_le_pi])
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (show -(Real.pi / 2) ≤ Real.pi / 2 by linarith [Real.pi_pos])
    hc.continuousOn (show s ∈ Icc (swarmNarrowPinchAngle lam (-(Real.pi / 2)))
      (swarmNarrowPinchAngle lam (Real.pi / 2)) by rwa [hleft,hright])
  refine ⟨rotAngle2D t torusAntiE0,by rw [norm_rotAngle2D,norm_torusAntiE0],?_⟩
  rw [cdx24_pinch_rotAnti lam t ht,heq,hu_eq]

theorem cdx24_angularTransport_surj_unit (lam : ℝ) {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ v : Euc 2, ‖v‖ = 1 ∧ cdx24AngularTransport (lam,v) = u := by
  obtain ⟨w,hw,he⟩ := swarmAngleShift2D_surjOn (show u ≠ 0 by intro h; rw [h,norm_zero] at hu; norm_num at hu)
  have hwn : ‖-w‖ = 1 := by rw [norm_neg,← norm_swarmAngleShift2D w,he,hu]
  obtain ⟨x,hx,hpx⟩ := cdx24_narrowPinch_surj_unit lam hwn
  let v := swarmPuncDiskDiffeo2D.toEquiv.symm x
  have hv : swarmPuncDiskDiffeo2D.toEquiv v = x := Equiv.apply_symm_apply _ _
  refine ⟨v,by rw [← norm_swarmPuncDiskDiffeo2D v,hv,hx],?_⟩
  unfold cdx24AngularTransport
  dsimp only
  rw [hv,hpx,neg_neg,he]

/-- The full torus image contains every angular pair at each admissible normal
coordinate. In particular, sign and angular compression do not restrict the
all-parameter full-torus clearance field. -/
theorem cdx24_fullParTor_radial_slice
    (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (v a b : Euc 2) (hv : ‖v‖ ≤ 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let vn := normalStripMap α ρ v
    euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • a,
      (1 + (vn 0 - vn 1) / 64) • b) ∈
        swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D := by
  intro vn
  let w := swarmParFlipV1 sgn v
  have hw : ‖w‖ ≤ 1 := (norm_swarmParFlipV1 sgn v).trans_le hv
  have hflip : swarmParFlipV1 sgn w = v := swarmParFlipV1_involutive sgn v
  obtain ⟨θ,hθ,hθeq⟩ := cdx24_angularTransport_surj_unit (thetaPinchScale ρ v) ha
  obtain ⟨φ,hφ,hφeq⟩ := cdx24_angularTransport_surj_unit (phiPinchScale ρ v) hb
  refine ⟨torusThickMap θ φ w,⟨θ,φ,w,hθ,hφ,hw,rfl⟩,?_⟩
  rw [cdx24_parTorusMap_angular_formula sgn hα hρ0 hρ hθ hφ hw,hflip,hθeq,hφeq]

/-- Exact normal-angle product model of one full parallel copy. -/
theorem cdx24_fullParTor_eq_radial_image
    (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D =
      (fun p : Euc 2 × Euc 2 × Euc 2 =>
        let vn := normalStripMap α ρ p.1
        euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • p.2.1,
          (1 + (vn 0 - vn 1) / 64) • p.2.2)) ''
      (Metric.closedBall (0 : Euc 2) 1 ×ˢ
        (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1)) := by
  ext z
  constructor
  · rintro ⟨_,⟨θ,φ,v,hθ,hφ,hv,rfl⟩,rfl⟩
    let w := swarmParFlipV1 sgn v
    let a := cdx24AngularTransport (thetaPinchScale ρ w,θ)
    let b := cdx24AngularTransport (phiPinchScale ρ w,φ)
    refine ⟨(w,a,b),⟨mem_closedBall_zero_iff.mpr (by rw [norm_swarmParFlipV1]; exact hv),
      mem_sphere_zero_iff_norm.mpr (by rw [cdx24AngularTransport_norm]; exact hθ),
      mem_sphere_zero_iff_norm.mpr (by rw [cdx24AngularTransport_norm]; exact hφ)⟩,?_⟩
    exact (cdx24_parTorusMap_angular_formula sgn hα hρ0 hρ hθ hφ hv).symm
  · rintro ⟨⟨v,a,b⟩,⟨hv,ha,hb⟩,rfl⟩
    exact cdx24_fullParTor_radial_slice sgn hα hρ0 hρ v a b
      (mem_closedBall_zero_iff.mp hv) (mem_sphere_zero_iff_norm.mp ha) (mem_sphere_zero_iff_norm.mp hb)

#print axioms cdx24_pinch_rotAnti
#print axioms cdx24_narrowPinch_surj_unit
#print axioms cdx24_angularTransport_surj_unit
#print axioms cdx24_fullParTor_radial_slice
#print axioms cdx24_fullParTor_eq_radial_image
end Poincare4DModern.Core
