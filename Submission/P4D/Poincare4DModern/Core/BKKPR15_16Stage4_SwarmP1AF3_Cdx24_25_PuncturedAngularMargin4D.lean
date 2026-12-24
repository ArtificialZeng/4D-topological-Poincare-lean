import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The pinch is nondecreasing even at the degenerate endpoint of its parameter interval. -/
lemma cdx24_narrowPinchAngle_monotone {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Monotone (swarmNarrowPinchAngle lam) := by
  refine monotone_of_deriv_nonneg (fun s => (hasDerivAt_swarmNarrowPinchAngle lam s).differentiableAt) ?_
  intro s
  rw [(hasDerivAt_swarmNarrowPinchAngle lam s).deriv]
  exact h0.trans (swarmNarrowPinchAngle_deriv_ge h1 s)

/-- On the active arc, the pinch cannot move points past the boundary of the
arc, uniformly including scale zero. -/
lemma cdx24_narrowPinch_active_snd_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) (ha : u 0 < 0) (hb : |u 1| < 3 / 8) :
    |(swarmNarrowPinchMap lam u) 1| ≤ 3 / 8 := by
  have hcond : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ := ⟨ha, by rw [hu]; linarith⟩
  unfold swarmNarrowPinchMap
  rw [ite_eq_left hcond]
  simp only [hu, div_one, one_smul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg]
  set s := Real.arcsin (-u 1)
  by_cases hs : (3 / 8 : ℝ) ≤ |s|
  · rw [swarmNarrowPinchAngle_eq_self hs]
    have hsin : Real.sin s = -u 1 :=
      Real.sin_arcsin (by linarith [(abs_lt.mp hb).2]) (by linarith [(abs_lt.mp hb).1])
    rw [hsin, abs_neg]; exact hb.le
  · have hs' : |s| ≤ 3 / 8 := le_of_not_ge hs
    have hm := cdx24_narrowPinchAngle_monotone h0 h1
    have hl := hm (abs_le.mp hs').1
    have hh := hm (abs_le.mp hs').2
    rw [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |-(3 / 8 : ℝ)|)] at hl
    rw [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |(3 / 8 : ℝ)|)] at hh
    exact Real.abs_sin_le_abs.trans (abs_le.mpr ⟨hl, hh⟩)

/-- The image of the puncture center under the preliminary circle diffeomorphism
lies strictly outside the active pinch arc. -/
lemma cdx24_puncture_base_outside_pinch :
    (3 / 8 : ℝ) < |(swarmPuncDiskDiffeo2D.toEquiv torusBaseE0) 1| := by
  rw [swarmPuncDiskDiffeo2D_baseE0, rotAngle2D_torusBaseE0]
  change (3 / 8 : ℝ) < |Real.sin swarmParBeta|
  unfold swarmParBeta
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]
  simp only [zero_mul, neg_one_mul, zero_add, abs_neg]
  obtain ⟨hlo, hhi⟩ := swarmParZeroAngle_bounds
  have hpi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin (-swarmParZeroAngle) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hh : Real.sin (2 / 5 : ℝ) < Real.sin (-swarmParZeroAngle) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.sin_neg] at hsin_pos hh
  rw [abs_of_neg (by linarith : Real.sin swarmParZeroAngle < 0)]
  linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2 / 5)]

/-- The degenerate scale does not create any additional preimages of the
puncture angle. This is why compactification at rho=0 is legitimate here. -/
lemma cdx24_narrowPinch_preimage_puncture {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1)
    (he : swarmNarrowPinchMap lam u = swarmPuncDiskDiffeo2D.toEquiv torusBaseE0) :
    u = swarmPuncDiskDiffeo2D.toEquiv torusBaseE0 := by
  by_cases hcond : u 0 < 0 ∧ |u 1| < 3 / 8
  · have hb := cdx24_narrowPinch_active_snd_le h0 h1 hu hcond.1 hcond.2
    rw [he] at hb
    exact False.elim ((not_lt_of_ge hb) cdx24_puncture_base_outside_pinch)
  · have hfix : swarmNarrowPinchMap lam u = u := by
      by_cases hge : 0 ≤ u 0
      · exact swarmNarrowPinchMap_eq_id_of_nonneg hge
      · apply swarmNarrowPinchMap_eq_id_of_abs_ge (by linarith)
        rw [hu, mul_one]
        exact le_of_not_gt fun ht => hcond ⟨lt_of_not_ge hge, ht⟩
    exact hfix.symm.trans he

def cdx24AngularTransport (p : ℝ × Euc 2) : Euc 2 :=
  swarmAngleShift2D (-(swarmNarrowPinchMap p.1 (swarmPuncDiskDiffeo2D.toEquiv p.2)))

lemma cdx24AngularTransport_norm (p : ℝ × Euc 2) :
    ‖cdx24AngularTransport p‖ = ‖p.2‖ := by
  unfold cdx24AngularTransport
  rw [norm_swarmAngleShift2D, norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D]

lemma cdx24AngularTransport_base (lam : ℝ) :
    cdx24AngularTransport (lam, torusBaseE0) = torusBaseE0 := by
  have h := swarmNarrowPinchMap_eq_id_on_punc_image lam (t := 0) (by norm_num)
  rw [rotAngle2D_zero] at h
  unfold cdx24AngularTransport
  dsimp only
  rw [h, swarmPuncDiskDiffeo2D_baseE0]
  have hneg : -(rotAngle2D swarmParBeta torusBaseE0) = rotAngle2D swarmParZeroAngle torusBaseE0 := by
    unfold swarmParBeta
    rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  rw [hneg, swarmAngleShift2D_rotBase, swarmShiftAngle_swarmParZeroAngle, rotAngle2D_zero]

lemma cdx24AngularTransport_preimage_base {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) (he : cdx24AngularTransport (lam, u) = torusBaseE0) :
    u = torusBaseE0 := by
  rw [← cdx24AngularTransport_base lam] at he
  unfold cdx24AngularTransport at he
  have ha : -(swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv u)) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hu]; norm_num
  have hb : -(swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv torusBaseE0)) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]; norm_num
  have heq := neg_inj.mp (swarmAngleShift2D_injOn ha hb he)
  have hfix := swarmNarrowPinchMap_eq_id_on_punc_image lam (t := 0) (by norm_num)
  rw [rotAngle2D_zero] at hfix
  rw [hfix] at heq
  exact swarmPuncDiskDiffeo2D.toEquiv.injective
    (cdx24_narrowPinch_preimage_puncture h0 h1 (by rw [norm_swarmPuncDiskDiffeo2D, hu]) heq)

def cdx24HalfDefect (u : Euc 2) : ℝ := max 0 (-u 0) + |u 1|

lemma cdx24HalfDefect_nonneg (u : Euc 2) : 0 ≤ cdx24HalfDefect u := by
  unfold cdx24HalfDefect; positivity

lemma cdx24HalfDefect_continuous : Continuous cdx24HalfDefect := by
  unfold cdx24HalfDefect
  exact (continuous_const.max (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg).add
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs

lemma cdx24HalfDefect_zero_of_unit {u : Euc 2} (hu : ‖u‖ = 1) (h : cdx24HalfDefect u = 0) :
    u = torusBaseE0 := by
  unfold cdx24HalfDefect at h
  have h0 : 0 ≤ u 0 := by linarith [le_max_right (0 : ℝ) (-u 0), abs_nonneg (u 1)]
  have h1 : u 1 = 0 := abs_eq_zero.mp (by linarith [le_max_left (0 : ℝ) (-u 0), abs_nonneg (u 1)])
  have hs := EuclideanSpace.norm_sq_eq u
  rw [Fin.sum_univ_two, hu, h1] at hs
  simp only [Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hs
  have h00 : u 0 = 1 := by nlinarith
  ext i; fin_cases i <;> simp [torusBaseE0, h00, h1]

/-- A uniform positive angular margin for every offset scale (including its
degenerate limit) and every unit-circle input outside a fixed puncture arc. -/
theorem cdx24_uniform_angular_margin :
    ∃ d : ℝ, 0 < d ∧ ∀ (lam : ℝ) (u : Euc 2), 0 ≤ lam → lam ≤ 1 →
      ‖u‖ = 1 → (1 / 8 : ℝ) ≤ ‖u - torusBaseE0‖ →
      d ≤ cdx24HalfDefect (cdx24AngularTransport (lam, u)) := by
  let A : Set (ℝ × Euc 2) := Set.Icc 0 1 ×ˢ
    (Metric.sphere (0 : Euc 2) 1 ∩ {u | (1 / 8 : ℝ) ≤ ‖u - torusBaseE0‖})
  have hAc : IsCompact A := isCompact_Icc.prod
    ((isCompact_sphere _ _).inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hu (p : ℝ × Euc 2) (hp : p ∈ A) : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.1
  let g : ℝ × Euc 2 → ℝ × Euc 2 := fun p => (p.1, swarmPuncDiskDiffeo2D.toEquiv p.2)
  have hg : Continuous g := continuous_fst.prodMk (swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp continuous_snd)
  have hpin : ContinuousOn (fun p => -(swarmNarrowPinchMap (g p).1 (g p).2)) A :=
    (contDiffOn_swarmNarrowPinchMap.continuousOn.comp hg.continuousOn fun p hp => by
      change 0 < ‖swarmPuncDiskDiffeo2D.toEquiv p.2‖
      rw [norm_swarmPuncDiskDiffeo2D, hu p hp]; norm_num).neg
  have hAng : ContinuousOn cdx24AngularTransport A :=
    contDiffOn_swarmAngleShift2D.continuousOn.comp hpin fun p hp => by
      change -(swarmNarrowPinchMap p.1 (swarmPuncDiskDiffeo2D.toEquiv p.2)) ≠ 0
      apply norm_pos_iff.mp
      rw [norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hu p hp]; norm_num
  have hpos : ∀ p ∈ A, 0 < cdx24HalfDefect (cdx24AngularTransport p) := by
    intro p hp
    refine lt_of_le_of_ne (cdx24HalfDefect_nonneg _) ?_
    intro he
    have hnorm := cdx24AngularTransport_norm p
    rw [hu p hp] at hnorm
    have hb := cdx24HalfDefect_zero_of_unit hnorm he.symm
    have hEq := cdx24AngularTransport_preimage_base hp.1.1 hp.1.2 (hu p hp) hb
    have hdist : (1 / 8 : ℝ) ≤ ‖p.2 - torusBaseE0‖ := hp.2.2
    rw [hEq, sub_self, norm_zero] at hdist
    norm_num at hdist
  by_cases hne : A.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hAc.exists_isMinOn hne (cdx24HalfDefect_continuous.continuousOn.comp hAng fun _ _ => Set.mem_univ _)
    exact ⟨_, hpos p hp, fun lam u h0 h1 hu hd => hmin (show (lam, u) ∈ A from ⟨⟨h0, h1⟩, mem_sphere_zero_iff_norm.mpr hu, hd⟩)⟩
  · exact ⟨1, zero_lt_one, fun lam u h0 h1 hu hd => False.elim (hne ⟨(lam, u), ⟨h0, h1⟩, mem_sphere_zero_iff_norm.mpr hu, hd⟩)⟩

#print axioms cdx24_narrowPinchAngle_monotone
#print axioms cdx24_narrowPinch_active_snd_le
#print axioms cdx24_puncture_base_outside_pinch
#print axioms cdx24_narrowPinch_preimage_puncture
#print axioms cdx24AngularTransport_preimage_base
#print axioms cdx24_uniform_angular_margin
#print axioms cdx24AngularTransport_norm
#print axioms cdx24AngularTransport_base
#print axioms cdx24HalfDefect_nonneg
#print axioms cdx24HalfDefect_continuous
#print axioms cdx24HalfDefect_zero_of_unit
end Poincare4DModern.Core
