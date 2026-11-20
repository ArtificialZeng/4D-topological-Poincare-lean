import I4CAttachArc

/-!
# Explicit polynomial witness model in `Euclidean4 × [0, 1]` (`I4CWitnessModel`)
Defines `witnessD1`, `witnessN2`, the continuous retraction `witnessRetVec : ℝ⁴ → S¹`
(constant `(1, 0)` on `‖p‖ ≥ 4`), and the meridian `meridian4 : S¹ → ℝ⁴` inverting it.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D Poincare4D.H1.Handle

private lemma abs_le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : -b ≤ a ∧ a ≤ b :=
  ⟨by nlinarith, by nlinarith⟩

private lemma lt_of_sq_lt_sq {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by nlinarith

private lemma gt_of_sq_gt_sq {a b : ℝ} (h : b ^ 2 < a ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) : b < a := by
  nlinarith

lemma euc4_norm_sq (p : Euclidean4) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

lemma disk2_norm_sq (v : Disk 2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

def witnessPhi1 (p : Euclidean4) : ℝ :=
  ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 - 4) ^ 2 + 16 * (p 3) ^ 2

lemma continuous_witnessPhi1 : Continuous witnessPhi1 := by
  unfold witnessPhi1
  have c : ∀ i : Fin 4, Continuous fun p : Euclidean4 => p i := fun i => (EuclideanSpace.proj i).continuous
  exact (((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).sub continuous_const).pow 2 |>.add
    (continuous_const.mul ((c 3).pow 2))

def witnessD1 : Set (Euclidean4 × unitInterval) := {q | witnessPhi1 q.1 < 1}
def witnessD1Cl : Set (Euclidean4 × unitInterval) := {q | witnessPhi1 q.1 ≤ 1}

lemma isOpen_witnessD1 : IsOpen witnessD1 :=
  isOpen_lt (continuous_witnessPhi1.comp continuous_fst) continuous_const
lemma isClosed_witnessD1Cl : IsClosed witnessD1Cl :=
  isClosed_le (continuous_witnessPhi1.comp continuous_fst) continuous_const
lemma witnessD1_subset_witnessD1Cl : witnessD1 ⊆ witnessD1Cl :=
  fun _ h => le_of_lt (show witnessPhi1 _ < 1 from h)

lemma witnessD1Cl_norm_lt_three {q : Euclidean4 × unitInterval} (hq : q ∈ witnessD1Cl) :
    ‖q.1‖ < 3 := by
  set r : ℝ := (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2
  have h1 : (r - 4) ^ 2 + 16 * (q.1 3) ^ 2 ≤ 1 := hq
  have hr_sq : (r - 4) ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (q.1 3)]
  have hr_le : r ≤ 5 := by linarith [(abs_le_of_sq_le_sq hr_sq (by norm_num)).2]
  have hp3_le : (q.1 3) ^ 2 ≤ 1 / 16 := by linarith [sq_nonneg (r - 4)]
  exact lt_of_sq_lt_sq (by have := euc4_norm_sq q.1; linarith) (by norm_num)

def witnessPsi2 (q : Euclidean4 × unitInterval) : ℝ :=
  (q.1 1) ^ 2 + (q.1 2) ^ 2 + (1 / 16 : ℝ) * (witnessPhi1 q.1 - 4) ^ 2 +
    16 * ((q.2 : ℝ) - 1 / 2) ^ 2

lemma continuous_witnessPsi2 : Continuous witnessPsi2 := by
  unfold witnessPsi2
  have c : ∀ i : Fin 4, Continuous fun q : Euclidean4 × unitInterval => q.1 i :=
    fun i => (EuclideanSpace.proj i).continuous.comp continuous_fst
  have cp : Continuous fun q : Euclidean4 × unitInterval => witnessPhi1 q.1 :=
    continuous_witnessPhi1.comp continuous_fst
  have ct : Continuous fun q : Euclidean4 × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((((c 1).pow 2).add ((c 2).pow 2)).add
    (continuous_const.mul ((cp.sub continuous_const).pow 2))).add
    (continuous_const.mul ((ct.sub continuous_const).pow 2))

def witnessN2 : Set (Euclidean4 × unitInterval) := {q | 0 < q.1 0 ∧ witnessPsi2 q < 1 / 4}
def witnessN2Cl : Set (Euclidean4 × unitInterval) := {q | 0 ≤ q.1 0 ∧ witnessPsi2 q ≤ 1 / 4}

lemma isOpen_witnessN2 : IsOpen witnessN2 :=
  (isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_witnessPsi2 continuous_const)
lemma isClosed_witnessN2Cl : IsClosed witnessN2Cl :=
  (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp continuous_fst)).inter
    (isClosed_le continuous_witnessPsi2 continuous_const)
lemma witnessN2_subset_witnessN2Cl : witnessN2 ⊆ witnessN2Cl :=
  fun _ ⟨h0, h1⟩ => ⟨le_of_lt h0, le_of_lt h1⟩

lemma witnessN2Cl_bounds {q : Euclidean4 × unitInterval} (hq : q ∈ witnessN2Cl) :
    1 < q.1 0 ∧ ‖q.1‖ < 3 ∧ 2 ≤ witnessPhi1 q.1 ∧ (3 / 8 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 5 / 8 := by
  rcases hq with ⟨hp0, hpsi⟩; unfold witnessPsi2 at hpsi
  have ht_ab := abs_le_of_sq_le_sq
    (by linarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (witnessPhi1 q.1 - 4)] :
      ((q.2 : ℝ) - 1 / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2) (by norm_num)
  have hphi_ab := abs_le_of_sq_le_sq
    (by linarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg ((q.2 : ℝ) - 1 / 2)] :
      (witnessPhi1 q.1 - 4) ^ 2 ≤ 2 ^ 2) (by norm_num)
  have hphi_lo : 2 ≤ witnessPhi1 q.1 := by linarith
  have hphi_hi : witnessPhi1 q.1 ≤ 6 := by linarith
  set r : ℝ := (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2
  have hphi_def : (r - 4) ^ 2 + 16 * (q.1 3) ^ 2 = witnessPhi1 q.1 := rfl
  have hr_ab := abs_le_of_sq_le_sq (by linarith [sq_nonneg (q.1 3)] : (r - 4) ^ 2 ≤ (5 / 2 : ℝ) ^ 2) (by norm_num)
  have hp3_le : (q.1 3) ^ 2 ≤ 3 / 8 := by linarith [sq_nonneg (r - 4)]
  have hnorm : ‖q.1‖ < 3 := lt_of_sq_lt_sq (by have := euc4_norm_sq q.1; linarith) (by norm_num)
  have hp12 : (q.1 1) ^ 2 + (q.1 2) ^ 2 ≤ 1 / 4 := by
    linarith [sq_nonneg (witnessPhi1 q.1 - 4), sq_nonneg ((q.2 : ℝ) - 1 / 2)]
  have hp0_gt : 1 < q.1 0 := gt_of_sq_gt_sq (by linarith : (1 : ℝ) ^ 2 < (q.1 0) ^ 2) hp0 (by norm_num)
  exact ⟨hp0_gt, hnorm, hphi_lo, by linarith, by linarith⟩

lemma disjoint_witnessD1Cl_witnessN2Cl : Disjoint witnessD1Cl witnessN2Cl :=
  disjoint_left.mpr fun _ h1 h2 => by linarith [(witnessN2Cl_bounds h2).2.2.1, show witnessPhi1 _ ≤ 1 from h1]

def witnessPhiVec (p : Euclidean4) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 - 4), 4 * p 3]

lemma continuous_witnessPhiVec : Continuous witnessPhiVec := by
  unfold witnessPhiVec
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  have c : ∀ i : Fin 4, Continuous fun p : Euclidean4 => p i := fun i => (EuclideanSpace.proj i).continuous
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).sub continuous_const
  · exact continuous_const.mul (c 3)

lemma witnessPhiVec_norm_sq (p : Euclidean4) : ‖witnessPhiVec p‖ ^ 2 = witnessPhi1 p := by
  rw [disk2_norm_sq]; simp [witnessPhiVec, witnessPhi1]; ring

def witnessE0 : Disk 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

lemma witnessE0_norm : ‖witnessE0‖ = 1 := by
  have h : ‖witnessE0‖ ^ 2 = 1 := by rw [disk2_norm_sq]; simp [witnessE0]
  nlinarith [norm_nonneg witnessE0]

def witnessBlend (p : Euclidean4) : ℝ := max 0 (min 1 (‖p‖ - 3))
lemma continuous_witnessBlend : Continuous witnessBlend :=
  continuous_const.max (continuous_const.min (continuous_norm.sub continuous_const))

def witnessRawVec (p : Euclidean4) : Disk 2 :=
  (1 - witnessBlend p) • (‖witnessPhiVec p‖⁻¹ • witnessPhiVec p) + witnessBlend p • witnessE0

lemma witnessRawVec_eq_e0_of_four_le {p : Euclidean4} (hp : 4 ≤ ‖p‖) :
    witnessRawVec p = witnessE0 := by
  have hb : witnessBlend p = 1 := by
    unfold witnessBlend; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  simp [witnessRawVec, hb]

lemma witnessRawVec_ne_zero {p : Euclidean4} (hphi : 1 ≤ witnessPhi1 p) :
    witnessRawVec p ≠ 0 := by
  have hpn_pos : 0 < ‖witnessPhiVec p‖ := by
    have hsq := witnessPhiVec_norm_sq p; have hnn := norm_nonneg (witnessPhiVec p); nlinarith
  by_cases hle3 : ‖p‖ ≤ 3
  · have hb : witnessBlend p = 0 := by
      unfold witnessBlend; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [witnessRawVec, hb, sub_zero, one_smul, zero_smul, add_zero]
    intro h0
    have hn : ‖‖witnessPhiVec p‖⁻¹ • witnessPhiVec p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpn_pos, inv_mul_cancel₀ (ne_of_gt hpn_pos)]
    rw [h0, norm_zero] at hn; norm_num at hn
  · by_cases hge4 : 4 ≤ ‖p‖
    · rw [witnessRawVec_eq_e0_of_four_le hge4]
      intro h0; have := witnessE0_norm; rw [h0, norm_zero] at this; norm_num at this
    · push Not at hle3 hge4
      have hb_eq : witnessBlend p = ‖p‖ - 3 := by
        unfold witnessBlend; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hb_pos : 0 < witnessBlend p := by linarith
      have h1b_pos : 0 < 1 - witnessBlend p := by linarith
      intro h0
      have hc1 : witnessRawVec p 1 = 0 := by rw [h0]; rfl
      have hc0 : witnessRawVec p 0 = 0 := by rw [h0]; rfl
      have hpv0 : witnessPhiVec p 0 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 - 4 := by simp [witnessPhiVec]
      have hpv1 : witnessPhiVec p 1 = 4 * p 3 := by simp [witnessPhiVec]
      have he00 : witnessE0 0 = 1 := by simp [witnessE0]
      have he01 : witnessE0 1 = 0 := by simp [witnessE0]
      simp only [witnessRawVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hpv0, hpv1, he00, he01, mul_zero, add_zero, mul_one] at hc1 hc0
      have hp3 : p 3 = 0 := by
        have hmul : (1 - witnessBlend p) * (‖witnessPhiVec p‖⁻¹ * 4) ≠ 0 := by positivity
        exact (mul_eq_zero.mp (by linarith : (1 - witnessBlend p) * (‖witnessPhiVec p‖⁻¹ * 4) * p 3 = 0)).resolve_left hmul
      have hsq := euc4_norm_sq p
      have hnorm9 : (9 : ℝ) < ‖p‖ ^ 2 := by nlinarith
      have hrad : 5 < (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 - 4 := by rw [hp3] at hsq; linarith
      have hpos : 0 < (1 - witnessBlend p) * (‖witnessPhiVec p‖⁻¹ *
          ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 - 4)) + witnessBlend p := by positivity
      linarith

lemma continuousOn_witnessRawVec : ContinuousOn witnessRawVec {p | 1 ≤ witnessPhi1 p} := by
  unfold witnessRawVec
  have h1 : ContinuousOn (fun p => ‖witnessPhiVec p‖⁻¹) {p | 1 ≤ witnessPhi1 p} :=
    continuous_witnessPhiVec.norm.continuousOn.inv₀ fun p hp h0 => by
      have hsq := witnessPhiVec_norm_sq p; rw [h0] at hsq; norm_num at hsq; linarith [show (1 : ℝ) ≤ witnessPhi1 p from hp]
  exact ((continuous_const.sub continuous_witnessBlend).continuousOn.smul
    (h1.smul continuous_witnessPhiVec.continuousOn)).add
    (continuous_witnessBlend.continuousOn.smul continuousOn_const)

def witnessRetVec (p : Euclidean4) : Disk 2 := ‖witnessRawVec p‖⁻¹ • witnessRawVec p

lemma witnessRetVec_norm {p : Euclidean4} (hphi : 1 ≤ witnessPhi1 p) : ‖witnessRetVec p‖ = 1 := by
  have hpos : 0 < ‖witnessRawVec p‖ := norm_pos_iff.mpr (witnessRawVec_ne_zero hphi)
  rw [witnessRetVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]

lemma witnessRetVec_eq_e0_of_four_le {p : Euclidean4} (hp : 4 ≤ ‖p‖) :
    witnessRetVec p = witnessE0 := by
  rw [witnessRetVec, witnessRawVec_eq_e0_of_four_le hp, witnessE0_norm, inv_one, one_smul]

lemma continuousOn_witnessRetVec : ContinuousOn witnessRetVec {p | 1 ≤ witnessPhi1 p} :=
  (continuousOn_witnessRawVec.norm.inv₀ fun _ hp =>
    norm_ne_zero_iff.mpr (witnessRawVec_ne_zero hp)).smul continuousOn_witnessRawVec

def meridian4 (s : sphere (0 : Disk 2) 1) : Euclidean4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![Real.sqrt (4 + 2 * s.val 0), 0, 0, (1 / 2 : ℝ) * s.val 1]

lemma continuous_meridian4 : Continuous meridian4 := by
  unfold meridian4
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)

lemma meridian4_props (s : sphere (0 : Disk 2) 1) :
    0 < meridian4 s 0 ∧ ‖meridian4 s‖ < 3 ∧ witnessPhi1 (meridian4 s) = 4 ∧
    witnessRetVec (meridian4 s) = s.val := by
  have hs_norm : ‖s.val‖ = 1 := by simp
  have hs_sq : (s.val 0) ^ 2 + (s.val 1) ^ 2 = 1 := by
    have := disk2_norm_sq s.val; rw [hs_norm] at this; linarith
  have hs0_ab := abs_le_of_sq_le_sq (by linarith [sq_nonneg (s.val 1)] : (s.val 0) ^ 2 ≤ 1 ^ 2) (by norm_num)
  have h4pos : 0 < 4 + 2 * s.val 0 := by linarith
  have hsqrt_sq : (Real.sqrt (4 + 2 * s.val 0)) ^ 2 = 4 + 2 * s.val 0 := Real.sq_sqrt (le_of_lt h4pos)
  have hm0 : meridian4 s 0 = Real.sqrt (4 + 2 * s.val 0) := by simp [meridian4]
  have hm1 : meridian4 s 1 = 0 := by simp [meridian4]
  have hm2 : meridian4 s 2 = 0 := by simp [meridian4]
  have hm3 : meridian4 s 3 = (1 / 2 : ℝ) * s.val 1 := by simp [meridian4]
  have hm0_pos : 0 < meridian4 s 0 := by rw [hm0]; exact Real.sqrt_pos.mpr h4pos
  have hnorm_lt : ‖meridian4 s‖ < 3 := lt_of_sq_lt_sq (by
    have hsq := euc4_norm_sq (meridian4 s); rw [hm0, hm1, hm2, hm3, hsqrt_sq] at hsq
    have hs1_le : (s.val 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (s.val 0)]
    linarith) (by norm_num)
  have hphi : witnessPhi1 (meridian4 s) = 4 := by
    unfold witnessPhi1; rw [hm0, hm1, hm2, hm3, hsqrt_sq]
    have hcalc : (4 + 2 * s.val 0 + 0 ^ 2 + 0 ^ 2 - 4) ^ 2 + 16 * ((1 / 2 : ℝ) * s.val 1) ^ 2 =
        4 * ((s.val 0) ^ 2 + (s.val 1) ^ 2) := by ring
    rw [hcalc, hs_sq]; norm_num
  have hphiVec : witnessPhiVec (meridian4 s) = (2 : ℝ) • s.val := by
    ext i; fin_cases i
    · simp [witnessPhiVec, hm0, hm1, hm2, hsqrt_sq]
    · simp [witnessPhiVec, hm3]; ring
  have hphiVec_norm : ‖witnessPhiVec (meridian4 s)‖ = 2 := by
    rw [hphiVec, norm_smul, Real.norm_of_nonneg (by norm_num), hs_norm, mul_one]
  have hb : witnessBlend (meridian4 s) = 0 := by
    unfold witnessBlend; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hraw : witnessRawVec (meridian4 s) = s.val := by
    unfold witnessRawVec
    rw [hb, sub_zero, one_smul, zero_smul, add_zero, hphiVec_norm, hphiVec, smul_smul]
    norm_num
  exact ⟨hm0_pos, hnorm_lt, hphi, by rw [witnessRetVec, hraw, hs_norm, inv_one, one_smul]⟩

end Poincare4D.H1.Handle.I4C
