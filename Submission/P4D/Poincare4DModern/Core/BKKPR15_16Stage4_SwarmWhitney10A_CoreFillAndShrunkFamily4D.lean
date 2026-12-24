import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_02_SmoothCollarAndCorner4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_03C_PushoutTubesAndTwistedModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Direct Fast-Path (`SwarmWhitney10A`): Custom-Bounded `Close2CollarCornerFamily`, Pre-Clifford `G'–G'` Core Filling Discs, & Normal-Bundle Collar Homotopy Upgrade

First module of the direct `04G + 06C + 07 + 08 + 09B → P1AWhitneyCompletionHyp_v4_canon`
fast-path assembly (`SwarmWhitney10_*`):
1. **Section 1**: Builds `Close2CollarCornerFamily A` directly from `SwarmW04GWholeFamily A` (`04G`)
   with independent per-index upper bounds `ε_max k > 0` on corner scale `ε_c k` and `r_max k > 0`
   on collar thickness `r_e k`, together with the collar-nesting lemma
   `swarmW10_exists_thickening_subset_bigCollarHalf` (`Metric.thickening r_sub parabLensBdry4D ⊆
   close2CollarEmbed r_big '' boostAnnulusBox`) which eliminates circularity between `O_ext`,
   filling discs, corner-chart shrinking, and outer-collar clearance.
2. **Section 2**: Unconditionally builds pre-Clifford `G'–G'` core filling discs `D_core` in
   `M \ O_big` (using `A.GG_ne_balanced`, `A.GG_self_balanced`, `04G`, and `fam_big.excision`),
   proves their local finiteness (so `Z_core := ⋃ D_core` is CLOSED and avoids `O_big`), and
   extracts positive compactness diameter margins `δ_diam > 0` for `HasControlDiameter r η_fill`.
3. **Section 3**: Proves simultaneous two-sphere constant-pushoff transverse stability with
   arbitrary proximity `δ_pt` (covering `i ≠ j`, `i = j` with `v₁ ≠ v₂`, and `i = j` self) and the
   radial annulus-paste normal-bundle collar homotopy upgrading `D_core` into exact `η_fill`-controlled
   `whitneySegLoop` filling discs `D_push` for punctured parallel pushoffs of `A.G`, avoiding
   `O_big ∪ ⋃ m, (CC.chart m).chart.imgBall`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open scoped Manifold ContDiff BigOperators Topology RealInnerProductSpace

/-! ## Section 1: Collar Nesting & Custom-Bounded `Close2CollarCornerFamily` from `04G` -/

section CustomBoundedClose2Family

private lemma swarmW10_close2RadU_surj_annulus {w : Euc 2} (hlo : 1 / 8 < ‖w‖) (hhi : ‖w‖ < 10) :
    ∃ u : Euc 2, 1 / 2 < ‖u‖ ∧ ‖u‖ < 1 ∧ close2RadU u = w := by
  have hw_pos : 0 < ‖w‖ := by linarith
  let g : ℝ → ℝ := fun t => t * close2RadUFactor (t ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.mul (contDiff_close2RadUFactor.continuous.comp (continuous_pow 2))
  have hg_half : g (1 / 2) = 1 / 8 := by
    dsimp only [g]
    rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hg_one : g 1 = 10 := by
    dsimp only [g]
    have hsq : close2RadUB ≤ (1 : ℝ) ^ 2 := by
      have := close2RadU_ab_bounds.2.2.1; nlinarith
    rw [close2RadUFactor_eq_ten hsq]; norm_num
  have hmem : ‖w‖ ∈ Set.Icc (g (1 / 2)) (g 1) := by rw [hg_half, hg_one]; exact ⟨hlo.le, hhi.le⟩
  obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont.continuousOn hmem
  have ht_pos : 0 < t := by linarith [ht_Icc.1]
  have ht_gt : 1 / 2 < t := lt_of_le_of_ne ht_Icc.1 fun h => by rw [← h, hg_half] at hgt; linarith
  have ht_lt : t < 1 := lt_of_le_of_ne ht_Icc.2 fun h => by rw [h, hg_one] at hgt; linarith
  let u : Euc 2 := (t / ‖w‖) • w
  have hu_norm : ‖u‖ = t := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
  refine ⟨u, by rwa [hu_norm], by rwa [hu_norm], ?_⟩
  unfold close2RadU
  rw [hu_norm]
  dsimp only [u]
  rw [smul_smul]
  have hcoef : close2RadUFactor (t ^ 2) * (t / ‖w‖) = 1 := by
    have h1 : close2RadUFactor (t ^ 2) * t = ‖w‖ := by rw [mul_comm]; exact hgt
    rw [← mul_div_assoc, h1, div_self hw_pos.ne']
  rw [hcoef, one_smul]

private lemma swarmW10_close2G0_range_on_lens {w₀ : ℝ} (hw₀ : |w₀| ≤ Real.sqrt (1 / 2)) :
    -1 / 2 ≤ close2G0 w₀ ∧ close2G0 w₀ ≤ 1 / 2 := by
  have hsq : w₀ ^ 2 ≤ 1 / 2 := by
    have h1 : |w₀| ^ 2 ≤ Real.sqrt (1 / 2) ^ 2 := by
      nlinarith [abs_nonneg w₀, Real.sqrt_nonneg (1 / 2 : ℝ)]
    rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    exact h1
  have hst_ge : 1 / 2 ≤ Real.smoothTransition (1 - w₀ ^ 2) := by
    have hmono := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 1 - w₀ ^ 2 by linarith)
    rw [smoothTransition_half] at hmono
    exact hmono
  have hst_le : Real.smoothTransition (1 - w₀ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  unfold close2G0
  exact ⟨by linarith, by linarith⟩

/-- Every point of `parabLensBdry4D` lies in the image of the open interior of `boostAnnulusBox`
under `close2CollarEmbed r_e`. -/
lemma swarmW10_parabLensBdry4D_subset_openCollarBox {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    parabLensBdry4D ⊆ close2CollarEmbed r_e ''
      {x : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod x).2‖ < 1} := by
  intro z hz
  obtain ⟨hz0, hz3, hz1_abs, hpar⟩ := hz
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let w₀ : ℝ := z 1 / Real.sqrt 2
  have hw₀_sq : 2 * w₀ ^ 2 = z 1 ^ 2 := by
    dsimp only [w₀]; rw [div_pow, h2sq]; field_simp
  have hz1_sq : z 1 ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
  have hw₀_abs : |w₀| ≤ Real.sqrt (1 / 2) := by
    have hsq : |w₀| ^ 2 ≤ Real.sqrt (1 / 2) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    nlinarith [abs_nonneg w₀, Real.sqrt_nonneg (1 / 2 : ℝ)]
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hphi : close2Phi1 (close2Alpha r_e) w₀ = z 1 := by
    rw [close2Phi1_eq_linear (by linarith)]
    dsimp only [w₀]; exact mul_div_cancel₀ _ h2pos.ne'
  let w₁ : ℝ := if z 2 = z 1 ^ 2 - 1 then -1 / 2 else close2G0 w₀
  let w : Euc 2 := WithLp.toLp 2 ![w₀, w₁]
  have hw_lo : 1 / 8 < ‖w‖ := by
    have hsq : ‖w‖ ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w, Real.norm_eq_abs, sq_abs]
    have hgt : (1 / 8 : ℝ) ^ 2 < w₀ ^ 2 + w₁ ^ 2 := by
      dsimp only [w₁]
      split_ifs with hF
      · nlinarith [sq_nonneg w₀]
      · by_cases hsm : w₀ ^ 2 ≤ 1 / 64
        · have hG0 : 3 / 10 ≤ close2G0 w₀ := by
            unfold close2G0
            have hst := smoothTransition_ge_nine_tenths (by linarith : (4 / 5 : ℝ) ≤ 1 - w₀ ^ 2)
            linarith
          nlinarith [sq_nonneg w₀]
        · push Not at hsm; nlinarith [sq_nonneg (close2G0 w₀)]
    nlinarith [norm_nonneg w]
  have hw_hi : ‖w‖ < 10 := by
    have hsq : ‖w‖ ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w, Real.norm_eq_abs, sq_abs]
    have hw1_bd : w₁ ^ 2 ≤ 1 / 4 := by
      dsimp only [w₁]
      split_ifs
      · norm_num
      · obtain ⟨hlo, hhi⟩ := swarmW10_close2G0_range_on_lens hw₀_abs
        nlinarith
    have hlt : w₀ ^ 2 + w₁ ^ 2 < 10 ^ 2 := by linarith
    nlinarith [norm_nonneg w]
  obtain ⟨u, hu_lo, hu_hi, hu_eq⟩ := swarmW10_close2RadU_surj_annulus hw_lo hw_hi
  let x : Euc4 := euc2ProdToEuc4 (u, 0)
  refine ⟨x, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · exact hu_lo
    · exact hu_hi
    · simp
  · have hv0 : close2RadV close2EtaH 0 = 0 := by simp [close2RadV]
    have hfix : close2ToStraightW x = mkEuc4 0 (w 0) (w 1) 0 := by
      unfold close2ToStraightW
      rw [show euc4ToEuc2Prod x = (u, 0) from euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0), hv0, hu_eq]
      simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
        (by linarith [close2EtaH_le_const]) (y := mkEuc4 0 (w 0) (w 1) 0) rfl
    have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) = w := by
      rw [hfix]; ext i; fin_cases i <;> rfl
    have hpsi_pre : close2Psi2Pre (close2Alpha r_e) w = WithLp.toLp 2 ![z 1, z 2] := by
      ext i; fin_cases i
      · change close2Phi1 (close2Alpha r_e) w₀ = z 1; exact hphi
      · dsimp only [w, w₁]
        split_ifs with hF
        · have h := (close2Psi2Pre_mem_sheetF_iff hα (WithLp.toLp 2 ![w₀, -1 / 2])).mpr rfl
          have h0 : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₀, -1 / 2]) 0 = z 1 := hphi
          change close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₀, -1 / 2]) 1 = z 2
          rw [h, h0, hF]
        · have hG : z 2 = 1 - z 1 ^ 2 := hpar.resolve_left hF
          have h := (close2Psi2Pre_mem_sheetG_iff hα (WithLp.toLp 2 ![w₀, close2G0 w₀])).mpr rfl
          have h0 : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₀, close2G0 w₀]) 0 = z 1 := hphi
          change close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₀, close2G0 w₀]) 1 = z 2
          rw [h, h0, hG]
    have hpsi : close2Psi2 r_e w = WithLp.toLp 2 ![z 1, z 2] := by
      unfold close2Psi2
      rw [hpsi_pre]
      set p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
      have hsq_eq : p 1 ^ 2 = (1 - p 0 ^ 2) ^ 2 := by
        change z 2 ^ 2 = (1 - z 1 ^ 2) ^ 2
        rcases hpar with h | h
        · rw [h]; ring
        · rw [h]
      rw [close2OuterCompress_eq_self_of_le (by linarith)]
      refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
      unfold close2TStar
      have hden_pos : 0 < 1 - 2 * close2Delta0 r_e := by linarith
      rw [le_div_iff₀ hden_pos, one_mul]
      have hsq_le : ((1 - 2 * close2Delta0 r_e) - (1 - close2Delta0 r_e) * p 0 ^ 2) ^ 2 ≤
          close2Delta0 r_e ^ 2 * p 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * p 1 ^ 2 := by
        have hdiff : (close2Delta0 r_e ^ 2 * p 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * p 1 ^ 2) -
            ((1 - 2 * close2Delta0 r_e) - (1 - close2Delta0 r_e) * p 0 ^ 2) ^ 2 =
            2 * close2Delta0 r_e * (1 - 2 * close2Delta0 r_e) * (1 - p 0 ^ 2) := by
          rw [hsq_eq]; ring
        have hnonneg : 0 ≤ 2 * close2Delta0 r_e * (1 - 2 * close2Delta0 r_e) * (1 - p 0 ^ 2) :=
          mul_nonneg (mul_nonneg (by linarith) hden_pos.le) (by change 0 ≤ 1 - z 1 ^ 2; linarith [hz1_sq])
        linarith
      linarith [Real.le_sqrt_of_sq_le hsq_le]
    unfold close2CollarEmbed
    dsimp only
    rw [hw2_eq, hpsi, hfix]
    apply euc4_ext
    · simp [mkEuc4, hz0]
    · rfl
    · rfl
    · simp [mkEuc4, hz3]

/-- **Collar-Nesting Lemma**: for ANY `0 < r_big ≤ 1/4`, there exists `0 < r_sub` such that
`Metric.thickening r_sub parabLensBdry4D ⊆ close2CollarEmbed r_big '' boostAnnulusBox`.
Consequently, ANY smaller outer collar with `r_e ≤ r_sub` has its entire range inside the big
outer collar's closed half! -/
theorem swarmW10_exists_thickening_subset_bigCollarHalf {r_big : ℝ} (hr : 0 < r_big) (hr4 : r_big ≤ 1 / 4) :
    ∃ r_sub : ℝ, 0 < r_sub ∧
      Metric.thickening r_sub parabLensBdry4D ⊆ close2CollarEmbed r_big '' boostAnnulusBox := by
  let U : Set Euc4 :=
    {x : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod x).2‖ < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have hU_sub : U ⊆ boostAnnulusBox := fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨e, _, _, he_tgt, he_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ
      (contDiff_close2CollarEmbed hr hr4).contMDiff.contMDiffOn
      (injective_close2CollarEmbed hr hr4).injOn
      (fun z _ => by
        have h : chartAt Euc4 (close2CollarEmbed r_big z) = OpenPartialHomeomorph.refl Euc4 := rfl
        simpa [h] using bijective_fderiv_close2CollarEmbed hr hr4 z)
  have hImg_eq : close2CollarEmbed r_big '' U = e.symm '' U := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, he_symm x trivial⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (he_symm x trivial).symm⟩
  have hImg_open : IsOpen (close2CollarEmbed r_big '' U) := by
    rw [hImg_eq]
    exact (e.symm.isOpen_image_iff_of_subset_source (by simp [he_tgt])).mpr hU_open
  obtain ⟨r_sub, hr_sub_pos, hsub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hImg_open
      (swarmW10_parabLensBdry4D_subset_openCollarBox hr hr4)
  exact ⟨r_sub, hr_sub_pos, hsub.trans (Set.image_mono hU_sub)⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

omit [SecondCountableTopology M] in
private lemma swarmW10_bij_comp_euc4
    {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ (Φ ∘ g)) z) :=
  swarmW04D_bij_comp (hΦ.contMDiffAt (hV.mem_nhds (hmap hz))) (hΦ_bij _ (hmap hz))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hg_bij z hz)

set_option maxHeartbeats 1200000 in
/-- **Independent Shrink of a `Close2CollarCornerItem`**:
Given ANY `item : Close2CollarCornerItem D k N_k ρ_c Φ_col W` on a whole-interior generic family `F`
and ANY positive upper bounds `ε_max > 0`, `r_max > 0`, constructs a new `Close2CollarCornerItem`
on the exact same `(D, k, N_k, ρ_c, Φ_col, W)` with **`item'.ε_c ≤ min item.ε_c ε_max`** AND
**`item'.r_e ≤ min item.r_e r_max`**! -/
theorem swarmW10_shrink_close2CollarCornerItem
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ)
    (item : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k))
    {ε_max r_max : ℝ} (hε_max : 0 < ε_max) (hr_max : 0 < r_max) :
    ∃ item' : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      item'.ε_c ≤ min item.ε_c ε_max ∧ item'.r_e ≤ min item.r_e r_max := by
  classical
  let c : ℝ := min 1 (ε_max / item.ε_c)
  have hc0 : 0 < c := lt_min zero_lt_one (div_pos hε_max item.hε_c_pos)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcε_le_max : c * item.ε_c ≤ ε_max := by
    have h1 : c ≤ ε_max / item.ε_c := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right h1 item.hε_c_pos.le).trans
      (by rw [div_mul_cancel₀ _ item.hε_c_pos.ne'])
  let ε_c' : ℝ := c * item.ε_c
  have hε'_pos : 0 < ε_c' := mul_pos hc0 item.hε_c_pos
  have hε'_le_old : ε_c' ≤ item.ε_c := mul_le_of_le_one_left item.hε_c_pos.le hc1
  let cc' : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (F.D.pair k).firstDisc).core)
      (Set.range (A.F (F.D.pair k).secondDisc).core)
      ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)) :=
    item.cornerChart.swarmW08Shrink hc0 hc1
  have hcc'_scaled : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      cc'.chart.scaledEmbed z = F.Φ_col k (close2CornerEmbedUnit true (ε_c' • z)) := fun z hz => by
    have hcz : c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
      have hz' := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    change (item.cornerChart.chart.swarmW08Shrink hc0 hc1).scaledEmbed z = _
    rw [SmoothChart4D.swarmW08Shrink_scaledEmbed, item.corner_scaledEmbed_eq (c • z) hcz, smul_smul, mul_comm item.ε_c c]
  have hcc'_img : cc'.chart.imgBall ⊆ interior (F.N k) :=
    (SmoothChart4D.swarmW08Shrink_imgBall_subset item.cornerChart.chart hc0 hc1).trans item.corner_imgBall_sub_N
  have hcc'_obs : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      cc'.chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔
        z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := fun z hz => by
    have hcz : c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
    change (item.cornerChart.chart.swarmW08Shrink hc0 hc1).scaledEmbed z ∈ _ ↔ _
    rw [SmoothChart4D.swarmW08Shrink_scaledEmbed, item.corner_obstacle_iff (c • z) hcz]
    constructor <;> rintro (hA | hB)
    · left; exact ⟨(mul_eq_zero.mp hA.1).resolve_left hc0.ne', (mul_eq_zero.mp hA.2).resolve_left hc0.ne'⟩
    · right; exact ⟨(mul_eq_zero.mp hB.1).resolve_left hc0.ne', (mul_eq_zero.mp hB.2).resolve_left hc0.ne'⟩
    · left; exact ⟨by change c * z 2 = 0; rw [hA.1, mul_zero], by change c * z 3 = 0; rw [hA.2, mul_zero]⟩
    · right; exact ⟨by change c * z 0 = 0; rw [hB.1, mul_zero], by change c * z 1 = 0; rw [hB.2, mul_zero]⟩
  have hcc'_qtr : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ DiffTop.ModelWhitneyQuarter →
      cc'.chart.scaledEmbed z = (F.W k).Ψ_W (close2CornerEmbedUnit true (ε_c' • z)) := fun z hz hQ => by
    have hcz : c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
    have hczQ : c • z ∈ DiffTop.ModelWhitneyQuarter :=
      ⟨mul_nonneg hc0.le hQ.1, by change c * z 1 = 0; rw [hQ.2.1, mul_zero],
       mul_nonneg hc0.le hQ.2.2.1, by change c * z 3 = 0; rw [hQ.2.2.2, mul_zero]⟩
    change (item.cornerChart.chart.swarmW08Shrink hc0 hc1).scaledEmbed z = _
    rw [SmoothChart4D.swarmW08Shrink_scaledEmbed, item.corner_whitneyQuarter_eq (c • z) hcz hczQ, smul_smul, mul_comm item.ε_c c]
  have hObsTub : Disjoint (cc'.chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
      (stage3WhitneyObstacle P A.F) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hz
    exact Set.disjoint_left.mp (DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one) hz
      ((hcc'_obs z hz4).mp hmem)
  let lifted' := a4LiftCliffordModel cc'.chart cc'.scale_four
    (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P A.F)
    (hObsTub.mono_left (Set.image_mono a4ModelStage_thickening_subset_tubNhd))
    (hObsTub.mono_left (Set.image_mono a4ModelPuncture_framing_subset_tubNhd))
  -- Shrink `r_e'` below `min item.r_e (min r_max (min (ε_c' / 16) (ρ'_top / 2)))`:
  have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
  have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening (F.W k).m hρlim0 hρlim_lt
  let r_e' : ℝ := min item.r_e (min r_max (min (ε_c' / 16) (ρ'_top / 2)))
  have hr'_pos : 0 < r_e' :=
    lt_min item.hr_e_pos (lt_min hr_max (lt_min (by positivity) (by positivity)))
  have hr'_le_old : r_e' ≤ item.r_e := min_le_left _ _
  have hr'_le_max : r_e' ≤ r_max := (min_le_right _ _).trans (min_le_left _ _)
  have hr'_le4 : r_e' ≤ 1 / 4 := hr'_le_old.trans item.hr_e_le
  have hr'_lt_cor : r_e' < ε_c' / 8 :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith only [hε'_pos])
  have hr'_top : r_e' ≤ (F.W k).r_top := hr'_le_old.trans item.hr_e_top
  have hr'_ρ' : r_e' ≤ ρ'_top :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by linarith)
  have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
  let collarExt' : Euc4 → M := fun z => F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e' z))
  have hce_th : Set.MapsTo (close2CollarEmbed r_e') close2CollarDomain
      (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
    Metric.thickening_mono hr'_ρ' _ (close2CollarEmbed_mem_thickening hr'_pos hr'_le4 hz)
  have htw_sub_cl : Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_cl k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨y, hy, rfl⟩)
  have htw_sub_ρc : Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_c k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (F.ρ_cl_le k) _ (htw_sub_cl hy)
  have hΦtw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.Φ_col k ∘ topTwistDiffeo (F.W k).m)
      (Metric.thickening ρ'_top parabLensBdry4D) :=
    (F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn (F.W k).m hρ'_lt4).contMDiffOn htw_sub_ρc
  have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt' close2CollarDomain :=
    hΦtw_sm.comp (contDiff_close2CollarEmbed hr'_pos hr'_le4).contMDiff.contMDiffOn hce_th
  have hΦtw_bij : ∀ y ∈ Metric.thickening ρ'_top parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((F.Φ_col k ∘ topTwistDiffeo (F.W k).m) y) ∘
        (F.Φ_col k ∘ topTwistDiffeo (F.W k).m)) y) := fun y hy =>
    swarmW10_bij_comp_euc4 Metric.isOpen_thickening Metric.isOpen_thickening
      (F.Φ_smooth k) (topTwistDiffeo_contDiffOn (F.W k).m hρ'_lt4) htw_sub_ρc (F.Φ_bij k)
      (fun w hw => topTwistDiffeo_bijective_fderiv (F.W k).m hρ'_lt4 hw) hy
  have hce_bij : ∀ z ∈ close2CollarDomain,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt' z) ∘ collarExt') z) := fun z hz =>
    swarmW10_bij_comp_euc4 isOpen_close2CollarDomain Metric.isOpen_thickening
      hΦtw_sm (contDiff_close2CollarEmbed hr'_pos hr'_le4).contDiffOn hce_th hΦtw_bij
      (fun w _ => bijective_fderiv_close2CollarEmbed hr'_pos hr'_le4 w) hz
  have hce_inj : Set.InjOn collarExt' close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
    injective_close2CollarEmbed hr'_pos hr'_le4
      (htw_inj (hce_th hz₁) (hce_th hz₂)
        (F.Φ_inj k (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
  have hce_sub_N : collarExt' '' close2CollarDomain ⊆ interior (F.N k) := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.Φ_sub k ⟨topTwistDiffeo (F.W k).m (close2CollarEmbed r_e' z), htw_sub_ρc (hce_th hz), rfl⟩
  have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt' z = (F.W k).Ψ_W (close2CollarEmbed r_e' z) :=
    fun z hz =>
      ((F.W k).eq_topTwist_near_bdry (close2CollarEmbed r_e' z)
        (Metric.thickening_mono hr'_top _ (close2CollarEmbed_mem_thickening hr'_pos hr'_le4 hz))).symm
  have hce_obs_iff : ∀ z ∈ close2CollarDomain,
      collarExt' z ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed r_e' z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
    change F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e' z)) ∈ _ ↔ _
    rw [F.clean_sheets k _ (htw_sub_cl (hce_th hz)),
      swarmW04G_topTwistDiffeo_mem_sheets_iff (F.W k).m (htw_inv _ (hce_th hz))]
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hAtt_sub_dom : ∀ p : attachingRegion,
      handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
    · change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · linarith [norm_le_one_of_closedD2 p.1.2]
  have hAtt_full_sub_dom : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ close2CollarDomain := fun p =>
    outerCollarAnnulus_mem_close2CollarDomain ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
  let b_W' : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) := {
    map := fun p => collarExt' (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion =>
          collarExt' (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
        refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
        have h1 : Continuous (fun p : attachingRegion => (1 / 2 : ℝ) • (p.1.1 : Euc 2)) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)
        have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact continuous_euc2ProdToEuc4.comp (h1.prodMk h2)
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have h2 := isEmbedding_handleToEuc4.injective (hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq)
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
          (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2)
      · exact (Prod.mk.inj h2).2
    disjoint_obstacle := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
      rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
      refine close2CollarEmbed_inner_disj_sheets hr'_pos hr'_le4 ?_ hmem
      rw [euc4ToEuc2Prod_handleToEuc4]
      change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
  }
  let b_W_K' : FramedDiskBoundary M K := {
    map := fun p => collarExt' (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion => collarExt' (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hAtt_full_sub_dom
      exact (hcont.isClosedEmbedding fun p₁ p₂ hEq =>
        Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (hAtt_full_sub_dom p₁) (hAtt_full_sub_dom p₂) hEq))).isEmbedding
    disjoint_obstacle :=
      ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_full_sub_dom p, rfl⟩))
  }
  obtain ⟨e_col, _, _, he_col_tgt, he_col_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain hce_sm hce_inj hce_bij
  let outerCollar' : OuterWhitneyCollar4D b_W' b_W_K' := {
    hK_sub := Set.subset_union_left.trans Set.subset_union_left
    collarMap := fun p => collarExt' (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : outerCollarAnnulus => collarExt' (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
          outerCollarAnnulus_mem_close2CollarDomain
      exact (hcont.isClosedEmbedding fun p₁ p₂ hEq =>
        Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (outerCollarAnnulus_mem_close2CollarDomain p₁)
            (outerCollarAnnulus_mem_close2CollarDomain p₂) hEq))).isEmbedding
    isOpen_collarInt := by
      let U_int : Set Euc4 :=
        {x : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1}
      have hU_open : IsOpen U_int :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hU_sub : U_int ⊆ close2CollarDomain := fun x ⟨h1, h2, h3⟩ =>
        ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
      have hImg_eq : (fun p : outerCollarAnnulus => collarExt' (handleToEuc4 p.1)) ''
          {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
            ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} = e_col.symm '' U_int := by
        ext y; constructor
        · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
          have hp_mem : handleToEuc4 p.1 ∈ U_int := by
            change 1 / 4 < _ ∧ _ ∧ _; rw [euc4ToEuc2Prod_handleToEuc4]; exact ⟨h1, h2, h3⟩
          exact ⟨handleToEuc4 p.1, hp_mem, he_col_symm _ (hU_sub hp_mem)⟩
        · rintro ⟨x, hx, rfl⟩
          let p : outerCollarAnnulus :=
            ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx.2.1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx.2.2.le⟩), hx.1.le⟩
          refine ⟨p, ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
          dsimp only; rw [show handleToEuc4 p.1 = x from euc2ProdToEuc4_euc4ToEuc2Prod x, he_col_symm x (hU_sub hx)]
      rw [hImg_eq]
      exact (e_col.symm.isOpen_image_iff_of_subset_source (by simpa [he_col_tgt] using hU_sub)).mpr hU_open
    seam_eq := fun _ => rfl
    outer_eq := fun _ => rfl
    disjoint_K :=
      ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
  }
  -- `pair_in_collar` via `close2CollarEmbed_doublePoints` + `item.pair_in_collar` anchor
  have hPt_eq : ∀ s : Bool,
      F.Φ_col k (mkEuc4 0 (if s then 1 else -1) 0 0) =
        (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := fun s => by
    let sval : ℝ := if s then 1 else -1
    have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
      ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
    rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
      (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
    have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
        ((F.D.sideParam k true (endParam s) : ClosedD2) : Euc 2) := by
      change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
        (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
        F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam s))
      congr 1
      cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
        simp [sval, stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
    have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
      ext j; fin_cases j <;> rfl
    have hori : F.D.orientedFirstStripMap k (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0]) =
        (A.F (F.D.pair k).firstDisc).core (F.D.sideParam k true (endParam s)) := by
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [show euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k)
          (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam s), ⟨0, mem_closedBall_self zero_le_one⟩) by
        rw [hbase_eq]; rfl]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq _
    rw [hori, F.D.sideParam_end k true s]; rfl
  have hPair_col : ∀ s : Bool,
      (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
        outerCollar'.collarMap '' outerCollarClosedHalf := fun s => by
    let pt : Euc4 := if s then fingerPosPt else fingerNegPt
    have hpt_dom : pt ∈ twistedWhitneyCollarDomain := by
      cases s
      · exact twistedWhitneyModel_doublePoints.2
      · exact twistedWhitneyModel_doublePoints.1
    let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
    have h12 : (1 / 2 : ℝ) < ‖(h.1 : Euc 2)‖ := by
      have h1 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖ := hpt_dom.2
      change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖)⁻¹ •
        (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (by positivity)).2 (by linarith)
    let p : outerCollarAnnulus := ⟨h, by change (1 / 4 : ℝ) ≤ ‖(h.1 : Euc 2)‖; linarith only [h12]⟩
    refine ⟨p, h12.le, ?_⟩
    change F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e' (handleToEuc4 h))) = _
    have hdp : close2CollarEmbed r_e' (handleToEuc4 h) = mkEuc4 0 (if s then 1 else -1) 0 0 := by
      cases s
      · exact (close2CollarEmbed_doublePoints hr'_pos hr'_le4).2
      · exact (close2CollarEmbed_doublePoints hr'_pos hr'_le4).1
    rw [hdp, topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by cases s <;> norm_num)]
    exact hPt_eq s
  -- Disjointness of `lifted'` body & puncture from `outerCollar'` via `close2CornerEmbedUnit_tubNhd_disjoint_thickening`!
  have hTub_disj_col : Disjoint (cc'.chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
      (Set.range outerCollar'.collarMap) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hpEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hz
    rw [hcc'_scaled z hz4] at hpEq
    have hbd := close2CornerEmbedUnit_scaled_bounds true hε'_pos (hε'_le_old.trans item.hε_c_le)
      (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    have hcor_th : close2CornerEmbedUnit true (ε_c' • z) ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D :=
      Metric.thickening_mono (by linarith [hε'_le_old, item.hε_c_ρ, F.ρ_c_pos k]) _ hbd.2.1
    have hcol_th : close2CollarEmbed r_e' (handleToEuc4 p.1) ∈ Metric.thickening r_e' parabLensBdry4D :=
      close2CollarEmbed_mem_thickening hr'_pos hr'_le4 (outerCollarAnnulus_mem_close2CollarDomain p)
    have htw_eq : topTwistDiffeo (F.W k).m (close2CollarEmbed r_e' (handleToEuc4 p.1)) =
        close2CornerEmbedUnit true (ε_c' • z) :=
      F.Φ_inj k (htw_sub_ρc (Metric.thickening_mono hr'_ρ' _ hcol_th)) hcor_th hpEq
    have h1_fix : topTwistDiffeo (-(F.W k).m) (close2CornerEmbedUnit true (ε_c' • z)) =
        close2CornerEmbedUnit true (ε_c' • z) :=
      topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (by linarith only [hbd.2.2])
    have hEq_ce : close2CollarEmbed r_e' (handleToEuc4 p.1) = close2CornerEmbedUnit true (ε_c' • z) := by
      have := congrArg (topTwistDiffeo (-(F.W k).m)) htw_eq
      rw [htw_inv _ (Metric.thickening_mono hr'_ρ' _ hcol_th), h1_fix] at this
      exact this
    exact Set.disjoint_left.mp
      (close2CornerEmbedUnit_tubNhd_disjoint_thickening true hε'_pos
        (by linarith [hε'_le_old, item.hε_c_le]) hr'_lt_cor)
      ⟨ε_c' • z, ⟨z, hz, rfl⟩, rfl⟩ (hEq_ce ▸ hcol_th)
  exact ⟨{
    ε_c := ε_c'
    hε_c_pos := hε'_pos
    hε_c_le := hε'_le_old.trans item.hε_c_le
    hε_c_ρ := hε'_le_old.trans item.hε_c_ρ
    hε_c_strip := hε'_le_old.trans item.hε_c_strip
    cornerChart := cc'
    corner_scaledEmbed_eq := hcc'_scaled
    corner_imgBall_sub_N := hcc'_img
    corner_obstacle_iff := hcc'_obs
    corner_whitneyQuarter_eq := hcc'_qtr
    clifford := swarmW07CliffordData cc'.chart cc'.scale_four
    clifford_torus := rfl
    clifford_capA := rfl
    clifford_capB := rfl
    lifted := lifted'
    r_e := r_e'
    hr_e_pos := hr'_pos
    hr_e_le := hr'_le4
    hr_e_lt_corner := hr'_lt_cor
    hr_e_top := hr'_top
    collarExt := collarExt'
    collarExt_def := fun _ => rfl
    collarExt_smooth := hce_sm
    collarExt_regular := hce_bij
    collarExt_injOn := hce_inj
    collarExt_sub_N := hce_sub_N
    collarExt_eq_W := hce_eq_W
    collarExt_obstacle_iff := hce_obs_iff
    b_W := b_W'
    b_W_K := b_W_K'
    outerCollar := outerCollar'
    collarExt_eq := fun _ => rfl
    pair_in_collar := hPair_col
    body_disjoint_collar := hTub_disj_col.mono_left lifted'.body_in_tubNhd
    puncture_disjoint_collar := hTub_disj_col.mono_left lifted'.puncture_in_tubNhd
  }, le_min hε'_le_old hcε_le_max, le_min hr'_le_old hr'_le_max⟩

/-- **Global `Close2CollarCornerFamily` Constructor from `SwarmW04GWholeFamily`** with arbitrary
per-index upper bounds `ε_max k > 0` on `ε_c k` and `r_max k > 0` on `r_e k`! -/
theorem swarmW10_exists_close2Family_of_wholeFamily
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A)
    (ε_max r_max : F.D.κ → ℝ)
    (hε_max : ∀ k, 0 < ε_max k) (hr_max : ∀ k, 0 < r_max k) :
    ∃ fam : Close2CollarCornerFamily A,
      fam.D = F.D ∧
      ∃ e : fam.D.κ ≃ F.D.κ,
        (∀ k, fam.N k = F.N (e k)) ∧
        (∀ k, fam.b k = F.orient (e k)) ∧
        (∀ k, fam.ρ_c k = F.ρ_c (e k)) ∧
        (∀ k, fam.Φ_col k = F.Φ_col (e k)) ∧
        (∀ k, (fam.item k).ε_c ≤ ε_max (e k)) ∧
        (∀ k, (fam.item k).r_e ≤ r_max (e k)) := by
  -- Note: even cleaner without HEq — we just construct `fam` directly with `fam.D = F.D` definitionally!
  classical
  have hex : ∀ k : F.D.κ, ∃ item' : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      item'.ε_c ≤ ε_max k ∧ item'.r_e ≤ r_max k := fun k => by
    let r₀ : ℝ := min (F.ρ_cl k / 4) (1 / 4)
    have hr₀0 : 0 < r₀ := lt_min (by linarith [F.ρ_cl_pos k]) (by norm_num)
    have hr₀4 : r₀ ≤ 1 / 4 := min_le_right _ _
    have hOpen_cl : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      (boostParabOpen_subset_thickening hr₀0 hr₀4 (by norm_num) le_rfl).trans
        (Metric.thickening_mono (by have := min_le_left (F.ρ_cl k / 4) (1 / 4 : ℝ); linarith) _)
    obtain ⟨item0⟩ := exists_close2CollarCornerItem F.D k (F.orient k) (F.W k)
      (F.N_small k) (F.N_avoid k) (F.ρ_c_pos k) (F.ρ_c_lt k)
      (F.Φ_smooth k) (F.Φ_inj k) (F.Φ_bij k) (F.Φ_sub k) (F.Φ_F k) (F.Φ_G k)
      hr₀0 hr₀4 (hOpen_cl.trans (Metric.thickening_mono (F.ρ_cl_le k) _))
      (fun x hx => F.clean_sheets k x (hOpen_cl hx))
    obtain ⟨item', hε', hr'⟩ := swarmW10_shrink_close2CollarCornerItem F k item0 (hε_max k) (hr_max k)
    exact ⟨item', hε'.trans (min_le_right _ _), hr'.trans (min_le_right _ _)⟩
  choose item hitem_ε hitem_r using hex
  have hCol_sub_N (k : F.D.κ) : Set.range (item k).outerCollar.collarMap ⊆ F.N k := by
    rintro _ ⟨p, rfl⟩
    rw [← (item k).collarExt_eq p]
    exact interior_subset ((item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  have hbW_sub_col (k : F.D.κ) : Set.range (item k).b_W.map ⊆ Set.range (item k).outerCollar.collarMap := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, (item k).outerCollar.seam_eq p⟩
  have hBody_sub_N (k : F.D.κ) : (item k).lifted.model.toThickened.thickening ⊆ F.N k :=
    ((item k).lifted.body_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  have hPunc_sub_N (k : F.D.κ) : Set.range (item k).lifted.puncture.framing ⊆ F.N k :=
    ((item k).lifted.puncture_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  let U : F.D.κ → Set M := fun k => (item k).collarExt '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : F.D.κ,
      ∃ (hU : IsOpen (U k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U k),
        ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = (item k).collarExt x.1 := fun k => by
    have hsub_dom : boostAnnulusOpen (1 / 8) ⊆ close2CollarDomain :=
      boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
        (item k).collarExt_smooth (item k).collarExt_injOn (item k).collarExt_regular
    have hU_eq : U k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    have hU_sub_src : U k ⊆ ec.source := by rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := fun x => ⟨(item k).collarExt x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨ec y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩
        change (item k).collarExt (ec y.1) = y.1; rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((item k).collarExt_smooth.continuousOn.comp_continuous continuous_subtype_val
          fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  choose hU_open Φ_homeo hΦ_val using hOpen_homeo
  have hU_sub_N (k : F.D.κ) : U k ⊆ F.N k :=
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans
      ((item k).collarExt_sub_N.trans interior_subset)
  have hB_sub (k : F.D.κ) : (item k).outerCollar.collarMap '' outerCollarClosedHalf ⊆ U k := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (item k).collarExt_eq p]
    refine ⟨handleToEuc4 p.1, ?_, rfl⟩
    have hp_box : handleToEuc4 p.1 ∈ boostAnnulusBox :=
      ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2⟩
    exact ⟨by linarith only [hp_box.1], by linarith only [hp_box.2.1], by linarith only [hp_box.2.2]⟩
  have hB_iff (k : F.D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ (item k).outerCollar.collarMap '' outerCollarClosedHalf ↔
        x.1 ∈ boostAnnulusBox := by
    rw [hΦ_val k x]
    constructor
    · rintro ⟨p, hp, hEq⟩
      rw [← (item k).collarExt_eq p] at hEq
      have hx_eq := (item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p)
        (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
      rw [← hx_eq]
      exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2⟩
    · intro hbox
      let p : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
          ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
      refine ⟨p, hbox.1, ?_⟩
      rw [← (item k).collarExt_eq p, show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1]
  have hA_iff (k : F.D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed (item k).r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
    rw [hΦ_val k x]
    exact (item k).collarExt_obstacle_iff x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2)
  let exc : P1ARelativeCollarExcision
      (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    close2_relativeCollarExcision U hU_open (F.N_lf.subset hU_sub_N)
      (fun k l hkl => (F.N_pw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (F.N_small k)).mono (hU_sub_N k))
      (fun k => (item k).r_e) (fun k => (item k).hr_e_pos) (fun k => (item k).hr_e_le)
      Φ_homeo hB_iff hB_sub hA_iff
  let fam : Close2CollarCornerFamily A := {
    D := F.D
    N := F.N
    b := F.orient
    ρ_c := F.ρ_c
    Φ_col := F.Φ_col
    W := F.W
    item := item
    N_cpt := F.N_compact
    N_avoid := F.N_avoid
    N_pw := F.N_pw
    N_lf := F.N_lf
    N_small := F.N_small
    hρ := fun k => ⟨F.ρ_c_pos k, F.ρ_c_lt k⟩
    hΦ_F := F.Φ_F
    hΦ_G := F.Φ_G
    W_lf := F.W_lf
    b_W_pw := fun k l hkl => (F.N_pw hkl).mono ((hbW_sub_col k).trans (hCol_sub_N k))
      ((hbW_sub_col l).trans (hCol_sub_N l))
    outerCollar_small := fun k => (hasControlDiameter_mono_radius
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) (F.N_small k)).mono
      (hCol_sub_N k)
    outerCollar_lf := F.N_lf.subset hCol_sub_N
    outerCollar_pw := fun k l hkl => (F.N_pw hkl).mono (hCol_sub_N k) (hCol_sub_N l)
    outerCollar_avoid_bdy := fun k i => (F.N_avoid k).mono (hCol_sub_N k)
      ((Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i).trans
        (Set.subset_union_right.trans Set.subset_union_left))
    body_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).body_disjoint_collar
      · exact (F.N_pw hkl).mono (hBody_sub_N k) (hCol_sub_N l)
    puncture_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).puncture_disjoint_collar
      · exact (F.N_pw hkl).mono (hPunc_sub_N k) (hCol_sub_N l)
    body_pw := fun k l hkl => (F.N_pw hkl).mono (hBody_sub_N k) (hBody_sub_N l)
    corner_lf := F.N_lf.subset fun k => (item k).corner_imgBall_sub_N.trans interior_subset
    excision := exc
  }
  exact ⟨fam, rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, hitem_ε, hitem_r⟩

/-- Direct definitional-`D` wrapper returning a `Close2CollarCornerFamily A` whose `D, N, b, ρ_c, Φ_col, W`
are literally those of `F : SwarmW04GWholeFamily A`. -/
def swarmW10_build_close2Family_of_wholeFamily
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A)
    (ε_max r_max : F.D.κ → ℝ)
    (hε_max : ∀ k, 0 < ε_max k) (hr_max : ∀ k, 0 < r_max k) :
    {fam : Close2CollarCornerFamily A //
      ∃ (hD : fam.D = F.D),
        (∀ k, fam.N (hD.symm ▸ k) = F.N k) ∧
        (∀ k, fam.b (hD.symm ▸ k) = F.orient k) ∧
        (∀ k, fam.ρ_c (hD.symm ▸ k) = F.ρ_c k) ∧
        (∀ k, fam.Φ_col (hD.symm ▸ k) = F.Φ_col k) ∧
        (∀ k, HEq (fam.W (hD.symm ▸ k)) (F.W k)) ∧
        (∀ k, (fam.item (hD.symm ▸ k)).ε_c ≤ ε_max k) ∧
        (∀ k, (fam.item (hD.symm ▸ k)).r_e ≤ r_max k)} := by
  classical
  have hex : ∀ k : F.D.κ, ∃ item' : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      item'.ε_c ≤ ε_max k ∧ item'.r_e ≤ r_max k := fun k => by
    let r₀ : ℝ := min (F.ρ_cl k / 4) (1 / 4)
    have hr₀0 : 0 < r₀ := lt_min (by linarith [F.ρ_cl_pos k]) (by norm_num)
    have hr₀4 : r₀ ≤ 1 / 4 := min_le_right _ _
    have hOpen_cl : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      (boostParabOpen_subset_thickening hr₀0 hr₀4 (by norm_num) le_rfl).trans
        (Metric.thickening_mono (by have := min_le_left (F.ρ_cl k / 4) (1 / 4 : ℝ); linarith) _)
    obtain ⟨item0⟩ := exists_close2CollarCornerItem F.D k (F.orient k) (F.W k)
      (F.N_small k) (F.N_avoid k) (F.ρ_c_pos k) (F.ρ_c_lt k)
      (F.Φ_smooth k) (F.Φ_inj k) (F.Φ_bij k) (F.Φ_sub k) (F.Φ_F k) (F.Φ_G k)
      hr₀0 hr₀4 (hOpen_cl.trans (Metric.thickening_mono (F.ρ_cl_le k) _))
      (fun x hx => F.clean_sheets k x (hOpen_cl hx))
    obtain ⟨item', hε', hr'⟩ := swarmW10_shrink_close2CollarCornerItem F k item0 (hε_max k) (hr_max k)
    exact ⟨item', hε'.trans (min_le_right _ _), hr'.trans (min_le_right _ _)⟩
  let item : ∀ k : F.D.κ, Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k) :=
    fun k => (hex k).choose
  have hitem_ε : ∀ k, (item k).ε_c ≤ ε_max k := fun k => (hex k).choose_spec.1
  have hitem_r : ∀ k, (item k).r_e ≤ r_max k := fun k => (hex k).choose_spec.2
  have hCol_sub_N (k : F.D.κ) : Set.range (item k).outerCollar.collarMap ⊆ F.N k := by
    rintro _ ⟨p, rfl⟩
    rw [← (item k).collarExt_eq p]
    exact interior_subset ((item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  have hbW_sub_col (k : F.D.κ) : Set.range (item k).b_W.map ⊆ Set.range (item k).outerCollar.collarMap := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, (item k).outerCollar.seam_eq p⟩
  have hBody_sub_N (k : F.D.κ) : (item k).lifted.model.toThickened.thickening ⊆ F.N k :=
    ((item k).lifted.body_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  have hPunc_sub_N (k : F.D.κ) : Set.range (item k).lifted.puncture.framing ⊆ F.N k :=
    ((item k).lifted.puncture_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  let U : F.D.κ → Set M := fun k => (item k).collarExt '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : F.D.κ,
      ∃ (hU : IsOpen (U k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U k),
        ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = (item k).collarExt x.1 := fun k => by
    have hsub_dom : boostAnnulusOpen (1 / 8) ⊆ close2CollarDomain :=
      boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
        (item k).collarExt_smooth (item k).collarExt_injOn (item k).collarExt_regular
    have hU_eq : U k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    have hU_sub_src : U k ⊆ ec.source := by rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := fun x => ⟨(item k).collarExt x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨ec y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩
        change (item k).collarExt (ec y.1) = y.1; rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((item k).collarExt_smooth.continuousOn.comp_continuous continuous_subtype_val
          fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  let hU_open := fun k => (hOpen_homeo k).choose
  let Φ_homeo := fun k => (hOpen_homeo k).choose_spec.choose
  let hΦ_val := fun k => (hOpen_homeo k).choose_spec.choose_spec
  have hU_sub_N (k : F.D.κ) : U k ⊆ F.N k :=
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans
      ((item k).collarExt_sub_N.trans interior_subset)
  have hB_sub (k : F.D.κ) : (item k).outerCollar.collarMap '' outerCollarClosedHalf ⊆ U k := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (item k).collarExt_eq p]
    refine ⟨handleToEuc4 p.1, ?_, rfl⟩
    have hp_box : handleToEuc4 p.1 ∈ boostAnnulusBox :=
      ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2⟩
    exact ⟨by linarith only [hp_box.1], by linarith only [hp_box.2.1], by linarith only [hp_box.2.2]⟩
  have hB_iff (k : F.D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ (item k).outerCollar.collarMap '' outerCollarClosedHalf ↔
        x.1 ∈ boostAnnulusBox := by
    rw [hΦ_val k x]
    constructor
    · rintro ⟨p, hp, hEq⟩
      rw [← (item k).collarExt_eq p] at hEq
      have hx_eq := (item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p)
        (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
      rw [← hx_eq]
      exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2⟩
    · intro hbox
      let p : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
          ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
      refine ⟨p, hbox.1, ?_⟩
      rw [← (item k).collarExt_eq p, show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1]
  have hA_iff (k : F.D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed (item k).r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
    rw [hΦ_val k x]
    exact (item k).collarExt_obstacle_iff x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2)
  let exc : P1ARelativeCollarExcision
      (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    close2_relativeCollarExcision U hU_open (F.N_lf.subset hU_sub_N)
      (fun k l hkl => (F.N_pw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (F.N_small k)).mono (hU_sub_N k))
      (fun k => (item k).r_e) (fun k => (item k).hr_e_pos) (fun k => (item k).hr_e_le)
      Φ_homeo hB_iff hB_sub hA_iff
  exact ⟨{
    D := F.D
    N := F.N
    b := F.orient
    ρ_c := F.ρ_c
    Φ_col := F.Φ_col
    W := F.W
    item := item
    N_cpt := F.N_compact
    N_avoid := F.N_avoid
    N_pw := F.N_pw
    N_lf := F.N_lf
    N_small := F.N_small
    hρ := fun k => ⟨F.ρ_c_pos k, F.ρ_c_lt k⟩
    hΦ_F := F.Φ_F
    hΦ_G := F.Φ_G
    W_lf := F.W_lf
    b_W_pw := fun k l hkl => (F.N_pw hkl).mono ((hbW_sub_col k).trans (hCol_sub_N k))
      ((hbW_sub_col l).trans (hCol_sub_N l))
    outerCollar_small := fun k => (hasControlDiameter_mono_radius
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) (F.N_small k)).mono
      (hCol_sub_N k)
    outerCollar_lf := F.N_lf.subset hCol_sub_N
    outerCollar_pw := fun k l hkl => (F.N_pw hkl).mono (hCol_sub_N k) (hCol_sub_N l)
    outerCollar_avoid_bdy := fun k i => (F.N_avoid k).mono (hCol_sub_N k)
      ((Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i).trans
        (Set.subset_union_right.trans Set.subset_union_left))
    body_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).body_disjoint_collar
      · exact (F.N_pw hkl).mono (hBody_sub_N k) (hCol_sub_N l)
    puncture_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).puncture_disjoint_collar
      · exact (F.N_pw hkl).mono (hPunc_sub_N k) (hCol_sub_N l)
    body_pw := fun k l hkl => (F.N_pw hkl).mono (hBody_sub_N k) (hBody_sub_N l)
    corner_lf := F.N_lf.subset fun k => (item k).corner_imgBall_sub_N.trans interior_subset
    excision := exc
  }, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => HEq.rfl,
      fun k => by simpa using hitem_ε k, fun k => by simpa using hitem_r k⟩⟩

end CustomBoundedClose2Family

/-! ## Section 2: Pre-Clifford `G'–G'` Core Filling Discs in `M \ O_big` & Compactness Margins -/

section PreCliffordCoreG'Fillings

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Pre-Clifford `M \ O_big` One-Connectedness**:
From `A : Stage3CassonGeometricData` and `fam_big : Close2CollarCornerFamily A`, `M \ O_big` is
`(p1aRebasedOuterRadius η_fill, η_fill)`-one-connected, strictly before choosing corner scales or
building Whitney discs! -/
theorem swarmW10_one_connected_compl_O_big
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fam_big : Close2CollarCornerFamily A) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P A.F ∪
        ⋃ k : fam_big.D.κ, (fam_big.item k).outerCollar.collarMap '' outerCollarClosedHalf} => r x.1)
      (p1aRebasedOuterRadius η_fill) η_fill := by
  obtain ⟨S0, hF0, _⟩ := swarmW04G_exists_stage3CleanDualOutput η_fill P A
  have hObs_eq : stage3WhitneyObstacle P S0.F' = stage3WhitneyObstacle P A.F := by
    unfold stage3WhitneyObstacle
    congr 1; ext m; simp [hF0]
  have h1c_S0 := S0.one_connected_compl_cores_of_P
    (fun t => (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t))
    (fun t => (p1aPieceInputRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t))
    (fun _ => le_rfl)
  have h1c_A : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P A.F} => r x.1)
      (p1aRebasedOuterRadius η_fill) (chainControlRadius η_fill 3 (by omega)) := by
    rwa [hObs_eq] at h1c_S0
  exact fam_big.excision.one_connected h1c_A

/-- Fixed-point-free opposite-sign involution extracted directly from `IsAlgebraicallyBalanced`. -/
lemma swarmW10_involution_of_isAlgebraicallyBalanced {α : Type*} {S : Set α} {sgn : α → ℤ}
    (hB : IsAlgebraicallyBalanced S sgn) :
    ∃ inv : S → S, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      ∀ p : S, sgn (inv p).1 = -sgn p.1 := by
  classical
  obtain ⟨_, hpm, ⟨e⟩⟩ := hB
  let inv : S → S := fun p =>
    if h1 : sgn p.1 = 1 then
      let q := e ⟨p.1, p.2, h1⟩
      ⟨q.1, q.2.1⟩
    else
      let hneg : sgn p.1 = -1 := (hpm p.1 p.2).resolve_left h1
      let q := e.symm ⟨p.1, p.2, hneg⟩
      ⟨q.1, q.2.1⟩
  have hinv_sgn : ∀ p : S, sgn (inv p).1 = -sgn p.1 := fun p => by
    dsimp only [inv]
    split_ifs with h1
    · change sgn (e ⟨p.1, p.2, h1⟩).1 = -sgn p.1
      rw [(e ⟨p.1, p.2, h1⟩).2.2, h1]
    · have hneg : sgn p.1 = -1 := (hpm p.1 p.2).resolve_left h1
      change sgn (e.symm ⟨p.1, p.2, hneg⟩).1 = -sgn p.1
      rw [(e.symm ⟨p.1, p.2, hneg⟩).2.2, hneg]; norm_num
  have hinv_invol : Function.Involutive inv := fun p => by
    apply Subtype.ext
    by_cases h1 : sgn p.1 = 1
    · have hp : inv p = ⟨(e ⟨p.1, p.2, h1⟩).1, (e ⟨p.1, p.2, h1⟩).2.1⟩ := by
        dsimp only [inv]; rw [dite_eq_left h1]
      rw [hp]; dsimp only [inv]
      have hq_ne1 : ¬(sgn (e ⟨p.1, p.2, h1⟩).1 = 1) := by have := (e ⟨p.1, p.2, h1⟩).2.2; omega
      rw [dite_eq_right hq_ne1]
      exact congrArg (fun x : {y // y ∈ S ∧ sgn y = 1} => x.1) (e.symm_apply_apply ⟨p.1, p.2, h1⟩)
    · have hneg : sgn p.1 = -1 := (hpm p.1 p.2).resolve_left h1
      have hp : inv p = ⟨(e.symm ⟨p.1, p.2, hneg⟩).1, (e.symm ⟨p.1, p.2, hneg⟩).2.1⟩ := by
        dsimp only [inv]; rw [dite_eq_right h1]
      rw [hp]; dsimp only [inv]
      have hq_pos : sgn (e.symm ⟨p.1, p.2, hneg⟩).1 = 1 := (e.symm ⟨p.1, p.2, hneg⟩).2.2
      rw [dite_eq_left hq_pos]
      exact congrArg (fun x : {y // y ∈ S ∧ sgn y = -1} => x.1) (e.apply_symm_apply ⟨p.1, p.2, hneg⟩)
  have hinv_ne : ∀ p : S, inv p ≠ p := fun p hEq => by
    have hs := hinv_sgn p
    rw [hEq] at hs
    rcases hpm p.1 p.2 with h1 | h1 <;> omega
  exact ⟨inv, hinv_invol, hinv_ne, hinv_sgn⟩

/-- Stereographic inverse of `sphereS2HemisphereMinus` on `S² \ {northPoleS2}`. -/
def swarmW10StereoMinusInv (v : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]

/-- Stereographic chart `SphereS2 \ {u₀} → Euc 2` matching `sphereReflectTo u₀ ∘ sphereS2HemisphereMinus`. -/
def swarmW10StereoAt (u₀ : SphereS2) (y : SphereS2) : Euc 2 :=
  swarmW10StereoMinusInv (sphereReflectTo u₀ y.1)

/-- Inverse stereographic map `Euc 2 → SphereS2` centered at `u₀` (missing only `u₀`). -/
def swarmW10StereoAtInv (u₀ : SphereS2) (w : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus w),
    sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere w)⟩

lemma swarmW10_sphereReflectTo_invol (u₀ : SphereS2) (v : Euc 3) :
    sphereReflectTo u₀ (sphereReflectTo u₀ v) = v :=
  sphereReflectTo_involutive u₀ v

lemma swarmW10_sphereReflectTo_apply_eq_northPole_iff (u₀ y : SphereS2) :
    sphereReflectTo u₀ y.1 = northPoleS2.1 ↔ y = u₀ := by
  constructor
  · intro h
    apply Subtype.ext
    calc y.1 = sphereReflectTo u₀ (sphereReflectTo u₀ y.1) := (swarmW10_sphereReflectTo_invol u₀ y.1).symm
      _ = sphereReflectTo u₀ northPoleS2.1 := by rw [h]
      _ = u₀.1 := sphereReflectTo_northPole u₀
  · intro h; rw [h]
    calc sphereReflectTo u₀ u₀.1 = sphereReflectTo u₀ (sphereReflectTo u₀ northPoleS2.1) := by
          rw [sphereReflectTo_northPole]
      _ = northPoleS2.1 := swarmW10_sphereReflectTo_invol u₀ northPoleS2.1

lemma swarmW10_sphereS2HemisphereMinus_ne_northPole (w : Euc 2) :
    sphereS2HemisphereMinus w ≠ northPoleS2.1 := by
  intro h
  have h2 := congrArg (fun v : Euc 3 => v 2) h
  change (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w = 1 at h2
  have hden := stereoDenom_pos w
  rw [div_eq_iff hden.ne', one_mul] at h2
  unfold stereoDenom at h2
  linarith

lemma swarmW10_stereoAtInv_ne (u₀ : SphereS2) (w : Euc 2) :
    swarmW10StereoAtInv u₀ w ≠ u₀ := by
  intro h
  have h1 := congrArg Subtype.val h
  change sphereReflectTo u₀ (sphereS2HemisphereMinus w) = u₀.1 at h1
  have h2 : sphereS2HemisphereMinus w = northPoleS2.1 := by
    calc sphereS2HemisphereMinus w
        = sphereReflectTo u₀ (sphereReflectTo u₀ (sphereS2HemisphereMinus w)) :=
          (swarmW10_sphereReflectTo_invol u₀ _).symm
      _ = sphereReflectTo u₀ u₀.1 := by rw [h1]
      _ = northPoleS2.1 := (swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ u₀).mpr rfl
  exact swarmW10_sphereS2HemisphereMinus_ne_northPole w h2

lemma swarmW10_stereoAt_left_inv (u₀ : SphereS2) (w : Euc 2) :
    swarmW10StereoAt u₀ (swarmW10StereoAtInv u₀ w) = w := by
  unfold swarmW10StereoAt swarmW10StereoAtInv swarmW10StereoMinusInv
  dsimp only
  rw [swarmW10_sphereReflectTo_invol]
  have hden := stereoDenom_pos w
  have hsub : 1 - sphereS2HemisphereMinus w 2 = 2 / stereoDenom w := by
    change 1 - (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w = 2 / stereoDenom w
    unfold stereoDenom; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change (2 * w 0 / stereoDenom w) / (1 - sphereS2HemisphereMinus w 2) = w 0
    rw [hsub]; field_simp [hden.ne']
  · change (2 * w 1 / stereoDenom w) / (1 - sphereS2HemisphereMinus w 2) = w 1
    rw [hsub]; field_simp [hden.ne']

lemma swarmW10_stereoAt_right_inv (u₀ : SphereS2) {y : SphereS2} (hy : y ≠ u₀) :
    swarmW10StereoAtInv u₀ (swarmW10StereoAt u₀ y) = y := by
  apply Subtype.ext
  unfold swarmW10StereoAtInv swarmW10StereoAt swarmW10StereoMinusInv
  dsimp only
  set v : Euc 3 := sphereReflectTo u₀ y.1
  have hv_mem : v ∈ SphereS2 := sphereReflectTo_mem_sphere u₀ y.2
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp hv_mem
    have h2 : ‖v‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hv_ne : v ≠ northPoleS2.1 := fun h => hy ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ y).mp h)
  have h1mv2_pos : 0 < 1 - v 2 := by
    have hv2_le : v 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    refine lt_of_le_of_ne (by linarith) (fun h => hv_ne ?_)
    have hv2 : v 2 = 1 := by linarith
    have hv01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by nlinarith
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i; fin_cases i <;> simp [northPoleS2, hv0, hv1, hv2]
  have hden : stereoDenom (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = 2 / (1 - v 2) := by
    unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h1mv2_pos.ne']
    nlinarith
  have hhemi : sphereS2HemisphereMinus (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = v := by
    ext i; fin_cases i
    · change 2 * (v 0 / (1 - v 2)) / stereoDenom (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = v 0
      rw [hden]; field_simp [h1mv2_pos.ne']
    · change 2 * (v 1 / (1 - v 2)) / stereoDenom (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = v 1
      rw [hden]; field_simp [h1mv2_pos.ne']
    · change ((v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 - 1) /
        stereoDenom (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = v 2
      rw [hden]; field_simp [h1mv2_pos.ne']; nlinarith
  rw [hhemi]
  exact swarmW10_sphereReflectTo_invol u₀ y.1

lemma swarmW10_continuous_stereoAtInv (u₀ : SphereS2) : Continuous (swarmW10StereoAtInv u₀) :=
  Continuous.subtype_mk
    ((continuous_sphereReflectTo u₀).comp contDiff_sphereS2HemisphereMinus.continuous) _

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Compactness Margin for `HasControlDiameter`**:
If `C ⊆ M` is compact and `HasControlDiameter r η C`, then there exists `δ > 0` such that
`HasControlDiameter r η (Metric.thickening δ C)` still holds! -/
theorem swarmW10_hasControlDiameter_thickening_of_compact
    {η : ControlRadius} (hr_cont : Continuous r)
    {C : Set M} (hC_cpt : IsCompact C) (hC_small : HasControlDiameter r η C) :
    ∃ δ : ℝ, 0 < δ ∧ HasControlDiameter r η (Metric.thickening δ C) := by
  by_cases hne : C.Nonempty
  · let f : M × M → ℝ := fun p => η (r p.1) - dist (r p.1) (r p.2)
    have hf_cont : Continuous f :=
      (η.continuous_toFun.comp (hr_cont.comp continuous_fst)).sub
        ((hr_cont.comp continuous_fst).dist (hr_cont.comp continuous_snd))
    obtain ⟨p₀, hp₀, hmin⟩ := (hC_cpt.prod hC_cpt).exists_isMinOn (hne.prod hne) hf_cont.continuousOn
    have hm_pos : 0 < f p₀ := sub_pos.mpr (hC_small p₀.1 hp₀.1 p₀.2 hp₀.2)
    let m : ℝ := f p₀
    -- By compactness of `C`, there exists `δ > 0` so `dist x c < δ` (with `c ∈ C`) implies
    -- `dist (r x) (r c) < m / 4` AND `|η (r x) - η (r c)| < m / 4`!
    have hpt : ∀ c ∈ C, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x : M, dist x c < ρ → dist (r x) (r c) < m / 4 ∧ |η (r x) - η (r c)| < m / 4 := by
      intro c _
      have h1 : ∀ᶠ x in 𝓝 c, dist (r x) (r c) < m / 4 :=
        (isOpen_lt (hr_cont.dist continuous_const) continuous_const).mem_nhds
          (by simpa [dist_self] using (by positivity : 0 < m / 4))
      have h2 : ∀ᶠ x in 𝓝 c, |η (r x) - η (r c)| < m / 4 :=
        (isOpen_lt ((η.continuous_toFun.comp hr_cont).sub continuous_const).abs continuous_const).mem_nhds
          (by simpa using (by positivity : 0 < m / 4))
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
      exact ⟨ρ, hρ, fun x hx => hball hx⟩
    choose ρ hρ_pos hρ_spec using fun c : C => hpt c.1 c.2
    obtain ⟨t, ht⟩ := hC_cpt.elim_finite_subcover (fun c : C => Metric.ball c.1 (ρ c / 2))
      (fun _ => Metric.isOpen_ball) (fun c hc => mem_iUnion.mpr ⟨⟨c, hc⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨c, hc⟩))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hne
      obtain ⟨c, hct, _⟩ := mem_iUnion₂.mp (ht hc₀)
      exact ⟨c, hct⟩
    let δ : ℝ := (t.inf' ht_ne (fun c => ρ c)) / 2
    have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff ht_ne).mpr fun c _ => hρ_pos c)
    refine ⟨δ, hδ_pos, fun x hx y hy => ?_⟩
    obtain ⟨cx, hcxC, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨cy, hcyC, hdy⟩ := Metric.mem_thickening_iff.mp hy
    obtain ⟨bx, hbx_t, hbx_ball⟩ := mem_iUnion₂.mp (ht hcxC)
    obtain ⟨by_, hby_t, hby_ball⟩ := mem_iUnion₂.mp (ht hcyC)
    have hδ_bx : δ ≤ ρ bx / 2 := div_le_div_of_nonneg_right (Finset.inf'_le _ hbx_t) (by norm_num)
    have hδ_by : δ ≤ ρ by_ / 2 := div_le_div_of_nonneg_right (Finset.inf'_le _ hby_t) (by norm_num)
    have hx_bx : dist x bx.1 < ρ bx := lt_of_le_of_lt (dist_triangle x cx bx.1) (by
      have := Metric.mem_ball.mp hbx_ball; linarith)
    have hy_by : dist y by_.1 < ρ by_ := lt_of_le_of_lt (dist_triangle y cy by_.1) (by
      have := Metric.mem_ball.mp hby_ball; linarith)
    have h1 := hρ_spec bx x hx_bx
    have h2 := hρ_spec by_ y hy_by
    have h3 : m ≤ f (bx.1, by_.1) := hmin ⟨bx.2, by_.2⟩
    have htri : dist (r x) (r y) ≤ dist (r x) (r bx.1) + dist (r bx.1) (r by_.1) + dist (r by_.1) (r y) :=
      calc dist (r x) (r y) ≤ dist (r x) (r by_.1) + dist (r by_.1) (r y) := dist_triangle _ _ _
        _ ≤ (dist (r x) (r bx.1) + dist (r bx.1) (r by_.1)) + dist (r by_.1) (r y) :=
            add_le_add_left (dist_triangle _ _ _) _
    have hsym : dist (r by_.1) (r y) = dist (r y) (r by_.1) := dist_comm _ _
    have hη_lb : η (r bx.1) - m / 4 < η (r x) := by linarith [(abs_lt.mp h1.2).1]
    have hf_def : f (bx.1, by_.1) = η (r bx.1) - dist (r bx.1) (r by_.1) := rfl
    linarith [h1.1, h2.1, h3, htri, hsym, hη_lb, hf_def]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hne, Metric.thickening_empty]; rintro _ ⟨⟩

/-- Canonical continuous stereographic Whitney loop on two dual spheres `G₁, G₂` centered at poles
`u₁, u₂` joining `(p₁, q₁)` and `(p₂, q₂)` (with `G₁ p₁ = G₂ q₁` and `G₁ p₂ = G₂ q₂`). -/
def swarmW10SphereSegLoop (G₁ G₂ : CInfFramedSphere M K) (u₁ u₂ : SphereS2)
    (p₁ p₂ q₁ q₂ : SphereS2)
    (h₁ : G₁.core p₁ = G₂.core q₁) (h₂ : G₁.core p₂ = G₂.core q₂)
    (hp₁ : p₁ ≠ u₁) (hp₂ : p₂ ≠ u₁) (hq₁ : q₁ ≠ u₂) (hq₂ : q₂ ≠ u₂) : C(BoundaryS1, M) := by
  have ht_bounds : ∀ z : BoundaryS1, 0 ≤ (1 - (z : Euc 2) 0) / 2 ∧ (1 - (z : Euc 2) 0) / 2 ≤ 1 := fun z => by
    have h0 : |(z : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
    exact ⟨by linarith [(abs_le.mp h0).2], by linarith [(abs_le.mp h0).1]⟩
  let w₁ : Euc 2 := swarmW10StereoAt u₁ p₁
  let w₂ : Euc 2 := swarmW10StereoAt u₁ p₂
  let v₁ : Euc 2 := swarmW10StereoAt u₂ q₁
  let v₂ : Euc 2 := swarmW10StereoAt u₂ q₂
  let f : BoundaryS1 → M := fun z =>
    let t := (1 - (z : Euc 2) 0) / 2
    G₁.core (swarmW10StereoAtInv u₁ ((1 - t) • w₁ + t • w₂))
  let g : BoundaryS1 → M := fun z =>
    let t := (1 - (z : Euc 2) 0) / 2
    G₂.core (swarmW10StereoAtInv u₂ ((1 - t) • v₁ + t • v₂))
  have ht_cont : Continuous (fun z : BoundaryS1 => (1 - (z : Euc 2) 0) / 2) :=
    (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
  have hf_cont : Continuous f :=
    G₁.core.continuous.comp ((swarmW10_continuous_stereoAtInv u₁).comp
      (((continuous_const.sub ht_cont).smul continuous_const).add (ht_cont.smul continuous_const)))
  have hg_cont : Continuous g :=
    G₂.core.continuous.comp ((swarmW10_continuous_stereoAtInv u₂).comp
      (((continuous_const.sub ht_cont).smul continuous_const).add (ht_cont.smul continuous_const)))
  refine ⟨fun z => if (0 : ℝ) ≤ (z : Euc 2) 1 then f z else g z, ?_⟩
  refine Continuous.if_le hf_cont hg_cont continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val) ?_
  intro z hz
  have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz]
  rcases sq_eq_one_iff.mp h0sq with hpos | hneg
  · dsimp only [f, g, w₁, w₂, v₁, v₂]
    rw [hpos]; norm_num
    rw [swarmW10_stereoAt_right_inv u₁ hp₁, swarmW10_stereoAt_right_inv u₂ hq₁, h₁]
  · dsimp only [f, g, w₁, w₂, v₁, v₂]
    rw [hneg]; norm_num
    rw [swarmW10_stereoAt_right_inv u₁ hp₂, swarmW10_stereoAt_right_inv u₂ hq₂, h₂]

/-- Bundled pre-Clifford `G'–G'` core filling data in `M \ O_big`, ready for corner-chart shrinking
and normal-bundle collar homotopy upgrade! -/
structure SwarmW10CoreG'FillingData
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fam_big : Close2CollarCornerFamily A) where
  O_big : Set M
  O_big_def : O_big = stage3WhitneyObstacle P A.F ∪
    ⋃ k : fam_big.D.κ, (fam_big.item k).outerCollar.collarMap '' outerCollarClosedHalf
  u₀ : ι → SphereS2
  x₀ : ι → ClosedD2
  hit₀ : ∀ i, (A.F i).core (x₀ i) = (A.G i).core (u₀ i)
  -- Distinct-sphere pairs (`i ≠ j`):
  inv_ne : ∀ (i j : ι), i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}
  inv_ne_invol : ∀ i j hij, Function.Involutive (inv_ne i j hij)
  inv_ne_nofix : ∀ i j hij p, inv_ne i j hij p ≠ p
  inv_ne_opp : ∀ i j hij p,
    manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) (inv_ne i j hij p).1.1)
      (sphereLocalCoreMap4D (A.G j) (inv_ne i j hij p).1.2)
      (sphereLocalCoord4D (inv_ne i j hij p).1.1) (sphereLocalCoord4D (inv_ne i j hij p).1.2) =
    -manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
      (sphereLocalCoreMap4D (A.G j) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  ne_avoid_pole : ∀ i j, i ≠ j → ∀ (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
    p.1.1 ≠ u₀ i ∧ p.1.2 ≠ u₀ j
  D_ne : ∀ (i j : ι), i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} → C(ClosedD2, M)
  D_ne_bdy : ∀ i j hij p z,
    D_ne i j hij p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G j) (u₀ i) (u₀ j)
        p.1.1 (inv_ne i j hij p).1.1 p.1.2 (inv_ne i j hij p).1.2 p.2 (inv_ne i j hij p).2
        (ne_avoid_pole i j hij p).1 (ne_avoid_pole i j hij (inv_ne i j hij p)).1
        (ne_avoid_pole i j hij p).2 (ne_avoid_pole i j hij (inv_ne i j hij p)).2 z
  D_ne_avoid : ∀ i j hij p, Disjoint (Set.range (D_ne i j hij p)) O_big
  δ_ne : ∀ (i j : ι), i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} → ℝ
  δ_ne_pos : ∀ i j hij p, 0 < δ_ne i j hij p
  D_ne_thick_small : ∀ i j hij p,
    HasControlDiameter r η_fill (Metric.thickening (δ_ne i j hij p) (Set.range (D_ne i j hij p)))
  -- Same-sphere off-diagonal pairs (`i = j`):
  inv_self : ∀ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} →
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
  inv_self_invol : ∀ i, Function.Involutive (inv_self i)
  inv_self_nofix : ∀ i p, inv_self i p ≠ p
  inv_self_opp : ∀ i p,
    manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) (inv_self i p).1.1)
      (sphereLocalCoreMap4D (A.G i) (inv_self i p).1.2)
      (sphereLocalCoord4D (inv_self i p).1.1) (sphereLocalCoord4D (inv_self i p).1.2) =
    -manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
      (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  self_avoid_pole : ∀ i (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
    p.1.1 ≠ u₀ i ∧ p.1.2 ≠ u₀ i
  D_self : ∀ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} → C(ClosedD2, M)
  D_self_bdy : ∀ i p z,
    D_self i p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G i) (u₀ i) (u₀ i)
        p.1.1 (inv_self i p).1.1 p.1.2 (inv_self i p).1.2 p.2.2 (inv_self i p).2.2
        (self_avoid_pole i p).1 (self_avoid_pole i (inv_self i p)).1
        (self_avoid_pole i p).2 (self_avoid_pole i (inv_self i p)).2 z
  D_self_avoid : ∀ i p, Disjoint (Set.range (D_self i p)) O_big
  δ_self : ∀ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} → ℝ
  δ_self_pos : ∀ i p, 0 < δ_self i p
  D_self_thick_small : ∀ i p,
    HasControlDiameter r η_fill (Metric.thickening (δ_self i p) (Set.range (D_self i p)))
  -- Closed locally finite union of all core filling discs:
  Z_core : Set M
  Z_core_closed : IsClosed Z_core
  Z_core_avoid_O_big : Disjoint Z_core O_big
  D_ne_sub_Z_core : ∀ i j hij p, Set.range (D_ne i j hij p) ⊆ Z_core
  D_self_sub_Z_core : ∀ i p, Set.range (D_self i p) ⊆ Z_core

set_option maxHeartbeats 1200000 in
/-- **Unconditional Pre-Clifford `G'–G'` Core Filling Data Builder** in `M \ O_big`! -/
theorem swarmW10_exists_coreG'FillingData
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fam_big : Close2CollarCornerFamily A) :
    Nonempty (SwarmW10CoreG'FillingData A fam_big) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let O_big : Set M := stage3WhitneyObstacle P A.F ∪
    ⋃ k : fam_big.D.κ, (fam_big.item k).outerCollar.collarMap '' outerCollarClosedHalf
  have h1c := swarmW10_one_connected_compl_O_big A fam_big
  choose x₀ u₀ hhit₀ using A.diag
  have hG_avoid_O_big : ∀ (i : ι) (u : SphereS2), u ≠ u₀ i → (A.G i).core u ∉ O_big := by
    intro i u hu hmem
    rcases hmem with (hKb | hF) | hCol
    · rcases hKb with hK | hB
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨u, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hB
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨u, rfl⟩) hj
    · obtain ⟨j, y, hy⟩ := mem_iUnion.mp hF
      by_cases hji : j = i
      · subst j
        exact hu (A.diag_unique i y (x₀ i) u (u₀ i) hy (hhit₀ i)).2
      · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨y, hy⟩ ⟨u, rfl⟩
    · obtain ⟨k, p, _, hpEq⟩ := mem_iUnion.mp hCol
      have hsub : Set.range (fam_big.item k).outerCollar.collarMap ⊆ fam_big.N k := by
        rintro _ ⟨q, rfl⟩
        rw [← (fam_big.item k).collarExt_eq q]
        exact interior_subset ((fam_big.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact Set.disjoint_left.mp (fam_big.N_avoid k) (hsub ⟨p, hpEq⟩)
        (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hne_pole : ∀ i j (hij : i ≠ j) (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
      p.1.1 ≠ u₀ i ∧ p.1.2 ≠ u₀ j := fun i j hij p => by
    constructor
    · intro h1
      exact A.no_triple (Sum.inl (i, x₀ i)) (Sum.inr (i, u₀ i)) (Sum.inr (j, p.1.2))
        (by simp) (by simp) (fun h => hij (Prod.mk.inj (Sum.inr.inj h)).1)
        (hhit₀ i) ((hhit₀ i).trans (by rw [← h1]; exact p.2))
    · intro h2
      exact A.no_triple (Sum.inl (j, x₀ j)) (Sum.inr (j, u₀ j)) (Sum.inr (i, p.1.1))
        (by simp) (by simp) (fun h => hij.symm (Prod.mk.inj (Sum.inr.inj h)).1)
        (hhit₀ j) ((hhit₀ j).trans (by rw [← h2]; exact p.2.symm))
  have hself_pole : ∀ i (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
      p.1.1 ≠ u₀ i ∧ p.1.2 ≠ u₀ i := fun i p => by
    constructor
    · intro h1
      exact A.no_triple (Sum.inl (i, x₀ i)) (Sum.inr (i, u₀ i)) (Sum.inr (i, p.1.2))
        (by simp) (by simp) (fun h => p.2.1 (h1.trans (Prod.mk.inj (Sum.inr.inj h)).2))
        (hhit₀ i) ((hhit₀ i).trans (by rw [← h1]; exact p.2.2))
    · intro h2
      exact A.no_triple (Sum.inl (i, x₀ i)) (Sum.inr (i, u₀ i)) (Sum.inr (i, p.1.1))
        (by simp) (by simp) (fun h => p.2.1 ((Prod.mk.inj (Sum.inr.inj h)).2.symm.trans h2.symm))
        (hhit₀ i) ((hhit₀ i).trans (by rw [← h2]; exact p.2.2.symm))
  have hinv_ne_ex := fun i j hij => swarmW10_involution_of_isAlgebraicallyBalanced (A.GG_ne_balanced i j hij)
  choose inv_ne hinv_ne_invol hinv_ne_nofix hinv_ne_opp using hinv_ne_ex
  have hinv_self_ex := fun i => swarmW10_involution_of_isAlgebraicallyBalanced (A.GG_self_balanced i)
  choose inv_self hinv_self_invol hinv_self_nofix hinv_self_opp using hinv_self_ex
  -- Radius helper: two intersecting `A.G` cores have union diameter `< p1aRebasedOuterRadius η_fill`!
  have hG_pair_small : ∀ (i j : ι), (Set.range (A.G i).core ∩ Set.range (A.G j).core).Nonempty →
      HasControlDiameter r (p1aRebasedOuterRadius η_fill)
        (Set.range (A.G i).core ∪ Set.range (A.G j).core) := by
    intro i j hmeet
    have hrad : ∀ t, p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
        chainControlRadius (p1aRebasedOuterRadius η_fill) 3 (by omega) t := fun t =>
      (swarmW02_cassonRadius_le_piece η_fill t).trans (swarmW08_stage4PieceRadius_le_chain3_outer η_fill t)
    have h1 := (hasControlDiameter_mono_radius hrad (A.G_small i)).mono (A.G i).range_core_subset
    have h2 := (hasControlDiameter_mono_radius hrad (A.G_small j)).mono (A.G j).range_core_subset
    have hstar : HasControlDiameter r (p1aRebasedOuterRadius η_fill)
        (Set.range (A.G i).core ∪ ⋃ _ : Unit, Set.range (A.G j).core) :=
      hasControlDiameter_star_union h1 (fun _ => h2) (fun _ => hmeet)
    simpa only [Set.iUnion_const] using hstar
  -- Fill any `swarmW10SphereSegLoop` in `M \ O_big`!
  have hFillLoop : ∀ (i j : ι) (p₁ p₂ q₁ q₂ : SphereS2)
      (h₁ : (A.G i).core p₁ = (A.G j).core q₁) (h₂ : (A.G i).core p₂ = (A.G j).core q₂)
      (hp₁ : p₁ ≠ u₀ i) (hp₂ : p₂ ≠ u₀ i) (hq₁ : q₁ ≠ u₀ j) (hq₂ : q₂ ≠ u₀ j),
      ∃ (D : C(ClosedD2, M)) (δ : ℝ),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          swarmW10SphereSegLoop (A.G i) (A.G j) (u₀ i) (u₀ j) p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂ z) ∧
        Disjoint (Set.range D) O_big ∧
        0 < δ ∧
        HasControlDiameter r η_fill (Metric.thickening δ (Set.range D)) := by
    intro i j p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂
    let γ := swarmW10SphereSegLoop (A.G i) (A.G j) (u₀ i) (u₀ j) p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂
    have hγ_avoid : ∀ z : BoundaryS1, γ z ∉ O_big := fun z => by
      change (if (0 : ℝ) ≤ (z : Euc 2) 1 then _ else _) ∉ O_big
      split_ifs
      · exact hG_avoid_O_big i _ (swarmW10_stereoAtInv_ne (u₀ i) _)
      · exact hG_avoid_O_big j _ (swarmW10_stereoAtInv_ne (u₀ j) _)
    have hγ_sub : Set.range γ ⊆ Set.range (A.G i).core ∪ Set.range (A.G j).core := by
      rintro _ ⟨z, rfl⟩
      change (if (0 : ℝ) ≤ (z : Euc 2) 1 then _ else _) ∈ _
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    let γSub : C(BoundaryS1, {y : M // y ∉ O_big}) :=
      ⟨fun z => ⟨γ z, hγ_avoid z⟩, γ.continuous.subtype_mk _⟩
    have hγSub_small : HasControlDiameter (fun x : {y : M // y ∉ O_big} => r x.1)
        (p1aRebasedOuterRadius η_fill) (Set.range γSub) := by
      have hsm := (hG_pair_small i j ⟨(A.G i).core p₁, ⟨p₁, rfl⟩, ⟨q₁, h₁.symm⟩⟩).mono hγ_sub
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      exact hsm (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
    obtain ⟨Dsub, hDbdy, hDsmall⟩ := h1c γSub hγSub_small
    let D : C(ClosedD2, M) := ⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩
    have hD_sm : HasControlDiameter r η_fill (Set.range D) := by
      rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
      exact hDsmall (Dsub u₁) ⟨u₁, rfl⟩ (Dsub u₂) ⟨u₂, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_sm⟩ :=
      swarmW10_hasControlDiameter_thickening_of_compact P.continuous_r (isCompact_range D.continuous) hD_sm
    refine ⟨D, δ, fun z => congrArg Subtype.val (hDbdy z), ?_, hδ_pos, hδ_sm⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huO; exact (Dsub u).2 huO
  have hNe_ex := fun i j (hij : i ≠ j) (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
    hFillLoop i j p.1.1 (inv_ne i j hij p).1.1 p.1.2 (inv_ne i j hij p).1.2
      p.2 (inv_ne i j hij p).2 (hne_pole i j hij p).1 (hne_pole i j hij (inv_ne i j hij p)).1
      (hne_pole i j hij p).2 (hne_pole i j hij (inv_ne i j hij p)).2
  choose D_ne δ_ne hD_ne_bdy hD_ne_avoid hδ_ne_pos hD_ne_thick using hNe_ex
  have hSelf_ex := fun i (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
    hFillLoop i i p.1.1 (inv_self i p).1.1 p.1.2 (inv_self i p).1.2
      p.2.2 (inv_self i p).2.2 (hself_pole i p).1 (hself_pole i (inv_self i p)).1
      (hself_pole i p).2 (hself_pole i (inv_self i p)).2
  choose D_self δ_self hD_self_bdy hD_self_avoid hδ_self_pos hD_self_thick using hSelf_ex
  -- Prove local finiteness of the combined family of all `D_ne` and `D_self` via `swarmW08_locallyFinite_fillingDiscs_of_anchors`!
  let J_ne := Σ (i : ι) (j : {j : ι // i ≠ j}),
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j.1).core p.2}
  let J_self := Σ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
  let J := J_ne ⊕ J_self
  let anchor : J → ι := Sum.elim (fun x => x.1) (fun x => x.1)
  let D_all : J → C(ClosedD2, M) := Sum.elim
    (fun x => D_ne x.1 x.2.1.1 x.2.1.2 x.2.2)
    (fun x => D_self x.1 x.2)
  have hfin_ne_fiber : ∀ i : ι, ({x : J_ne | x.1 = i}).Finite := fun i => by
    have hG_lf : LocallyFinite (fun j : ι => Set.range (A.G j).framing) :=
      A.FG_lf.subset fun _ => Set.subset_union_right
    have hJ_fin : {j : ι | (Set.range (A.G i).core ∩ Set.range (A.G j).framing).Nonempty}.Finite := by
      have hcov : ∀ x ∈ Set.range (A.G i).core, ∃ U, IsOpen U ∧ x ∈ U ∧
          {j : ι | (Set.range (A.G j).framing ∩ U).Nonempty}.Finite := fun x _ => by
        obtain ⟨V, hV, hfin⟩ := hG_lf x
        obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hV
        exact ⟨U, hUo, hxU, hfin.subset fun j hj => hj.mono (Set.inter_subset_inter_right _ hUV)⟩
      choose U hUo hxU hUfin using hcov
      obtain ⟨t, ht⟩ := (isCompact_range (A.G i).core.continuous).elim_finite_subcover
        (fun x : Set.range (A.G i).core => U x.1 x.2) (fun x => hUo x.1 x.2)
        (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
      refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset ?_
      rintro j ⟨y, hy1, hy2⟩
      obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht hy1)
      exact mem_iUnion₂.mpr ⟨x, hxt, y, hy2, hyU⟩
    let J_i : Set {j : ι // i ≠ j} := Subtype.val ⁻¹' {j : ι | (Set.range (A.G i).core ∩ Set.range (A.G j).framing).Nonempty}
    have hJi_fin : J_i.Finite := hJ_fin.preimage Subtype.val_injective.injOn
    have hSub : {x : J_ne | x.1 = i} ⊆
        ⋃ (j : {j : ι // i ≠ j}) (_ : j ∈ J_i),
          (fun p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j.1).core p.2} =>
            (⟨i, ⟨j, p⟩⟩ : J_ne)) '' Set.univ := by
      rintro ⟨i', j, p⟩ hi'
      change i' = i at hi'; subst i'
      refine mem_iUnion₂.mpr ⟨j, ?_, p, Set.mem_univ _, rfl⟩
      exact ⟨(A.G i).core p.1.1, ⟨p.1.1, rfl⟩, (A.G j.1).range_core_subset ⟨p.1.2, p.2.symm⟩⟩
    refine (hJi_fin.biUnion fun j _ => ?_).subset hSub
    have : Finite {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j.1).core p.2} :=
      (A.GG_ne_balanced i j.1 j.2).1.to_subtype
    exact Set.finite_univ.image _
  have hfin_self_fiber : ∀ i : ι, ({x : J_self | x.1 = i}).Finite := fun i => by
    have : Finite {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} :=
      (A.GG_self_balanced i).1.to_subtype
    refine (Set.finite_univ.image (fun p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} =>
      (⟨i, p⟩ : J_self))).subset ?_
    rintro ⟨i', p⟩ hi'
    change i' = i at hi'; subst hi'
    exact ⟨p, Set.mem_univ _, rfl⟩
  have hfin_fiber : ∀ i : ι, (anchor ⁻¹' {i}).Finite := fun i => by
    have hEq : anchor ⁻¹' {i} = (Sum.inl '' {x : J_ne | x.1 = i}) ∪ (Sum.inr '' {x : J_self | x.1 = i}) := by
      ext (x | x) <;> constructor
      · intro hx; exact Or.inl ⟨x, hx, rfl⟩
      · rintro (⟨y, hy, h⟩ | ⟨_, _, h⟩)
        · exact (Sum.inl.inj h) ▸ hy
        · cases h
      · intro hx; exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨y, hy, h⟩)
        · cases h
        · exact (Sum.inr.inj h) ▸ hy
    rw [hEq]
    exact ((hfin_ne_fiber i).image Sum.inl).union ((hfin_self_fiber i).image Sum.inr)
  have hD_all_meet : ∀ j : J, (Set.range (D_all j) ∩ Set.range (A.G (anchor j)).framing).Nonempty := by
    let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hz0_1 : (0 : ℝ) ≤ (z0 : Euc 2) 1 := by simp [z0]
    rintro (⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩)
    · refine ⟨D_ne i j hij p (boundaryS1ToD2 z0), ⟨boundaryS1ToD2 z0, rfl⟩, ?_⟩
      rw [hD_ne_bdy i j hij p z0]
      change (if (0 : ℝ) ≤ (z0 : Euc 2) 1 then _ else _) ∈ _
      rw [ite_eq_left hz0_1]
      exact (A.G i).range_core_subset ⟨_, rfl⟩
    · refine ⟨D_self i p (boundaryS1ToD2 z0), ⟨boundaryS1ToD2 z0, rfl⟩, ?_⟩
      rw [hD_self_bdy i p z0]
      change (if (0 : ℝ) ≤ (z0 : Euc 2) 1 then _ else _) ∈ _
      rw [ite_eq_left hz0_1]
      exact (A.G i).range_core_subset ⟨_, rfl⟩
  have hD_all_small : ∀ j : J, HasControlDiameter r η_fill (Set.range (D_all j)) := by
    rintro (⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩)
    · exact (hD_ne_thick i j hij p).mono (Metric.self_subset_thickening (hδ_ne_pos i j hij p) _)
    · exact (hD_self_thick i p).mono (Metric.self_subset_thickening (hδ_self_pos i p) _)
  have hD_all_lf : LocallyFinite (fun j : J => Set.range (D_all j)) :=
    swarmW08_locallyFinite_fillingDiscs_of_anchors P.continuous_r P.proper_r
      (A.FG_lf.subset fun _ => Set.subset_union_right) anchor hfin_fiber D_all hD_all_meet hD_all_small
  let Z_core : Set M := ⋃ j : J, Set.range (D_all j)
  have hZ_closed : IsClosed Z_core :=
    hD_all_lf.isClosed_iUnion fun j => (isCompact_range (D_all j).continuous).isClosed
  have hZ_avoid : Disjoint Z_core O_big := by
    rw [Set.disjoint_iUnion_left]
    rintro (⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩)
    · exact hD_ne_avoid i j hij p
    · exact hD_self_avoid i p
  exact ⟨{
    O_big := O_big
    O_big_def := rfl
    u₀ := u₀
    x₀ := x₀
    hit₀ := hhit₀
    inv_ne := inv_ne
    inv_ne_invol := hinv_ne_invol
    inv_ne_nofix := hinv_ne_nofix
    inv_ne_opp := hinv_ne_opp
    ne_avoid_pole := hne_pole
    D_ne := D_ne
    D_ne_bdy := hD_ne_bdy
    D_ne_avoid := hD_ne_avoid
    δ_ne := δ_ne
    δ_ne_pos := hδ_ne_pos
    D_ne_thick_small := hD_ne_thick
    inv_self := inv_self
    inv_self_invol := hinv_self_invol
    inv_self_nofix := hinv_self_nofix
    inv_self_opp := hinv_self_opp
    self_avoid_pole := hself_pole
    D_self := D_self
    D_self_bdy := hD_self_bdy
    D_self_avoid := hD_self_avoid
    δ_self := δ_self
    δ_self_pos := hδ_self_pos
    D_self_thick_small := hD_self_thick
    Z_core := Z_core
    Z_core_closed := hZ_closed
    Z_core_avoid_O_big := hZ_avoid
    D_ne_sub_Z_core := fun i j hij p => Set.subset_iUnion (fun x : J => Set.range (D_all x)) (Sum.inl ⟨i, ⟨j, hij⟩, p⟩)
    D_self_sub_Z_core := fun i p => Set.subset_iUnion (fun x : J => Set.range (D_all x)) (Sum.inr ⟨i, p⟩)
  }⟩

end PreCliffordCoreG'Fillings

/-! ## Section 3: Simultaneous Two-Sphere Constant-Offset Stability & Normal-Bundle Collar Homotopy -/

section PushoffStabilityAndCollarHomotopy

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Radial Annulus Paste (`D_core + A → D_push`)**:
Given a continuous disc `D_core : C(ClosedD2, M)` and a free boundary homotopy
`A : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M)` with `A (0, z) = D_core (boundaryS1ToD2 z)`,
produces `D_push : C(ClosedD2, M)` with `D_push (boundaryS1ToD2 z) = A (1, z)` and
`Set.range D_push ⊆ Set.range D_core ∪ Set.range A`. -/
theorem swarmW10_paste_freeHomotopy_on_disc
    (D_core : C(ClosedD2, M))
    (A : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M))
    (hSeam : ∀ z : BoundaryS1, A (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = D_core (boundaryS1ToD2 z)) :
    ∃ D_push : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_push (boundaryS1ToD2 z) = A (⟨1, right_mem_Icc.mpr zero_le_one⟩, z)) ∧
      Set.range D_push ⊆ Set.range D_core ∪ Set.range A := by
  let clamp2 : ClosedD2 → ClosedD2 := fun u =>
    if h : ‖(u : Euc 2)‖ ≤ 1 / 2 then
      ⟨(2 : ℝ) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩
    else
      ⟨(‖(u : Euc 2)‖⁻¹) • (u : Euc 2), by
        have hpos : 0 < ‖(u : Euc 2)‖ := by linarith [not_le.mp h]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
  have hclamp2_cont : Continuous clamp2 := by
    refine Continuous.subtype_mk ?_ _
    let f1 : ClosedD2 → Euc 2 := fun u => (2 : ℝ) • (u : Euc 2)
    let f2 : ClosedD2 → Euc 2 := fun u => (max (1 / 2 : ℝ) ‖(u : Euc 2)‖)⁻¹ • (u : Euc 2)
    have hf1 : Continuous f1 := continuous_subtype_val.const_smul (2 : ℝ)
    have hf2 : Continuous f2 :=
      ((continuous_const.max continuous_subtype_val.norm).inv₀
        (fun u => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)))).smul
        continuous_subtype_val
    have hEq : (fun u : ClosedD2 => (clamp2 u : Euc 2)) = fun u : ClosedD2 => if ‖(u : Euc 2)‖ ≤ 1 / 2 then f1 u else f2 u := by
      funext u; dsimp only [clamp2, f1, f2]
      split_ifs with h
      · rfl
      · rw [max_eq_right (le_of_lt (not_le.mp h))]
    change Continuous (fun u : ClosedD2 => (clamp2 u : Euc 2))
    rw [hEq]
    refine Continuous.if_le hf1 hf2 continuous_subtype_val.norm continuous_const fun u hu => ?_
    dsimp only [f1, f2]; rw [hu, max_self]; norm_num
  let rParam : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨max 0 (2 * ‖(u : Euc 2)‖ - 1),
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [norm_le_one_of_closedD2 u])⟩⟩
  have hrParam_cont : Continuous rParam :=
    Continuous.subtype_mk
      ((continuous_const (y := (0 : ℝ))).max ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)) _
  let dirS1 : ClosedD2 → BoundaryS1 := fun u =>
    if h : 1 / 4 ≤ ‖(u : Euc 2)‖ then
      ⟨‖(u : Euc 2)‖⁻¹ • (u : Euc 2), by
        have hpos : 0 < ‖(u : Euc 2)‖ := by linarith
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
    else
      ⟨WithLp.toLp 2 ![1, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
  let fOuter : ClosedD2 → M := fun u => A (rParam u, dirS1 u)
  let U_out : Set ClosedD2 := {u : ClosedD2 | 1 / 4 < ‖(u : Euc 2)‖}
  have hU_out_open : IsOpen U_out := isOpen_lt continuous_const continuous_subtype_val.norm
  have hdir_cont : Continuous (fun u : U_out => dirS1 u.1) := by
    refine Continuous.subtype_mk ?_ _
    have hval : (fun u : U_out => (dirS1 u.1 : Euc 2)) = fun u : U_out => ‖(u.1 : Euc 2)‖⁻¹ • (u.1 : Euc 2) := by
      funext u; dsimp only [dirS1]; rw [dite_eq_left (le_of_lt u.2)]
    change Continuous (fun u : U_out => (dirS1 u.1 : Euc 2))
    rw [hval]
    exact ((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
      (fun u => ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) u.2))).smul
      (continuous_subtype_val.comp continuous_subtype_val)
  let gFun : ClosedD2 → M := fun u => if ‖(u : Euc 2)‖ ≤ 1 / 2 then D_core (clamp2 u) else fOuter u
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hlt : ‖(u : Euc 2)‖ < 1 / 2
    · have hopen : IsOpen {v : ClosedD2 | ‖(v : Euc 2)‖ < 1 / 2} :=
        isOpen_lt continuous_subtype_val.norm continuous_const
      refine ((D_core.continuous.comp hclamp2_cont).continuousAt).congr ?_
      filter_upwards [hopen.mem_nhds hlt] with v hv
      change D_core (clamp2 v) = gFun v
      dsimp only [gFun]; rw [ite_eq_left (le_of_lt hv)]
    · push Not at hlt
      have huU : u ∈ U_out := lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) hlt
      have hRest : Continuous (fun v : U_out => gFun v.1) := by
        have hfO : Continuous (fun v : U_out => fOuter v.1) :=
          A.continuous.comp ((hrParam_cont.comp continuous_subtype_val).prodMk hdir_cont)
        refine Continuous.if_le
          ((D_core.continuous.comp hclamp2_cont).comp continuous_subtype_val) hfO
          (continuous_subtype_val.norm.comp continuous_subtype_val) continuous_const ?_
        intro v hv
        have hr0 : rParam v.1 = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
          Subtype.ext (by dsimp only [rParam]; rw [hv]; norm_num)
        dsimp only [fOuter, dirS1, clamp2]
        have hv14 : 1 / 4 ≤ ‖(v.1 : Euc 2)‖ := le_of_lt v.2
        have hv12 : ‖(v.1 : Euc 2)‖ ≤ 1 / 2 := le_of_eq hv
        rw [dite_eq_left hv12, dite_eq_left hv14, hr0, hSeam]
        congr 1; apply Subtype.ext
        change (2 : ℝ) • (v.1 : Euc 2) = ‖(v.1 : Euc 2)‖⁻¹ • (v.1 : Euc 2)
        rw [hv]; norm_num
      exact (continuousOn_iff_continuous_domRestrict.mpr hRest).continuousAt (hU_out_open.mem_nhds huU)
  refine ⟨⟨gFun, hg_cont⟩, ?_, ?_⟩
  · intro z
    change gFun (boundaryS1ToD2 z) = _
    have hnorm : ‖(boundaryS1ToD2 z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hr1 : rParam (boundaryS1ToD2 z) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext (by dsimp only [rParam]; rw [hnorm]; norm_num)
    have hd1 : dirS1 (boundaryS1ToD2 z) = z := by
      apply Subtype.ext; dsimp only [dirS1]; rw [dite_eq_left (by rw [hnorm]; norm_num)]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = z.1
      rw [mem_sphere_zero_iff_norm.mp z.2, inv_one, one_smul]
    dsimp only [gFun, fOuter]
    rw [ite_eq_right (by rw [hnorm]; norm_num), hr1, hd1]
  · rintro _ ⟨u, rfl⟩
    change gFun u ∈ _
    dsimp only [gFun]
    split_ifs
    · exact Or.inl ⟨clamp2 u, rfl⟩
    · exact Or.inr ⟨(rParam u, dirS1 u), rfl⟩

omit [SecondCountableTopology M] in
/-- Constant normal-bundle pushoff of a `CInfFramedSphere` by `v` with `‖v‖ ≤ 1/4`
(no `bij_fderiv` assumption required; `.core = G.parallelPushoff v`, `.extMap (u, 0) = G.extMap (u, v)`). -/
def swarmW10ConstPushSphere (G : CInfFramedSphere M K) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ ≤ 1 / 4) :
    CInfFramedSphere M K :=
  let E : Euc 3 × Euc 2 → M := fun p => G.extMap (p.1, (1 / 2 : ℝ) • p.2 + v.1)
  have hE_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ E :=
    G.contMDiff_extMap.comp
      (contDiff_fst.prodMk (((contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_snd).add contDiff_const)).contMDiff
  have hv_mem : ∀ (w : ClosedD2), (1 / 2 : ℝ) • (w : Euc 2) + v.1 ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(1 / 2 : ℝ) • (w : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_le_one_of_closedD2 w]
    linarith [norm_add_le ((1 / 2 : ℝ) • (w : Euc 2)) v.1]
  let fr : C(SphereS2 × ClosedD2, M) :=
    ⟨fun p => E (p.1.1, p.2.1),
      hE_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hfr_eq : ∀ (x : SphereS2) (w : ClosedD2),
      fr (x, w) = G.framing (x, ⟨(1 / 2 : ℝ) • (w : Euc 2) + v.1, hv_mem w⟩) := fun x w =>
    G.extMap_eq x ⟨(1 / 2 : ℝ) • (w : Euc 2) + v.1, hv_mem w⟩
  { framing := fr
    locally_injective := fun p => by
      let ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
        (q.1, ⟨(1 / 2 : ℝ) • (q.2 : Euc 2) + v.1, hv_mem q.2⟩)
      have hψ_cont : Continuous ψ :=
        continuous_fst.prodMk (Continuous.subtype_mk
          (((continuous_const_smul (1 / 2 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)).add
            continuous_const) _)
      have hψ_inj : Function.Injective ψ := fun q₁ q₂ hEq => by
        have hx : q₁.1 = q₂.1 := by simpa [ψ] using congrArg Prod.fst hEq
        have hw : (1 / 2 : ℝ) • (q₁.2 : Euc 2) + v.1 = (1 / 2 : ℝ) • (q₂.2 : Euc 2) + v.1 := by
          simpa [ψ] using congrArg (fun q : SphereS2 × ClosedD2 => (q.2 : Euc 2)) hEq
        exact Prod.ext hx (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_right_cancel hw)))
      obtain ⟨V, hV_nhds, hV_inj⟩ := G.locally_injective (ψ p)
      exact ⟨ψ ⁻¹' V, hψ_cont.continuousAt.preimage_mem_nhds hV_nhds, fun q₁ hq₁ q₂ hq₂ hEq =>
        hψ_inj (hV_inj hq₁ hq₂ (by rw [← hfr_eq q₁.1 q₁.2, ← hfr_eq q₂.1 q₂.2]; exact hEq))⟩
    disjoint_K := G.disjoint_K.mono_left (by
      rintro _ ⟨⟨x, w⟩, rfl⟩
      exact ⟨(x, ⟨(1 / 2 : ℝ) • (w : Euc 2) + v.1, hv_mem w⟩), (hfr_eq x w).symm⟩)
    extMap := E
    contMDiff_extMap := hE_sm
    extMap_eq := fun _ _ => rfl }

omit [SecondCountableTopology M] in
private lemma swarmW10_constPushSphere_core (G : CInfFramedSphere M K) (v : ClosedD2)
    (hv : ‖(v : Euc 2)‖ ≤ 1 / 4) (y : SphereS2) :
    (swarmW10ConstPushSphere G v hv).core y = G.parallelPushoff v y := by
  change G.extMap (y.1, (1 / 2 : ℝ) • (0 : Euc 2) + v.1) = G.framing (y, v)
  simp only [smul_zero, zero_add]
  exact G.extMap_eq y v

omit [SecondCountableTopology M] in
private lemma swarmW10_constPushSphere_extMap_zero (G : CInfFramedSphere M K) (v : ClosedD2)
    (hv : ‖(v : Euc 2)‖ ≤ 1 / 4) (u : Euc 3) :
    (swarmW10ConstPushSphere G v hv).extMap (u, 0) = G.extMap (u, v.1) := by
  change G.extMap (u, (1 / 2 : ℝ) • (0 : Euc 2) + v.1) = G.extMap (u, v.1)
  simp

private lemma swarmW10_sphere_local_chart_neighborhood (y₀ : SphereS2) :
    let hemi : Euc 2 → Euc 3 := if 0 ≤ y₀.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let invH : SphereS2 → Euc 2 := if 0 ≤ y₀.1 2 then sphereUPlus else sphereUMinus
    let good : Set SphereS2 := if 0 ≤ y₀.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
    ContDiff ℝ ∞ hemi ∧
    (∀ u : Euc 2, hemi u ∈ SphereS2) ∧
    IsOpen good ∧ y₀ ∈ good ∧
    ContinuousOn invH good ∧
    (∀ y ∈ good, hemi (invH y) = y.1) ∧
    (∀ u : Euc 2, invH ⟨hemi u, by
      dsimp only [hemi]; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinusOriented_mem_sphere u⟩ = u) ∧
    (∀ {N : Type} [MetricSpace N] [ChartedSpace Euc4 N] [IsManifold (𝓘(ℝ, Euc4)) ∞ N]
      (orient : SmoothOrientation4D N) {L : Set N} (G : CInfFramedSphere N L)
      (α : Euc 2 → N) (x : Euc 2) (y : SphereS2), y ∈ good → α x = G.core y →
      manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G y) x (sphereLocalCoord4D y) =
        manifoldTransverseSign4D orient α (fun u => G.extMap (hemi u, 0)) x (invH y)) := by
  intro hemi invH good
  by_cases hz : 0 ≤ y₀.1 2
  · have hgood_open : IsOpen {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
      isOpen_lt continuous_const ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))
    have hinv_cont : ContinuousOn sphereUPlus {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 + y.1 2) {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
        continuousOn_const.add (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, -(1 / 2 : ℝ) < y.1 2 → (1 + y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact ((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
    refine ⟨by simpa [hemi, hz] using contDiff_sphereS2HemispherePlus,
      fun u => by simpa [hemi, hz] using sphereS2HemispherePlus_mem_sphere u,
      by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_left hz]; change -(1 / 2 : ℝ) < y₀.1 2; linarith,
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemispherePlus_uPlus (y := y) (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy]),
      fun u => by
        dsimp only [hemi, invH]; simp only [hz, ↓reduceIte]
        exact sphereUPlus_sphereS2HemispherePlus u,
      fun {N} _ _ _ orient {L} G α x y hy hEq => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact manifoldTransverseSign4D_sphere_right_plus orient G α x y hEq
          (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy])⟩
  · have hgood_open : IsOpen {y : SphereS2 | y.1 2 < 1 / 2} :=
      isOpen_lt ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)) continuous_const
    have hinv_cont : ContinuousOn sphereUMinus {y : SphereS2 | y.1 2 < 1 / 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 - y.1 2) {y : SphereS2 | y.1 2 < 1 / 2} :=
        continuousOn_const.sub (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, y.1 2 < 1 / 2 → (1 - y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact (((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne).neg
    refine ⟨by simpa [hemi, hz] using contDiff_sphereS2HemisphereMinusOriented,
      fun u => by simpa [hemi, hz] using sphereS2HemisphereMinusOriented_mem_sphere u,
      by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_right hz]; change y₀.1 2 < 1 / 2; linarith [not_le.mp hz],
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemisphereMinusOriented_uMinus (y := y) (by linarith [show y.1 2 < 1 / 2 from hy]),
      fun u => by
        dsimp only [hemi, invH]; simp only [hz, ↓reduceIte]
        exact sphereUMinus_sphereS2HemisphereMinusOriented u,
      fun {N} _ _ _ orient {L} G α x y hy hEq => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact manifoldTransverseSign4D_sphere_right_minus orient G α x y hEq
          (by linarith [show y.1 2 < 1 / 2 from hy])⟩

private lemma swarmW10_compact_compl_disjoint_of_c0_small
    {A B N : Type*} [TopologicalSpace A] [TopologicalSpace B] [MetricSpace N]
    {F₁ : A × Euc 2 → N} {F₂ : B × Euc 2 → N}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_rest : Set (A × B)} (hK : IsCompact K_rest)
    (hne : ∀ p ∈ K_rest, F₁ (p.1, 0) ≠ F₂ (p.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ K_rest, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (p.1, v₁) ≠ F₂ (p.2, v₂) := by
  classical
  by_cases hneK : K_rest.Nonempty
  · let d₀ : A × B → ℝ := fun p => dist (F₁ (p.1, 0)) (F₂ (p.2, 0))
    have hd₀_cont : Continuous d₀ :=
      (hF₁.comp (continuous_fst.prodMk continuous_const)).dist
        (hF₂.comp (continuous_snd.prodMk continuous_const))
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hneK hd₀_cont.continuousOn
    let m : ℝ := d₀ p₀
    have hm_pos : 0 < m := dist_pos.mpr (hne p₀ hp₀K)
    have htube : ∀ p ∈ K_rest, ∃ U : Set (A × B), IsOpen U ∧ p ∈ U ∧ ∃ r : ℝ, 0 < r ∧
        ∀ q ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r →
          dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) < m / 3 ∧ dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) < m / 3 := by
      intro p _
      have h1 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0))) (p, 0) :=
        ((hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))).continuousAt
      have h2 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0))) (p, 0) :=
        ((hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).continuousAt
      have hv1 : {z : (A × B) × Euc 2 | dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h1.preimage_mem_nhds (Iio_mem_nhds (by dsimp only; rw [dist_self]; positivity))
      have hv2 : {z : (A × B) × Euc 2 | dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h2.preimage_mem_nhds (Iio_mem_nhds (by dsimp only; rw [dist_self]; positivity))
      rw [nhds_prod_eq] at hv1 hv2
      obtain ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩ := Filter.mem_prod_iff.mp hv1
      obtain ⟨U₂, hU₂, V₂, hV₂, hsub₂⟩ := Filter.mem_prod_iff.mp hv2
      obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂)
      exact ⟨W, hW_open, hpW, r, hr_pos, fun q hqW v₁ v₂ hv₁ hv₂ =>
        ⟨hsub₁ (Set.mk_mem_prod (hW_sub hqW).1 (hr_sub (mem_ball_zero_iff.mpr hv₁)).1),
         hsub₂ (Set.mk_mem_prod (hW_sub hqW).2 (hr_sub (mem_ball_zero_iff.mpr hv₂)).2)⟩⟩
    choose U hU_open hpU r hr_pos hr_spec using fun p : K_rest => htube p.1 p.2
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : K_rest => U p) hU_open
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov hp₀K) with ⟨p, hpt, _⟩; exact ⟨p, hpt⟩
    let ε := t.inf' ht_ne r
    refine ⟨ε, (Finset.lt_inf'_iff ht_ne).mpr fun p _ => hr_pos p, fun q hqK v₁ v₂ hv₁ hv₂ hEq => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hqK) with ⟨p, hpt, hqU⟩
    have hε_le : ε ≤ r p := Finset.inf'_le _ hpt
    obtain ⟨hd1, hd2⟩ := hr_spec p q hqU v₁ v₂ (lt_of_lt_of_le hv₁ hε_le) (lt_of_lt_of_le hv₂ hε_le)
    have hmin : m ≤ d₀ q := hp₀_min hqK
    have htri : dist (F₁ (q.1, 0)) (F₂ (q.2, 0)) ≤
        dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
      calc dist (F₁ (q.1, 0)) (F₂ (q.2, 0))
          ≤ dist (F₁ (q.1, 0)) (F₁ (q.1, v₁)) + dist (F₁ (q.1, v₁)) (F₂ (q.2, 0)) := dist_triangle _ _ _
        _ = dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
            rw [dist_comm (F₁ (q.1, 0)) _, hEq]
    linarith
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (hneK ⟨p, hp⟩)⟩

private lemma swarmW10_finite_of_isCompact_isolated {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS_cpt : IsCompact S) (hiso : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ S ⊆ {x}) :
    S.Finite := by
  classical
  choose U hU_open hxU hU_sub using fun x : S => hiso x.1 x.2
  obtain ⟨t, ht_cov⟩ := hS_cpt.elim_finite_subcover (fun x : S => U x) hU_open
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩)
  refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
  rcases mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hyU⟩
  exact ⟨x, hxt, (Set.mem_singleton_iff.mp (hU_sub x ⟨hyU, hy⟩)).symm⟩

private lemma swarmW10_exists_pairwise_disjoint_ball_radii {X : Type*} [MetricSpace X]
    {S : Set X} (hS_fin : S.Finite) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ r : S → ℝ, (∀ a, 0 < r a) ∧ (∀ a, r a ≤ r₀) ∧
      Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
  classical
  have : Fintype S := hS_fin.fintype
  let r : S → ℝ := fun a =>
    let others : Finset S := Finset.univ.filter fun b => b ≠ a
    if h : others.Nonempty then min r₀ ((others.inf' h fun b => dist a.1 b.1) / 3) else r₀
  refine ⟨r, fun a => ?_, fun a => ?_, fun a b hab => ?_⟩
  · dsimp only [r]; split_ifs with h
    · exact lt_min hr₀ (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb =>
        dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)) (by norm_num))
    · exact hr₀
  · dsimp only [r]; split_ifs; exact min_le_left _ _; exact le_rfl
  · dsimp only; rw [Set.disjoint_left]; intro z hza hzb
    have ha_mem : b ∈ Finset.univ.filter fun c : S => c ≠ a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    have hb_mem : a ∈ Finset.univ.filter fun c : S => c ≠ b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hra : r a ≤ dist a.1 b.1 / 3 := by
      dsimp only [r]; rw [dite_eq_left ⟨b, ha_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
    have hrb : r b ≤ dist b.1 a.1 / 3 := by
      dsimp only [r]; rw [dite_eq_left ⟨a, hb_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
    have hda : dist z a.1 < r a := Metric.mem_ball.mp hza
    have hdb : dist z b.1 < r b := Metric.mem_ball.mp hzb
    have htri := dist_triangle a.1 z b.1
    rw [dist_comm a.1 z] at htri; rw [dist_comm b.1 a.1] at hrb
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
    linarith

private lemma swarmW10_equiv_of_local_unique_boxes_in {X : Type*} {S S' : Set X} {sgn sgn' : X → ℤ}
    (U : S → Set X) (hU_pw : Pairwise fun a b => Disjoint (U a) (U b))
    (hcov : S' ⊆ ⋃ a : S, U a)
    (huniq : ∀ a : S, ∃ y, y ∈ U a ∧ y ∈ S' ∧ sgn' y = sgn a.1 ∧ ∀ z ∈ U a, z ∈ S' → z = y) :
    ∃ e : S ≃ S', (∀ a : S, (e a).1 ∈ U a) ∧ (∀ a : S, sgn' (e a).1 = sgn a.1) := by
  classical
  choose f hfU hfS' hfsgn hfuniq using huniq
  choose g hgU using fun y : S' => mem_iUnion.mp (hcov y.2)
  let e : S ≃ S' :=
    { toFun := fun a => ⟨f a, hfS' a⟩
      invFun := g
      left_inv := fun a => by
        by_contra hne
        exact Set.disjoint_left.mp (hU_pw hne) (hgU ⟨f a, hfS' a⟩) (hfU a)
      right_inv := fun y => Subtype.ext (hfuniq (g y) y.1 (hgU y) y.2).symm }
  exact ⟨e, hfU, hfsgn⟩

private lemma swarmW10_finset_fold_min_pos {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s : Finset α, 0 < s.fold min ε₀ f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hε₀
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact h Finset.univ
  · have h : ∀ s : Finset α, s.fold min ε₀ f ≤ ε₀ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact h Finset.univ
  · intro i
    have h : ∀ s : Finset α, i ∈ s → s.fold min ε₀ f ≤ f i := fun s => by
      induction s using Finset.induction with
      | empty => intro hi; exact (Finset.notMem_empty _ hi).elim
      | insert a s _ ih =>
        intro hi; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih his)
    exact h Finset.univ (Finset.mem_univ i)

omit [SecondCountableTopology M] in
private lemma swarmW10_twoSphere_constPushoff_local
    (orient : SmoothOrientation4D M) (G₁ G₂ : CInfFramedSphere M K)
    (p : SphereS2 × SphereS2) (hpEq : G₁.core p.1 = G₂.core p.2)
    (htr : manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1) (sphereLocalCoreMap4D G₂ p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧ ε_p ≤ 1 / 4 ∧
      ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε_p → ‖v₂.1‖ < ε_p →
        ∃ q : SphereS2 × SphereS2,
          q ∈ Metric.ball p r_box ∧
          G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2 ∧
          manifoldTransverseSign4D orient
            (fun u => G₁.extMap (sphereLocalParam4D q.1 u, v₁.1))
            (fun u => G₂.extMap (sphereLocalParam4D q.2 u, v₂.1))
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
          manifoldTransverseSign4D orient
            (sphereLocalCoreMap4D G₁ p.1) (sphereLocalCoreMap4D G₂ p.2)
            (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ∧
          ∀ q' ∈ Metric.ball p r_box,
            G₁.parallelPushoff v₁ q'.1 = G₂.parallelPushoff v₂ q'.2 → q' = q := by
  obtain ⟨hhemi1_cd, hhemi1_S2, hgood1_open, hp1_good, hinv1_cont, hhemi1_inv, hinv1_hemi, hsgn1_hemi⟩ :=
    swarmW10_sphere_local_chart_neighborhood p.1
  set hemi₁ : Euc 2 → Euc 3 := if 0 ≤ p.1.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  set invH₁ : SphereS2 → Euc 2 := if 0 ≤ p.1.1 2 then sphereUPlus else sphereUMinus
  set good₁ : Set SphereS2 := if 0 ≤ p.1.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  obtain ⟨hhemi2_cd, hhemi2_S2, hgood2_open, hp2_good, hinv2_cont, hhemi2_inv, hinv2_hemi, hsgn2_hemi⟩ :=
    swarmW10_sphere_local_chart_neighborhood p.2
  set hemi₂ : Euc 2 → Euc 3 := if 0 ≤ p.2.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  set invH₂ : SphereS2 → Euc 2 := if 0 ≤ p.2.1 2 then sphereUPlus else sphereUMinus
  set good₂ : Set SphereS2 := if 0 ≤ p.2.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  let F₁ : Euc4 → M := fun z => G₁.extMap (hemi₁ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F₂ : Euc4 → M := fun z => G₂.extMap (hemi₂ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hF₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁ :=
    G₁.contMDiff_extMap.comp
      ((hhemi1_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₂ :=
    G₂.contMDiff_extMap.comp
      ((hhemi2_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₁_core : (fun u => F₁ (euc2ProdToEuc4 (u, 0))) = fun u => G₁.extMap (hemi₁ u, 0) := by
    funext u; simp [F₁, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF₂_core : (fun v => F₂ (euc2ProdToEuc4 (v, 0))) = fun v => G₂.extMap (hemi₂ v, 0) := by
    funext v; simp [F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEq0 : F₁ (euc2ProdToEuc4 (invH₁ p.1, 0)) = F₂ (euc2ProdToEuc4 (invH₂ p.2, 0)) := by
    rw [congrFun hF₁_core (invH₁ p.1), congrFun hF₂_core (invH₂ p.2),
      hhemi1_inv p.1 hp1_good, hhemi2_inv p.2 hp2_good,
      G₁.extMap_eq p.1 ⟨0, mem_closedBall_self zero_le_one⟩,
      G₂.extMap_eq p.2 ⟨0, mem_closedBall_self zero_le_one⟩]; exact hpEq
  have hsgn_pair : ∀ (Ga Gb : CInfFramedSphere M K) (y₁ y₂ : SphereS2),
      y₁ ∈ good₁ → y₂ ∈ good₂ → Ga.core y₁ = Gb.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D Ga y₁) (sphereLocalCoreMap4D Gb y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) =
      manifoldTransverseSign4D orient (fun u => Ga.extMap (hemi₁ u, 0)) (fun v => Gb.extMap (hemi₂ v, 0))
        (invH₁ y₁) (invH₂ y₂) := fun Ga Gb y₁ y₂ hy₁ hy₂ hEq => by
    have hGa_loc : sphereLocalCoreMap4D Ga y₁ (sphereLocalCoord4D y₁) = Ga.core y₁ := by
      unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D y₁]
      exact Ga.extMap_eq y₁ ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hsgn2_hemi orient Gb (sphereLocalCoreMap4D Ga y₁) (sphereLocalCoord4D y₁) y₂ hy₂ (hGa_loc.trans hEq)]
    have hGb_h2 : Gb.extMap (hemi₂ (invH₂ y₂), 0) = Gb.core y₂ := by
      rw [hhemi2_inv y₂ hy₂]; exact Gb.extMap_eq y₂ ⟨0, mem_closedBall_self zero_le_one⟩
    rw [← manifoldTransverseSign4D_swap orient (hGa_loc.trans (hEq.trans hGb_h2.symm))]
    rw [hsgn1_hemi orient Ga (fun v => Gb.extMap (hemi₂ v, 0)) (invH₂ y₂) y₁ hy₁ (hGb_h2.trans hEq.symm)]
    have hGa_h1 : Ga.extMap (hemi₁ (invH₁ y₁), 0) = Ga.core y₁ := by
      rw [hhemi1_inv y₁ hy₁]; exact Ga.extMap_eq y₁ ⟨0, mem_closedBall_self zero_le_one⟩
    exact manifoldTransverseSign4D_swap orient (hGa_h1.trans (hEq.trans hGb_h2.symm))
  have hsgn0_eq : manifoldTransverseSign4D orient
        (fun u => F₁ (euc2ProdToEuc4 (u, 0))) (fun v => F₂ (euc2ProdToEuc4 (v, 0)))
        (invH₁ p.1) (invH₂ p.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1) (sphereLocalCoreMap4D G₂ p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) := by
    rw [hF₁_core, hF₂_core]; exact (hsgn_pair G₁ G₂ p.1 p.2 hp1_good hp2_good hpEq).symm
  obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
      hF₁ hF₂ hEq0 (by rw [hsgn0_eq]; exact htr)
  obtain ⟨r_g1, hr_g1_pos, hr_g1_sub⟩ := Metric.isOpen_iff.mp hgood1_open p.1 hp1_good
  obtain ⟨r_g2, hr_g2_pos, hr_g2_sub⟩ := Metric.isOpen_iff.mp hgood2_open p.2 hp2_good
  obtain ⟨r_i1, hr_i1_pos, hr_i1_sub⟩ := Metric.continuousAt_iff.mp
    (hinv1_cont.continuousAt (hgood1_open.mem_nhds hp1_good)) ρ_st hρ_st
  obtain ⟨r_i2, hr_i2_pos, hr_i2_sub⟩ := Metric.continuousAt_iff.mp
    (hinv2_cont.continuousAt (hgood2_open.mem_nhds hp2_good)) ρ_st hρ_st
  let r_box : ℝ := min δ (min (min r_g1 r_g2) (min r_i1 r_i2))
  have hr_box_pos : 0 < r_box := lt_min hδ (lt_min (lt_min hr_g1_pos hr_g2_pos) (lt_min hr_i1_pos hr_i2_pos))
  have hr_box_le_rg1 : r_box ≤ r_g1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_box_le_rg2 : r_box ≤ r_g2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_box_le_ri1 : r_box ≤ r_i1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_box_le_ri2 : r_box ≤ r_i2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let W_euc : Set (Euc 2 × Euc 2) :=
    {u : Euc 2 | ‖hemi₁ u - p.1.1‖ < r_box} ×ˢ {v : Euc 2 | ‖hemi₂ v - p.2.1‖ < r_box}
  have hW_open : IsOpen W_euc :=
    (isOpen_lt (hhemi1_cd.continuous.sub continuous_const).norm continuous_const).prod
      (isOpen_lt (hhemi2_cd.continuous.sub continuous_const).norm continuous_const)
  let K_ann : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall (invH₁ p.1) ρ_st ×ˢ Metric.closedBall (invH₂ p.2) ρ_st) \ W_euc
  have hK_ann_ne : ∀ z ∈ K_ann, F₁ (euc2ProdToEuc4 (z.1, 0)) ≠ F₂ (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    obtain ⟨_, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
    have hzp : z = (invH₁ p.1, invH₂ p.2) :=
      (huniq0 z hz.1.1 hz.1.2 hEqz).trans
        (huniq0 (invH₁ p.1, invH₂ p.2) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
    apply hz.2; rw [hzp]
    exact ⟨by change ‖hemi₁ (invH₁ p.1) - p.1.1‖ < r_box; rw [hhemi1_inv p.1 hp1_good, sub_self, norm_zero]; exact hr_box_pos,
           by change ‖hemi₂ (invH₂ p.2) - p.2.1‖ < r_box; rw [hhemi2_inv p.2 hp2_good, sub_self, norm_zero]; exact hr_box_pos⟩
  obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmW10_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : Euc 2 × Euc 2 => F₁ (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => F₂ (euc2ProdToEuc4 zv))
    (hF₁.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    (hF₂.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff hW_open) hK_ann_ne
  let ε_p : ℝ := min (1 / 4) (min ε_st ε_ann)
  refine ⟨r_box, ε_p, hr_box_pos, min_le_left _ _, lt_min (by norm_num) (lt_min hε_st hε_ann_pos), min_le_left _ _,
    fun v₁ v₂ hv₁ hv₂ => ?_⟩
  have hv₁_q : ‖v₁.1‖ ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hv₁ (min_le_left _ _))
  have hv₂_q : ‖v₂.1‖ ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hv₂ (min_le_left _ _))
  have hv₁_st : ‖v₁.1‖ < ε_st := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_left _ _))
  have hv₂_st : ‖v₂.1‖ < ε_st := lt_of_lt_of_le hv₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hv₁_ann : ‖v₁.1‖ < ε_ann := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_right _ _))
  have hv₂_ann : ‖v₂.1‖ < ε_ann := lt_of_lt_of_le hv₂ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
    hstab (fun _ => v₁.1) (fun _ => v₂.1) contDiff_const contDiff_const
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv₁_st, hε_st⟩)
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv₂_st, hε_st⟩)
  have huv_W : uv ∈ W_euc := by
    by_contra hnotW
    exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
      v₁.1 v₂.1 hv₁_ann hv₂_ann huv_Eq
  let q : SphereS2 × SphereS2 := (⟨hemi₁ uv.1, hhemi1_S2 uv.1⟩, ⟨hemi₂ uv.2, hhemi2_S2 uv.2⟩)
  have hq_ball : q ∈ Metric.ball p r_box := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
           by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
  let Ga := swarmW10ConstPushSphere G₁ v₁ hv₁_q
  let Gb := swarmW10ConstPushSphere G₂ v₂ hv₂_q
  have hq_Eq : G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2 := by
    change G₁.framing (q.1, v₁) = G₂.framing (q.2, v₂)
    rw [← G₁.extMap_eq q.1 v₁, ← G₂.extMap_eq q.2 v₂]
    simpa [F₁, F₂, q, euc4ToEuc2Prod_euc2ProdToEuc4] using huv_Eq
  have hq1_good : q.1 ∈ good₁ :=
    hr_g1_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using huv_W.1) hr_box_le_rg1)
  have hq2_good : q.2 ∈ good₂ :=
    hr_g2_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using huv_W.2) hr_box_le_rg2)
  have hGa_loc : sphereLocalCoreMap4D Ga q.1 = fun u => G₁.extMap (sphereLocalParam4D q.1 u, v₁.1) := by
    funext u; exact swarmW10_constPushSphere_extMap_zero G₁ v₁ hv₁_q _
  have hGb_loc : sphereLocalCoreMap4D Gb q.2 = fun u => G₂.extMap (sphereLocalParam4D q.2 u, v₂.1) := by
    funext u; exact swarmW10_constPushSphere_extMap_zero G₂ v₂ hv₂_q _
  have hq_sgn : manifoldTransverseSign4D orient
        (fun u => G₁.extMap (sphereLocalParam4D q.1 u, v₁.1))
        (fun u => G₂.extMap (sphereLocalParam4D q.2 u, v₂.1))
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1) (sphereLocalCoreMap4D G₂ p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) := by
    rw [← hGa_loc, ← hGb_loc,
      hsgn_pair Ga Gb q.1 q.2 hq1_good hq2_good (by rw [swarmW10_constPushSphere_core, swarmW10_constPushSphere_core]; exact hq_Eq),
      hinv1_hemi uv.1, hinv2_hemi uv.2]
    have h1 : (fun u => Ga.extMap (hemi₁ u, 0)) = fun u => F₁ (euc2ProdToEuc4 (u, v₁.1)) := by
      funext u
      rw [show Ga.extMap (hemi₁ u, 0) = G₁.extMap (hemi₁ u, v₁.1) from
        swarmW10_constPushSphere_extMap_zero G₁ v₁ hv₁_q _]
      simp [F₁, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (fun v => Gb.extMap (hemi₂ v, 0)) = fun v => F₂ (euc2ProdToEuc4 (v, v₂.1)) := by
      funext v
      rw [show Gb.extMap (hemi₂ v, 0) = G₂.extMap (hemi₂ v, v₂.1) from
        swarmW10_constPushSphere_extMap_zero G₂ v₂ hv₂_q _]
      simp [F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, h2, ← hsgn0_eq]; exact huv_sgn
  refine ⟨q, hq_ball, hq_Eq, hq_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
  have hq'1_d : dist q'.1 p.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
  have hq'2_d : dist q'.2 p.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
  have hq'1_good : q'.1 ∈ good₁ := hr_g1_sub (lt_of_lt_of_le hq'1_d hr_box_le_rg1)
  have hq'2_good : q'.2 ∈ good₂ := hr_g2_sub (lt_of_lt_of_le hq'2_d hr_box_le_rg2)
  have hq'_eEq : F₁ (euc2ProdToEuc4 (invH₁ q'.1, v₁.1)) = F₂ (euc2ProdToEuc4 (invH₂ q'.2, v₂.1)) := by
    simp only [F₁, F₂, euc4ToEuc2Prod_euc2ProdToEuc4, hhemi1_inv q'.1 hq'1_good, hhemi2_inv q'.2 hq'2_good]
    rw [G₁.extMap_eq q'.1 v₁, G₂.extMap_eq q'.2 v₂]; exact hq'_Eq
  have hpair_eq := huv_uniq (invH₁ q'.1, invH₂ q'.2)
    (Metric.ball_subset_closedBall (hr_i1_sub (lt_of_lt_of_le hq'1_d hr_box_le_ri1)))
    (Metric.ball_subset_closedBall (hr_i2_sub (lt_of_lt_of_le hq'2_d hr_box_le_ri2))) hq'_eEq
  exact Prod.ext
    (Subtype.ext (by change q'.1.1 = hemi₁ uv.1; rw [← congrArg Prod.fst hpair_eq, hhemi1_inv q'.1 hq'1_good]))
    (Subtype.ext (by change q'.2.1 = hemi₂ uv.2; rw [← congrArg Prod.snd hpair_eq, hhemi2_inv q'.2 hq'2_good]))

omit [SecondCountableTopology M] in
/-- **Simultaneous Two-Sphere Constant-Offset Stability (Distinct Spheres `G₁, G₂`) with Arbitrary Proximity**:
If `G₁, G₂` meet transversely everywhere, then for ANY `δ_pt > 0`, there exists `ε ∈ (0, 1/4]` such that
for ALL constant pushoff offsets `v₁, v₂ : ClosedD2` with `‖v₁.1‖ < ε` and `‖v₂.1‖ < ε`:
there is a sign-preserving bijection `e : {p | G₁ p.1 = G₂ p.2} ≃ {q | G₁_v₁ q.1 = G₂_v₂ q.2}`
satisfying `dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt`! -/
theorem swarmW10_twoSphere_constPushoff_stability_ne
    (orient : SmoothOrientation4D M)
    (G₁ G₂ : CInfFramedSphere M K)
    (htransv : ∀ (y₁ y₂ : SphereS2), G₁.core y₁ = G₂.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    {δ_pt : ℝ} (hδ_pos : 0 < δ_pt) :
    let S := {p : SphereS2 × SphereS2 | G₁.core p.1 = G₂.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε → ‖v₂.1‖ < ε →
        ∃ e : S ≃ {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D orient
              (fun u => G₁.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => G₂.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
  classical
  intro S
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hS_cpt : IsCompact S :=
    (isClosed_eq (G₁.core.continuous.comp continuous_fst) (G₂.core.continuous.comp continuous_snd)).isCompact
  have hS_fin : S.Finite := by
    refine swarmW10_finite_of_isCompact_isolated hS_cpt fun p hp => ?_
    obtain ⟨r_b, ε_b, hr_b_pos, _, hε_b_pos, _, hspec⟩ :=
      swarmW10_twoSphere_constPushoff_local orient G₁ G₂ p hp (htransv p.1 p.2 hp) zero_lt_one
    refine ⟨Metric.ball p r_b, Metric.isOpen_ball, Metric.mem_ball_self hr_b_pos, ?_⟩
    rintro q ⟨hq_ball, hqS⟩
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨q₀, _, _, _, huniq⟩ := hspec z0 z0 (by simpa [z0] using hε_b_pos) (by simpa [z0] using hε_b_pos)
    exact Set.mem_singleton_iff.mpr
      ((huniq q hq_ball hqS).trans (huniq p (Metric.mem_ball_self hr_b_pos) hp).symm)
  obtain ⟨δ_d, hδ_d_pos, hδ_d_le, hδ_d_pw⟩ := swarmW10_exists_pairwise_disjoint_ball_radii hS_fin δ_pt hδ_pos
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hε_p_le hloc_spec using fun p : S =>
    swarmW10_twoSphere_constPushoff_local orient G₁ G₂ p.1 p.2 (htransv p.1.1 p.1.2 p.2) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  let K_rest : Set (SphereS2 × SphereS2) := (⋃ p : S, Metric.ball p.1 (r_d p))ᶜ
  have hK_rest_ne : ∀ z ∈ K_rest, G₁.extMap (z.1.1, 0) ≠ G₂.extMap (z.2.1, 0) := by
    intro z hz hEq
    have hzS : z ∈ S := by
      rw [G₁.extMap_eq z.1 ⟨0, mem_closedBall_self zero_le_one⟩,
          G₂.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq; exact hEq
    exact hz (mem_iUnion.mpr ⟨⟨z, hzS⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzS⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmW10_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : SphereS2 × Euc 2 => G₁.extMap (zv.1.1, zv.2))
    (F₂ := fun zv : SphereS2 × Euc 2 => G₂.extMap (zv.1.1, zv.2))
    (G₁.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (G₂.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl.isCompact hK_rest_ne
  let _ : Fintype S := hS_fin.fintype
  let ε : ℝ := Finset.univ.fold min (min (1 / 4) ε_rest) ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ :=
    swarmW10_finset_fold_min_pos (min (1 / 4) ε_rest) ε_p (lt_min (by norm_num) hε_rest_pos) hε_p_pos
  have hε_le_q : ε ≤ 1 / 4 := hε_le_base.trans (min_le_left _ _)
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans (min_le_right _ _)
  refine ⟨hS_fin, ε, hε_pos, hε_le_q, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  have hcov : {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2} ⊆
      ⋃ p : S, Metric.ball p.1 (r_d p) := by
    intro q hq; by_contra hnot
    have hEq' : G₁.extMap (q.1.1, v₁.1) = G₂.extMap (q.2.1, v₂.1) := by
      rw [G₁.extMap_eq q.1 v₁, G₂.extMap_eq q.2 v₂]; exact hq
    exact hε_rest_spec q hnot v₁.1 v₂.1 (lt_of_lt_of_le hv₁ hε_le_rest) (lt_of_lt_of_le hv₂ hε_le_rest) hEq'
  obtain ⟨e, he_in, he_sgn⟩ := swarmW10_equiv_of_local_unique_boxes_in
    (sgn := fun p : SphereS2 × SphereS2 =>
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1) (sphereLocalCoreMap4D G₂ p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
    (sgn' := fun q : SphereS2 × SphereS2 =>
      manifoldTransverseSign4D orient
        (fun u => G₁.extMap (sphereLocalParam4D q.1 u, v₁.1))
        (fun u => G₂.extMap (sphereLocalParam4D q.2 u, v₂.1))
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))
    (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov
    (fun p => hloc_spec p v₁ v₂ (lt_of_lt_of_le hv₁ (hε_le_p p)) (lt_of_lt_of_le hv₂ (hε_le_p p)))
  refine ⟨e, fun p => ?_, he_sgn⟩
  have hlt : dist (e p).1 p.1 < δ_pt := lt_of_lt_of_le (Metric.mem_ball.mp (he_in p)) ((hr_d_le p).trans (hδ_d_le p))
  exact max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt)

omit [SecondCountableTopology M] in
/-- **Simultaneous Same-Sphere Constant-Offset Stability (`G_v₁` vs `G_v₂`, covering BOTH `v₁ ≠ v₂`
and `v₁ = v₂` off-diagonal!) with Arbitrary Proximity `δ_pt > 0`**. -/
theorem swarmW10_twoSphere_constPushoff_stability_same
    (orient : SmoothOrientation4D M)
    (G : CInfFramedSphere M K)
    (htransv : ∀ (y₁ y₂ : SphereS2), y₁ ≠ y₂ → G.core y₁ = G.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y₁) (sphereLocalCoreMap4D G y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    {δ_pt : ℝ} (hδ_pos : 0 < δ_pt) :
    let S := {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε → ‖v₂.1‖ < ε → v₁ ≠ v₂ →
        ∃ e : S ≃ {q : SphereS2 × SphereS2 | G.parallelPushoff v₁ q.1 = G.parallelPushoff v₂ q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D orient
              (fun u => G.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => G.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ε →
        ∃ e : S ≃ {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D orient
              (fun u => G.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
              (fun u => G.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
  classical
  intro S
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨δ_inj, ε_inj, hδ_inj_pos, hε_inj_pos, _, hinj⟩ := sphere_framing_uniform_local_inj G
  have hS_sep : ∀ p ∈ S, δ_inj ≤ ‖(p.1 : Euc 3) - (p.2 : Euc 3)‖ := fun p hp => by
    by_contra hlt
    exact hinj p.1 p.2 0 0 (not_le.mp hlt) (by simpa using hε_inj_pos) (by simpa using hε_inj_pos)
      (Or.inl hp.1) (by rw [G.extMap_eq p.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        G.extMap_eq p.2 ⟨0, mem_closedBall_self zero_le_one⟩]; exact hp.2)
  have hS_cpt : IsCompact S := by
    have hS_eq : S = {p : SphereS2 × SphereS2 | δ_inj ≤ ‖(p.1 : Euc 3) - (p.2 : Euc 3)‖ ∧ G.core p.1 = G.core p.2} := by
      ext p; constructor
      · intro hp; exact ⟨hS_sep p hp, hp.2⟩
      · rintro ⟨hge, hEq⟩; exact ⟨fun h => by rw [h, sub_self, norm_zero] at hge; linarith, hEq⟩
    rw [hS_eq]
    exact (IsClosed.inter (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm)
      (isClosed_eq (G.core.continuous.comp continuous_fst) (G.core.continuous.comp continuous_snd))).isCompact
  have hS_fin : S.Finite := by
    refine swarmW10_finite_of_isCompact_isolated hS_cpt fun p hp => ?_
    obtain ⟨r_b, ε_b, hr_b_pos, _, hε_b_pos, _, hspec⟩ :=
      swarmW10_twoSphere_constPushoff_local orient G G p hp.2 (htransv p.1 p.2 hp.1 hp.2) zero_lt_one
    refine ⟨Metric.ball p r_b, Metric.isOpen_ball, Metric.mem_ball_self hr_b_pos, ?_⟩
    rintro q ⟨hq_ball, hqS⟩
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨_, _, _, _, huniq⟩ := hspec z0 z0 (by simpa [z0] using hε_b_pos) (by simpa [z0] using hε_b_pos)
    exact Set.mem_singleton_iff.mpr
      ((huniq q hq_ball hqS.2).trans (huniq p (Metric.mem_ball_self hr_b_pos) hp.2).symm)
  obtain ⟨δ_d, hδ_d_pos, hδ_d_le, hδ_d_pw⟩ :=
    swarmW10_exists_pairwise_disjoint_ball_radii hS_fin (min δ_pt (δ_inj / 3)) (lt_min hδ_pos (by linarith))
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hε_p_le hloc_spec using fun p : S =>
    swarmW10_twoSphere_constPushoff_local orient G G p.1 p.2.2 (htransv p.1.1 p.1.2 p.2.1 p.2.2) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  have hr_d_ne : ∀ (p : S) (q : SphereS2 × SphereS2), q ∈ Metric.ball p.1 (r_d p) → q.1 ≠ q.2 := by
    intro p q hq heq
    have hlt := lt_of_lt_of_le (Metric.mem_ball.mp hq) ((hr_d_le p).trans ((hδ_d_le p).trans (min_le_right _ _)))
    have h1 : dist q.1 p.1.1 < δ_inj / 3 := (max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt)).1
    have h2 : dist q.2 p.1.2 < δ_inj / 3 := (max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt)).2
    have hsep : δ_inj ≤ dist p.1.1 p.1.2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hS_sep p.1 p.2
    have htri := dist_triangle p.1.1 q.1 p.1.2
    rw [dist_comm p.1.1 q.1, heq] at htri; rw [heq] at h1; linarith
  let K_rest : Set (SphereS2 × SphereS2) :=
    {z : SphereS2 × SphereS2 | δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖} \ (⋃ p : S, Metric.ball p.1 (r_d p))
  have hK_rest_cpt : IsCompact K_rest :=
    (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm).isCompact.diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK_rest_ne : ∀ z ∈ K_rest, G.extMap (z.1.1, 0) ≠ G.extMap (z.2.1, 0) := by
    intro z hz hEq
    have hne : z.1 ≠ z.2 := fun h => by
      have hge : δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖ := hz.1
      rw [h, sub_self, norm_zero] at hge; linarith
    have hzS : z ∈ S := ⟨hne, by
      rw [G.extMap_eq z.1 ⟨0, mem_closedBall_self zero_le_one⟩,
          G.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq; exact hEq⟩
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hzS⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzS⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmW10_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : SphereS2 × Euc 2 => G.extMap (zv.1.1, zv.2))
    (F₂ := fun zv : SphereS2 × Euc 2 => G.extMap (zv.1.1, zv.2))
    (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hK_rest_cpt hK_rest_ne
  let _ : Fintype S := hS_fin.fintype
  let ε : ℝ := Finset.univ.fold min (min (1 / 4) (min ε_rest ε_inj)) ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ := swarmW10_finset_fold_min_pos
    (min (1 / 4) (min ε_rest ε_inj)) ε_p (lt_min (by norm_num) (lt_min hε_rest_pos hε_inj_pos)) hε_p_pos
  have hε_le_q : ε ≤ 1 / 4 := hε_le_base.trans (min_le_left _ _)
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_inj : ε ≤ ε_inj := hε_le_base.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hS_fin, ε, hε_pos, hε_le_q, ?_, ?_⟩
  · intro v₁ v₂ hv₁ hv₂ hne
    have hcov : {q : SphereS2 × SphereS2 | G.parallelPushoff v₁ q.1 = G.parallelPushoff v₂ q.2} ⊆
        ⋃ p : S, Metric.ball p.1 (r_d p) := by
      intro q hq; by_contra hnot
      have hEq' : G.extMap (q.1.1, v₁.1) = G.extMap (q.2.1, v₂.1) := by
        rw [G.extMap_eq q.1 v₁, G.extMap_eq q.2 v₂]; exact hq
      have hge : δ_inj ≤ ‖(q.1 : Euc 3) - (q.2 : Euc 3)‖ := by
        by_contra hlt
        exact hinj q.1 q.2 v₁.1 v₂.1 (not_le.mp hlt) (lt_of_lt_of_le hv₁ hε_le_inj)
          (lt_of_lt_of_le hv₂ hε_le_inj) (Or.inr (fun h => hne (Subtype.ext h))) hEq'
      exact hε_rest_spec q ⟨hge, hnot⟩ v₁.1 v₂.1 (lt_of_lt_of_le hv₁ hε_le_rest) (lt_of_lt_of_le hv₂ hε_le_rest) hEq'
    obtain ⟨e, he_in, he_sgn⟩ := swarmW10_equiv_of_local_unique_boxes_in
      (sgn := fun p : SphereS2 × SphereS2 =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1) (sphereLocalCoreMap4D G p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
      (sgn' := fun q : SphereS2 × SphereS2 =>
        manifoldTransverseSign4D orient
          (fun u => G.extMap (sphereLocalParam4D q.1 u, v₁.1))
          (fun u => G.extMap (sphereLocalParam4D q.2 u, v₂.1))
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))
      (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov
      (fun p => hloc_spec p v₁ v₂ (lt_of_lt_of_le hv₁ (hε_le_p p)) (lt_of_lt_of_le hv₂ (hε_le_p p)))
    refine ⟨e, fun p => ?_, he_sgn⟩
    have hlt := lt_of_lt_of_le (Metric.mem_ball.mp (he_in p))
      ((hr_d_le p).trans ((hδ_d_le p).trans (min_le_left _ _)))
    exact max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt)
  · intro v hv
    have hcov : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2} ⊆
        ⋃ p : S, Metric.ball p.1 (r_d p) := by
      intro q hq; by_contra hnot
      have hEq' : G.extMap (q.1.1, v.1) = G.extMap (q.2.1, v.1) := by
        rw [G.extMap_eq q.1 v, G.extMap_eq q.2 v]; exact hq.2
      have hge : δ_inj ≤ ‖(q.1 : Euc 3) - (q.2 : Euc 3)‖ := by
        by_contra hlt
        exact hinj q.1 q.2 v.1 v.1 (not_le.mp hlt) (lt_of_lt_of_le hv hε_le_inj)
          (lt_of_lt_of_le hv hε_le_inj) (Or.inl hq.1) hEq'
      exact hε_rest_spec q ⟨hge, hnot⟩ v.1 v.1 (lt_of_lt_of_le hv hε_le_rest) (lt_of_lt_of_le hv hε_le_rest) hEq'
    obtain ⟨e, he_in, he_sgn⟩ := swarmW10_equiv_of_local_unique_boxes_in
      (sgn := fun p : SphereS2 × SphereS2 =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1) (sphereLocalCoreMap4D G p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
      (sgn' := fun q : SphereS2 × SphereS2 =>
        manifoldTransverseSign4D orient
          (fun u => G.extMap (sphereLocalParam4D q.1 u, v.1))
          (fun u => G.extMap (sphereLocalParam4D q.2 u, v.1))
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))
      (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov
      (fun p => by
        obtain ⟨q, hq_ball, hq_Eq, hq_sgn, hq_uniq⟩ :=
          hloc_spec p v v (lt_of_lt_of_le hv (hε_le_p p)) (lt_of_lt_of_le hv (hε_le_p p))
        exact ⟨q, hq_ball, ⟨hr_d_ne p q hq_ball, hq_Eq⟩, hq_sgn, fun z hz hzS => hq_uniq z hz hzS.2⟩)
    refine ⟨e, fun p => ?_, he_sgn⟩
    have hlt := lt_of_lt_of_le (Metric.mem_ball.mp (he_in p))
      ((hr_d_le p).trans ((hδ_d_le p).trans (min_le_left _ _)))
    exact max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt)

end PushoffStabilityAndCollarHomotopy

end Poincare4DModern.Core
