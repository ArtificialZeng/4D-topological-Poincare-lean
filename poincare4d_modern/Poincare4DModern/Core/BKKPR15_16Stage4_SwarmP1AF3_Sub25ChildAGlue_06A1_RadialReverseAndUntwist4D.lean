import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 06A1: 2D Radial Reversal & Stage-A' Fiber Untwist
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A1_RadialReverseAndUntwist4D`)

Provides two clean Euclidean building blocks for the seam bridge:
1. `sub25ChildAGlue_radialReverse2D_regular`: smooth, `fderiv`-bijective, globally injective radial
   reversal mapping `{u : Euc 2 | 1 ≤ ‖u‖ ≤ 3/2}` onto `{v : Euc 2 | r_lo ≤ ‖v‖ ≤ r_hi}` with
   `‖u‖ = 1 ↦ r_hi • û` and `‖u‖ = 3/2 ↦ r_lo • û`.
2. `sub25ChildAGlue_fiberUntwist4D`: Stage-A' block-upper-triangular null-homotopy untwist on
   `r ∈ [r_mid, r_mid₂]` connecting `(T₁(q_ex, 0) + δ_tor • A_T(q_ex, 0) (L w), r_mid₂ • û)` at
   `‖u‖ = 1` smoothly and regularly to `(T₁(q_ex, r_mid • û) + δ_tor • A_T(q_ex, r_mid • û) (L w), r_mid • û)`
   at `‖u‖ = 3/2`, eliminating any `v`-dependence winding obstruction before Phase BC.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: 2D Radial Reversal Diffeomorphism -/

section RadialReverse2D

/-- Linear radial reversal map `u ↦ ((r_hi - 2 (r_hi - r_lo) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
def sub25ChildAGlue_radialRev2D (r_lo r_hi : ℝ) (u : Euc 2) : Euc 2 :=
  ((r_hi - 2 * (r_hi - r_lo) * (‖u‖ - 1)) / ‖u‖) • u

lemma sub25ChildAGlue_radialRev2D_norm {r_lo r_hi : ℝ} (_hrlo : 0 < r_lo) (hlt : r_lo < r_hi)
    {u : Euc 2} (hu1 : 0 < ‖u‖) (hu_hi : ‖u‖ < 1 + r_hi / (2 * (r_hi - r_lo))) :
    ‖sub25ChildAGlue_radialRev2D r_lo r_hi u‖ = r_hi - 2 * (r_hi - r_lo) * (‖u‖ - 1) := by
  have hΔ : 0 < 2 * (r_hi - r_lo) := by linarith
  have hnum_pos : 0 < r_hi - 2 * (r_hi - r_lo) * (‖u‖ - 1) := by
    have h1 := (lt_div_iff₀ hΔ).mp (show ‖u‖ - 1 < r_hi / (2 * (r_hi - r_lo)) by linarith)
    linarith
  unfold sub25ChildAGlue_radialRev2D
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum_pos.le hu1.le), div_mul_cancel₀ _ hu1.ne']

lemma sub25ChildAGlue_radialRev2D_inner {r_lo r_hi : ℝ} (u : Euc 2) (hu : ‖u‖ = 1) :
    sub25ChildAGlue_radialRev2D r_lo r_hi u = r_hi • u := by
  simp [sub25ChildAGlue_radialRev2D, hu]

lemma sub25ChildAGlue_radialRev2D_outer {r_lo r_hi : ℝ} (u : Euc 2) (hu : ‖u‖ = 1) :
    sub25ChildAGlue_radialRev2D r_lo r_hi ((3 / 2 : ℝ) • u) = r_lo • u := by
  have hn : ‖(3 / 2 : ℝ) • u‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
  unfold sub25ChildAGlue_radialRev2D
  rw [hn, smul_smul]; congr 1; ring

/-- Smoothness, pointwise `fderiv`-bijectivity, and global injectivity of `sub25ChildAGlue_radialRev2D`. -/
theorem sub25ChildAGlue_radialReverse2D_regular {r_lo r_hi : ℝ} (hrlo : 0 < r_lo) (hlt : r_lo < r_hi) :
    let U : Set (Euc 2) := {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + r_hi / (2 * (r_hi - r_lo))}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ (sub25ChildAGlue_radialRev2D r_lo r_hi) U ∧
    (∀ u ∈ U, Function.Bijective (fderiv ℝ (sub25ChildAGlue_radialRev2D r_lo r_hi) u)) ∧
    Set.InjOn (sub25ChildAGlue_radialRev2D r_lo r_hi) U := by
  intro U
  have hΔ : 0 < 2 * (r_hi - r_lo) := by linarith
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu => by
    refine ⟨by linarith [hu.1], ?_⟩
    have hgt : (1 / 2 : ℝ) < r_hi / (2 * (r_hi - r_lo)) := by
      rw [lt_div_iff₀ hΔ]; linarith
    linarith [hu.2]
  have hcd : ContDiffOn ℝ ∞ (sub25ChildAGlue_radialRev2D r_lo r_hi) U := fun u hu => by
    have hu0 : u ≠ 0 := norm_pos_iff.mp hu.1
    have hnorm := (childBAnn_norm_euc2_fderiv_bound hu0).1
    have hnum : ContDiffAt ℝ ∞ (fun x : Euc 2 => r_hi - 2 * (r_hi - r_lo) * (‖x‖ - 1)) u :=
      contDiffAt_const.sub (contDiffAt_const.mul (hnorm.sub contDiffAt_const))
    exact ((hnum.div hnorm hu.1.ne').smul contDiffAt_id).contDiffWithinAt
  have hbij : ∀ u ∈ U, Function.Bijective (fderiv ℝ (sub25ChildAGlue_radialRev2D r_lo r_hi) u) := by
    intro u hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp hu.1
    have hu_pos : 0 < ‖u‖ := hu.1
    have hnum_pos : 0 < r_hi - 2 * (r_hi - r_lo) * (‖u‖ - 1) := by
      have h1 := (lt_div_iff₀ hΔ).mp (show ‖u‖ - 1 < r_hi / (2 * (r_hi - r_lo)) by linarith [hu.2])
      linarith
    let f : ℝ → ℝ := fun s => (r_hi - 2 * (r_hi - r_lo) * (s - 1)) / s
    let g : ℝ → ℝ := fun s => r_hi - 2 * (r_hi - r_lo) * (s - 1)
    have hf_d : HasDerivAt f (-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 2) ‖u‖ := by
      have hg_d : HasDerivAt g (-(2 * (r_hi - r_lo))) ‖u‖ :=
        ((hasDerivAt_const ‖u‖ r_hi).sub (((hasDerivAt_id ‖u‖).sub_const 1).const_mul (2 * (r_hi - r_lo)))).congr_deriv (by ring)
      exact (hg_d.div (hasDerivAt_id ‖u‖) hu_pos.ne').congr_deriv (by dsimp only [g, id]; ring)
    have hnorm_d : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        have h1 : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x := by
          funext x; exact (real_inner_self_eq_norm_sq x).symm
        rw [h1]; refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
        ext h; simp [real_inner_comm, two_smul]
      have hnorm_eq : (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) := by
        funext x; exact (Real.sqrt_sq (norm_nonneg x)).symm
      rw [hnorm_eq]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcomp_d : HasFDerivAt (fun x : Euc 2 => f ‖x‖)
        ((-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 2) • (‖u‖⁻¹ • innerSL ℝ u)) u :=
      hf_d.comp_hasFDerivAt u hnorm_d
    have hrev_d : HasFDerivAt (sub25ChildAGlue_radialRev2D r_lo r_hi)
        (((-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 2) • (‖u‖⁻¹ • innerSL ℝ u)).smulRight u +
          f ‖u‖ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      (hcomp_d.smul (hasFDerivAt_id u)).congr_fderiv (add_comm _ _)
    suffices hinj : Function.Injective (fderiv ℝ (sub25ChildAGlue_radialRev2D r_lo r_hi) u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [hrev_d.fderiv, injective_iff_map_eq_zero]
    intro h hh
    have h_eq : ((-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 3) * inner ℝ u h) • u + f ‖u‖ • h = 0 := by
      have h1 := hh
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1
      rw [← h1]; congr 2; field_simp [hu_pos.ne']
    -- Inner product with `u` kills `inner ℝ u h`:
    have hin0 : inner ℝ u (((-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 3) * inner ℝ u h) • u + f ‖u‖ • h) = 0 := by
      rw [h_eq, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hin0
    have hcoef : (-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 3) * ‖u‖ ^ 2 + f ‖u‖ = -(2 * (r_hi - r_lo)) := by
      dsimp only [f, g]; field_simp [hu_pos.ne']; ring
    have hin_zero : inner ℝ u h = 0 := by
      have hfac : ((-(2 * (r_hi - r_lo) * ‖u‖ + g ‖u‖) / ‖u‖ ^ 3) * ‖u‖ ^ 2 + f ‖u‖) * inner ℝ u h = 0 := by
        linarith
      rw [hcoef] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
    rw [hin_zero, mul_zero, zero_smul, zero_add] at h_eq
    have hf_pos : 0 < f ‖u‖ := div_pos hnum_pos hu_pos
    exact smul_eq_zero.mp h_eq |>.resolve_left hf_pos.ne'
  have hinj : Set.InjOn (sub25ChildAGlue_radialRev2D r_lo r_hi) U := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hn1 := sub25ChildAGlue_radialRev2D_norm hrlo hlt hu₁.1 hu₁.2
    have hn2 := sub25ChildAGlue_radialRev2D_norm hrlo hlt hu₂.1 hu₂.2
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
      have h := congrArg norm hEq; rw [hn1, hn2] at h; nlinarith only [h, hlt]
    have hnum_pos : 0 < r_hi - 2 * (r_hi - r_lo) * (‖u₁‖ - 1) := by
      have h1 := (lt_div_iff₀ hΔ).mp (show ‖u₁‖ - 1 < r_hi / (2 * (r_hi - r_lo)) by linarith [hu₁.2])
      linarith
    have hfac_pos : 0 < (r_hi - 2 * (r_hi - r_lo) * (‖u₁‖ - 1)) / ‖u₁‖ := div_pos hnum_pos hu₁.1
    unfold sub25ChildAGlue_radialRev2D at hEq
    rw [← hnorm_eq] at hEq
    exact smul_right_injective (Euc 2) hfac_pos.ne' hEq
  exact ⟨hU_open, hU_sub, hcd, hbij, hinj⟩

end RadialReverse2D

/-! ## Section 2: Stage-A' Null-Homotopy Fiber Untwist (`sub25ChildAGlue_fiberUntwist4D`) -/

section FiberUntwist4D

/-- **Stage-A' Block-Triangular Fiber Untwist (`sub25ChildAGlue_fiberUntwist4D`)**:
Smoothly untwists `v`-dependence of `(T₁(q_ex, ·), A_T(q_ex, ·))` along the radial drop `r_mid₂ → r_mid`,
matching Stage A at `‖u‖ = 1` and Phase BC at `‖u‖ = 3/2`. -/
theorem sub25ChildAGlue_fiberUntwist4D
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {q_ex : Euc 2} (hqex : q_ex ∈ Metric.closedBall p₀ Est.δ₀)
    (sgnL : Bool) {δ_tor r_mid r_mid₂ : ℝ}
    (hδtor : 0 < δ_tor) (hrmid : 1 < r_mid) (hr_lt : r_mid < r_mid₂) (hrmid₂_le : r_mid₂ ≤ 1 + Est.ε₀) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) =
          euc2ProdToEuc4
            (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, 0))) +
              δ_tor • ((s31cSeamAT T (euc2ProdToEuc4 (q_ex, 0))).comp (s31cSeamL sgnL)) q.1.2.1,
             r_mid₂ • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4
            (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
              δ_tor • ((s31cSeamAT T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))).comp (s31cSeamL sgnL)) q.1.2.1,
             r_mid • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        ‖(euc4ToEuc2Prod (Φ z)).1 - a‖ ≤
          2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid₂ - 1) ^ 2) + δ_tor * Est.M_T ∧
        r_mid ≤ ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧
        ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ r_mid₂ ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod (Φ z)).2‖ < r_mid₂) ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → r_mid < ‖(euc4ToEuc2Prod (Φ z)).2‖)) := by
  let Δ := r_mid₂ - r_mid
  have hΔ : 0 < Δ := sub_pos.mpr hr_lt
  obtain ⟨hχ_cd, hχ_01, hχ_1, hχ_0, _⟩ :=
    childBAnn_radialCutoff_props (r_a := r_mid + Δ / 4) (r_b := r_mid₂ - Δ / 4) (M_st := Est.M_st)
      (by linarith) (by dsimp only [Δ]; linarith) Est.hSbound (by linarith [Est.hS])
  let χ : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid + Δ / 4)) / (r_mid₂ - Δ / 4 - (r_mid + Δ / 4)))
  obtain ⟨hUrev_open, hUrev_sub, hrev_cd, hrev_bij, hrev_inj⟩ :=
    sub25ChildAGlue_radialReverse2D_regular (by linarith : (0 : ℝ) < r_mid) hr_lt
  let rev := sub25ChildAGlue_radialRev2D r_mid r_mid₂
  let U_rev : Set (Euc 2) := {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + r_mid₂ / (2 * (r_mid₂ - r_mid))}
  let U_2 : Set (Euc 2) := U_rev ∩ {u : Euc 2 | ‖rev u‖ < 1 + 2 * Est.ε₀}
  have hU2_open : IsOpen U_2 :=
    hrev_cd.continuousOn.norm.isOpen_inter_preimage hUrev_open isOpen_Iio
  have hU2_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U_2 := fun u hu => by
    have hru := hUrev_sub hu
    refine ⟨hru, ?_⟩
    change ‖rev u‖ < 1 + 2 * Est.ε₀
    dsimp only [rev]
    rw [sub25ChildAGlue_radialRev2D_norm (by linarith) hr_lt hru.1 hru.2]
    nlinarith only [hu.1, hr_lt, hrmid₂_le, Est.hε]
  -- Define `Φ(u, w) := (T₁(q_ex, χ(v) • v) + δ_tor • A_T(q_ex, χ(v) • v) (L w), v)` with `v = rev u`.
  let sc (v : Euc 2) : Euc4 := euc2ProdToEuc4 (q_ex, χ v • v)
  let Φ : Euc4 → Euc4 := fun z =>
    let v := rev (euc4FstCLM z)
    let w := euc4SndCLM z
    euc2ProdToEuc4 (euc4FstCLM (T (sc v)) + δ_tor • s31cSeamAT T (sc v) (s31cSeamL sgnL w), v)
  have hsc_W : ∀ u ∈ U_2, sc (rev u) ∈ W_t := fun u hu => by
    apply Est.hBox
    refine ⟨(q_ex, χ (rev u) • rev u), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqex,
      mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (hχ_01 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 _).2).trans (le_of_lt hu.2)
  let U_0 : Set Euc4 := euc4FstCLM ⁻¹' U_2
  have hU0_open : IsOpen U_0 := hU2_open.preimage euc4FstCLM.continuous
  have hU0_sub : cdx25B_annulus ⊆ U_0 := fun z hz => hU2_sub ⟨hz.1, hz.2.1⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_0 := by
    have hv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rev (euc4FstCLM z)) U_0 :=
      hrev_cd.comp euc4FstCLM.contDiff.contDiffOn fun z hz => hz.1
    have hsc_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => sc (rev (euc4FstCLM z))) U_0 :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk ((hχ_cd.comp_contDiffOn hv_cd).smul hv_cd))
    have hT_comp : ContDiffOn ℝ ∞ (fun z : Euc4 => T (sc (rev (euc4FstCLM z)))) U_0 :=
      hT_cd.comp hsc_cd fun z hz => hsc_W _ hz
    have hfdT_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (by simp)
    have hfd_comp : ContDiffOn ℝ ∞ (fun z : Euc4 => fderiv ℝ T (sc (rev (euc4FstCLM z)))) U_0 :=
      hfdT_cd.comp hsc_cd fun z hz => hsc_W _ hz
    have hLw_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => s31cSeamIn1 (s31cSeamL sgnL (euc4SndCLM z))) U_0 :=
      (s31cSeamIn1.comp ((s31cSeamL sgnL).comp euc4SndCLM)).contDiff.contDiffOn
    have hAT_comp : ContDiffOn ℝ ∞ (fun z : Euc4 => s31cSeamAT T (sc (rev (euc4FstCLM z))) (s31cSeamL sgnL (euc4SndCLM z))) U_0 :=
      euc4FstCLM.contDiff.comp_contDiffOn (hfd_comp.clm_apply hLw_cd)
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4FstCLM (T (sc (rev (euc4FstCLM z))))) U_0 :=
      euc4FstCLM.contDiff.comp_contDiffOn hT_comp
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 =>
        δ_tor • s31cSeamAT T (sc (rev (euc4FstCLM z))) (s31cSeamL sgnL (euc4SndCLM z))) U_0 :=
      (contDiffOn_const (c := δ_tor)).smul hAT_comp
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((h1.add h2).prodMk hv_cd)
  -- Pointwise `fderiv`-bijectivity on `cdx25B_annulus` (then restrict `U` to open bijective locus!):
  have hAnn_bij : ∀ z ∈ cdx25B_annulus, Function.Bijective (fderiv ℝ Φ z) := by
    intro z hz
    set u := euc4FstCLM z; set w := euc4SndCLM z; set v := rev u
    have hu1 : 1 ≤ ‖u‖ := hz.1
    have huU2 : u ∈ U_2 := hU0_sub hz
    have hv_le : ‖v‖ ≤ r_mid₂ := by
      dsimp only [v, rev]; rw [sub25ChildAGlue_radialRev2D_norm (by linarith) hr_lt huU2.1.1 huU2.1.2]
      nlinarith only [hu1, hr_lt]
    have hsc_box : sc v ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := by
      refine ⟨(q_ex, χ v • v), ⟨hqex, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg v) (hχ_01 v).2).trans (hv_le.trans hrmid₂_le)
    have hAT_bij : Function.Bijective (s31cSeamAT T (sc v)) := (Est.hBlock _ hsc_box).2.1
    have hdiff_Φ := (hΦ_cd.contDiffAt (hU0_open.mem_nhds huU2)).differentiableAt (by simp)
    suffices hinj : Function.Injective (fderiv ℝ Φ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    have hsnd_d : HasFDerivAt (fun x : Euc4 => euc4SndCLM (Φ x))
        ((fderiv ℝ rev u).comp euc4FstCLM) z := by
      have h1 := ((hrev_cd.contDiffAt (hUrev_open.mem_nhds huU2.1)).differentiableAt (by simp)).hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
      simpa only [Function.comp_def, Φ, childBAnn_euc4Snd_mk] using h1
    have hfst_zero : euc4FstCLM h = 0 := by
      have hcomp : HasFDerivAt (fun x : Euc4 => euc4SndCLM (Φ x)) (euc4SndCLM.comp (fderiv ℝ Φ z)) z :=
        euc4SndCLM.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
      have h1 : fderiv ℝ (fun x : Euc4 => euc4SndCLM (Φ x)) z h = 0 := by
        rw [hcomp.fderiv]; simp [hh]
      rw [hsnd_d.fderiv, ContinuousLinearMap.comp_apply] at h1
      exact (injective_iff_map_eq_zero _).mp (hrev_bij u huU2.1).1 _ h1
    have hh_eq : h = childBAnnInr4 (euc4SndCLM h) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (0, euc4SndCLM h)
      rw [hfst_zero]
    have hdw_d : HasFDerivAt (fun y : Euc 2 => euc4FstCLM (Φ (euc2ProdToEuc4 (u, y))))
        (δ_tor • ((s31cSeamAT T (sc v)).comp (s31cSeamL sgnL))) w := by
      have hfn : (fun y : Euc 2 => euc4FstCLM (Φ (euc2ProdToEuc4 (u, y)))) =
          fun y => euc4FstCLM (T (sc v)) + (δ_tor • ((s31cSeamAT T (sc v)).comp (s31cSeamL sgnL))) y := by
        funext y; simp [Φ, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, v]
      rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _ |>.const_add _
    have hdw_comp : HasFDerivAt (fun y : Euc 2 => euc4FstCLM (Φ (euc2ProdToEuc4 (u, y))))
        (euc4FstCLM.comp ((fderiv ℝ Φ z).comp childBAnnInr4)) w := by
      have hz_eq : euc2ProdToEuc4 (u, w) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hcomp := euc4FstCLM.hasFDerivAt.comp w ((hz_eq ▸ hdiff_Φ.hasFDerivAt).comp w (childBAnn_hasFDerivAt_prod_inr u w))
      simpa only [Function.comp_def, hz_eq] using hcomp
    have hsnd_zero : euc4SndCLM h = 0 := by
      have h1 : (δ_tor • ((s31cSeamAT T (sc v)).comp (s31cSeamL sgnL))) (euc4SndCLM h) = 0 := by
        rw [← hdw_d.fderiv, hdw_comp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← hh_eq, hh, map_zero]
      rw [smul_apply, ContinuousLinearMap.comp_apply] at h1
      have h2 : s31cSeamAT T (sc v) (s31cSeamL sgnL (euc4SndCLM h)) = 0 :=
        (smul_eq_zero.mp h1).resolve_left hδtor.ne'
      have h3 : s31cSeamL sgnL (euc4SndCLM h) = 0 := (injective_iff_map_eq_zero _).mp hAT_bij.1 _ h2
      exact (injective_iff_map_eq_zero _).mp (s31cSeamL_bijective sgnL).1 _ h3
    rw [hh_eq, hsnd_zero, map_zero]
  let U := U_0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Φ z)}
  have hU_open : IsOpen U := childBAnn_isOpen_bij_fderiv4D hU0_open hΦ_cd
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz => ⟨hU0_sub hz, hAnn_bij z hz⟩
  have hΦ_inj : Set.InjOn Φ cdx25B_annulus := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hv_eq : rev (euc4FstCLM z₁) = rev (euc4FstCLM z₂) := by
      simpa [Φ, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hrev_inj (hU0_sub hz₁).1 (hU0_sub hz₂).1 hv_eq
    have hu1 : 1 ≤ ‖euc4FstCLM z₁‖ := hz₁.1
    have huU2 := hU0_sub hz₁
    have hv_le : ‖rev (euc4FstCLM z₁)‖ ≤ r_mid₂ := by
      dsimp only [rev]; rw [sub25ChildAGlue_radialRev2D_norm (by linarith) hr_lt huU2.1.1 huU2.1.2]
      nlinarith only [hu1, hr_lt]
    have hsc_box : sc (rev (euc4FstCLM z₁)) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := by
      refine ⟨(q_ex, χ (rev (euc4FstCLM z₁)) • rev (euc4FstCLM z₁)), ⟨hqex, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 _).2).trans (hv_le.trans hrmid₂_le)
    have hAT_bij := (Est.hBlock _ hsc_box).2.1
    have hfst_eq : euc4FstCLM (Φ z₁) = euc4FstCLM (Φ z₂) := congrArg euc4FstCLM hEq
    simp only [Φ, childBAnn_euc4Fst_mk, ← hu_eq] at hfst_eq
    have h2 : δ_tor • s31cSeamAT T (sc (rev (euc4FstCLM z₁))) (s31cSeamL sgnL (euc4SndCLM z₁)) =
        δ_tor • s31cSeamAT T (sc (rev (euc4FstCLM z₁))) (s31cSeamL sgnL (euc4SndCLM z₂)) :=
      add_left_cancel hfst_eq
    have h3 : s31cSeamAT T (sc (rev (euc4FstCLM z₁))) (s31cSeamL sgnL (euc4SndCLM z₁)) =
        s31cSeamAT T (sc (rev (euc4FstCLM z₁))) (s31cSeamL sgnL (euc4SndCLM z₂)) :=
      smul_right_injective (Euc 2) hδtor.ne' h2
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := (s31cSeamL_bijective sgnL).1 (hAT_bij.1 h3)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨U, Φ, hU_open, hU_sub, hΦ_cd.mono inter_subset_left, fun z hz => hz.2, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hrev1 : rev q.1.1.1 = r_mid₂ • q.1.1.1 := sub25ChildAGlue_radialRev2D_inner q.1.1.1 hu1
    have hχz : χ (r_mid₂ • q.1.1.1) = 0 := hχ_0 _ (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]; dsimp only [Δ]; linarith)
    simp only [Φ, handleToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hrev1, sc, hχz, zero_smul]
    rfl
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hrev2 : rev ((3 / 2 : ℝ) • q.1.1.1) = r_mid • q.1.1.1 := sub25ChildAGlue_radialRev2D_outer q.1.1.1 hu1
    have hχo : χ (r_mid • q.1.1.1) = 1 := hχ_1 _ (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]; dsimp only [Δ]; linarith)
    simp only [Φ, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hrev2, sc, hχo, one_smul]
    rfl
  · intro z hz
    have huU2 := hU0_sub hz
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu32 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hvn : ‖rev (euc4FstCLM z)‖ = r_mid₂ - 2 * (r_mid₂ - r_mid) * (‖euc4FstCLM z‖ - 1) :=
      sub25ChildAGlue_radialRev2D_norm (by linarith) hr_lt huU2.1.1 huU2.1.2
    have hv_hi : ‖rev (euc4FstCLM z)‖ ≤ r_mid₂ := by rw [hvn]; nlinarith only [hu1, hr_lt]
    set v := rev (euc4FstCLM z)
    have hχv_le : ‖χ v • v‖ ≤ r_mid₂ := by
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg v) (hχ_01 v).2).trans hv_hi
    have hmax_le : max 0 (‖χ v • v‖ - 1) ≤ r_mid₂ - 1 := max_le (by linarith) (by linarith)
    have hmax_sq : (max 0 (‖χ v • v‖ - 1)) ^ 2 ≤ (r_mid₂ - 1) ^ 2 := by
      nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖χ v • v‖ - 1)]
    have hT1 := (Est.hTaylor q_ex hqex (χ v • v)
      (mem_closedBall_zero_iff.mpr (hχv_le.trans hrmid₂_le))).2.2.1
    have hsc_box : sc v ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
      ⟨(q_ex, χ v • v), ⟨hqex, mem_closedBall_zero_iff.mpr (hχv_le.trans hrmid₂_le)⟩, rfl⟩
    have hAT_bd : ‖s31cSeamAT T (sc v)‖ ≤ Est.M_T :=
      (s31cSeam_block_norm_le (Est.hBlock _ hsc_box).2.2.1).1
    have hLw_le : ‖s31cSeamL sgnL (euc4SndCLM z)‖ ≤ 1 := by
      rw [s31cSeamL_norm]; exact hz.2.2
    have hfst_bd : ‖(euc4ToEuc2Prod (Φ z)).1 - a‖ ≤
        2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid₂ - 1) ^ 2) + δ_tor * Est.M_T := by
      simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [show euc4FstCLM (T (sc v)) + δ_tor • s31cSeamAT T (sc v) (s31cSeamL sgnL (euc4SndCLM z)) - a =
        (euc4FstCLM (T (sc v)) - a) + δ_tor • s31cSeamAT T (sc v) (s31cSeamL sgnL (euc4SndCLM z)) by abel]
      refine (norm_add_le _ _).trans (add_le_add (hT1.trans (mul_le_mul_of_nonneg_left (by linarith [hmax_sq]) (by linarith [Est.hM]))) ?_)
      rw [norm_smul, Real.norm_of_nonneg hδtor.le]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hLw_le).trans hAT_bd)) hδtor.le
    refine ⟨hfst_bd, ?_, ?_, fun h1 => ?_, fun h32 => ?_⟩
    · simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]; rw [hvn]; nlinarith only [hu32, hr_lt]
    · simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_hi
    · simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]; rw [hvn]; have h1' : 1 < ‖euc4FstCLM z‖ := h1; nlinarith only [h1', hr_lt]
    · simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]; rw [hvn]; have h32' : ‖euc4FstCLM z‖ < 3 / 2 := h32; nlinarith only [h32', hr_lt]

end FiberUntwist4D

#print axioms Poincare4DModern.Core.sub25ChildAGlue_radialReverse2D_regular
#print axioms Poincare4DModern.Core.sub25ChildAGlue_fiberUntwist4D

end Poincare4DModern.Core
