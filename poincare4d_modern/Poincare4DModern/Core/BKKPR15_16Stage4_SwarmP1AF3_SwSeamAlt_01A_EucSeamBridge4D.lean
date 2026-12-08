import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A2_PhaseBCTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Slot 3 Orthogonal Seam Bridge (`SwSeamAlt`) — Module 01A: Zero-`L_push` Euclidean 4D Seam Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01A_EucSeamBridge4D`)

Constructs the pure Euclidean 4D seam-crossing regular annulus `Φ_seam : Cdx25B2RegularAnnulus Euc4`
centered directly at `q_ex = p₀` (`‖q_ex - p₀‖ = 0`, zero `L_push` / zero `Cdx25B_90` linear budget!)
connecting:
- inner boundary (`‖u‖ = 1`): `euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW w, R_out • u)`
- outer boundary (`‖u‖ = 3/2`): `T (euc2ProdToEuc4 (p₀ + δ_tor • L_end w, r_end • u))`

with:
1. `swSeamAlt_convex_coneCollar_hull`: explicit open convex Minkowski cone∪collar hull `H_out`
   containing `ball a r_col` and `ball (a + t_src • z) (t_src / 5)`, every point of which satisfies
   either `‖u - a‖ < 16 * r_col` (collar zone) or `(1/2) * ‖u - a‖ < inner (u - a) z` (forward cone).
2. `swSeamAlt_radialReverse2D_regular`: smooth radial reversal `[1, 3/2] → [r_lo, r_hi]`.
3. `swSeamAlt_starContract_regular`: block-triangular star contraction from `(a + δ_tor • A_T(0)(L_end w), r_mid_hi • u)`
   to `(T₁(p₀, r_mid • u) + δ_tor • A_T(r_mid • u)(L_end w), r_mid • u)`.
4. `swSeamAlt_phaseBC_annulus`: pre-composition of compiled `childBAnn_seamTransition_phaseBC_regular`
   at `q_ex = p₀` with `(u, w) ↦ (δ_tor • L_end w, ρ_rev u)`.
5. `swSeamAlt_euc_seamBridge`: joins `s31c_seam_stageA_adapter4D` (`Φ_A`), `Φ_star`, and `Φ_BC`
   inside `H_out × {1 + ε/3 < ‖v‖ ≤ R_out}` for arbitrarily small `r_end - 1 < e_max` and `δ_tor ≤ δ_max`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Open Convex Minkowski Cone-or-Collar Hull -/

section ConeCollarHull

/-- Open convex hull of `ball a r_col` and `ball (a + t_src • z) (t_src / 5)`. -/
def swSeamAltConeCollarHull (a : Euc 2) (z : BoundaryS1) (t_src r_col : ℝ) : Set (Euc 2) :=
  ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
    Metric.ball (a + (lam * t_src) • z.1) ((1 - lam) * r_col + lam * (t_src / 5))

lemma swSeamAltConeCollarHull_isOpen (a : Euc 2) (z : BoundaryS1) (t_src r_col : ℝ) :
    IsOpen (swSeamAltConeCollarHull a z t_src r_col) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

lemma swSeamAltConeCollarHull_convex (a : Euc 2) (z : BoundaryS1) (t_src r_col : ℝ) :
    Convex ℝ (swSeamAltConeCollarHull a z t_src r_col) := by
  intro x hx y hy s t hs ht hst
  rcases mem_iUnion₂.mp hx with ⟨l₁, hl₁, hx₁⟩
  rcases mem_iUnion₂.mp hy with ⟨l₂, hl₂, hy₂⟩
  have hlm : s * l₁ + t * l₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hl₁.1, hl₂.1], by nlinarith [hl₁.2, hl₂.2]⟩
  refine mem_iUnion₂.mpr ⟨s * l₁ + t * l₂, hlm, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx₁ hy₂ ⊢
  have hsub : (s • x + t • y) - (a + ((s * l₁ + t * l₂) * t_src) • z.1) =
      s • (x - (a + (l₁ * t_src) • z.1)) + t • (y - (a + (l₂ * t_src) • z.1)) := by
    have ha : (s + t) • a = a := by rw [hst, one_smul]
    calc (s • x + t • y) - (a + ((s * l₁ + t * l₂) * t_src) • z.1)
        = (s • x + t • y) - ((s + t) • a + ((s * (l₁ * t_src)) + (t * (l₂ * t_src))) • z.1) := by
            rw [ha, show (s * l₁ + t * l₂) * t_src = s * (l₁ * t_src) + t * (l₂ * t_src) by ring]
      _ = s • (x - (a + (l₁ * t_src) • z.1)) + t • (y - (a + (l₂ * t_src) • z.1)) := by
            simp only [add_smul, smul_sub, smul_add, smul_smul]; abel
  rw [hsub]
  have hrad : (1 - (s * l₁ + t * l₂)) * r_col + (s * l₁ + t * l₂) * (t_src / 5) =
      s * ((1 - l₁) * r_col + l₁ * (t_src / 5)) + t * ((1 - l₂) * r_col + l₂ * (t_src / 5)) := by
    have h1 : 1 - (s * l₁ + t * l₂) = s * (1 - l₁) + t * (1 - l₂) := by linarith
    rw [h1]; ring
  rw [hrad]
  have htri : ‖s • (x - (a + (l₁ * t_src) • z.1)) + t • (y - (a + (l₂ * t_src) • z.1))‖ ≤
      s * ‖x - (a + (l₁ * t_src) • z.1)‖ + t * ‖y - (a + (l₂ * t_src) • z.1)‖ := by
    calc _ ≤ ‖s • (x - (a + (l₁ * t_src) • z.1))‖ + ‖t • (y - (a + (l₂ * t_src) • z.1))‖ :=
          norm_add_le _ _
      _ = s * ‖x - (a + (l₁ * t_src) • z.1)‖ + t * ‖y - (a + (l₂ * t_src) • z.1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 : s * ‖x - (a + (l₁ * t_src) • z.1)‖ < s * ((1 - l₁) * r_col + l₁ * (t_src / 5)) :=
      mul_lt_mul_of_pos_left hx₁ hsp
    have h2 : t * ‖y - (a + (l₂ * t_src) • z.1)‖ ≤ t * ((1 - l₂) * r_col + l₂ * (t_src / 5)) :=
      mul_le_mul_of_nonneg_left hy₂.le ht
    linarith

lemma swSeamAltConeCollarHull_ball_a (a : Euc 2) (z : BoundaryS1) (t_src r_col : ℝ) :
    Metric.ball a r_col ⊆ swSeamAltConeCollarHull a z t_src r_col := fun u hu => by
  refine mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using hu

lemma swSeamAltConeCollarHull_ball_src (a : Euc 2) (z : BoundaryS1) (t_src r_col : ℝ) :
    Metric.ball (a + t_src • z.1) (t_src / 5) ⊆ swSeamAltConeCollarHull a z t_src r_col := fun u hu => by
  refine mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa using hu

lemma swSeamAltConeCollarHull_mem_bounds {a : Euc 2} {z : BoundaryS1} {t_src r_col : ℝ}
    (ht : 0 < t_src) (hr : 0 < r_col) {u : Euc 2}
    (hu : u ∈ swSeamAltConeCollarHull a z t_src r_col) :
    ‖u - a‖ < max r_col ((6 / 5 : ℝ) * t_src) ∧
      (‖u - a‖ < 16 * r_col ∨ (1 / 2 : ℝ) * ‖u - a‖ < inner ℝ (u - a) z.1) := by
  rcases mem_iUnion₂.mp hu with ⟨lam, ⟨hl0, hl1⟩, hub⟩
  rw [Metric.mem_ball, dist_eq_norm] at hub
  have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
  set d := u - (a + (lam * t_src) • z.1)
  have hsplit : u - a = (lam * t_src) • z.1 + d := by dsimp only [d]; abel
  have hd_lt : ‖d‖ < (1 - lam) * r_col + lam * (t_src / 5) := hub
  have hnorm_le : ‖u - a‖ ≤ lam * t_src + ‖d‖ := by
    rw [hsplit]
    calc ‖(lam * t_src) • z.1 + d‖ ≤ ‖(lam * t_src) • z.1‖ + ‖d‖ := norm_add_le _ _
      _ = lam * t_src + ‖d‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hl0 ht.le), hz1, mul_one]
  have hmax : ‖u - a‖ < max r_col ((6 / 5 : ℝ) * t_src) := by
    have h1 : (1 - lam) * r_col ≤ (1 - lam) * max r_col ((6 / 5 : ℝ) * t_src) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : lam * ((6 / 5 : ℝ) * t_src) ≤ lam * max r_col ((6 / 5 : ℝ) * t_src) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hl0
    linarith
  refine ⟨hmax, ?_⟩
  by_cases hcase : lam * t_src ≤ 10 * r_col
  · left
    have h1 : (1 - lam) * r_col ≤ r_col := by nlinarith
    have h2 : lam * (t_src / 5) ≤ 2 * r_col := by linarith
    linarith
  · right
    push Not at hcase
    have h1 : (1 - lam) * r_col ≤ r_col := by nlinarith
    have hd_lt2 : ‖d‖ < (3 / 10 : ℝ) * (lam * t_src) := by linarith
    have hcs : -(‖d‖) ≤ inner ℝ d z.1 := by
      have h := abs_real_inner_le_norm d z.1
      rw [hz1, mul_one] at h
      exact (abs_le.mp h).1
    have hinn : inner ℝ (u - a) z.1 = lam * t_src + inner ℝ d z.1 := by
      rw [hsplit, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hz1]
      simp
    linarith

end ConeCollarHull

/-! ## Section 2: Radial Reversal, Star Contraction, and Phase-BC Regular Annulus -/

section EucBridgePieces

/-- Smooth radial reversal `u ↦ ((r_hi - 2 (r_hi - r_lo) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma swSeamAlt_radialReverse2D_regular {r_lo r_hi : ℝ} (hrlo : 0 < r_lo) (hlt : r_lo < r_hi) :
    let r_of : ℝ → ℝ := fun s => r_hi - 2 * (r_hi - r_lo) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    let U : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ ρ U ∧
    (∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u)) ∧
    Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
    (∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖) := by
  intro r_of ρ U
  have hslope : 0 < 2 * (r_hi - r_lo) := by linarith
  have hr_cont : Continuous (fun u : Euc 2 => r_of ‖u‖) :=
    continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hr_cont)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu =>
    ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith [hu.1, hu.2, hrlo, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd := (childBAnn_norm_euc2_fderiv_bound hu0).1
    exact (((contDiffAt_const.sub (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))).div
      hnorm_cd (norm_pos_iff.mpr hu0).ne').smul contDiffAt_id).contDiffWithinAt
  have hρ_bij : ∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u) := fun u hu => by
    suffices hinj : Function.Injective (fderiv ℝ ρ u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hnd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x from
          funext fun x => (real_inner_self_eq_norm_sq x).symm]
        exact ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
          (by ext h; simp [real_inner_comm, two_smul])
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) from
        funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖)
          ((-(2 * (r_hi - r_lo)) * ‖u‖⁻¹) • innerSL ℝ u) u :=
        ((hasFDerivAt_const r_hi u).sub ((hnd.sub_const 1).const_mul (2 * (r_hi - r_lo)))).congr_fderiv
          (by ext h; simp [smul_apply]; ring)
      have hinv_d : HasFDerivAt (fun x : Euc 2 => (‖x‖)⁻¹)
          ((-(‖u‖ ^ 2)⁻¹ * ‖u‖⁻¹) • innerSL ℝ u) u :=
        ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd).congr_fderiv
          (by ext h; simp [smul_apply]; ring)
      have hmul : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ * (‖x‖)⁻¹) _ u := hr_d.mul hinv_d
      rw [show (fun x : Euc 2 => r_of ‖x‖ * (‖x‖)⁻¹) = (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) from
        funext fun x => (div_eq_mul_inv _ _).symm] at hmul
      refine hmul.congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp)
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [hρ_d.fderiv] at hh
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hinn : inner ℝ u ((r_of ‖u‖ / ‖u‖) • h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) • u) = 0 := by
      rw [hh, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimpl : (r_of ‖u‖ / ‖u‖) * inner ℝ u h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) * ‖u‖ ^ 2 =
        (-(2 * (r_hi - r_lo))) * inner ℝ u h := by
      field_simp [hu_pos.ne']; ring
    rw [hsimpl] at hinn
    have huh0 : inner ℝ u h = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
    rw [huh0, mul_zero, zero_smul, add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (div_pos hu.2 hu_pos).ne'
  have hnorm_eq : ∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖ := fun u hu1 hu2 => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hr_pos : 0 < r_of ‖u‖ := (hU_sub ⟨hu1, hu2⟩).2
    dsimp only [ρ]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
  have hρ_inj : Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hn : ‖ρ u₁‖ = ‖ρ u₂‖ := congrArg norm hEq
    rw [hnorm_eq u₁ hu₁.1 hu₁.2, hnorm_eq u₂ hu₂.1 hu₂.2] at hn
    have hnu : ‖u₁‖ = ‖u₂‖ := by dsimp only [r_of] at hn; nlinarith [hlt]
    have hcoef : r_of ‖u₁‖ / ‖u₁‖ ≠ 0 := (div_pos (hU_sub hu₁).2 (by linarith [hu₁.1])).ne'
    dsimp only [ρ] at hEq
    rw [← hnu] at hEq
    exact smul_right_injective (Euc 2) hcoef hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- **Block-triangular star contraction `Φ_star`**: connects `(a + δ_tor • A_T(0)(L_end w), r_mid_hi • u)`
at `‖u‖ = 1` smoothly, regularly, and injectively onto `(T₁(p₀, r_mid • u) + δ_tor • A_T(r_mid • u)(L_end w), r_mid • u)`
at `‖u‖ = 3/2`, with `r_mid ≤ ‖p.2‖ ≤ r_mid_hi` and `‖p.1 - a‖ ≤ 2 M_T (r_mid_hi - 1)² + M_T δ_tor`. -/
theorem swSeamAlt_starContract_regular
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {L_end : Euc 2 →L[ℝ] Euc 2} (hL_bij : Bijective L_end) (hL_norm : ∀ w, ‖L_end w‖ = ‖w‖)
    {r_mid r_mid_hi δ_tor : ℝ}
    (hrm1 : 1 < r_mid) (hrm_lt : r_mid < r_mid_hi) (hrmhi_le : r_mid_hi ≤ 1 + Est.ε₀)
    (hδ0 : 0 < δ_tor) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p₀, v))).comp childBAnnInl4)
    ∃ Φ : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, Φ.F (handleToEuc4 q.1) =
        euc2ProdToEuc4 (a + δ_tor • A_T 0 (L_end q.1.2.1), r_mid_hi • q.1.1.1)) ∧
      (∀ q : attachingRegion, Φ.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (p₀, r_mid • q.1.1.1))) +
          δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1), r_mid • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        ‖euc4FstCLM (Φ.F z) - a‖ ≤ 2 * Est.M_T * (r_mid_hi - 1) ^ 2 + Est.M_T * δ_tor ∧
        r_mid ≤ ‖euc4SndCLM (Φ.F z)‖ ∧ ‖euc4SndCLM (Φ.F z)‖ ≤ r_mid_hi ∧
        (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM (Φ.F z)‖ < r_mid_hi) ∧
        (‖euc4FstCLM z‖ < 3 / 2 → r_mid < ‖euc4SndCLM (Φ.F z)‖)) := by
  intro A_T
  obtain ⟨hU2_open, hU2_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    swSeamAlt_radialReverse2D_regular (by linarith : 0 < r_mid) hrm_lt
  set r_of : ℝ → ℝ := fun s => r_mid_hi - 2 * (r_mid_hi - r_mid) * (s - 1)
  set ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  set U₂ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let U_v : Set (Euc 2) := {u ∈ U₂ | ‖ρ u‖ < 1 + 2 * Est.ε₀}
  have hUv_open : IsOpen U_v :=
    hρ_cd.continuousOn.norm.isOpen_inter_preimage hU2_open (isOpen_Iio)
  have hUv_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U_v := fun u hu => by
    refine ⟨hU2_sub hu, ?_⟩
    rw [hρ_norm u hu.1 hu.2]
    dsimp only [r_of]; nlinarith [hu.1, hu.2, Est.hε]
  let V_open : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ U_v}
  have hV_open : IsOpen V_open := hUv_open.preimage euc4FstCLM.continuous
  have hV_sub : cdx25B_annulus ⊆ V_open := fun z hz => hUv_sub ⟨hz.1, hz.2.1⟩
  let ΦF : Euc4 → Euc4 := fun z =>
    let u := euc4FstCLM z; let w := euc4SndCLM z; let s := χ ‖u‖; let v := ρ u
    euc2ProdToEuc4 ((1 - s) • a + s • euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) +
      δ_tor • A_T (s • v) (L_end w), v)
  have hT_box_W : ∀ v : Euc 2, ‖v‖ < 1 + 2 * Est.ε₀ → euc2ProdToEuc4 (p₀, v) ∈ W_t := fun v hv =>
    Est.hBox ⟨(p₀, v), ⟨Metric.mem_closedBall_self (by linarith [Est.hδ]),
      Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr hv)⟩, rfl⟩
  have hΦ_cd : ContDiffOn ℝ ∞ ΦF V_open := by
    have hnorm_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) V_open := fun z hz => by
      have hu0 : euc4FstCLM z ≠ 0 := by intro h0; have := hz.1.1; rw [h0, norm_zero] at this; linarith
      exact ((childBAnn_norm_euc2_fderiv_bound hu0).1.comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hχz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => χ ‖euc4FstCLM z‖) V_open := hχ_cd.comp_contDiffOn hnorm_cd
    have hρz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ρ (euc4FstCLM z)) V_open :=
      hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun z hz => hz.1
    have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (by simp)
    have hTz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (p₀, ρ (euc4FstCLM z)))) V_open :=
      hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hρz_cd))
        fun z hz => hT_box_W _ hz.2
    have hsv_in : ∀ z ∈ V_open, euc2ProdToEuc4 (p₀, χ ‖euc4FstCLM z‖ • ρ (euc4FstCLM z)) ∈ W_t := fun z hz => by
      apply hT_box_W
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hz.2
    have hATz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (χ ‖euc4FstCLM z‖ • ρ (euc4FstCLM z))) V_open :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)) euc4FstCLM).contDiff.comp_contDiffOn
        (((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInl4).contDiff.comp_contDiffOn
          (hTfd_cd.comp (euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
            (contDiffOn_const.prodMk (hχz_cd.smul hρz_cd))) hsv_in))
    have hATw_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (χ ‖euc4FstCLM z‖ • ρ (euc4FstCLM z)) (L_end (euc4SndCLM z))) V_open :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff.comp_contDiffOn
        (hATz_cd.prodMk (L_end.contDiff.comp euc4SndCLM.contDiff).contDiffOn)
    have h1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 - χ ‖euc4FstCLM z‖) • a +
        χ ‖euc4FstCLM z‖ • euc4FstCLM (T (euc2ProdToEuc4 (p₀, ρ (euc4FstCLM z)))) +
        δ_tor • A_T (χ ‖euc4FstCLM z‖ • ρ (euc4FstCLM z)) (L_end (euc4SndCLM z))) V_open :=
      (((contDiffOn_const (c := (1 : ℝ)).sub hχz_cd).smul (contDiffOn_const (c := a))).add
        (hχz_cd.smul (euc4FstCLM.contDiff.comp_contDiffOn hTz_cd))).add
        ((contDiffOn_const (c := δ_tor)).smul hATw_cd)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1_cd.prodMk hρz_cd)
  have hAT_bij_box : ∀ v : Euc 2, ‖v‖ ≤ 1 + Est.ε₀ → Function.Bijective (A_T v) := fun v hv =>
    (Est.hBlock _ ⟨(p₀, v), ⟨Metric.mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩).2.1
  let U_bij : Set Euc4 := V_open ∩ {z : Euc4 | Function.Bijective (fderiv ℝ ΦF z)}
  have hUbij_open : IsOpen U_bij := childBAnn_isOpen_bij_fderiv4D hV_open hΦ_cd
  have hΦ_bij_ann : ∀ z ∈ cdx25B_annulus, Function.Bijective (fderiv ℝ ΦF z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ ΦF z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    have hu_in : euc4FstCLM z ∈ U_v := hV_sub hz
    have hρ_d : HasFDerivAt (fun x : Euc4 => euc4SndCLM (ΦF x)) ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM) z := by
      have h1 : HasFDerivAt (fun x : Euc4 => ρ (euc4FstCLM x)) ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM) z :=
        ((hρ_cd.contDiffAt (hU2_open.mem_nhds hu_in.1)).differentiableAt (by simp)).hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by dsimp only [ΦF]; exact childBAnn_euc4Snd_mk _ _)
    have hΦ_d := ((hΦ_cd.contDiffAt (hV_open.mem_nhds hu_in)).differentiableAt (by simp)).hasFDerivAt
    have hsnd_d := euc4SndCLM.hasFDerivAt.comp z hΦ_d
    have hρh : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h) = 0 := by
      have hu := hsnd_d.unique hρ_d
      have h0 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hu
      simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at h0
      exact h0.symm
    have hh1 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hu_in.1).1 _ hρh
    have hh_eq : h = childBAnnInr4 (euc4SndCLM h) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (0, euc4SndCLM h)
      rw [hh1]
    set s := χ ‖euc4FstCLM z‖
    set v := ρ (euc4FstCLM z)
    have hfst_inr : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (ΦF (euc2ProdToEuc4 (euc4FstCLM z, w))))
        (δ_tor • ((A_T (s • v)).comp L_end)) (euc4SndCLM z) := by
      have hlin : (fun w : Euc 2 => euc4FstCLM (ΦF (euc2ProdToEuc4 (euc4FstCLM z, w)))) =
          fun w => ((1 - s) • a + s • euc4FstCLM (T (euc2ProdToEuc4 (p₀, v)))) +
            (δ_tor • ((A_T (s • v)).comp L_end)) w := by
        funext w; dsimp only [ΦF, s, v]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
        simp [ContinuousLinearMap.comp_apply]
      rw [hlin]
      exact (δ_tor • ((A_T (s • v)).comp L_end)).hasFDerivAt.const_add _
    have hfst_inr2 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (ΦF (euc2ProdToEuc4 (euc4FstCLM z, w))))
        (euc4FstCLM.comp ((fderiv ℝ ΦF z).comp childBAnnInr4)) (euc4SndCLM z) := by
      have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hΦ_d' : HasFDerivAt ΦF (fderiv ℝ ΦF z) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z)) := by
        rwa [hz_eq]
      have h1 := euc4FstCLM.hasFDerivAt.comp (euc4SndCLM z)
        (hΦ_d'.comp (euc4SndCLM z) (childBAnn_hasFDerivAt_prod_inr (euc4FstCLM z) (euc4SndCLM z)))
      simpa only [Function.comp_def] using h1
    have huniq := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4SndCLM h)) (hfst_inr2.unique hfst_inr)
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at huniq
    rw [← hh_eq, hh, map_zero] at huniq
    have hsv_le : ‖s • v‖ ≤ 1 + Est.ε₀ := by
      have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
      have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
      have hvn : ‖v‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz1 hz2
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), hvn]
      have hrv : r_of ‖euc4FstCLM z‖ ≤ r_mid_hi := by dsimp only [r_of]; nlinarith [hz1, hz2, hrm_lt]
      exact (mul_le_of_le_one_left (by dsimp only [r_of]; nlinarith [hz1, hz2, hrm_lt])
        (Real.smoothTransition.le_one _)).trans (hrv.trans hrmhi_le)
    have hh2 : euc4SndCLM h = 0 :=
      (injective_iff_map_eq_zero _).mp (hL_bij.1) _
        ((injective_iff_map_eq_zero _).mp (hAT_bij_box (s • v) hsv_le).1 _
          (smul_eq_zero.mp huniq.symm |>.resolve_left hδ0.ne'))
    rw [hh_eq, hh2, map_zero]
  have hΦ_inj : Set.InjOn ΦF cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h2 : ρ (euc4FstCLM z₁) = ρ (euc4FstCLM z₂) := by
      simpa only [ΦF, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    have h1 := congrArg euc4FstCLM hEq
    simp only [ΦF, childBAnn_euc4Fst_mk, hu_eq] at h1
    have hAw : A_T (χ ‖euc4FstCLM z₂‖ • ρ (euc4FstCLM z₂)) (L_end (euc4SndCLM z₁)) =
        A_T (χ ‖euc4FstCLM z₂‖ • ρ (euc4FstCLM z₂)) (L_end (euc4SndCLM z₂)) :=
      smul_right_injective (Euc 2) hδ0.ne' (add_left_cancel h1)
    have hsv_le : ‖χ ‖euc4FstCLM z₂‖ • ρ (euc4FstCLM z₂)‖ ≤ 1 + Est.ε₀ := by
      have hz2_1 : 1 ≤ ‖euc4FstCLM z₂‖ := hz₂.1
      have hz2_2 : ‖euc4FstCLM z₂‖ ≤ 3 / 2 := hz₂.2.1
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), hρ_norm (euc4FstCLM z₂) hz2_1 hz2_2]
      have hrv : r_of ‖euc4FstCLM z₂‖ ≤ r_mid_hi := by dsimp only [r_of]; nlinarith [hz2_1, hz2_2, hrm_lt]
      exact (mul_le_of_le_one_left (by dsimp only [r_of]; nlinarith [hz2_1, hz2_2, hrm_lt])
        (Real.smoothTransition.le_one _)).trans (hrv.trans hrmhi_le)
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := hL_bij.1 ((hAT_bij_box _ hsv_le).1 hAw)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨{
    U := U_bij, F := ΦF, hU := hUbij_open
    hSub := fun z hz => ⟨hV_sub hz, hΦ_bij_ann z hz⟩
    hcd := (hΦ_cd.mono inter_subset_left).contMDiffOn
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hz.2
    hinj := hΦ_inj }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hχ0 : χ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    change euc2ProdToEuc4 _ = _
    have hf : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := childBAnn_euc4Fst_mk _ _
    have hs : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := childBAnn_euc4Snd_mk _ _
    simp only [hf, hs, hu1, hχ0, sub_zero, one_smul, zero_smul, add_zero, ρ, r_of, sub_self, mul_zero, div_one]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hχ1 : χ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hf : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 :=
      childBAnn_euc4Fst_mk _ _
    have hs : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 :=
      childBAnn_euc4Snd_mk _ _
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_mid • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hu32, smul_smul]; congr 1; ring
    change euc2ProdToEuc4 _ = _
    simp only [hf, hs, hu32, hχ1, sub_self, zero_smul, one_smul, zero_add, hρ32]
  · intro z hz
    set u := euc4FstCLM z; set w := euc4SndCLM z; set s := χ ‖u‖; set v := ρ u
    have hu1 : 1 ≤ ‖u‖ := hz.1
    have hu2 : ‖u‖ ≤ 3 / 2 := hz.2.1
    have hv_norm : ‖v‖ = r_of ‖u‖ := hρ_norm u hu1 hu2
    have hv_lo : r_mid ≤ ‖v‖ := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hu1, hu2, hrm_lt]
    have hv_hi : ‖v‖ ≤ r_mid_hi := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hu1, hu2, hrm_lt]
    have hfst : euc4FstCLM (ΦF z) - a =
        s • (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) + δ_tor • A_T (s • v) (L_end w) := by
      dsimp only [ΦF, u, w, s, v]; rw [childBAnn_euc4Fst_mk, sub_smul, one_smul, smul_sub]; abel
    have hT1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a‖ ≤ 2 * Est.M_T * (r_mid_hi - 1) ^ 2 := by
      have ht := (Est.hTaylor p₀ (Metric.mem_closedBall_self Est.hδ.le) v
        (mem_closedBall_zero_iff.mpr (hv_hi.trans hrmhi_le))).2.2.1
      rw [sub_self, norm_zero, zero_add] at ht
      have hmax : max 0 (‖v‖ - 1) ≤ r_mid_hi - 1 := max_le (by linarith) (by linarith)
      have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ (r_mid_hi - 1) ^ 2 := by
        nlinarith [hmax, le_max_left (0 : ℝ) (‖v‖ - 1)]
      exact ht.trans (mul_le_mul_of_nonneg_left hsq (by linarith [Est.hM]))
    have hAT_bd : ‖A_T (s • v) (L_end w)‖ ≤ Est.M_T := by
      have hsv_le : ‖s • v‖ ≤ 1 + Est.ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hv_hi.trans hrmhi_le)
      have h1 := (childBAnn_opNorm_fst_inl (fderiv ℝ T (euc2ProdToEuc4 (p₀, s • v)))).trans
        (Est.hBlock _ ⟨(p₀, s • v), ⟨Metric.mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr hsv_le⟩, rfl⟩).2.2.1
      calc ‖A_T (s • v) (L_end w)‖ ≤ ‖A_T (s • v)‖ * ‖L_end w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Est.M_T * 1 := by rw [hL_norm]; exact mul_le_mul h1 hz.2.2 (norm_nonneg w) (by linarith [Est.hM])
        _ = Est.M_T := mul_one _
    have hsnd_eq : euc4SndCLM (ΦF z) = v := by dsimp only [ΦF, u, v]; exact childBAnn_euc4Snd_mk _ _
    refine ⟨?_, hsnd_eq ▸ hv_lo, hsnd_eq ▸ hv_hi, fun hgt => ?_, fun hlt => ?_⟩
    · rw [hfst]
      calc ‖s • (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) + δ_tor • A_T (s • v) (L_end w)‖
          ≤ ‖s • (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a)‖ + ‖δ_tor • A_T (s • v) (L_end w)‖ := norm_add_le _ _
        _ = s * ‖euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a‖ + δ_tor * ‖A_T (s • v) (L_end w)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
              Real.norm_of_nonneg hδ0.le]
        _ ≤ 1 * (2 * Est.M_T * (r_mid_hi - 1) ^ 2) + δ_tor * Est.M_T := by
            gcongr; exact Real.smoothTransition.le_one _
        _ = 2 * Est.M_T * (r_mid_hi - 1) ^ 2 + Est.M_T * δ_tor := by ring
    · rw [hsnd_eq, hv_norm]; dsimp only [r_of]; nlinarith
    · rw [hsnd_eq, hv_norm]; dsimp only [r_of]; nlinarith

/-- **Phase-BC Regular Annulus at `q_ex = p₀`**: pre-composes compiled
`childBAnn_seamTransition_phaseBC_regular` with `(u, w) ↦ (δ_tor • L_end w, ρ_rev(r_end, r_mid) u)`. -/
theorem swSeamAlt_phaseBC_annulus
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {L_end : Euc 2 →L[ℝ] Euc 2} (hL_bij : Bijective L_end) (hL_norm : ∀ w, ‖L_end w‖ = ‖w‖)
    {r_end r_mid₁ r_mid δ_tor : ℝ}
    (hrend1 : 1 < r_end) (hrm1 : r_end < r_mid₁) (hrm : r_mid₁ < r_mid) (hrm_le : r_mid ≤ 1 + Est.ε₀)
    (hδ0 : 0 < δ_tor) (hδ_le : δ_tor ≤ Est.δ₀ / 4)
    (hSmall_B1 : Est.M_T * (r_mid - 1) ≤ min (1 / 8) (Est.c_A / (32 * Est.M_T)))
    (hSmall_B2 : (2 * Est.M_st / (r_mid - r_mid₁)) * (2 * Est.M_T * (r_mid - 1) ^ 2) ≤ 1 / 8)
    (hSmall_δ1 : Est.M_T * δ_tor ≤ min (Est.c_A / 4) (min (1 / 16) ((r_mid - r_mid₁) / 4)))
    (hSmall_δ2 : (2 * Est.M_st / (r_mid₁ - r_end)) * (Est.M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + 2 * Est.M_st / (r_mid₁ - r_end) * δ_tor) * (Est.M_T * δ_tor) ≤ Est.c_A / (32 * Est.M_T)) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p₀, v))).comp childBAnnInl4)
    ∃ Φ : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, Φ.F (handleToEuc4 q.1) =
        euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (p₀, r_mid • q.1.1.1))) +
          δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1), r_mid • q.1.1.1)) ∧
      (∀ q : attachingRegion, Φ.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T (euc2ProdToEuc4 (p₀ + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        ‖euc4FstCLM (Φ.F z) - a‖ ≤ 2 * Est.M_T * (r_mid - 1) ^ 2 + 2 * Est.M_T * δ_tor ∧
        r_end - (2 * Est.M_T * (r_mid - 1) ^ 2 + Est.M_T * δ_tor) ≤ ‖euc4SndCLM (Φ.F z)‖ ∧
        ‖euc4SndCLM (Φ.F z)‖ ≤ r_mid ∧
        (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM (Φ.F z)‖ < r_mid) ∧
        (z ∈ cdx25B_openAnnulus →
          (∃ ξ v : Euc 2, ‖ξ‖ ≤ δ_tor ∧ r_end < ‖v‖ ∧ ‖v‖ ≤ r_end + (r_mid₁ - r_end) / 4 ∧
            Φ.F z = T (euc2ProdToEuc4 (p₀ + ξ, v))) ∨
          r_end + (r_mid₁ - r_end) / 4 - (2 * Est.M_T * (r_mid - 1) ^ 2 + Est.M_T * δ_tor) ≤ ‖euc4SndCLM (Φ.F z)‖)) := by
  intro A_T
  have hBC := childBAnn_seamTransition_phaseBC_regular T hWt_open (p_0 := p₀) (q_ex := p₀)
    hT_cd Est.hBox Est.hδ Est.hε Est.hc Est.hM Est.hS Est.hSbound
    (Metric.mem_closedBall_self (by positivity [Est.hδ]))
    hδ0 hδ_le hrend1 hrm1 hrm hrm_le
    (fun q hq => ⟨(Est.hBlock q hq).1, (Est.hBlock q hq).2.2.1, (Est.hBlock q hq).2.2.2⟩)
    (fun v hv => by
      have ht := Est.hTaylor p₀ (Metric.mem_closedBall_self Est.hδ.le) v hv
      exact ⟨ht.1, ht.2.1, ht.2.2.2⟩)
    (by simpa [sub_self, norm_zero, zero_add] using hSmall_B1)
    (by simpa [sub_self, norm_zero, zero_add] using hSmall_B2)
    hSmall_δ1 hSmall_δ2 hSmall_δ3
  obtain ⟨U_BC, hUBC_open, hUBC_sub, hΨ_cd, hΨ_bij, hΨ_inj, hΨ_hi, hΨ_lo, hΨ_est⟩ := hBC
  set Ψ_BC : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z; let v := euc4SndCLM z
    let Δ_B := r_mid - r_mid₁; let Δ_C := r_mid₁ - r_end
    let χ_B : Euc 2 → ℝ := fun w => 1 - Real.smoothTransition ((‖w‖ - (r_mid₁ + Δ_B / 4)) / (Δ_B / 2))
    let χ_C : Euc 2 → ℝ := fun w => 1 - Real.smoothTransition ((‖w‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
    let ψ : Euc 2 → Euc 2 := fun w => w + χ_B w • (euc4SndCLM (T (euc2ProdToEuc4 (p₀, w))) - w)
    euc2ProdToEuc4
      (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) + A_T v ξ +
        χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (p₀ + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - A_T v ξ),
       ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (p₀ + ξ, v))) -
          euc4SndCLM (T (euc2ProdToEuc4 (p₀, v)))))
  obtain ⟨hU2_open, hU2_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    swSeamAlt_radialReverse2D_regular (by linarith : 0 < r_end) (by linarith : r_end < r_mid)
  set r_of : ℝ → ℝ := fun s => r_mid - 2 * (r_mid - r_end) * (s - 1)
  set ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  set U₂ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let J : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), ρ (euc4FstCLM z))
  let U_J : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ U₂}
  have hUJ_open : IsOpen U_J := hU2_open.preimage euc4FstCLM.continuous
  have hJ_cd : ContDiffOn ℝ ∞ J U_J := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => δ_tor • L_end (euc4SndCLM z)) U_J :=
      (contDiffOn_const (c := δ_tor)).smul (L_end.contDiff.comp euc4SndCLM.contDiff).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => ρ (euc4FstCLM z)) U_J :=
      hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)
  have hJ_bij : ∀ z ∈ U_J, Function.Bijective (fderiv ℝ J z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ J z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hρ_d := ((hρ_cd.contDiffAt (hU2_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have hL_d : HasFDerivAt (fun x : Euc4 => δ_tor • L_end (euc4SndCLM x))
        ((δ_tor • L_end).comp euc4SndCLM) z := ((δ_tor • L_end).comp euc4SndCLM).hasFDerivAt
    have hJd : HasFDerivAt J (euc2ProdToEuc4CLM.comp (((δ_tor • L_end).comp euc4SndCLM).prod
        ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hL_d.prodMk hρ_d)
    rw [hJd.fderiv, injective_iff_map_eq_zero]; intro h hh
    have hp : (((δ_tor • L_end).comp euc4SndCLM).prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM)) h = 0 :=
      (Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4) (hh.trans (map_zero euc2ProdToEuc4CLM).symm)
    have h1 : euc4FstCLM h = 0 :=
      (injective_iff_map_eq_zero _).mp (hρ_bij _ hz).1 _ (by simpa using congrArg Prod.snd hp)
    have h2 : euc4SndCLM h = 0 :=
      (injective_iff_map_eq_zero _).mp hL_bij.1 _
        ((smul_eq_zero.mp (by simpa using congrArg Prod.fst hp)).resolve_left hδ0.ne')
    have h0 : euc4ToEuc2Prod h = (0, 0) := Prod.ext h1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h, h0]; exact map_zero euc2ProdToEuc4CLM
  have hJ_box : ∀ z ∈ cdx25B_annulus, J z ∈ childBAnnProdBox (0 : Euc 2) δ_tor r_mid := fun z hz => by
    refine ⟨(δ_tor • L_end (euc4SndCLM z), ρ (euc4FstCLM z)), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ0.le, hL_norm]
      exact mul_le_of_le_one_right hδ0.le hz.2.2
    · have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
      have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
      rw [mem_closedBall_zero_iff, hρ_norm (euc4FstCLM z) hz1 hz2]
      dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]
  have hJ_inj : Set.InjOn J cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hp := (Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4) hEq
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ (congrArg Prod.snd hp)
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ :=
      hL_bij.1 (smul_right_injective (Euc 2) hδ0.ne' (congrArg Prod.fst hp))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  have hPre := cdx25B2_precomp_regular (M := Euc4) hUJ_open hUBC_open hΨ_cd.contMDiffOn
    (fun z hz => by simpa [chartAt, Function.comp_def] using hΨ_bij z hz) hJ_cd hJ_bij
  refine ⟨{
    U := U_J ∩ J ⁻¹' U_BC, F := Ψ_BC ∘ J, hU := hPre.1
    hSub := fun z hz => ⟨hU2_sub ⟨hz.1, hz.2.1⟩, hUBC_sub (hJ_box z hz)⟩
    hcd := hPre.2.1, hbij := hPre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => hJ_inj hz₁ hz₂ (hΨ_inj (hJ_box z₁ hz₁) (hJ_box z₂ hz₂) hEq) }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = r_mid • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    have hJ1 : J (handleToEuc4 q.1) = euc2ProdToEuc4 (δ_tor • L_end q.1.2.1, r_mid • q.1.1.1) := by
      change euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))),
        ρ (euc4FstCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)))) = _
      rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hρ1]
    change Ψ_BC (J (handleToEuc4 q.1)) = _
    rw [hJ1, hΨ_hi _ _ (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]; linarith)]
    simp only [map_smul]; rfl
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hu32, smul_smul]; congr 1; ring
    have hJ32 : J (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (δ_tor • L_end q.1.2.1, r_end • q.1.1.1) := by
      dsimp only [J]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hρ32]
    change Ψ_BC (J _) = _
    rw [hJ32, hΨ_lo _ _ (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]; linarith)]
  · intro z hz
    set ξ := δ_tor • L_end (euc4SndCLM z)
    set v := ρ (euc4FstCLM z)
    have hξ_mem : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
      rw [mem_closedBall_zero_iff]; dsimp only [ξ]
      rw [norm_smul, Real.norm_of_nonneg hδ0.le, hL_norm]
      exact mul_le_of_le_one_right hδ0.le hz.2.2
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hv_norm : ‖v‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz1 hz2
    have hv_lo : r_end ≤ ‖v‖ := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]
    have hv_hi : ‖v‖ ≤ r_mid := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) r_mid := mem_closedBall_zero_iff.mpr hv_hi
    have hest := hΨ_est ξ hξ_mem v hv_mem
    have hT1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a‖ ≤ 2 * Est.M_T * (r_mid - 1) ^ 2 := by
      have ht := (Est.hTaylor p₀ (Metric.mem_closedBall_self Est.hδ.le) v
        (mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le))).2.2.1
      rw [sub_self, norm_zero, zero_add] at ht
      have hmax : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith)
      have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by
        nlinarith [hmax, le_max_left (0 : ℝ) (‖v‖ - 1)]
      exact ht.trans (mul_le_mul_of_nonneg_left hsq (by linarith [Est.hM]))
    have hF1 : ‖euc4FstCLM (Ψ_BC (J z)) - a‖ ≤ 2 * Est.M_T * (r_mid - 1) ^ 2 + 2 * Est.M_T * δ_tor := by
      have htri := norm_add_le (euc4FstCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))))
        (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a)
      rw [sub_add_sub_cancel] at htri
      exact htri.trans (add_le_add hest.1 hT1) |>.trans (by linarith)
    have hF2_lo : r_end - (2 * Est.M_T * (r_mid - 1) ^ 2 + Est.M_T * δ_tor) ≤ ‖euc4SndCLM (Ψ_BC (J z))‖ := by
      have hsub := hest.2.1
      rw [sub_self, norm_zero, zero_add] at hsub
      have htri := norm_add_le (euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))))
        (v - euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))))
      rw [add_sub_cancel, norm_sub_rev] at htri
      linarith
    have hF2_lt : 1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM (Ψ_BC (J z))‖ < r_mid := fun hgt =>
      hest.2.2 (by rw [hv_norm]; dsimp only [r_of]; nlinarith)
    have hF2_le : ‖euc4SndCLM (Ψ_BC (J z))‖ ≤ r_mid := by
      rcases eq_or_lt_of_le hz1 with h1 | hgt
      · have hvn : ‖v‖ = r_mid := by rw [hv_norm, ← h1]; dsimp only [r_of]; ring
        have hhi := hΨ_hi ξ v (by rw [hvn]; linarith)
        change ‖euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v)))‖ ≤ r_mid
        rw [hhi, childBAnn_euc4Snd_mk, hvn]
      · exact (hF2_lt hgt).le
    have hOpen_sep : z ∈ cdx25B_openAnnulus →
        (∃ ξ' v' : Euc 2, ‖ξ'‖ ≤ δ_tor ∧ r_end < ‖v'‖ ∧ ‖v'‖ ≤ r_end + (r_mid₁ - r_end) / 4 ∧
          Ψ_BC (J z) = T (euc2ProdToEuc4 (p₀ + ξ', v'))) ∨
        r_end + (r_mid₁ - r_end) / 4 - (2 * Est.M_T * (r_mid - 1) ^ 2 + Est.M_T * δ_tor) ≤ ‖euc4SndCLM (Ψ_BC (J z))‖ := by
      intro hzo
      have hv_gt : r_end < ‖v‖ := by
        rw [hv_norm]; dsimp only [r_of]; have hlt : ‖euc4FstCLM z‖ < 3 / 2 := hzo.2.1; nlinarith [hrm1, hrm]
      by_cases hcut : ‖v‖ ≤ r_end + (r_mid₁ - r_end) / 4
      · left
        refine ⟨ξ, v, mem_closedBall_zero_iff.mp hξ_mem, hv_gt, hcut, ?_⟩
        exact hΨ_lo ξ v hcut
      · right
        push Not at hcut
        have hsub := hest.2.1
        rw [sub_self, norm_zero, zero_add] at hsub
        have htri := norm_add_le (euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))))
          (v - euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))))
        rw [add_sub_cancel, norm_sub_rev] at htri
        linarith
    exact ⟨hF1, hF2_lo, hF2_le, hF2_lt, hOpen_sep⟩

end EucBridgePieces

/-! ## Section 3: Complete Zero-`L_push` Euclidean 4D Seam Bridge -/

section FullEucSeamBridge

/-- **Zero-`L_push` Euclidean 4D Seam Bridge (`swSeamAlt_euc_seamBridge`)**:
Given seam estimates `Est` for `T` at `p₀ → a`, an exit face `(a_exit, δ_out, R_out)` inside
`ball (a + t_src • z) (t_src / 5)`, and ANY prescribed `(e_max, δ_max)`, constructs ONE regular
4D annulus `Φ_seam : Cdx25B2RegularAnnulus Euc4` connecting:
- `‖u‖ = 1`: `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)`
- `‖u‖ = 3/2`: `T (p₀ + δ_tor • L_end w, r_end • u)`
inside `swSeamAltConeCollarHull a z t_src r_col × {1 + (r_end - 1)/3 < ‖v‖ ≤ R_out}` with
`16 * r_col ≤ (Est.c_A / (16 * Est.M_T)) * (r_end - 1)` (guaranteeing automatic collar-or-cone
own-torus clearance!) and arbitrarily small `r_end - 1 < e_max`, `δ_tor ≤ δ_max`! -/
theorem swSeamAlt_euc_seamBridge
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2} {z : BoundaryS1}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {L_end : Euc 2 →L[ℝ] Euc 2} (hL_bij : Bijective L_end) (hL_norm : ∀ w, ‖L_end w‖ = ‖w‖)
    {a_exit : Euc 2} {t_src δ_out R_out e_max δ_max c_col : ℝ}
    (_ht_pos : 0 < t_src) (hδout0 : 0 < δ_out) (hRout1 : 1 < R_out)
    (hemax0 : 0 < e_max) (hδmax0 : 0 < δ_max)
    (hccol0 : 0 < c_col) (hccol_le : c_col ≤ Est.c_A / (256 * Est.M_T))
    (hExit_in : Metric.closedBall a_exit δ_out ⊆ Metric.ball (a + t_src • z.1) (t_src / 5))
    (flipW : Bool)
    (hdet : 0 < LinearMap.det
      ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p₀, 0))).comp childBAnnInl4)).comp
        (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    ∃ (r_end δ_tor r_col : ℝ) (Φ_seam : Cdx25B2RegularAnnulus Euc4),
      1 < r_end ∧ r_end < 1 + e_max ∧ r_end < R_out ∧
      0 < δ_tor ∧ δ_tor ≤ δ_max ∧ δ_tor ≤ Est.δ₀ / 4 ∧
      0 < r_col ∧ r_col = c_col * (r_end - 1) ∧
      16 * r_col ≤ (Est.c_A / (16 * Est.M_T)) * (r_end - 1) ∧
      (∀ q : attachingRegion, Φ_seam.F (handleToEuc4 q.1) =
        euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion, Φ_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T (euc2ProdToEuc4 (p₀ + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ p ∈ Φ_seam.F '' cdx25B_annulus,
        euc4FstCLM p ∈ swSeamAltConeCollarHull a z t_src r_col ∧
        1 + (r_end - 1) / 3 < ‖euc4SndCLM p‖ ∧ ‖euc4SndCLM p‖ ≤ R_out) ∧
      (∀ p ∈ Φ_seam.F '' cdx25B_openAnnulus,
        (∃ ξ v : Euc 2, ‖ξ‖ ≤ δ_tor ∧ r_end < ‖v‖ ∧ ‖v‖ ≤ r_end + (r_end - 1) / 4 ∧
          p = T (euc2ProdToEuc4 (p₀ + ξ, v))) ∨
        r_end + (r_end - 1) / 8 ≤ ‖euc4SndCLM p‖) := by
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  have hcA0 : 0 < Est.c_A := Est.hc
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p₀, v))).comp childBAnnInl4)
  -- Choose `ε > 0` small enough for all radii, quadratic-vs-linear bounds, and `childBAnn_seamTransition_phaseBC_regular`.
  let C_B1 : ℝ := min (1 / 8) (Est.c_A / (32 * Est.M_T))
  have hCB1 : 0 < C_B1 := lt_min (by norm_num) (by positivity)
  let ε : ℝ := min (e_max / 2) (min ((R_out - 1) / 8) (min (Est.ε₀ / 8)
    (min (C_B1 / (4 * Est.M_T)) (min (1 / (512 * Est.M_st * Est.M_T))
      (c_col / (128 * Est.M_T))))))
  have hε0 : 0 < ε :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith [Est.hε])
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hε_emax : ε ≤ e_max / 2 := min_le_left _ _
  have hε_R : ε ≤ (R_out - 1) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_ε0 : ε ≤ Est.ε₀ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_B1 : ε ≤ C_B1 / (4 * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_B2 : ε ≤ 1 / (512 * Est.M_st * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_quad : ε ≤ c_col / (128 * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let r_end : ℝ := 1 + ε
  let r_mid₁ : ℝ := 1 + 2 * ε
  let r_mid : ℝ := 1 + 3 * ε
  let r_mid_hi : ℝ := 1 + 4 * ε
  let r_col : ℝ := c_col * ε
  have hrcol0 : 0 < r_col := by dsimp only [r_col]; positivity
  -- Choose `δ_tor > 0` small enough for Phase BC and strict inclusion inside `ball a r_col` and radial margin `ε / 16`.
  let K_st : ℝ := 2 * Est.M_st / ε
  have hKst0 : 0 < K_st := by dsimp only [K_st]; positivity
  let C_δ1 : ℝ := min (Est.c_A / 4) (min (1 / 16) (ε / 16))
  have hCδ1 : 0 < C_δ1 := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let δ_tor : ℝ := min δ_max (min (Est.δ₀ / 4) (min (r_col / (4 * Est.M_T))
    (min (C_δ1 / Est.M_T) (min (1 / (8 * K_st * Est.M_T)) (Est.c_A / (128 * Est.M_T ^ 2))))))
  have hδ0 : 0 < δ_tor :=
    lt_min hδmax0 (lt_min (by linarith [Est.hδ]) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hδ_max : δ_tor ≤ δ_max := min_le_left _ _
  have hδ_δ0 : δ_tor ≤ Est.δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rcol : δ_tor ≤ r_col / (4 * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_C1 : δ_tor ≤ C_δ1 / Est.M_T :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_K : δ_tor ≤ 1 / (8 * K_st * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_A : δ_tor ≤ Est.c_A / (128 * Est.M_T ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- Arithmetic inequalities for Phase BC and radial / ball bounds:
  have hMδ_rcol : 2 * Est.M_T * δ_tor ≤ r_col / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * Est.M_T by positivity)).mp hδ_rcol; linarith
  have hQuad_rcol : 2 * Est.M_T * (4 * ε) ^ 2 ≤ r_col / 4 := by
    have h := (le_div_iff₀ (show 0 < 128 * Est.M_T by positivity)).mp hε_quad
    dsimp only [r_col]; nlinarith [h, hε0, hMT0]
  have hQuad_ε : 2 * Est.M_T * (3 * ε) ^ 2 ≤ ε / 16 := by
    have h := (le_div_iff₀ (show 0 < 512 * Est.M_st * Est.M_T by positivity)).mp hε_B2
    have h1 : 512 * Est.M_T * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_right Est.hS (show 0 ≤ 512 * Est.M_T * ε by positivity)
      linarith
    nlinarith [h1, hε0, hMT0]
  have hSmall_B1 : Est.M_T * (r_mid - 1) ≤ C_B1 := by
    have h := (le_div_iff₀ (show 0 < 4 * Est.M_T by positivity)).mp hε_B1
    dsimp only [r_mid]; nlinarith [hMT0]
  have hSmall_B2 : (2 * Est.M_st / (r_mid - r_mid₁)) * (2 * Est.M_T * (r_mid - 1) ^ 2) ≤ 1 / 8 := by
    have h := (le_div_iff₀ (show 0 < 512 * Est.M_st * Est.M_T by positivity)).mp hε_B2
    rw [show r_mid - r_mid₁ = ε by dsimp only [r_mid, r_mid₁]; ring,
        show r_mid - 1 = 3 * ε by dsimp only [r_mid]; ring]
    have hrew : 2 * Est.M_st / ε * (2 * Est.M_T * (3 * ε) ^ 2) = 36 * Est.M_st * Est.M_T * ε := by
      field_simp [hε0.ne']; ring
    rw [hrew]; nlinarith
  have hSmall_δ1 : Est.M_T * δ_tor ≤ C_δ1 := by
    have h := (le_div_iff₀ hMT0).mp hδ_C1; linarith
  have hSmall_δ1_BC : Est.M_T * δ_tor ≤ min (Est.c_A / 4) (min (1 / 16) ((r_mid - r_mid₁) / 4)) := by
    refine le_min (hSmall_δ1.trans (min_le_left _ _))
      (le_min (hSmall_δ1.trans ((min_le_right _ _).trans (min_le_left _ _))) ?_)
    have h16 := hSmall_δ1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [show r_mid - r_mid₁ = ε by dsimp only [r_mid, r_mid₁]; ring]; linarith
  have hSmall_δ2 : (2 * Est.M_st / (r_mid₁ - r_end)) * (Est.M_T * δ_tor) ≤ 1 / 8 := by
    have h := (le_div_iff₀ (show 0 < 8 * K_st * Est.M_T by positivity)).mp hδ_K
    rw [show r_mid₁ - r_end = ε by dsimp only [r_mid₁, r_end]; ring]
    change K_st * (Est.M_T * δ_tor) ≤ 1 / 8; linarith
  have hSmall_δ3 : (3 + 2 * Est.M_st / (r_mid₁ - r_end) * δ_tor) * (Est.M_T * δ_tor) ≤
      Est.c_A / (32 * Est.M_T) := by
    have hA := (le_div_iff₀ (show 0 < 128 * Est.M_T ^ 2 by positivity)).mp hδ_A
    have hK := (le_div_iff₀ (show 0 < 8 * K_st * Est.M_T by positivity)).mp hδ_K
    have hKδ : K_st * δ_tor ≤ 1 := by
      have := mul_le_mul_of_nonneg_left Est.hM (show 0 ≤ K_st * δ_tor by positivity); linarith
    rw [show r_mid₁ - r_end = ε by dsimp only [r_mid₁, r_end]; ring]
    change (3 + K_st * δ_tor) * (Est.M_T * δ_tor) ≤ Est.c_A / (32 * Est.M_T)
    rw [le_div_iff₀ (show 0 < 32 * Est.M_T by positivity)]
    have hMδ_pos : 0 < Est.M_T * δ_tor := mul_pos hMT0 hδ0
    have h1 : (3 + K_st * δ_tor) * (Est.M_T * δ_tor) ≤ 4 * (Est.M_T * δ_tor) := by nlinarith [hKδ, hMδ_pos]
    have h2 : 4 * (Est.M_T * δ_tor) * (32 * Est.M_T) = 128 * Est.M_T ^ 2 * δ_tor := by ring
    nlinarith [h1, h2, hA, hMT0]
  -- Piece 1: `Φ_A` via compiled `s31c_seam_stageA_adapter4D` inside `H_out = swSeamAltConeCollarHull a z t_src r_col`.
  let H_out : Set (Euc 2) := swSeamAltConeCollarHull a z t_src r_col
  have hH_exit : Metric.closedBall a_exit δ_out ⊆ H_out :=
    hExit_in.trans (swSeamAltConeCollarHull_ball_src a z t_src r_col)
  have hH_tgt : ∀ w : Euc 2, ‖w‖ ≤ 1 → a + δ_tor • (A_T 0).comp L_end w ∈ H_out := fun w hw => by
    apply swSeamAltConeCollarHull_ball_a a z t_src r_col
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
    have hAT0 : ‖A_T 0‖ ≤ Est.M_T :=
      (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ ⟨(p₀, 0),
        ⟨Metric.mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩).2.2.1
    have hLw : ‖(A_T 0) (L_end w)‖ ≤ Est.M_T := by
      calc ‖A_T 0 (L_end w)‖ ≤ ‖A_T 0‖ * ‖L_end w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Est.M_T * 1 := by rw [hL_norm]; exact mul_le_mul hAT0 hw (norm_nonneg w) hMT0.le
        _ = Est.M_T := mul_one _
    calc δ_tor * ‖(A_T 0) (L_end w)‖ ≤ δ_tor * Est.M_T := mul_le_mul_of_nonneg_left hLw hδ0.le
      _ < r_col := by linarith
  have hdet' : 0 < LinearMap.det (((A_T 0).comp L_end).comp (tgReflY2D flipW)).toLinearMap := by
    simpa only [A_T, ContinuousLinearMap.comp_assoc] using hdet
  have hrmhi_gt1 : 1 < r_mid_hi := by dsimp only [r_mid_hi]; linarith
  have hrmhi_lt_Rout : r_mid_hi < R_out := by dsimp only [r_mid_hi]; linarith
  obtain ⟨U_A, Φ_AF, hUA_open, hUA_sub, hΦA_cd, hΦA_bij, hΦA_inj, hΦA_in, hΦA_out, hΦA_rng⟩ :=
    s31c_seam_stageA_adapter4D hδout0 hδ0 hrmhi_gt1 hrmhi_lt_Rout
      (swSeamAltConeCollarHull_isOpen a z t_src r_col)
      (swSeamAltConeCollarHull_convex a z t_src r_col)
      hH_exit (M_tgt := (A_T 0).comp L_end) hH_tgt flipW hdet'
  let Φ_A : Cdx25B2RegularAnnulus Euc4 := {
    U := U_A, F := Φ_AF, hU := hUA_open, hSub := hUA_sub
    hcd := hΦA_cd.contMDiffOn
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hΦA_bij p hp
    hinj := hΦA_inj }
  -- Piece 2: `Φ_star`
  obtain ⟨Φ_star, hSt_in, hSt_out, hSt_est⟩ :=
    swSeamAlt_starContract_regular hWt_open hT_cd Est hL_bij hL_norm
      (r_mid := r_mid) (r_mid_hi := r_mid_hi) (δ_tor := δ_tor)
      (by dsimp only [r_mid]; linarith) (by dsimp only [r_mid, r_mid_hi]; linarith)
      (by dsimp only [r_mid_hi]; linarith) hδ0
  -- Piece 3: `Φ_BC`
  obtain ⟨Φ_BC, hBC_in, hBC_out, hBC_est⟩ :=
    swSeamAlt_phaseBC_annulus hWt_open hT_cd Est hL_bij hL_norm
      (r_end := r_end) (r_mid₁ := r_mid₁) (r_mid := r_mid) (δ_tor := δ_tor)
      (by dsimp only [r_end]; linarith) (by dsimp only [r_end, r_mid₁]; linarith)
      (by dsimp only [r_mid₁, r_mid]; linarith) (by dsimp only [r_mid]; linarith)
      hδ0 hδ_δ0 hSmall_B1 hSmall_B2 hSmall_δ1_BC hSmall_δ2 hSmall_δ3
  -- Join `Φ_A` and `Φ_star` in open room `V₁ := {p | p.1 ∈ ball a r_col ∧ 1 + (7/2)*ε < ‖p.2‖ ∧ ‖p.2‖ < R_out}`:
  let V₁ : Set Euc4 := {p : Euc4 | euc4FstCLM p ∈ Metric.ball a r_col ∧
    1 + (7 / 2 : ℝ) * ε < ‖euc4SndCLM p‖ ∧ ‖euc4SndCLM p‖ < R_out}
  have hV₁_open : IsOpen V₁ :=
    (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSep_ASt : Disjoint (Φ_A.F '' cdx25B_openAnnulus) (Φ_star.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    have h1 := (hΦA_rng p₁ ⟨hp₁.1, hp₁.2.1.le, hp₁.2.2⟩).2.2.2.2 hp₁.2.1
    have h2 := (hSt_est p₂ hp₂).2.2.1
    change r_mid_hi < ‖euc4SndCLM (Φ_A.F p₁)‖ at h1
    rw [hEq] at h2; linarith
  have hRoom₁ : ∀ q : attachingRegion, Φ_star.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [hSt_in q]
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hAT0 : ‖A_T 0‖ ≤ Est.M_T :=
      (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ ⟨(p₀, 0),
        ⟨Metric.mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩).2.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [childBAnn_euc4Fst_mk, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
      have hLw : ‖A_T 0 (L_end q.1.2.1)‖ ≤ Est.M_T := by
        calc ‖A_T 0 (L_end q.1.2.1)‖ ≤ ‖A_T 0‖ * ‖L_end q.1.2.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Est.M_T * 1 := by rw [hL_norm]; exact mul_le_mul hAT0 (mem_closedBall_zero_iff.mp q.1.2.2) (norm_nonneg _) hMT0.le
          _ = Est.M_T := mul_one _
      calc δ_tor * ‖A_T 0 (L_end q.1.2.1)‖ ≤ δ_tor * Est.M_T := mul_le_mul_of_nonneg_left hLw hδ0.le
        _ < r_col := by linarith
    · rw [childBAnn_euc4Snd_mk, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid_hi]; linarith), hu1, mul_one]
      dsimp only [r_mid_hi]; linarith
    · rw [childBAnn_euc4Snd_mk, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid_hi]; linarith), hu1, mul_one]
      dsimp only [r_mid_hi]; linarith
  obtain ⟨Φ_AS, hAS_in, hAS_out, hAS_sub, hAS_open⟩ :=
    cdx25B2_join_annuli Φ_A Φ_star hV₁_open (fun q => (hΦA_out q).trans (hSt_in q).symm) hSep_ASt hRoom₁
  -- Join `Φ_AS` and `Φ_BC` in open room `V₂ := {p | p.1 ∈ ball a r_col ∧ 1 + (5/2)*ε < ‖p.2‖ ∧ ‖p.2‖ < R_out}`:
  let V₂ : Set Euc4 := {p : Euc4 | euc4FstCLM p ∈ Metric.ball a r_col ∧
    1 + (5 / 2 : ℝ) * ε < ‖euc4SndCLM p‖ ∧ ‖euc4SndCLM p‖ < R_out}
  have hV₂_open : IsOpen V₂ :=
    (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSep_AS_BC : Disjoint (Φ_AS.F '' cdx25B_openAnnulus) (Φ_BC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro p hp₁ ⟨q₂, hq₂, rfl⟩
    have hBC_le := (hBC_est q₂ hq₂).2.2.1
    rcases hAS_open hp₁ with (⟨q₁, hq₁, hEq⟩ | hV1) | ⟨q₁, hq₁, hEq⟩
    · have h1 := (hΦA_rng q₁ hq₁).2.1
      change r_mid_hi ≤ ‖euc4SndCLM (Φ_A.F q₁)‖ at h1
      rw [hEq] at h1; dsimp only [r_mid, r_mid_hi] at *; linarith
    · have h1 := hV1.2.1; dsimp only [r_mid] at *; linarith
    · have h1 := (hSt_est q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩).2.2.2.2 hq₁.2.1
      rw [hEq] at h1; linarith
  have hRoom₂ : ∀ q : attachingRegion, Φ_BC.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    have hmem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    have h1 := (hBC_est _ hmem).1
    rw [hBC_in q]
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← hBC_in q]
      have hsq : (3 * ε) ^ 2 ≤ (4 * ε) ^ 2 := by nlinarith
      have hq3 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ r_col / 4 := by
        rw [show r_mid - 1 = 3 * ε by dsimp only [r_mid]; ring]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hQuad_rcol
      linarith
    · rw [childBAnn_euc4Snd_mk, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith), hu1, mul_one]
      dsimp only [r_mid]; linarith
    · rw [childBAnn_euc4Snd_mk, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith), hu1, mul_one]
      dsimp only [r_mid]; linarith
  obtain ⟨Φ_seam, hS_in, hS_out, hS_sub, hS_open⟩ :=
    cdx25B2_join_annuli Φ_AS Φ_BC hV₂_open (fun q => (hAS_out q).trans ((hSt_out q).trans (hBC_in q).symm))
      hSep_AS_BC hRoom₂
  have hMδ_ε : Est.M_T * δ_tor ≤ ε / 16 :=
    hSmall_δ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r_end, δ_tor, r_col, Φ_seam,
    by dsimp only [r_end]; linarith, by dsimp only [r_end]; linarith, by dsimp only [r_end]; linarith,
    hδ0, hδ_max, hδ_δ0, hrcol0,
    by dsimp only [r_col, r_end]; ring,
    by
      have h1 : 16 * c_col ≤ Est.c_A / (16 * Est.M_T) := by
        have h := mul_le_mul_of_nonneg_left hccol_le (by norm_num : (0 : ℝ) ≤ 16)
        exact h.trans_eq (by field_simp [hMT0.ne']; ring)
      have h2 := mul_le_mul_of_nonneg_right h1 hε0.le
      dsimp only [r_col, r_end]; linarith,
    fun q => (hS_in q).trans ((hAS_in q).trans (hΦA_in q)),
    fun q => (hS_out q).trans (hBC_out q), ?_, ?_⟩
  · intro p hp
    have hInGood : ∀ q ∈ Φ_A.F '' cdx25B_annulus ∪ V₁ ∪ Φ_star.F '' cdx25B_annulus ∪ V₂ ∪ Φ_BC.F '' cdx25B_annulus,
        euc4FstCLM q ∈ H_out ∧ 1 + (r_end - 1) / 3 < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ ≤ R_out := by
      rintro q ((((⟨x, hx, rfl⟩ | hV1) | ⟨x, hx, rfl⟩) | hV2) | ⟨x, hx, rfl⟩)
      · have hr := hΦA_rng x hx
        refine ⟨hr.1, ?_, hr.2.2.1⟩
        have : r_mid_hi ≤ ‖euc4SndCLM (Φ_A.F x)‖ := hr.2.1
        dsimp only [r_end, r_mid_hi] at *; linarith
      · exact ⟨swSeamAltConeCollarHull_ball_a a z t_src r_col hV1.1,
          by dsimp only [r_end]; linarith [hV1.2.1], hV1.2.2.le⟩
      · have hs := hSt_est x hx
        refine ⟨swSeamAltConeCollarHull_ball_a a z t_src r_col ?_,
          by dsimp only [r_end, r_mid] at *; linarith [hs.2.1],
          by dsimp only [r_mid_hi] at *; linarith [hs.2.2.1]⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : 2 * Est.M_T * (r_mid_hi - 1) ^ 2 ≤ r_col / 4 := by
          rw [show r_mid_hi - 1 = 4 * ε by dsimp only [r_mid_hi]; ring]; exact hQuad_rcol
        linarith [hs.1]
      · exact ⟨swSeamAltConeCollarHull_ball_a a z t_src r_col hV2.1,
          by dsimp only [r_end]; linarith [hV2.2.1], hV2.2.2.le⟩
      · have hb := hBC_est x hx
        refine ⟨swSeamAltConeCollarHull_ball_a a z t_src r_col ?_, ?_,
          by dsimp only [r_mid] at *; linarith [hb.2.2.1]⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hsq : (3 * ε) ^ 2 ≤ (4 * ε) ^ 2 := by nlinarith
          have h1 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ r_col / 4 := by
            rw [show r_mid - 1 = 3 * ε by dsimp only [r_mid]; ring]
            exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hQuad_rcol
          linarith [hb.1]
        · have hq3 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ ε / 16 := by
            rw [show r_mid - 1 = 3 * ε by dsimp only [r_mid]; ring]; exact hQuad_ε
          dsimp only [r_end] at *; linarith [hb.2.1]
    apply hInGood p
    rcases hS_sub hp with (hAS | hV2) | hBC
    · rcases hAS_sub hAS with (hA | hV1) | hSt
      · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hV1)))
      · exact Or.inl (Or.inl (Or.inr hSt))
    · exact Or.inl (Or.inr hV2)
    · exact Or.inr hBC
  · intro p hp
    rcases hS_open hp with (hAS | hV2) | ⟨x, hx, rfl⟩
    · right
      rcases hAS_sub hAS with (⟨x, hx, rfl⟩ | hV1) | ⟨x, hx, rfl⟩
      · have hr : r_mid_hi ≤ ‖euc4SndCLM (Φ_A.F x)‖ := (hΦA_rng x hx).2.1
        dsimp only [r_end, r_mid_hi] at *; linarith
      · dsimp only [r_end]; linarith [hV1.2.1]
      · have hs := (hSt_est x hx).2.1
        dsimp only [r_end, r_mid] at *; linarith
    · right; dsimp only [r_end]; linarith [hV2.2.1]
    · have hbc := (hBC_est x ⟨hx.1, hx.2.1.le, hx.2.2⟩).2.2.2.2 hx
      rcases hbc with ⟨ξ, v, hξ, hv1, hv2, hEq⟩ | hlo
      · left
        refine ⟨ξ, v, hξ, hv1, ?_, hEq⟩
        rw [show r_mid₁ - r_end = r_end - 1 by dsimp only [r_mid₁, r_end]; ring] at hv2
        exact hv2
      · right
        have hq3 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ ε / 16 := by
          rw [show r_mid - 1 = 3 * ε by dsimp only [r_mid]; ring]; exact hQuad_ε
        rw [show r_mid₁ - r_end = ε by dsimp only [r_mid₁, r_end]; ring] at hlo
        dsimp only [r_end] at *; linarith

end FullEucSeamBridge

#print axioms swSeamAltConeCollarHull_isOpen
#print axioms swSeamAltConeCollarHull_convex
#print axioms swSeamAltConeCollarHull_mem_bounds
#print axioms swSeamAlt_radialReverse2D_regular
#print axioms swSeamAlt_starContract_regular
#print axioms swSeamAlt_phaseBC_annulus
#print axioms swSeamAlt_euc_seamBridge

end Poincare4DModern.Core
