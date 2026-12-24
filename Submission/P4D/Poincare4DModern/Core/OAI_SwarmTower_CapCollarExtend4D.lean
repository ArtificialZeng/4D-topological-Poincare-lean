import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Stage2CollarGlue4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_KinkyLayerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Cap Collar Extension Across the Torus-Outlet Seam (`OAI_SwarmTower_CapCollarExtend4D`)

Bridges ANY `SmoothCap4D (basis{A,B} j)` (embedded or balanced kinky!) attached to a stage
`S₁ : SmoothModelSurfaceStage4D b₁` equipped with `E₁ : IntrinsicStageAtlas_ST S₁ (1/8) _ _ s_im₁`
across the `stage2CollarH_ST` torus-outlet collar into a `CInfFramedDisc b_col` (`f_ext`) such that:
1. `(E₁.Ψ ∘ C₁.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle] (f_ext.extMap ∘ complexTwoToEuc4CLE_A8)`
   (exact collar match required by A8's `kinkyDisc_oai_stage_in_outletDisk_open_A8`!),
2. `f_ext` is regular on `ClosedD2`,
3. If `C.disc.framing` is injective (embedded cap, e.g. A3's standard basis caps), then
   `f_ext.framing` is injective (giving an embedded framed `DiffeoOn` outlet disk in `ℂ²`!),
4. For ANY immersed cap `C` (with interior transverse double points and no triple points), `f_ext`
   preserves `h_dp_open`, `h_dp_transv`, `h_no_triple`, the exact signed self-intersection sum
   `discSelfInterSignSum orient f_ext = discSelfInterSignSum orient C.disc`, and the exact double-point
   count,
5. Every interior core point `f_ext.extMap (euc2ProdToEuc4 (u, 0))` (`‖u‖ < 1`) lies either in
   `C.disc.framing '' {p | (p.1 : Euc2) ∈ OpenD2}` or in the signed outer torus collar
   `S₁.torusMap j '' {torusThickMap θφ v | 1 < dist², (if side then v 0 < 0 else 0 < v 0)}`,
   guaranteeing automatic disjointness from `E₁.Ψ '' C₁.zeroSection` and across all outlets `(j, f)`.

Zero `sorry`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Section 1 — Smooth Global Radial Squash & Local-to-Global Extension -/

section SmoothGlobalSquash

/-- Smooth global map `Euc2 → Euc2` equal to `id` on `closedBall 0 a` and mapping all of `Euc2`
into `ball 0 b` (`0 < a < b`). -/
def squashBall2D_ST (a b : ℝ) (u : Euc2) : Euc2 :=
  let c := (b - a) / 2
  let t := Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / ((a + c) ^ 2 - a ^ 2))
  ((1 - t) + t * (a / Real.sqrt (‖u‖ ^ 2 + 1))) • u

lemma squashBall2D_ST_eq_id {a b : ℝ} (ha : 0 < a) (hab : a < b) {u : Euc2} (hu : ‖u‖ ≤ a) :
    squashBall2D_ST a b u = u := by
  have hc : 0 < (b - a) / 2 := by linarith
  have hden : 0 < (a + (b - a) / 2) ^ 2 - a ^ 2 := by nlinarith
  have hnum : ‖u‖ ^ 2 - a ^ 2 ≤ 0 := by nlinarith [norm_nonneg u]
  have ht0 : Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / ((a + (b - a) / 2) ^ 2 - a ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  unfold squashBall2D_ST
  dsimp only
  rw [ht0, sub_zero, zero_mul, add_zero, one_smul]

lemma squashBall2D_ST_norm_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : Euc2) :
    ‖squashBall2D_ST a b u‖ < b := by
  let c := (b - a) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hden : 0 < (a + c) ^ 2 - a ^ 2 := by nlinarith
  let t := Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / ((a + c) ^ 2 - a ^ 2))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have hsq_pos : 0 < Real.sqrt (‖u‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hfrac_lt : ‖u‖ / Real.sqrt (‖u‖ ^ 2 + 1) < 1 := by
    rw [div_lt_one hsq_pos, Real.lt_sqrt (norm_nonneg u)]
    linarith
  have hcoeff_nn : 0 ≤ (1 - t) + t * (a / Real.sqrt (‖u‖ ^ 2 + 1)) :=
    add_nonneg (by linarith) (mul_nonneg ht0 (div_nonneg ha.le hsq_pos.le))
  have hnorm : ‖squashBall2D_ST a b u‖ =
      (1 - t) * ‖u‖ + t * (a * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + 1))) := by
    change ‖((1 - t) + t * (a / Real.sqrt (‖u‖ ^ 2 + 1))) • u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
    ring
  rw [hnorm]
  by_cases hle : ‖u‖ ≤ a + c
  · have h1 : a * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + 1)) < a := by nlinarith
    have h2 : (1 - t) * ‖u‖ + t * (a * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + 1))) ≤
        (1 - t) * (a + c) + t * a := by
      have hA : (1 - t) * ‖u‖ ≤ (1 - t) * (a + c) := mul_le_mul_of_nonneg_left hle (by linarith)
      have hB : t * (a * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + 1))) ≤ t * a :=
        mul_le_mul_of_nonneg_left h1.le ht0
      linarith
    have h3 : (1 - t) * (a + c) + t * a ≤ a + c := by nlinarith
    have h4 : a + c < b := by dsimp [c]; linarith
    linarith
  · push Not at hle
    have hge1 : 1 ≤ (‖u‖ ^ 2 - a ^ 2) / ((a + c) ^ 2 - a ^ 2) := by
      rw [one_le_div hden]; nlinarith [norm_nonneg u]
    have ht_eq1 : t = 1 := Real.smoothTransition.one_of_one_le hge1
    rw [ht_eq1, sub_self, zero_mul, zero_add, one_mul]
    nlinarith

lemma squashBall2D_ST_contDiff (a b : ℝ) : ContDiff ℝ ∞ (squashBall2D_ST a b) := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  have ht : ContDiff ℝ ∞ (fun u : Euc2 =>
      Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / ((a + (b - a) / 2) ^ 2 - a ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => Real.sqrt (‖u‖ ^ 2 + 1)) :=
    ContDiff.sqrt (hnsq.add contDiff_const) (fun u => by positivity)
  have hdiv : ContDiff ℝ ∞ (fun u : Euc2 => a / Real.sqrt (‖u‖ ^ 2 + 1)) :=
    contDiff_const.div hsq (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
  unfold squashBall2D_ST
  exact ((contDiff_const.sub ht).add (ht.mul hdiv)).smul contDiff_id

/-- Extend any locally smooth map `F` defined on an open neighborhood of `closedBall 0 a ×ˢ closedBall 0 c`
(in `(u, v)` coordinates of `Euc4`) to a globally smooth `ContMDiff ∞` map `Euc4 → M` agreeing
identically with `F` on `{‖u‖ ≤ a ∧ ‖v‖ ≤ c}`. -/
lemma extendLocalSmoothToGlobal_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set Euc4} {F : Euc4 → M} {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hSub : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < b ∧ ‖(euc4ToEuc2Prod q).2‖ < d} ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U) :
    ∃ F_glob : Euc4 → M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glob ∧
      (∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ ≤ a → ‖(euc4ToEuc2Prod q).2‖ ≤ c → F_glob q = F q) := by
  let S : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (squashBall2D_ST a b (euc4ToEuc2Prod q).1,
      squashBall2D_ST c d (euc4ToEuc2Prod q).2)
  have hS_cd : ContDiff ℝ ∞ S :=
    euc2ProdToEuc4CLE_ST.contDiff.comp
      (((squashBall2D_ST_contDiff a b).comp (contDiff_fst.comp euc2ProdToEuc4CLE_ST.symm.contDiff)).prodMk
        ((squashBall2D_ST_contDiff c d).comp (contDiff_snd.comp euc2ProdToEuc4CLE_ST.symm.contDiff)))
  refine ⟨F ∘ S, ?_, fun q h1 h2 => ?_⟩
  · rw [← contMDiffOn_univ]
    refine hF.comp hS_cd.contMDiff.contMDiffOn fun q _ => hSub ?_
    change ‖(euc4ToEuc2Prod (S q)).1‖ < b ∧ ‖(euc4ToEuc2Prod (S q)).2‖ < d
    simp only [S, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨squashBall2D_ST_norm_lt ha hab _, squashBall2D_ST_norm_lt hc hcd _⟩
  · change F (S q) = F q
    congr 1
    simp only [S, squashBall2D_ST_eq_id ha hab h1, squashBall2D_ST_eq_id hc hcd h2]
    exact euc2ProdToEuc4_euc4ToEuc2Prod q

end SmoothGlobalSquash

/-! ## Section 2 — Concave Linear-Core Radial Diffeomorphisms (`capRadMap_ST` & `normalSquashMap_ST`) -/

section ConcaveRadialMaps

/-- Local helper: Fréchet derivative of `w ↦ ‖w‖` on `ℂ \ {0}`. -/
private lemma hasFDerivAt_norm_cap_ST {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasFDerivAt_id z).norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp_hasFDerivAt z hsq
  have heq : ((fun x : ℝ => Real.sqrt x) ∘ fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => ‖w‖ :=
    funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [heq, Real.sqrt_sq (norm_nonneg z)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnz]

/-- Strictly increasing `C^∞` concave radial profile `capRadFun_ST r_dp : ℝ → ℝ` for `0 ≤ r_dp < 1`:
- `capRadFun_ST r_dp r = (4 * r_mid) * r` for `r ≤ r₀` (linear scaling mapping `[0, r₀]` onto
  `[0, (r_mid + r_dp) / 2] ⊃ [0, r_dp]`, where `r_mid := max (1/2) ((1 + r_dp)/2)` and
  `r₀ := 1/4 - (r_mid - r_dp) / (8 * r_mid) ∈ [1/8, 1/4)`),
- `capRadFun_ST r_dp r = 1 - 2 * (1 - r_mid) * (3/4 - r)` for `r ≥ 1/4`,
- `capRadFun_ST r_dp (3/4) = 1`, and `deriv (capRadFun_ST r_dp) r ≥ 2 * (1 - r_mid) > 0` everywhere! -/
def capRadMid_ST (r_dp : ℝ) : ℝ := max (1 / 2) ((1 + r_dp) / 2)
def capRadDelta_ST (r_dp : ℝ) : ℝ := (capRadMid_ST r_dp - r_dp) / (8 * capRadMid_ST r_dp)
def capRadLinearEnd_ST (r_dp : ℝ) : ℝ := 1 / 4 - capRadDelta_ST r_dp

def capRadFun_ST (r_dp : ℝ) (r : ℝ) : ℝ :=
  let r_mid := capRadMid_ST r_dp
  let a' := 4 * r_mid
  let b' := 2 * (1 - r_mid)
  let δ := capRadDelta_ST r_dp
  let x := 3 / 4 - r
  let lam := Real.smoothTransition ((x - 1 / 2) / δ)
  1 - ((1 - lam) * (b' * x) + lam * (1 - a' * (3 / 4 - x)))

lemma capRadMid_ST_bounds {r_dp : ℝ} (_h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    1 / 2 ≤ capRadMid_ST r_dp ∧ r_dp < capRadMid_ST r_dp ∧ capRadMid_ST r_dp < 1 := by
  unfold capRadMid_ST
  refine ⟨le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by norm_num) (by linarith)⟩

lemma capRadDelta_ST_bounds {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    0 < capRadDelta_ST r_dp ∧ capRadDelta_ST r_dp ≤ 1 / 8 := by
  obtain ⟨hm1, hmr, _⟩ := capRadMid_ST_bounds h0 h1
  unfold capRadDelta_ST
  have hden : 0 < 8 * capRadMid_ST r_dp := by linarith
  refine ⟨div_pos (by linarith) hden, (div_le_iff₀ hden).mpr (by linarith)⟩

lemma capRadLinearEnd_ST_bounds {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    1 / 8 ≤ capRadLinearEnd_ST r_dp ∧ capRadLinearEnd_ST r_dp < 1 / 4 := by
  obtain ⟨hd0, hd8⟩ := capRadDelta_ST_bounds h0 h1
  unfold capRadLinearEnd_ST; constructor <;> linarith

lemma capRadFun_ST_eq_linear {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) {r : ℝ}
    (hr : r ≤ capRadLinearEnd_ST r_dp) :
    capRadFun_ST r_dp r = (4 * capRadMid_ST r_dp) * r := by
  obtain ⟨hd0, _⟩ := capRadDelta_ST_bounds h0 h1
  have hge1 : 1 ≤ ((3 / 4 - r) - 1 / 2) / capRadDelta_ST r_dp := by
    rw [one_le_div hd0]; unfold capRadLinearEnd_ST at hr; linarith
  unfold capRadFun_ST
  dsimp only
  rw [Real.smoothTransition.one_of_one_le hge1]; ring

lemma capRadFun_ST_eq_outer {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) {r : ℝ} (hr : 1 / 4 ≤ r) :
    capRadFun_ST r_dp r = 1 - 2 * (1 - capRadMid_ST r_dp) * (3 / 4 - r) := by
  obtain ⟨hd0, _⟩ := capRadDelta_ST_bounds h0 h1
  have hle0 : ((3 / 4 - r) - 1 / 2) / capRadDelta_ST r_dp ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
  unfold capRadFun_ST
  dsimp only
  rw [Real.smoothTransition.zero_of_nonpos hle0]; ring

lemma capRadFun_ST_at_three_quarters {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    capRadFun_ST r_dp (3 / 4) = 1 := by
  rw [capRadFun_ST_eq_outer h0 h1 (by norm_num)]; ring

lemma capRadFun_ST_at_linearEnd_gt {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    r_dp < capRadFun_ST r_dp (capRadLinearEnd_ST r_dp) := by
  rw [capRadFun_ST_eq_linear h0 h1 le_rfl]
  obtain ⟨hm1, hmr, _⟩ := capRadMid_ST_bounds h0 h1
  have hm_ne : capRadMid_ST r_dp ≠ 0 := by linarith
  unfold capRadLinearEnd_ST capRadDelta_ST
  have hmul : (4 * capRadMid_ST r_dp) * ((capRadMid_ST r_dp - r_dp) / (8 * capRadMid_ST r_dp)) =
      (capRadMid_ST r_dp - r_dp) / 2 := by
    field_simp [hm_ne]; ring
  linarith

lemma capRadFun_ST_contDiff (r_dp : ℝ) : ContDiff ℝ ∞ (capRadFun_ST r_dp) := by
  unfold capRadFun_ST
  have hlam : ContDiff ℝ ∞ (fun r : ℝ =>
      Real.smoothTransition (((3 / 4 - r) - 1 / 2) / capRadDelta_ST r_dp)) :=
    Real.smoothTransition.contDiff.comp ((((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))
  exact contDiff_const.sub (((contDiff_const.sub hlam).mul (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
    (hlam.mul (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (contDiff_const.sub contDiff_id))))))

lemma capRadFun_ST_deriv_pos {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) (r : ℝ) :
    0 < deriv (capRadFun_ST r_dp) r := by
  obtain ⟨hm1, _, hm2⟩ := capRadMid_ST_bounds h0 h1
  obtain ⟨hd0, _⟩ := capRadDelta_ST_bounds h0 h1
  set r_mid := capRadMid_ST r_dp
  set a' := 4 * r_mid
  set b' := 2 * (1 - r_mid)
  set δ := capRadDelta_ST r_dp
  have ha'_ge : 2 ≤ a' := by dsimp [a']; linarith
  have hb'_pos : 0 < b' := by dsimp [b']; linarith
  have hb'_le : b' ≤ 1 := by dsimp [b']; linarith
  have hA_d : HasDerivAt (fun t : ℝ => 1 - b' * (3 / 4 - t)) b' r := by
    have h1' := ((hasDerivAt_const r (3 / 4 : ℝ)).fun_sub (hasDerivAt_id r)).const_mul b'
    have h2' := (hasDerivAt_const r (1 : ℝ)).fun_sub h1'
    exact h2'.congr_deriv (by ring)
  by_cases hr : 1 / 4 < r
  · have hev : capRadFun_ST r_dp =ᶠ[𝓝 r] fun t => 1 - b' * (3 / 4 - t) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hr)
        fun t ht => capRadFun_ST_eq_outer h0 h1 (show 1 / 4 < t from ht).le
    rw [hev.deriv_eq, hA_d.deriv]; exact hb'_pos
  · push Not at hr
    set x := 3 / 4 - r
    have hlam_d : HasDerivAt (fun t : ℝ => Real.smoothTransition (((3 / 4 - t) - 1 / 2) / δ))
        (-(deriv Real.smoothTransition ((x - 1 / 2) / δ) / δ)) r := by
      have h1' : HasDerivAt (fun t : ℝ => ((3 / 4 - t) - 1 / 2) / δ) (-(1 / δ)) r := by
        have ha := (((hasDerivAt_const r (3 / 4 : ℝ)).fun_sub (hasDerivAt_id r)).sub_const (1 / 2 : ℝ)).div_const δ
        exact ha.congr_deriv (by ring)
      have h2' := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero _).hasDerivAt.comp r h1'
      exact h2'.congr_deriv (by dsimp [x]; ring)
    have hEq_fun : capRadFun_ST r_dp = fun t : ℝ =>
        (1 - b' * (3 / 4 - t)) +
          Real.smoothTransition (((3 / 4 - t) - 1 / 2) / δ) * ((a' - b') * (t - 1 / 4)) := by
      funext t; unfold capRadFun_ST; dsimp only [r_mid, a', b', δ]; ring
    have hB_d : HasDerivAt (fun t : ℝ => (a' - b') * (t - 1 / 4)) (a' - b') r :=
      (((hasDerivAt_id r).sub_const (1 / 4 : ℝ)).const_mul (a' - b')).congr_deriv (by ring)
    have htot := hA_d.fun_add (hlam_d.fun_mul hB_d)
    rw [hEq_fun, htot.deriv]
    have hlam0 : 0 ≤ Real.smoothTransition ((x - 1 / 2) / δ) := Real.smoothTransition.nonneg _
    have hd_nn : 0 ≤ deriv Real.smoothTransition ((x - 1 / 2) / δ) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hterm1 : 0 ≤ (-(deriv Real.smoothTransition ((x - 1 / 2) / δ) / δ)) * ((a' - b') * (r - 1 / 4)) := by
      have : (-(deriv Real.smoothTransition ((x - 1 / 2) / δ) / δ)) * ((a' - b') * (r - 1 / 4)) =
          (deriv Real.smoothTransition ((x - 1 / 2) / δ) / δ) * ((a' - b') * (1 / 4 - r)) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg hd_nn hd0.le) (mul_nonneg (by linarith) (by linarith))
    nlinarith

lemma capRadFun_ST_strictMono {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    StrictMono (capRadFun_ST r_dp) :=
  strictMono_of_deriv_pos (capRadFun_ST_deriv_pos h0 h1)

lemma capRadFun_ST_pos {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) {r : ℝ} (hr : 0 < r) :
    0 < capRadFun_ST r_dp r := by
  have hzero : capRadFun_ST r_dp 0 = 0 := by
    rw [capRadFun_ST_eq_linear h0 h1 (by linarith [(capRadLinearEnd_ST_bounds h0 h1).1]), mul_zero]
  rw [← hzero]
  exact capRadFun_ST_strictMono h0 h1 hr

/-- Radial diffeomorphism `capRadMap_ST r_dp : ℂ → ℂ` equal to `(4 * capRadMid_ST r_dp) • z` on
`closedBall 0 (capRadLinearEnd_ST r_dp)`, smooth and bijective everywhere with bijective `fderiv`,
mapping `closedBall 0 (3/4)` onto `closedBall 0 1`! -/
def capRadMap_ST (r_dp : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (capRadFun_ST r_dp ‖z‖ / ‖z‖) • z

lemma capRadMap_ST_eq_linear {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) {z : ℂ}
    (hz : ‖z‖ ≤ capRadLinearEnd_ST r_dp) :
    capRadMap_ST r_dp z = (4 * capRadMid_ST r_dp) • z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [capRadMap_ST]
  · unfold capRadMap_ST
    simp only [hz0, ↓reduceIte]
    rw [capRadFun_ST_eq_linear h0 h1 hz, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz0)]

lemma capRadMap_ST_norm {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) (z : ℂ) :
    ‖capRadMap_ST r_dp z‖ = capRadFun_ST r_dp ‖z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [capRadMap_ST, ↓reduceIte, norm_zero]
    rw [capRadFun_ST_eq_linear h0 h1 (by linarith [(capRadLinearEnd_ST_bounds h0 h1).1]), mul_zero]
  · unfold capRadMap_ST
    have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hpos : 0 < capRadFun_ST r_dp ‖z‖ := capRadFun_ST_pos h0 h1 hnpos
    simp only [hz0, ↓reduceIte]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hnpos),
      div_mul_cancel₀ _ hnpos.ne']

lemma capRadMap_ST_contDiff {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    ContDiff ℝ ∞ (capRadMap_ST r_dp) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < capRadLinearEnd_ST r_dp
  · have hev : capRadMap_ST r_dp =ᶠ[𝓝 z] fun w => (4 * capRadMid_ST r_dp) • w :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => capRadMap_ST_eq_linear h0 h1 hw.le
    have hlin : ContDiff ℝ ∞ (fun w : ℂ => (4 * capRadMid_ST r_dp) • w) :=
      (contDiff_const (c := 4 * capRadMid_ST r_dp)).smul contDiff_id
    exact hlin.contDiffAt.congr_of_eventuallyEq hev
  · have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(capRadLinearEnd_ST_bounds h0 h1).1])
    have hev : capRadMap_ST r_dp =ᶠ[𝓝 z] fun w => (capRadFun_ST r_dp ‖w‖ / ‖w‖) • w :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hzne) fun w hw => by
        simp [capRadMap_ST, show w ≠ 0 from hw]
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hzne
    have hcd : ContDiffAt ℝ ∞ (fun w : ℂ => (capRadFun_ST r_dp ‖w‖ / ‖w‖) • w) z :=
      (((capRadFun_ST_contDiff r_dp).contDiffAt.comp z hnorm_cd).div hnorm_cd (norm_ne_zero_iff.mpr hzne)).smul
        contDiffAt_id
    exact hcd.congr_of_eventuallyEq hev

lemma capRadMap_ST_injective {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    Function.Injective (capRadMap_ST r_dp) := by
  intro z₁ z₂ hEq
  have hn_eq : ‖z₁‖ = ‖z₂‖ :=
    (capRadFun_ST_strictMono h0 h1).injective (by
      rw [← capRadMap_ST_norm h0 h1 z₁, ← capRadMap_ST_norm h0 h1 z₂, hEq])
  by_cases hz1 : z₁ = 0
  · subst hz1; exact (norm_eq_zero.mp (by simpa using hn_eq.symm)).symm
  · have hz2 : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [← hn_eq]; exact norm_ne_zero_iff.mpr hz1)
    unfold capRadMap_ST at hEq
    simp only [hz1, hz2, ↓reduceIte, hn_eq] at hEq
    have hsc_pos : 0 < capRadFun_ST r_dp ‖z₂‖ / ‖z₂‖ :=
      div_pos (capRadFun_ST_pos h0 h1 (norm_pos_iff.mpr hz2)) (norm_pos_iff.mpr hz2)
    exact smul_right_injective ℂ hsc_pos.ne' hEq

lemma capRadMap_ST_bijective_fderiv {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) (z : ℂ) :
    Function.Bijective (fderiv ℝ (capRadMap_ST r_dp) z) := by
  by_cases hz : ‖z‖ < capRadLinearEnd_ST r_dp
  · have hev : capRadMap_ST r_dp =ᶠ[𝓝 z] fun w => (4 * capRadMid_ST r_dp) • w :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => capRadMap_ST_eq_linear h0 h1 hw.le
    rw [hev.fderiv_eq]
    have hfd : HasFDerivAt (fun w : ℂ => (4 * capRadMid_ST r_dp) • w)
        ((4 * capRadMid_ST r_dp) • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).fun_const_smul (4 * capRadMid_ST r_dp)
    rw [hfd.fderiv]
    have hc_ne : 4 * capRadMid_ST r_dp ≠ 0 := by linarith [(capRadMid_ST_bounds h0 h1).1]
    have hinj : Function.Injective ((4 * capRadMid_ST r_dp) • ContinuousLinearMap.id ℝ ℂ) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      exact (smul_eq_zero.mp hv).resolve_left hc_ne
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(capRadLinearEnd_ST_bounds h0 h1).1])
    have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hev : capRadMap_ST r_dp =ᶠ[𝓝 z] fun w => (capRadFun_ST r_dp ‖w‖ / ‖w‖) • w :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hzne) fun w hw => by
        simp [capRadMap_ST, show w ≠ 0 from hw]
    rw [hev.fderiv_eq]
    set ρ := capRadFun_ST r_dp ‖z‖
    set ρ' := deriv (capRadFun_ST r_dp) ‖z‖
    have hρ_pos : 0 < ρ := capRadFun_ST_pos h0 h1 hnpos
    have hρ'_pos : 0 < ρ' := capRadFun_ST_deriv_pos h0 h1 ‖z‖
    have hdiv_d : HasDerivAt (fun r : ℝ => capRadFun_ST r_dp r / r)
        ((ρ' * ‖z‖ - ρ) / ‖z‖ ^ 2) ‖z‖ := by
      have h1' := ((capRadFun_ST_contDiff r_dp).differentiable (by simp) ‖z‖).hasDerivAt.fun_div
        (hasDerivAt_id ‖z‖) hnpos.ne'
      exact h1'.congr_deriv (by dsimp [ρ, ρ']; ring)
    have hsc_fd : HasFDerivAt (fun w : ℂ => capRadFun_ST r_dp ‖w‖ / ‖w‖)
        ((((ρ' * ‖z‖ - ρ) / ‖z‖ ^ 2) • (‖z‖⁻¹ • innerSL ℝ z))) z :=
      hdiv_d.comp_hasFDerivAt z (hasFDerivAt_norm_cap_ST hzne)
    have hrm_fd : HasFDerivAt (fun w : ℂ => (capRadFun_ST r_dp ‖w‖ / ‖w‖) • w)
        (((((ρ' * ‖z‖ - ρ) / ‖z‖ ^ 2) • (‖z‖⁻¹ • innerSL ℝ z)).smulRight z) +
          (ρ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1' := hsc_fd.smul (hasFDerivAt_id z)
      refine h1'.congr_fderiv ?_
      ext w; simp [ρ, add_comm]
    have hinj : Function.Injective (fderiv ℝ (fun w : ℂ => (capRadFun_ST r_dp ‖w‖ / ‖w‖) • w) z) := by
      rw [injective_iff_map_eq_zero, hrm_fd.fderiv]
      intro ξ hξ
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hξ
      have hin := congrArg (fun v : ℂ => inner ℝ z v) hξ
      rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at hin
      have hfac : ρ' * inner ℝ z ξ = 0 := by
        have hnz : ‖z‖ ≠ 0 := hnpos.ne'
        have hcalc : (ρ' * ‖z‖ - ρ) / ‖z‖ ^ 2 * (‖z‖⁻¹ * inner ℝ z ξ) * ‖z‖ ^ 2 +
            ρ / ‖z‖ * inner ℝ z ξ = ρ' * inner ℝ z ξ := by
          field_simp [hnz]; ring
        linarith
      have horth : inner ℝ z ξ = 0 := (mul_eq_zero.mp hfac).resolve_left hρ'_pos.ne'
      rw [horth, mul_zero, mul_zero, zero_smul, zero_add] at hξ
      exact (smul_eq_zero.mp hξ).resolve_left (div_pos hρ_pos hnpos).ne'
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Concave strictly increasing `C^∞` normal-fiber squash `normalSquash_ST R_w : ℝ → ℝ`:
equals `r` identically on `r ≤ R_w / 2`, maps `[0, 1]` strictly monotonically into `[0, R_w)`,
and has strictly positive derivative everywhere for `0 < R_w ≤ 1`. -/
def normalSquash_ST (R_w : ℝ) (r : ℝ) : ℝ :=
  let b' := R_w / 4
  let x := 3 * R_w / 4 - r
  let lam := Real.smoothTransition (x / (R_w / 4))
  3 * R_w / 4 - ((1 - lam) * (b' * x) + lam * x)

lemma normalSquash_ST_eq_id {R_w : ℝ} (hR0 : 0 < R_w) {r : ℝ} (hr : r ≤ R_w / 2) :
    normalSquash_ST R_w r = r := by
  have hge : 1 ≤ (3 * R_w / 4 - r) / (R_w / 4) := by
    rw [one_le_div (by linarith)]; linarith
  unfold normalSquash_ST; dsimp only
  rw [Real.smoothTransition.one_of_one_le hge]; ring

lemma normalSquash_ST_contDiff (R_w : ℝ) : ContDiff ℝ ∞ (normalSquash_ST R_w) := by
  unfold normalSquash_ST
  have hlam : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition ((3 * R_w / 4 - r) / (R_w / 4))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact contDiff_const.sub (((contDiff_const.sub hlam).mul (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
    (hlam.mul (contDiff_const.sub contDiff_id)))

lemma normalSquash_ST_deriv_pos {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) (r : ℝ) :
    0 < deriv (normalSquash_ST R_w) r := by
  set b' := R_w / 4
  have hb'_pos : 0 < b' := by dsimp [b']; linarith
  have hb'_lt : b' < 1 := by dsimp [b']; linarith
  have hA_d : HasDerivAt (fun t : ℝ => 3 * R_w / 4 - b' * (3 * R_w / 4 - t)) b' r := by
    have h1' := ((hasDerivAt_const r (3 * R_w / 4)).fun_sub (hasDerivAt_id r)).const_mul b'
    have h2' := (hasDerivAt_const r (3 * R_w / 4)).fun_sub h1'
    exact h2'.congr_deriv (by ring)
  by_cases hr : 3 * R_w / 4 < r
  · have hev : normalSquash_ST R_w =ᶠ[𝓝 r] fun t => 3 * R_w / 4 - b' * (3 * R_w / 4 - t) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hr) fun t ht => by
        have ht' : 3 * R_w / 4 < t := ht
        unfold normalSquash_ST; dsimp only
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; ring
    rw [hev.deriv_eq, hA_d.deriv]; exact hb'_pos
  · push Not at hr
    set x := 3 * R_w / 4 - r
    have hlam_d : HasDerivAt (fun t : ℝ => Real.smoothTransition ((3 * R_w / 4 - t) / (R_w / 4)))
        (-(deriv Real.smoothTransition (x / (R_w / 4)) / (R_w / 4))) r := by
      have h1' : HasDerivAt (fun t : ℝ => (3 * R_w / 4 - t) / (R_w / 4)) (-(1 / (R_w / 4))) r := by
        have ha := ((hasDerivAt_const r (3 * R_w / 4)).fun_sub (hasDerivAt_id r)).div_const (R_w / 4)
        exact ha.congr_deriv (by ring)
      have h2' := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero _).hasDerivAt.comp r h1'
      exact h2'.congr_deriv (by dsimp [x]; ring)
    have hEq_fun : normalSquash_ST R_w = fun t : ℝ =>
        (3 * R_w / 4 - b' * (3 * R_w / 4 - t)) +
          Real.smoothTransition ((3 * R_w / 4 - t) / (R_w / 4)) * ((1 - b') * (t - 3 * R_w / 4)) := by
      funext t; unfold normalSquash_ST; dsimp only [b']; ring
    have hB_d : HasDerivAt (fun t : ℝ => (1 - b') * (t - 3 * R_w / 4)) (1 - b') r :=
      (((hasDerivAt_id r).sub_const (3 * R_w / 4)).const_mul (1 - b')).congr_deriv (by ring)
    have htot := hA_d.fun_add (hlam_d.fun_mul hB_d)
    rw [hEq_fun, htot.deriv]
    have hlam0 : 0 ≤ Real.smoothTransition (x / (R_w / 4)) := Real.smoothTransition.nonneg _
    have hd_nn : 0 ≤ deriv Real.smoothTransition (x / (R_w / 4)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hterm : 0 ≤ (-(deriv Real.smoothTransition (x / (R_w / 4)) / (R_w / 4))) * ((1 - b') * (r - 3 * R_w / 4)) := by
      have : (-(deriv Real.smoothTransition (x / (R_w / 4)) / (R_w / 4))) * ((1 - b') * (r - 3 * R_w / 4)) =
          (deriv Real.smoothTransition (x / (R_w / 4)) / (R_w / 4)) * ((1 - b') * (3 * R_w / 4 - r)) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg hd_nn (by linarith)) (mul_nonneg (by linarith) (by linarith))
    nlinarith

lemma normalSquash_ST_strictMono {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) :
    StrictMono (normalSquash_ST R_w) :=
  strictMono_of_deriv_pos (normalSquash_ST_deriv_pos hR0 hR1)

lemma normalSquash_ST_lt_of_le_one {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) {r : ℝ} (hr : r ≤ 1) :
    normalSquash_ST R_w r < R_w := by
  have h1 : normalSquash_ST R_w r ≤ normalSquash_ST R_w 1 :=
    (normalSquash_ST_strictMono hR0 hR1).monotone hr
  have hval : normalSquash_ST R_w 1 = 3 * R_w / 4 + (R_w / 4) * (1 - 3 * R_w / 4) := by
    unfold normalSquash_ST; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  nlinarith

/-- Globally smooth injective normal-fiber squash `normalSquashMap_ST R_w : ℂ → ℂ` equal to `id`
on `closedBall 0 (R_w / 2)` and mapping `closedBall 0 1` into `ball 0 R_w` (`0 < R_w ≤ 1`)! -/
def normalSquashMap_ST (R_w : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (normalSquash_ST R_w ‖w‖ / ‖w‖) • w

lemma normalSquashMap_ST_eq_id {R_w : ℝ} (hR0 : 0 < R_w) {w : ℂ} (hw : ‖w‖ ≤ R_w / 2) :
    normalSquashMap_ST R_w w = w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [normalSquashMap_ST]
  · unfold normalSquashMap_ST
    simp only [hw0, ↓reduceIte]
    rw [normalSquash_ST_eq_id hR0 hw, div_self (norm_ne_zero_iff.mpr hw0), one_smul]

lemma normalSquashMap_ST_norm {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) (w : ℂ) :
    ‖normalSquashMap_ST R_w w‖ = normalSquash_ST R_w ‖w‖ := by
  by_cases hw0 : w = 0
  · subst hw0; simp [normalSquashMap_ST, normalSquash_ST_eq_id hR0 (by linarith : (0 : ℝ) ≤ R_w / 2)]
  · unfold normalSquashMap_ST
    have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hpos : 0 < normalSquash_ST R_w ‖w‖ := by
      have h0 : normalSquash_ST R_w 0 = 0 := normalSquash_ST_eq_id hR0 (by linarith)
      rw [← h0]; exact normalSquash_ST_strictMono hR0 hR1 hnpos
    simp only [hw0, ↓reduceIte]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hnpos),
      div_mul_cancel₀ _ hnpos.ne']

lemma normalSquashMap_ST_contDiff {R_w : ℝ} (hR0 : 0 < R_w) :
    ContDiff ℝ ∞ (normalSquashMap_ST R_w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : ‖w‖ < R_w / 2
  · have hev : normalSquashMap_ST R_w =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hw)
        fun z hz => normalSquashMap_ST_eq_id hR0 hz.le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hev : normalSquashMap_ST R_w =ᶠ[𝓝 w] fun z => (normalSquash_ST R_w ‖z‖ / ‖z‖) • z :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hwne) fun z hz => by
        simp [normalSquashMap_ST, show z ≠ 0 from hz]
    have hnorm_cd : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) w := contDiffAt_norm ℝ hwne
    exact ((((normalSquash_ST_contDiff R_w).contDiffAt.comp w hnorm_cd).div hnorm_cd
      (norm_ne_zero_iff.mpr hwne)).smul contDiffAt_id).congr_of_eventuallyEq hev

lemma normalSquashMap_ST_injective {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) :
    Function.Injective (normalSquashMap_ST R_w) := by
  intro w₁ w₂ hEq
  have hn_eq : ‖w₁‖ = ‖w₂‖ :=
    (normalSquash_ST_strictMono hR0 hR1).injective (by
      rw [← normalSquashMap_ST_norm hR0 hR1 w₁, ← normalSquashMap_ST_norm hR0 hR1 w₂, hEq])
  by_cases hw1 : w₁ = 0
  · subst hw1; exact (norm_eq_zero.mp (by simpa using hn_eq.symm)).symm
  · have hw2 : w₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [← hn_eq]; exact norm_ne_zero_iff.mpr hw1)
    unfold normalSquashMap_ST at hEq
    simp only [hw1, hw2, ↓reduceIte, hn_eq] at hEq
    have hpos : 0 < normalSquash_ST R_w ‖w₂‖ := by
      have h0 : normalSquash_ST R_w 0 = 0 := normalSquash_ST_eq_id hR0 (by linarith)
      rw [← h0]; exact normalSquash_ST_strictMono hR0 hR1 (norm_pos_iff.mpr hw2)
    exact smul_right_injective ℂ (div_pos hpos (norm_pos_iff.mpr hw2)).ne' hEq

lemma normalSquashMap_ST_bijective_fderiv {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) (w : ℂ) :
    Function.Bijective (fderiv ℝ (normalSquashMap_ST R_w) w) := by
  by_cases hw : ‖w‖ < R_w / 2
  · have hev : normalSquashMap_ST R_w =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hw)
        fun z hz => normalSquashMap_ST_eq_id hR0 hz.le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have hev : normalSquashMap_ST R_w =ᶠ[𝓝 w] fun z => (normalSquash_ST R_w ‖z‖ / ‖z‖) • z :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hwne) fun z hz => by
        simp [normalSquashMap_ST, show z ≠ 0 from hz]
    rw [hev.fderiv_eq]
    set ρ := normalSquash_ST R_w ‖w‖
    set ρ' := deriv (normalSquash_ST R_w) ‖w‖
    have hρ_pos : 0 < ρ := by
      have h0 : normalSquash_ST R_w 0 = 0 := normalSquash_ST_eq_id hR0 (by linarith)
      rw [← h0]; exact normalSquash_ST_strictMono hR0 hR1 hnpos
    have hρ'_pos : 0 < ρ' := normalSquash_ST_deriv_pos hR0 hR1 ‖w‖
    have hdiv_d : HasDerivAt (fun r : ℝ => normalSquash_ST R_w r / r)
        ((ρ' * ‖w‖ - ρ) / ‖w‖ ^ 2) ‖w‖ := by
      have h1' := ((normalSquash_ST_contDiff R_w).differentiable (by simp) ‖w‖).hasDerivAt.fun_div
        (hasDerivAt_id ‖w‖) hnpos.ne'
      exact h1'.congr_deriv (by dsimp [ρ, ρ']; ring)
    have hsc_fd : HasFDerivAt (fun z : ℂ => normalSquash_ST R_w ‖z‖ / ‖z‖)
        ((((ρ' * ‖w‖ - ρ) / ‖w‖ ^ 2) • (‖w‖⁻¹ • innerSL ℝ w))) w :=
      hdiv_d.comp_hasFDerivAt w (hasFDerivAt_norm_cap_ST hwne)
    have hrm_fd : HasFDerivAt (fun z : ℂ => (normalSquash_ST R_w ‖z‖ / ‖z‖) • z)
        (((((ρ' * ‖w‖ - ρ) / ‖w‖ ^ 2) • (‖w‖⁻¹ • innerSL ℝ w)).smulRight w) +
          (ρ / ‖w‖) • ContinuousLinearMap.id ℝ ℂ) w := by
      have h1' := hsc_fd.smul (hasFDerivAt_id w)
      refine h1'.congr_fderiv ?_
      ext z; simp [ρ, add_comm]
    have hinj : Function.Injective (fderiv ℝ (fun z : ℂ => (normalSquash_ST R_w ‖z‖ / ‖z‖) • z) w) := by
      rw [injective_iff_map_eq_zero, hrm_fd.fderiv]
      intro ξ hξ
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hξ
      have hin := congrArg (fun v : ℂ => inner ℝ w v) hξ
      rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at hin
      have hfac : ρ' * inner ℝ w ξ = 0 := by
        have hnz : ‖w‖ ≠ 0 := hnpos.ne'
        have hcalc : (ρ' * ‖w‖ - ρ) / ‖w‖ ^ 2 * (‖w‖⁻¹ * inner ℝ w ξ) * ‖w‖ ^ 2 +
            ρ / ‖w‖ * inner ℝ w ξ = ρ' * inner ℝ w ξ := by
          field_simp [hnz]; ring
        linarith
      have horth : inner ℝ w ξ = 0 := (mul_eq_zero.mp hfac).resolve_left hρ'_pos.ne'
      rw [horth, mul_zero, mul_zero, zero_smul, zero_add] at hξ
      exact (smul_eq_zero.mp hξ).resolve_left (div_pos hρ_pos hnpos).ne'
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end ConcaveRadialMaps

/-! ## Section 3 — Double-Point Radius, Boundary Injectivity & Linear-Reparam Sign Invariance -/

section CapBoundaryAndSigns

/-- Exact identification between A8's `complexToEuc2CLE_A8` and A9's `euc2ToComplex_A9.symm`. -/
lemma complexToEuc2CLE_A8_eq_euc2ToComplex_symm (z : ℂ) :
    complexToEuc2CLE_A8 z = euc2ToComplex_A9.symm z := by
  ext i; fin_cases i <;> rfl

lemma euc4ToEuc2Prod_complexTwoToEuc4CLE_A8 (p : complexTwoSpace) :
    euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p) = (euc2ToComplex_A9.symm p.1, euc2ToComplex_A9.symm p.2) := by
  apply Prod.ext <;> (ext i; fin_cases i <;> rfl)

/-- Any `SmoothCap4D b` has all core double points strictly in `OpenD2` (from `C.open_disj_bdy` + `b.isEmbedding`). -/
lemma SmoothCap4D.dp_in_openD2_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {u v : Euc2} (hu : u ∈ ClosedD2) (hv : v ∈ ClosedD2) (hne : u ≠ v)
    (hEq : discCoreMap4D C.disc u = discCoreMap4D C.disc v) :
    ‖u‖ < 1 ∧ ‖v‖ < 1 := by
  have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have h1 : ‖u‖ ≠ 1 := by
    intro hu1
    let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    rcases hv_le.eq_or_lt with hv1 | hvlt
    · let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      have hb_eq : b.map pu = b.map pv := by
        rw [← C.disc.agrees_boundary pu, ← C.disc.agrees_boundary pv,
          ← C.disc.extMap_eq pu.1, ← C.disc.extMap_eq pv.1]
        exact hEq
      have hpu_eq := b.isEmbedding.injective hb_eq
      exact hne (congrArg (fun q : attachingRegion => (q.1.1 : Euc2)) hpu_eq)
    · have hmem_open : discCoreMap4D C.disc v ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        refine ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hvlt, ?_⟩
        exact (C.disc.extMap_eq _).symm
      have hmem_bdy : discCoreMap4D C.disc u ∈ Set.range b.map :=
        ⟨pu, (C.disc.agrees_boundary pu).symm.trans (C.disc.extMap_eq pu.1).symm⟩
      exact Set.disjoint_left.mp C.open_disj_bdy hmem_open (hEq ▸ hmem_bdy)
  have h2 : ‖v‖ ≠ 1 := by
    intro hv1
    let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
    have hult : ‖u‖ < 1 := lt_of_le_of_ne hu_le h1
    have hmem_open : discCoreMap4D C.disc u ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      refine ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hult, ?_⟩
      exact (C.disc.extMap_eq _).symm
    have hmem_bdy : discCoreMap4D C.disc v ∈ Set.range b.map :=
      ⟨pv, (C.disc.agrees_boundary pv).symm.trans (C.disc.extMap_eq pv.1).symm⟩
    exact Set.disjoint_left.mp C.open_disj_bdy hmem_open (hEq.symm ▸ hmem_bdy)
  exact ⟨lt_of_le_of_ne hu_le h1, lt_of_le_of_ne hv_le h2⟩

/-- Compactness lemma: any `C : SmoothCap4D b` has bijective `fderiv` on an open thickening
`{‖u‖ < 1 + ε_reg, ‖v‖ < 1 + ε_reg}` of `StandardHandle`. -/
lemma SmoothCap4D.exists_regular_open_nbhd_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    ∃ ε_reg : ℝ, 0 < ε_reg ∧
      ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ < 1 + ε_reg → ‖(euc4ToEuc2Prod q).2‖ < 1 + ε_reg →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap q) ∘ C.disc.extMap) q) := by
  have hloc : ∀ p : StandardHandle, ∃ r > 0, ∀ q ∈ ball (handleToEuc4 p) r,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap q) ∘ C.disc.extMap) q) := fun p => by
    have hcd := C.disc.contMDiff_extMap.contMDiffAt (x := handleToEuc4 p)
    let e := chartAt Euc4 (C.disc.extMap (handleToEuc4 p))
    have hch_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (handleToEuc4 p) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp (handleToEuc4 p) hcd)
    have hdet_ne : LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) (handleToEuc4 p)).toLinearMap ≠ 0 :=
      (det_ne_zero_iff_bijective _).mpr (C.bij_fderiv p)
    have hcont_fd : ContinuousAt (fun q => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) q).toLinearMap) (handleToEuc4 p) :=
      continuous_det_euc4_clm_A8.continuousAt.comp (hch_cd.continuousAt_fderiv (by simp))
    have hev_det : ∀ᶠ q in 𝓝 (handleToEuc4 p),
        C.disc.extMap q ∈ e.source ∧ LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) q).toLinearMap ≠ 0 :=
      (C.disc.contMDiff_extMap.continuous.continuousAt.eventually
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).and
        (hcont_fd.eventually (isOpen_ne.mem_nhds hdet_ne))
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hev_det
    refine ⟨r, hr0, fun q hq => ?_⟩
    obtain ⟨hq_src, hq_det⟩ := hball hq
    have hq_bij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) q) :=
      (det_ne_zero_iff_bijective _).mp hq_det
    let e' := chartAt Euc4 (C.disc.extMap q)
    have htr_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e (C.disc.extMap q)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e' ∘ e.symm) (e (C.disc.extMap q)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e'.open_source.mem_nhds (by rw [e.left_inv hq_src]; exact mem_chart_source Euc4 _))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hq_src)))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have htr_inv_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (C.disc.extMap q)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ e'.symm) (e' (C.disc.extMap q)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e.open_source.mem_nhds (by rw [e'.left_inv (mem_chart_source Euc4 _)]; exact hq_src))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
            (e'.open_target.mem_nhds (e'.map_source (mem_chart_source Euc4 _))))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have htr_bij : Function.Bijective (fderiv ℝ (e' ∘ e.symm) (e (C.disc.extMap q))) := by
      have hcomp_id : (e' ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 (e' (C.disc.extMap q))] id := by
        have hev_t := e'.open_target.mem_nhds (e'.map_source (mem_chart_source Euc4 _))
        have hc : ContinuousAt e'.symm (e' (C.disc.extMap q)) :=
          e'.symm.continuousAt (e'.map_source (mem_chart_source Euc4 _))
        have hev_s : ∀ᶠ x in 𝓝 (e' (C.disc.extMap q)), e'.symm x ∈ e.source :=
          hc.eventually (by rw [e'.left_inv (mem_chart_source Euc4 _)]; exact e.open_source.mem_nhds hq_src)
        filter_upwards [hev_t, hev_s] with x hx1 hx2
        change e' (e.symm (e (e'.symm x))) = x
        rw [e.left_inv hx2, e'.right_inv hx1]
      have hfd_id := hcomp_id.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_id, fderiv_comp _ (by rw [Function.comp_apply, e'.left_inv (mem_chart_source Euc4 _)]; exact htr_cd.differentiableAt (by simp))
        (htr_inv_cd.differentiableAt (by simp))] at hfd_id
      rw [Function.comp_apply, e'.left_inv (mem_chart_source Euc4 _)] at hfd_id
      have hsurj : Function.Surjective (fderiv ℝ (e' ∘ e.symm) (e (C.disc.extMap q))) := fun v =>
        ⟨fderiv ℝ (e ∘ e'.symm) (e' (C.disc.extMap q)) v, by
          have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hfd_id; simpa using this⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
    have hev_c : (e' ∘ C.disc.extMap) =ᶠ[𝓝 q] (e' ∘ e.symm) ∘ (e ∘ C.disc.extMap) := by
      filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.eventually
        (e.open_source.mem_nhds hq_src)] with x hx
      change e' (C.disc.extMap x) = e' (e.symm (e (C.disc.extMap x)))
      rw [e.left_inv hx]
    have hce_diff : DifferentiableAt ℝ (e ∘ C.disc.extMap) q := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) q :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) hq_src).comp q
          C.disc.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    rw [hev_c.fderiv_eq, fderiv_comp q (htr_cd.differentiableAt (by simp)) hce_diff]
    exact htr_bij.comp hq_bij_e
  choose rad hrad_pos hrad_prop using hloc
  let W_reg : Set Euc4 := ⋃ p : StandardHandle, ball (handleToEuc4 p) (rad p)
  have hWreg_open : IsOpen W_reg := isOpen_iUnion fun _ => isOpen_ball
  let K_box : Set Euc4 := handleToEuc4 '' Set.univ
  have hKbox_sub : K_box ⊆ W_reg := by
    rintro _ ⟨p, _, rfl⟩; exact mem_iUnion.mpr ⟨p, mem_ball_self (hrad_pos p)⟩
  have hF_cpt : IsCompact (closedBall (0 : Euc4) 4 \ W_reg) :=
    (isCompact_closedBall 0 4).diff hWreg_open
  by_cases hne : (closedBall (0 : Euc4) 4 \ W_reg).Nonempty
  · let excess : Euc4 → ℝ := fun q => max ‖(euc4ToEuc2Prod q).1‖ ‖(euc4ToEuc2Prod q).2‖
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hF_cpt.exists_isMinOn hne
      ((continuous_norm.comp euc4FstCLM.continuous).max (continuous_norm.comp euc4SndCLM.continuous)).continuousOn
    have hq₀_gt1 : 1 < excess q₀ := by
      by_contra hle; push Not at hle
      have h1 : ‖(euc4ToEuc2Prod q₀).1‖ ≤ 1 := (le_max_left _ _).trans hle
      have h2 : ‖(euc4ToEuc2Prod q₀).2‖ ≤ 1 := (le_max_right _ _).trans hle
      let p0 : StandardHandle := (⟨_, mem_closedBall_zero_iff.mpr h1⟩, ⟨_, mem_closedBall_zero_iff.mpr h2⟩)
      exact hq₀_mem.2 (hKbox_sub ⟨p0, trivial, euc2ProdToEuc4_euc4ToEuc2Prod q₀⟩)
    refine ⟨min 1 (excess q₀ - 1), lt_min zero_lt_one (by linarith), fun q h1 h2 => ?_⟩
    have hq_norm : ‖q‖ ≤ 4 := by
      have hsq : ‖q‖ ^ 2 = ‖(euc4ToEuc2Prod q).1‖ ^ 2 + ‖(euc4ToEuc2Prod q).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
      have h1' : ‖(euc4ToEuc2Prod q).1‖ < 2 := h1.trans_le (by linarith [min_le_left 1 (excess q₀ - 1)])
      have h2' : ‖(euc4ToEuc2Prod q).2‖ < 2 := h2.trans_le (by linarith [min_le_left 1 (excess q₀ - 1)])
      nlinarith [norm_nonneg q, norm_nonneg (euc4ToEuc2Prod q).1, norm_nonneg (euc4ToEuc2Prod q).2]
    have hq_W : q ∈ W_reg := by
      by_contra hnot
      have hle : excess q₀ ≤ excess q := hq₀_min ⟨mem_closedBall_zero_iff.mpr hq_norm, hnot⟩
      have hlt : excess q < excess q₀ :=
        max_lt (h1.trans_le (by linarith [min_le_right 1 (excess q₀ - 1)]))
          (h2.trans_le (by linarith [min_le_right 1 (excess q₀ - 1)]))
      linarith
    rcases mem_iUnion.mp hq_W with ⟨p, hp⟩
    exact hrad_prop p q hp
  · refine ⟨1, zero_lt_one, fun q h1 h2 => ?_⟩
    have hq_norm : ‖q‖ ≤ 4 := by
      have hsq : ‖q‖ ^ 2 = ‖(euc4ToEuc2Prod q).1‖ ^ 2 + ‖(euc4ToEuc2Prod q).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg q, norm_nonneg (euc4ToEuc2Prod q).1, norm_nonneg (euc4ToEuc2Prod q).2]
    have hq_W : q ∈ W_reg := by
      by_contra hnot; exact hne ⟨q, mem_closedBall_zero_iff.mpr hq_norm, hnot⟩
    rcases mem_iUnion.mp hq_W with ⟨p, hp⟩
    exact hrad_prop p q hp

/-- Compactness lemma: for ANY `C : SmoothCap4D b`, there exist `0 < r_dp < r_inj < 1` such that:
1. Every core double-point preimage of `C.disc` has `‖u‖ < r_dp`,
2. `C.disc.extMap` is globally injective on the boundary collar `{r_inj ≤ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1}`! -/
lemma SmoothCap4D.exists_dp_radius_and_bdy_inj_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    ∃ (r_dp r_inj : ℝ), 0 < r_dp ∧ r_dp < r_inj ∧ r_inj < 1 ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < r_dp ∧ ‖v‖ < r_dp) ∧
      InjOn C.disc.extMap {q : Euc4 | r_inj ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
        ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
  classical
  obtain ⟨ε_reg, hεreg_pos, hεreg_prop⟩ := C.exists_regular_open_nbhd_ST
  let U_reg : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 + ε_reg ∧ ‖(euc4ToEuc2Prod q).2‖ < 1 + ε_reg}
  have hUreg_open : IsOpen U_reg :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  -- Step 1: Compactness of core double-point preimages gives `r_dp < 1`.
  have hloc_core : ∀ u : ClosedD2, ∃ V : Set Euc2, IsOpen V ∧ u.1 ∈ V ∧
      InjOn (discCoreMap4D C.disc) (V ∩ ClosedD2) := by
    intro u
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp0_U : handleToEuc4 p0 ∈ U_reg :=
      ⟨by simp [p0, handleToEuc4]; linarith [mem_closedBall_zero_iff.mp u.2],
       by simp [p0, handleToEuc4]; linarith⟩
    obtain ⟨W_e, _, hWe_open, hp_We, _, hWe_inj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn hUreg_open isCompact_singleton
        (singleton_subset_iff.mpr hp0_U)
        C.disc.contMDiff_extMap.contMDiffOn
        (fun q hq => hεreg_prop q hq.1 hq.2)
        (injOn_singleton _ _)
    let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
    have hemb_cont : Continuous emb0 :=
      euc2ProdToEuc4CLE_ST.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨emb0 ⁻¹' W_e, hemb_cont.isOpen_preimage _ hWe_open,
      show emb0 u.1 ∈ W_e from singleton_subset_iff.mp hp_We, fun x₁ hx₁ x₂ hx₂ hEq => ?_⟩
    have h4 := hWe_inj hx₁.1 hx₂.1 hEq
    have := congrArg (fun y => (euc4ToEuc2Prod y).1) h4
    simpa [emb0] using this
  choose V_u hVu_open hVu_mem hVu_inj using hloc_core
  let W_diag : Set (Euc2 × Euc2) := ⋃ u : ClosedD2, V_u u ×ˢ V_u u
  have hW_open : IsOpen W_diag := isOpen_iUnion fun u => (hVu_open u).prod (hVu_open u)
  let F_dp : Set (Euc2 × Euc2) :=
    ((ClosedD2 ×ˢ ClosedD2) \ W_diag) ∩ {uv : Euc2 × Euc2 | discCoreMap4D C.disc uv.1 = discCoreMap4D C.disc uv.2}
  have hFdp_cpt : IsCompact F_dp := by
    have hcont : Continuous (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLE_ST.continuous.comp (continuous_id.prodMk continuous_const))
    have hcl : IsClosed {uv : Euc2 × Euc2 | discCoreMap4D C.disc uv.1 = discCoreMap4D C.disc uv.2} :=
      isClosed_eq (hcont.comp continuous_fst) (hcont.comp continuous_snd)
    have hD : IsCompact ((ClosedD2 ×ˢ ClosedD2) \ W_diag) :=
      ((isCompact_closedBall (0 : Euc2) 1).prod (isCompact_closedBall 0 1)).diff hW_open
    exact hD.of_isClosed_subset (hD.isClosed.inter hcl) inter_subset_left
  have hr_dp : ∃ r_dp : ℝ, 0 < r_dp ∧ r_dp < 1 ∧
      ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < r_dp ∧ ‖v‖ < r_dp := by
    by_cases hne : F_dp.Nonempty
    · let rad : Euc2 × Euc2 → ℝ := fun uv => max ‖uv.1‖ ‖uv.2‖
      obtain ⟨uv₀, huv₀_mem, huv₀_max⟩ :=
        hFdp_cpt.exists_isMaxOn hne
          ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).continuousOn
      have huv₀_ne : uv₀.1 ≠ uv₀.2 := by
        intro heq
        let w₀ : ClosedD2 := ⟨uv₀.1, huv₀_mem.1.1.1⟩
        have h1 : uv₀.1 ∈ V_u w₀ := hVu_mem w₀
        have h2 : uv₀.2 ∈ V_u w₀ := heq ▸ h1
        exact huv₀_mem.1.2 (mem_iUnion.mpr ⟨w₀, h1, h2⟩)
      have hlt := C.dp_in_openD2_ST huv₀_mem.1.1.1 huv₀_mem.1.1.2 huv₀_ne huv₀_mem.2
      have hmax_lt : rad uv₀ < 1 := max_lt hlt.1 hlt.2
      let r_dp := max (1 / 2) ((rad uv₀ + 1) / 2)
      refine ⟨r_dp, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun u hu v hv hne_uv hEq => ?_⟩
      have hnotW : (u, v) ∉ W_diag := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨w, huw, hvw⟩
        exact hne_uv (hVu_inj w ⟨huw, hu⟩ ⟨hvw, hv⟩ hEq)
      have hle : rad (u, v) ≤ rad uv₀ := huv₀_max ⟨⟨⟨hu, hv⟩, hnotW⟩, hEq⟩
      have hrad_lt : rad (u, v) < r_dp :=
        lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      exact ⟨(le_max_left _ _).trans_lt hrad_lt, (le_max_right _ _).trans_lt hrad_lt⟩
    · refine ⟨1 / 2, by norm_num, by norm_num, fun u hu v hv hne_uv hEq => ?_⟩
      exfalso; apply hne; refine ⟨(u, v), ⟨⟨hu, hv⟩, ?_⟩, hEq⟩
      intro hmem; rcases mem_iUnion.mp hmem with ⟨w, huw, hvw⟩
      exact hne_uv (hVu_inj w ⟨huw, hu⟩ ⟨hvw, hv⟩ hEq)
  obtain ⟨r_dp, hrdp_pos, hrdp_lt1, hrdp_prop⟩ := hr_dp
  -- Step 2: Boundary injectivity via `exists_open_diffeo_of_compact_injOn` on `handleToEuc4 '' {‖u‖ = 1}`.
  let K_bdy : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hKbdy_cpt : IsCompact K_bdy := by
    have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1} :=
      isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    exact hcl.isCompact.image isEmbedding_handleToEuc4.continuous
  have hKbdy_U : K_bdy ⊆ U_reg := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
      by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  have hKbdy_inj : InjOn C.disc.extMap K_bdy := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    let q₁ : attachingRegion := ⟨p₁, mem_sphere_zero_iff_norm.mpr hp₁⟩
    let q₂ : attachingRegion := ⟨p₂, mem_sphere_zero_iff_norm.mpr hp₂⟩
    have hb_eq : b.map q₁ = b.map q₂ := by
      rw [← C.disc.agrees_boundary q₁, ← C.disc.agrees_boundary q₂,
        ← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]
      exact hEq
    exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) (b.isEmbedding.injective hb_eq)
  obtain ⟨W_bdy, _, hWbdy_open, hKbdy_sub, _, hWbdy_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_open hKbdy_cpt hKbdy_U
      C.disc.contMDiff_extMap.contMDiffOn
      (fun q hq => hεreg_prop q hq.1 hq.2) hKbdy_inj
  -- Find `r_inj ∈ (r_dp, 1)` such that `{r_inj ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1} ⊆ W_bdy` by compactness!
  let F_out : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} \ W_bdy
  have hFout_cpt : IsCompact F_out := by
    have hbox : IsCompact {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
      have heq : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} =
          euc2ProdToEuc4 '' (ClosedD2 ×ˢ ClosedD2) := by
        ext q; constructor
        · intro ⟨h1, h2⟩
          exact ⟨euc4ToEuc2Prod q, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod q⟩
        · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          simp [mem_closedBall_zero_iff.mp hu, mem_closedBall_zero_iff.mp hv]
      rw [heq]
      exact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image euc2ProdToEuc4CLE_ST.continuous
    exact hbox.diff hWbdy_open
  by_cases hne : F_out.Nonempty
  · obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hFout_cpt.exists_isMaxOn hne
      (continuous_norm.comp (continuous_fst.comp euc2ProdToEuc4CLE_ST.symm.continuous)).continuousOn
    have hq₀_lt1 : ‖(euc4ToEuc2Prod q₀).1‖ < 1 := by
      apply lt_of_le_of_ne hq₀_mem.1.1
      intro h1
      let p0 : StandardHandle :=
        (⟨(euc4ToEuc2Prod q₀).1, mem_closedBall_zero_iff.mpr hq₀_mem.1.1⟩,
         ⟨(euc4ToEuc2Prod q₀).2, mem_closedBall_zero_iff.mpr hq₀_mem.1.2⟩)
      have hmem_K : q₀ ∈ K_bdy := ⟨p0, h1, euc2ProdToEuc4_euc4ToEuc2Prod q₀⟩
      exact hq₀_mem.2 (hKbdy_sub hmem_K)
    let r_inj := max ((r_dp + 1) / 2) ((‖(euc4ToEuc2Prod q₀).1‖ + 1) / 2)
    refine ⟨r_dp, r_inj, hrdp_pos, lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith), hrdp_prop, hWbdy_inj.mono fun q hq => ?_⟩
    by_contra hnot
    have hle : ‖(euc4ToEuc2Prod q).1‖ ≤ ‖(euc4ToEuc2Prod q₀).1‖ := hq₀_max ⟨⟨hq.2.1, hq.2.2⟩, hnot⟩
    have : ‖(euc4ToEuc2Prod q₀).1‖ < r_inj := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith [hq.1]
  · let r_inj := (r_dp + 1) / 2
    refine ⟨r_dp, r_inj, hrdp_pos, by dsimp [r_inj]; linarith, by dsimp [r_inj]; linarith,
      hrdp_prop, hWbdy_inj.mono fun q hq => ?_⟩
    by_contra hnot; exact hne ⟨q, ⟨hq.2.1, hq.2.2⟩, hnot⟩

/-- Signed scaling equivalence `Euc2 ≃L[ℝ] Euc2`: `u ↦ c • (if refl then euc2Refl1_A9 u else u)`. -/
def signedScale2D_ST (refl : Bool) (c : ℝ) (hc : 0 < c) : Euc2 ≃L[ℝ] Euc2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => c • (if refl then euc2Refl1_A9 u else u)
      invFun := fun u => c⁻¹ • (if refl then euc2Refl1_A9 u else u)
      left_inv := fun u => by
        cases refl
        · simp [smul_smul, inv_mul_cancel₀ hc.ne']
        · simp [smul_smul, inv_mul_cancel₀ hc.ne', euc2Refl1_A9_self]
      right_inv := fun u => by
        cases refl
        · simp [smul_smul, mul_inv_cancel₀ hc.ne']
        · simp [smul_smul, mul_inv_cancel₀ hc.ne', euc2Refl1_A9_self]
      map_add' := fun u v => by cases refl <;> simp [smul_add]
      map_smul' := fun r u => by
        cases refl
        · dsimp only [Bool.false_eq_true, ↓reduceIte, RingHom.id_apply]; exact smul_comm c r u
        · simp only [↓reduceIte, map_smul, RingHom.id_apply]; exact smul_comm c r (euc2Refl1_A9 u) }

lemma signedScale2D_ST_norm (refl : Bool) {c : ℝ} (hc : 0 < c) (u : Euc2) :
    ‖signedScale2D_ST refl c hc u‖ = c * ‖u‖ := by
  change ‖c • (if refl then euc2Refl1_A9 u else u)‖ = c * ‖u‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  cases refl
  · rfl
  · simp only [↓reduceIte, LinearIsometryEquiv.norm_map]

/-- 4D block-diagonal signed scaling `A ⊕ A : Euc4 →L[ℝ] Euc4` matching `prodEucEquiv (2 + 2 = 4)`. -/
def signedScale4D_ST (refl : Bool) (c : ℝ) : Euc4 →L[ℝ] Euc4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2
        ![c * z 0, (if refl then -c else c) * z 1, c * z 2, (if refl then -c else c) * z 3]
      map_add' := fun x y => by cases refl <;> (ext i; fin_cases i <;> simp <;> ring)
      map_smul' := fun r x => by cases refl <;> (ext i; fin_cases i <;> simp <;> ring) }

lemma signedScale4D_ST_projLeft (refl : Bool) {c : ℝ} (hc : 0 < c) (z : Euc4) :
    projLeft (show 2 + 2 = 4 by norm_num) (signedScale4D_ST refl c z) =
      signedScale2D_ST refl c hc (projLeft (show 2 + 2 = 4 by norm_num) z) := by
  ext i
  fin_cases i
  · cases refl <;> simp [signedScale4D_ST, signedScale2D_ST, projLeft, prodEucEquiv, euc2Refl1_A9]
  · cases refl <;> simp [signedScale4D_ST, signedScale2D_ST, projLeft, prodEucEquiv, euc2Refl1_A9]

lemma signedScale4D_ST_projRight (refl : Bool) {c : ℝ} (hc : 0 < c) (z : Euc4) :
    projRight (show 2 + 2 = 4 by norm_num) (signedScale4D_ST refl c z) =
      signedScale2D_ST refl c hc (projRight (show 2 + 2 = 4 by norm_num) z) := by
  ext i
  fin_cases i
  · cases refl <;> simp [signedScale4D_ST, signedScale2D_ST, projRight, prodEucEquiv, euc2Refl1_A9]
  · cases refl <;> simp [signedScale4D_ST, signedScale2D_ST, projRight, prodEucEquiv, euc2Refl1_A9]

lemma det_signedScale4D_ST (refl : Bool) (c : ℝ) :
    LinearMap.det (signedScale4D_ST refl c).toLinearMap = c ^ 4 := by
  let b := PiLp.basisFun 2 ℝ (Fin 4)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (signedScale4D_ST refl c).toLinearMap =
      Matrix.diagonal ![c, (if refl then -c else c), c, (if refl then -c else c)] := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, signedScale4D_ST, PiLp.basisFun_apply, PiLp.basisFun_repr]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
  cases refl <;> simp <;> ring

/-- Local signed-scaling reparametrization invariance of BOTH `IsManifoldTransverseAt 4` and
`manifoldTransverseSign4D`: if `g =ᶠ[𝓝 u₁] f ∘ A` and `g =ᶠ[𝓝 u₂] f ∘ A` where `A = signedScale2D_ST`
and `f (A u₁) = f (A u₂)`, then transversality and sign are preserved IDENTICALLY (`det(A ⊕ A) = c^4 > 0`). -/
lemma isManifoldTransverseAt_and_sign_comp_signedScale_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {f g : Euc2 → M} (hf : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f)
    (refl : Bool) {c : ℝ} (hc : 0 < c) {u₁ u₂ : Euc2}
    (hg₁ : g =ᶠ[𝓝 u₁] f ∘ signedScale2D_ST refl c hc)
    (hg₂ : g =ᶠ[𝓝 u₂] f ∘ signedScale2D_ST refl c hc)
    (hEq : f (signedScale2D_ST refl c hc u₁) = f (signedScale2D_ST refl c hc u₂)) :
    (IsManifoldTransverseAt 4 g g u₁ u₂ ↔
      IsManifoldTransverseAt 4 f f (signedScale2D_ST refl c hc u₁) (signedScale2D_ST refl c hc u₂)) ∧
    manifoldTransverseSign4D orient g g u₁ u₂ =
      manifoldTransverseSign4D orient f f (signedScale2D_ST refl c hc u₁) (signedScale2D_ST refl c hc u₂) := by
  let A := signedScale2D_ST refl c hc
  have hgu₁ : g u₁ = f (A u₁) := hg₁.self_of_nhds
  have hgu₂ : g u₂ = f (A u₂) := hg₂.self_of_nhds
  let e := chartAt Euc4 (f (A u₁))
  have hc₁ : ContDiffAt ℝ ∞ (e ∘ f) (A u₁) := by
    have hch := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f (A u₁)))
      (mem_chart_source Euc4 (f (A u₁)))
    exact contMDiffAt_iff_contDiffAt.mp (hch.comp (A u₁) hf.contMDiffAt)
  have hc₂ : ContDiffAt ℝ ∞ (e ∘ f) (A u₂) := by
    have hmem2 : f (A u₂) ∈ e.source := by
      have h1 : f (A u₁) ∈ e.source := mem_chart_source Euc4 (f (A u₁))
      rwa [hEq] at h1
    have hch := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f (A u₁))) hmem2
    exact contMDiffAt_iff_contDiffAt.mp (hch.comp (A u₂) hf.contMDiffAt)
  have hfd₁ : fderiv ℝ (e ∘ g) u₁ = (fderiv ℝ (e ∘ f) (A u₁)).comp A.toContinuousLinearMap := by
    have hev : (e ∘ g) =ᶠ[𝓝 u₁] (e ∘ f) ∘ A := hg₁.mono fun _ h => congrArg e h
    rw [hev.fderiv_eq, fderiv_comp u₁ (hc₁.differentiableAt (by simp)) A.differentiableAt, A.fderiv]
  have hfd₂ : fderiv ℝ (e ∘ g) u₂ = (fderiv ℝ (e ∘ f) (A u₂)).comp A.toContinuousLinearMap := by
    have hev : (e ∘ g) =ᶠ[𝓝 u₂] (e ∘ f) ∘ A := hg₂.mono fun _ h => congrArg e h
    rw [hev.fderiv_eq, fderiv_comp u₂ (hc₂.differentiableAt (by simp)) A.differentiableAt, A.fderiv]
  have hrange₁ : LinearMap.range (fderiv ℝ (e ∘ g) u₁).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ f) (A u₁)).toLinearMap := by
    rw [hfd₁]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr A.surjective)
  have hrange₂ : LinearMap.range (fderiv ℝ (e ∘ g) u₂).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ f) (A u₂)).toLinearMap := by
    rw [hfd₂]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr A.surjective)
  have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ g) (e ∘ g) u₁ u₂ =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ f) (A u₁) (A u₂)).comp
        (signedScale4D_ST refl c) := by
    ext z
    simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply,
      hfd₁, hfd₂, signedScale4D_ST_projLeft refl hc z, signedScale4D_ST_projRight refl hc z]
    rfl
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ g) (e ∘ g) u₁ u₂).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ f) (A u₁) (A u₂)).toLinearMap *
        c ^ 4 := by
    rw [htd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_signedScale4D_ST]
  have hc4 : 0 < c ^ 4 := pow_pos hc 4
  constructor
  · unfold IsManifoldTransverseAt
    constructor
    · intro hg _
      have h1 := hg (by rw [hgu₁, hgu₂, hEq])
      rw [hgu₁] at h1
      change LinearMap.range (fderiv ℝ (e ∘ g) u₁).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ g) u₂).toLinearMap = ⊤ at h1
      rwa [hrange₁, hrange₂] at h1
    · intro hf' _
      rw [hgu₁]
      change LinearMap.range (fderiv ℝ (e ∘ g) u₁).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ g) u₂).toLinearMap = ⊤
      rw [hrange₁, hrange₂]
      exact hf' hEq
  · unfold manifoldTransverseSign4D transverseSign
    simp only [hgu₁]
    congr 1
    change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ g) (e ∘ g) u₁ u₂).toLinearMap
      if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) =
      (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ f) (A u₁) (A u₂)).toLinearMap
      if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0)
    dsimp only
    rw [hdet]
    set d₀ := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ f) (A u₁) (A u₂)).toLinearMap
    have hpos_iff : 0 < d₀ * c ^ 4 ↔ 0 < d₀ := mul_pos_iff_of_pos_right hc4
    have hneg_iff : d₀ * c ^ 4 < 0 ↔ d₀ < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    simp only [hpos_iff, hneg_iff]

end CapBoundaryAndSigns

/-! ## Section 4 — Torus-Collar Cap Extension (`extend_cap_across_torus_collar_ST`) -/

section TorusCollarCapExtension

/-- Smooth angular isotopy `capAngMap_ST : ℂ → ℂ` fixing `closedBall 0 (3/7)` identically,
preserving norm everywhere, and matching `‖z‖ • bridgeUnit_ST z` on `3/5 ≤ ‖z‖`. -/
def capAngMap_ST (z : ℂ) : ℂ :=
  if z = 0 then 0 else (3 / 4 : ℝ) • circleCollarIsoRev_A9 turnBridgeShifted_ST ((4 / 3 : ℝ) • z)

lemma capAngMap_ST_eq_id {z : ℂ} (hz : ‖z‖ ≤ 3 / 7) : capAngMap_ST z = z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [capAngMap_ST]
  · unfold capAngMap_ST
    have h43 : (4 / 3 : ℝ) • z ≠ 0 := smul_ne_zero (by norm_num) hz0
    have hnorm : ‖(4 / 3 : ℝ) • z‖ ≤ 4 / 7 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    simp only [hz0, ↓reduceIte]
    rw [circleCollarIsoRev_A9_eq_id h43 hnorm, smul_smul]; norm_num

lemma capAngMap_ST_eq_bridge {z : ℂ} (hz : 3 / 5 ≤ ‖z‖) :
    capAngMap_ST z = ‖z‖ • bridgeUnit_ST z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm : 4 / 5 ≤ ‖(4 / 3 : ℝ) • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  unfold capAngMap_ST
  simp only [hz0, ↓reduceIte]
  rw [circleCollarIsoRev_A9_eq_circle_map oaiCircleBridge_A9_eq_turnBridgeShifted hnorm,
    radialDirection_smul (by norm_num : (0 : ℝ) < 4 / 3),
    ← bridgeUnit_ST_eq hz0,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    ← Complex.real_smul, smul_smul]
  congr 1; ring

lemma capAngMap_ST_norm (z : ℂ) : ‖capAngMap_ST z‖ = ‖z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp [capAngMap_ST]
  · unfold capAngMap_ST
    simp only [hz0, ↓reduceIte]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      circleCollarIsoRev_A9_norm _ (smul_ne_zero (by norm_num) hz0),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

lemma capAngMap_ST_contDiff : ContDiff ℝ ∞ capAngMap_ST := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < 3 / 7
  · have hev : capAngMap_ST =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => capAngMap_ST_eq_id hw.le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hev : capAngMap_ST =ᶠ[𝓝 z]
        fun w => (3 / 4 : ℝ) • circleCollarIsoRev_A9 turnBridgeShifted_ST ((4 / 3 : ℝ) • w) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
        simp [capAngMap_ST, show w ≠ 0 from hw]
    have h43 : (4 / 3 : ℝ) • z ≠ 0 := smul_ne_zero (by norm_num) hz0
    have hcc : ContDiffAt ℝ ∞ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((4 / 3 : ℝ) • z) :=
      (circleCollarIsoRev_A9_contDiffOn turnBridgeShifted_ST_contDiff
        turnBridgeShifted_ST_add_one).contDiffAt (isOpen_ne.mem_nhds h43)
    have hlin : ContDiff ℝ ∞ (fun w : ℂ => (4 / 3 : ℝ) • w) :=
      (contDiff_const (c := (4 / 3 : ℝ))).smul contDiff_id
    have h34 : ContDiff ℝ ∞ (fun w : ℂ => (3 / 4 : ℝ) • w) :=
      (contDiff_const (c := (3 / 4 : ℝ))).smul contDiff_id
    have hcomp : ContDiffAt ℝ ∞ (fun w : ℂ => (3 / 4 : ℝ) • circleCollarIsoRev_A9 turnBridgeShifted_ST ((4 / 3 : ℝ) • w)) z :=
      h34.contDiffAt.comp z (hcc.comp z hlin.contDiffAt)
    exact hcomp.congr_of_eventuallyEq hev

lemma capAngMap_ST_injective : Function.Injective capAngMap_ST := by
  intro z₁ z₂ hEq
  have hn : ‖z₁‖ = ‖z₂‖ := by rw [← capAngMap_ST_norm z₁, ← capAngMap_ST_norm z₂, hEq]
  by_cases hz1 : z₁ = 0
  · subst hz1; exact (norm_eq_zero.mp (by simpa using hn.symm)).symm
  · have hz2 : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [← hn]; exact norm_ne_zero_iff.mpr hz1)
    unfold capAngMap_ST at hEq
    simp only [hz1, hz2, ↓reduceIte] at hEq
    have hcc_eq := smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0) hEq
    have hinj := circleCollarIsoRev_A9_injOn turnBridgeShifted_ST_contDiff
      turnBridgeShifted_ST_deriv_pos turnBridgeShifted_ST_add_one
    have h43_eq := hinj (smul_ne_zero (by norm_num) hz1) (smul_ne_zero (by norm_num) hz2) hcc_eq
    exact smul_right_injective ℂ (by norm_num : (4 / 3 : ℝ) ≠ 0) h43_eq

lemma capAngMap_ST_bijective_fderiv (z : ℂ) : Function.Bijective (fderiv ℝ capAngMap_ST z) := by
  by_cases hz : ‖z‖ < 3 / 7
  · have hev : capAngMap_ST =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => capAngMap_ST_eq_id hw.le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hev : capAngMap_ST =ᶠ[𝓝 z]
        fun w => (3 / 4 : ℝ) • circleCollarIsoRev_A9 turnBridgeShifted_ST ((4 / 3 : ℝ) • w) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
        simp [capAngMap_ST, show w ≠ 0 from hw]
    rw [hev.fderiv_eq]
    have h43 : (4 / 3 : ℝ) • z ≠ 0 := smul_ne_zero (by norm_num) hz0
    have hcc_diff : DifferentiableAt ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((4 / 3 : ℝ) • z) :=
      ((circleCollarIsoRev_A9_contDiffOn turnBridgeShifted_ST_contDiff
        turnBridgeShifted_ST_add_one).contDiffAt (isOpen_ne.mem_nhds h43)).differentiableAt (by simp)
    have hsc1 : HasFDerivAt (fun w : ℂ => (4 / 3 : ℝ) • w) ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).fun_const_smul (4 / 3 : ℝ)
    have hcomp : HasFDerivAt
        (fun w : ℂ => (3 / 4 : ℝ) • circleCollarIsoRev_A9 turnBridgeShifted_ST ((4 / 3 : ℝ) • w))
        ((3 / 4 : ℝ) • ((fderiv ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((4 / 3 : ℝ) • z)).comp
          ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℂ))) z :=
      (hcc_diff.hasFDerivAt.comp z hsc1).fun_const_smul (3 / 4 : ℝ)
    rw [hcomp.fderiv]
    have hbij_cc := circleCollarIsoRev_A9_bijective_fderiv turnBridgeShifted_ST_contDiff
      turnBridgeShifted_ST_deriv_pos turnBridgeShifted_ST_add_one h43
    have hsc_bij (c : ℝ) (hc : c ≠ 0) : Function.Bijective (c • ContinuousLinearMap.id ℝ ℂ) := by
      have hinj : Function.Injective (c • ContinuousLinearMap.id ℝ ℂ) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        exact (smul_eq_zero.mp hv).resolve_left hc
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hEq_clm : (3 / 4 : ℝ) • ((fderiv ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((4 / 3 : ℝ) • z)).comp
        ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) =
        ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp
          ((fderiv ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((4 / 3 : ℝ) • z)).comp
            ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) := by
      ext v; simp; ring
    rw [hEq_clm]
    exact (hsc_bij (3 / 4) (by norm_num)).comp (hbij_cc.comp (hsc_bij (4 / 3) (by norm_num)))

/-- Combined cap tangential reparametrization `capDomainMap_ST side ori r_dp : ℂ → Euc2`:
- linear signed scaling on `closedBall 0 (capRadLinearEnd_ST r_dp)`,
- matches `stage2CollarDir_ST side ori` identically on `‖z‖ = 3/4`,
- globally `C^∞` bijective diffeomorphism with `‖capDomainMap_ST ... z‖ = capRadFun_ST r_dp ‖z‖`. -/
def capDomainMap_ST (side ori : Bool) (r_dp : ℝ) (z : ℂ) : Euc2 :=
  (if side && !ori then (euc2Refl1_A9 : Euc2 → Euc2) else id)
    (euc2ToComplex_A9.symm (capRadMap_ST r_dp (capAngMap_ST z)))

lemma capDomainMap_ST_norm (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) (z : ℂ) :
    ‖capDomainMap_ST side ori r_dp z‖ = capRadFun_ST r_dp ‖z‖ := by
  unfold capDomainMap_ST
  cases (side && !ori) <;>
    simp [capRadMap_ST_norm h0 h1, capAngMap_ST_norm]

lemma capDomainMap_ST_eq_linear (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1)
    {z : ℂ} (hz : ‖z‖ ≤ capRadLinearEnd_ST r_dp) :
    capDomainMap_ST side ori r_dp z =
      signedScale2D_ST (side && !ori) (4 * capRadMid_ST r_dp)
        (by linarith [(capRadMid_ST_bounds h0 h1).1]) (euc2ToComplex_A9.symm z) := by
  have hz37 : ‖z‖ ≤ 3 / 7 := by linarith [(capRadLinearEnd_ST_bounds h0 h1).2]
  unfold capDomainMap_ST
  rw [capAngMap_ST_eq_id hz37, capRadMap_ST_eq_linear h0 h1 hz, map_smul]
  cases (side && !ori) <;> simp [signedScale2D_ST]

lemma capDomainMap_ST_at_three_quarters (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1)
    {z : ℂ} (hz : ‖z‖ = 3 / 4) :
    capDomainMap_ST side ori r_dp z = stage2CollarDir_ST side ori z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hbr_ne : ‖z‖ • bridgeUnit_ST z ≠ 0 :=
    smul_ne_zero (by linarith) (norm_ne_zero_iff.mp (by rw [bridgeUnit_ST_norm hz0]; norm_num))
  have hnorm_br : ‖‖z‖ • bridgeUnit_ST z‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), bridgeUnit_ST_norm hz0, mul_one, hz]
  unfold capDomainMap_ST stage2CollarDir_ST
  rw [capAngMap_ST_eq_bridge (by linarith)]
  have hrad : capRadMap_ST r_dp (‖z‖ • bridgeUnit_ST z) = bridgeUnit_ST z := by
    unfold capRadMap_ST
    simp only [hbr_ne, ↓reduceIte]
    rw [hnorm_br, capRadFun_ST_at_three_quarters h0 h1, smul_smul, hz]
    norm_num
  rw [hrad]

lemma capDomainMap_ST_contDiff (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    ContDiff ℝ ∞ (capDomainMap_ST side ori r_dp) := by
  have hbase : ContDiff ℝ ∞ (fun z : ℂ => euc2ToComplex_A9.symm (capRadMap_ST r_dp (capAngMap_ST z))) :=
    euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
      ((capRadMap_ST_contDiff h0 h1).comp capAngMap_ST_contDiff)
  unfold capDomainMap_ST
  cases (side && !ori)
  · exact hbase
  · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff.comp hbase

lemma capDomainMap_ST_injective (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) :
    Function.Injective (capDomainMap_ST side ori r_dp) := by
  have hbase : Function.Injective (fun z : ℂ => euc2ToComplex_A9.symm (capRadMap_ST r_dp (capAngMap_ST z))) :=
    euc2ToComplex_A9.symm.injective.comp ((capRadMap_ST_injective h0 h1).comp capAngMap_ST_injective)
  unfold capDomainMap_ST
  cases (side && !ori)
  · exact hbase
  · exact euc2Refl1_A9.injective.comp hbase

lemma capDomainMap_ST_bijective_fderiv (side ori : Bool) {r_dp : ℝ} (h0 : 0 ≤ r_dp) (h1 : r_dp < 1) (z : ℂ) :
    Function.Bijective (fderiv ℝ (capDomainMap_ST side ori r_dp) z) := by
  let L : ℂ ≃L[ℝ] Euc2 :=
    if side && !ori then
      euc2ToComplex_A9.symm.toContinuousLinearEquiv.trans euc2Refl1_A9.toContinuousLinearEquiv
    else
      euc2ToComplex_A9.symm.toContinuousLinearEquiv
  have hEq : capDomainMap_ST side ori r_dp = L ∘ capRadMap_ST r_dp ∘ capAngMap_ST := by
    funext w; unfold capDomainMap_ST; dsimp [L]; cases (side && !ori) <;> rfl
  rw [hEq,
    fderiv_comp z L.differentiableAt
      (((capRadMap_ST_contDiff h0 h1).differentiable (by simp) _).comp z
        (capAngMap_ST_contDiff.differentiable (by simp) z)),
    fderiv_comp z ((capRadMap_ST_contDiff h0 h1).differentiable (by simp) _)
      (capAngMap_ST_contDiff.differentiable (by simp) z),
    L.fderiv]
  exact L.bijective.comp ((capRadMap_ST_bijective_fderiv h0 h1 _).comp (capAngMap_ST_bijective_fderiv z))

/-- Properties of `stage2NormalAdj_ST` inherited from `stage2NormBridge_ST` at `r = 1`. -/
lemma stage2NormalAdj_ST_zero (side ori s_im : Bool) :
    stage2NormalAdj_ST side ori s_im 0 = 0 := by
  rw [← stage2NormBridge_ST_eq_adj side ori s_im (r := 1) (by norm_num)]
  exact stage2NormBridge_ST_zero side ori s_im 1

lemma stage2NormalAdj_ST_contDiffOn (side ori s_im : Bool) :
    ContDiffOn ℝ ∞ (stage2NormalAdj_ST side ori s_im) (ball (0 : ℂ) (1 / 2)) := by
  have hEq : stage2NormalAdj_ST side ori s_im =
      (fun p : ℝ × ℂ => stage2NormBridge_ST side ori s_im p.1 p.2) ∘ fun w : ℂ => ((1 : ℝ), w) :=
    funext fun w => (stage2NormBridge_ST_eq_adj side ori s_im (r := 1) (by norm_num) w).symm
  rw [hEq]
  have h1 : ContDiff ℝ ∞ (fun w : ℂ => ((1 : ℝ), w)) := contDiff_const.prodMk contDiff_id
  exact (stage2NormBridge_ST_contDiffOn side ori s_im).comp h1.contDiffOn (fun w hw => ⟨trivial, hw⟩)

lemma stage2NormalAdj_ST_norm_le_one (side ori s_im : Bool) {w : ℂ} (hw : ‖w‖ < 1 / 128) :
    ‖stage2NormalAdj_ST side ori s_im w‖ ≤ 1 := by
  rw [← stage2NormBridge_ST_eq_adj side ori s_im (r := 1) (by norm_num)]
  exact stage2NormBridge_ST_norm_le_one side ori s_im 1 hw

lemma stage2NormalAdj_ST_bijective_fderiv (side ori s_im : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
    Function.Bijective (fderiv ℝ (stage2NormalAdj_ST side ori s_im) w) := by
  have hEq : stage2NormalAdj_ST side ori s_im = stage2NormBridge_ST side ori s_im 1 :=
    funext fun z => (stage2NormBridge_ST_eq_adj side ori s_im (r := 1) (by norm_num) z).symm
  rw [hEq]
  exact stage2NormBridge_ST_bijective_fderiv side ori s_im 1 hw

lemma stage2NormalAdj_ST_injOn (side ori s_im : Bool) :
    InjOn (stage2NormalAdj_ST side ori s_im) (ball (0 : ℂ) (1 / 2)) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have h0 := congrArg (fun v : Euc2 => v 0) hEq
  have h1 := congrArg (fun v : Euc2 => v 1) hEq
  simp only [stage2NormalAdj_ST, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc0 : (if (!side && !ori) = true then -(1 : ℝ) else 1) * (16 * Real.pi) ≠ 0 := by
    have : (16 * Real.pi : ℝ) ≠ 0 := by positivity
    cases side <;> cases ori <;> simp [this]
  have hc1 : (if (side == s_im) = true then -(1 : ℝ) else 1) * 8 ≠ 0 := by
    cases side <;> cases s_im <;> norm_num
  have hre : w₁.re = w₂.re := mul_left_cancel₀ hc0 h0
  have harc : Real.arcsin w₁.im = Real.arcsin w₂.im := mul_left_cancel₀ hc1 h1
  have him1 : |w₁.im| ≤ 1 := by linarith [(Complex.abs_im_le_norm w₁).trans_lt (mem_ball_zero_iff.mp hw₁)]
  have him2 : |w₂.im| ≤ 1 := by linarith [(Complex.abs_im_le_norm w₂).trans_lt (mem_ball_zero_iff.mp hw₂)]
  have him : w₁.im = w₂.im := by
    have hs := congrArg Real.sin harc
    rwa [Real.sin_arcsin (abs_le.mp him1).1 (abs_le.mp him1).2,
      Real.sin_arcsin (abs_le.mp him2).1 (abs_le.mp him2).2] at hs
  exact Complex.ext hre him

/-- Compact separation of the inner core disk `{‖x₁‖ ≤ ρ₁, v = 0}` from the outer boundary annulus
`{ρ₂ ≤ ‖x₂‖ ≤ 1, ‖v‖ ≤ R_disj}` whenever `r_dp < ρ₁ < ρ₂ < 1`. -/
lemma SmoothCap4D.exists_collar_disjoint_normal_radius_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_dp ρ₁ ρ₂ : ℝ} (_h0 : 0 ≤ r_dp) (h1 : r_dp < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : ρ₂ < 1)
    (hdp : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < r_dp ∧ ‖v‖ < r_dp) :
    ∃ R_disj : ℝ, 0 < R_disj ∧ R_disj ≤ 1 ∧
      ∀ (x₁ x₂ v : Euc2), ‖x₁‖ ≤ ρ₁ → ρ₂ ≤ ‖x₂‖ → ‖x₂‖ ≤ 1 → ‖v‖ ≤ R_disj →
        C.disc.extMap (euc2ProdToEuc4 (x₁, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (x₂, v)) := by
  let K₁ : Set M := (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))) '' closedBall (0 : Euc2) ρ₁
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall 0 ρ₁).image
      (C.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLE_ST.continuous.comp (continuous_id.prodMk continuous_const)))
  let A₂ : Set Euc2 := {x : Euc2 | ρ₂ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hA₂_cpt : IsCompact A₂ :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx => mem_closedBall_zero_iff.mpr hx.2)
  let F_hit : Set (Euc2 × Euc2) :=
    {xv ∈ A₂ ×ˢ ClosedD2 | C.disc.extMap (euc2ProdToEuc4 xv) ∈ K₁}
  have hF_cpt : IsCompact F_hit := by
    have hcont : Continuous (fun xv : Euc2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 xv)) :=
      C.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLE_ST.continuous
    exact (hA₂_cpt.prod (isCompact_closedBall 0 1)).of_isClosed_subset
      (((hA₂_cpt.prod (isCompact_closedBall 0 1)).isClosed).inter (hK₁_cpt.isClosed.preimage hcont))
      (fun xv h => h.1)
  by_cases hne : F_hit.Nonempty
  · obtain ⟨xv₀, hxv₀_mem, hxv₀_min⟩ :=
      hF_cpt.exists_isMinOn hne (continuous_norm.comp continuous_snd).continuousOn
    have hxv₀_pos : 0 < ‖xv₀.2‖ := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro h0v
      have hv0 : xv₀.2 = 0 := norm_eq_zero.mp h0v.symm
      rcases hxv₀_mem.2 with ⟨x₁, hx₁_mem, hx₁_eq⟩
      have hpair : xv₀ = (xv₀.1, 0) := Prod.ext rfl hv0
      rw [hpair] at hx₁_eq
      have hx1_le : ‖x₁‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hx₁_mem
      have hne_x : x₁ ≠ xv₀.1 := by
        intro h; rw [h] at hx1_le; linarith [hxv₀_mem.1.1.1]
      have hlt := hdp x₁ (mem_closedBall_zero_iff.mpr (by linarith))
        xv₀.1 (mem_closedBall_zero_iff.mpr hxv₀_mem.1.1.2) hne_x hx₁_eq
      linarith [hxv₀_mem.1.1.1, hlt.2]
    refine ⟨min 1 (‖xv₀.2‖ / 2), lt_min zero_lt_one (half_pos hxv₀_pos), min_le_left _ _,
      fun x₁ x₂ v hx₁ hx₂_lo hx₂_hi hv hEq => ?_⟩
    have hmem_F : (x₂, v) ∈ F_hit :=
      ⟨⟨⟨hx₂_lo, hx₂_hi⟩, mem_closedBall_zero_iff.mpr (hv.trans (min_le_left _ _))⟩,
       ⟨x₁, mem_closedBall_zero_iff.mpr hx₁, hEq⟩⟩
    have hle : ‖xv₀.2‖ ≤ ‖v‖ := isMinOn_iff.mp hxv₀_min (x₂, v) hmem_F
    have hv_lt : ‖v‖ < ‖xv₀.2‖ := hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hxv₀_pos))
    linarith
  · refine ⟨1, zero_lt_one, le_rfl, fun x₁ x₂ v hx₁ hx₂_lo hx₂_hi hv hEq => ?_⟩
    exact hne ⟨(x₂, v), ⟨⟨⟨hx₂_lo, hx₂_hi⟩, mem_closedBall_zero_iff.mpr hv⟩,
      ⟨x₁, mem_closedBall_zero_iff.mpr hx₁, hEq⟩⟩⟩

lemma stage2NormalAdj_ST_norm_le_128_mul (side ori s_im : Bool) {w : ℂ} (hw : ‖w‖ < 1 / 128) :
    ‖stage2NormalAdj_ST side ori s_im w‖ ≤ 128 * ‖w‖ := by
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have harc : |Real.arcsin w.im| ≤ 2 * |w.im| := by
    have hlt : |w.im| ≤ 1 / 2 := by linarith
    have hbd : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ‖deriv Real.arcsin t‖ ≤ 2 := fun t ht => by
      have hd : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
        Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      rw [hd.deriv, one_div, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))]
      have hsq : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hdiff : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), DifferentiableAt ℝ Real.arcsin t := fun t ht =>
      (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc _ _)
      (show (0 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2) by norm_num)
      (show w.im ∈ Icc (-(1 / 2)) (1 / 2) from abs_le.mp hlt)
    simpa [Real.arcsin_zero, Real.norm_eq_abs] using hm
  have h0 : |(stage2NormalAdj_ST side ori s_im w) 0| ≤ 64 * ‖w‖ := by
    unfold stage2NormalAdj_ST
    simp only [Matrix.cons_val_zero, abs_mul]
    have hs : |(if (!side && !ori) = true then -(1 : ℝ) else 1)| = 1 := by cases side <;> cases ori <;> simp
    have h16 : |(16 : ℝ)| = 16 := by norm_num
    have hpi : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
    rw [hs, one_mul, h16, hpi]
    nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg w, abs_nonneg w.re]
  have h1 : |(stage2NormalAdj_ST side ori s_im w) 1| ≤ 16 * ‖w‖ := by
    unfold stage2NormalAdj_ST
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul]
    have hs : |(if (side == s_im) = true then -(1 : ℝ) else 1)| = 1 := by cases side <;> cases s_im <;> simp
    rw [hs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hsq : ‖stage2NormalAdj_ST side ori s_im w‖ ^ 2 ≤ (128 * ‖w‖) ^ 2 := by
    rw [euc2_norm_sq_expand, ← sq_abs ((stage2NormalAdj_ST side ori s_im w) 0),
      ← sq_abs ((stage2NormalAdj_ST side ori s_im w) 1)]
    nlinarith [abs_nonneg ((stage2NormalAdj_ST side ori s_im w) 0),
      abs_nonneg ((stage2NormalAdj_ST side ori s_im w) 1), norm_nonneg w]
  nlinarith [norm_nonneg (stage2NormalAdj_ST side ori s_im w), norm_nonneg w]

lemma normalSquash_ST_lt_two_mul_of_le_two {R_w : ℝ} (hR0 : 0 < R_w) (hR1 : R_w ≤ 1) {r : ℝ} (hr : r ≤ 2) :
    normalSquash_ST R_w r < 2 * R_w := by
  have h1 : normalSquash_ST R_w r ≤ normalSquash_ST R_w 2 :=
    (normalSquash_ST_strictMono hR0 hR1).monotone hr
  have hval : normalSquash_ST R_w 2 = 3 * R_w / 4 + (R_w / 4) * (2 - 3 * R_w / 4) := by
    unfold normalSquash_ST; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  nlinarith

lemma stage2CollarH_ST_torus_prop_cap (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_lo : 3 / 4 ≤ ‖p.1‖) (hr_lt : ‖p.1‖ < 1) (hre : |p.2.re| < 1 / 4) (him : |p.2.im| ≤ 1 / 4) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
      stage2CollarH_ST side ori s_im p = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let θv : Euc2 := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1
  let φv : Euc2 := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re
  have hθ : ‖θv‖ = 1 := by
    dsimp [θv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarDir_ST_norm _ _ hqz
    · exact stage2CollarCross_ST_norm _ _ _
  have hφ : ‖φv‖ = 1 := by
    dsimp [φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarCross_ST_norm _ _ _
    · exact stage2CollarDir_ST_norm _ _ hqz
  have hdist1 : 1 < ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    have hcr := stage2CollarCross_ST_dist_e0 side ori hre
    dsimp [θv, φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖stage2CollarDir_ST false ori p.1 - torusBaseE0‖,
        sq_nonneg ‖stage2CollarDir_ST true ori p.1 - torusBaseE0‖]
  have hv_le : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ ≤ 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hle := stage2Rho_ST_norm_le_one hr_lo (by linarith) him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hrho_pos : 0 < stage2Rho_ST ‖p.1‖ p.2.im := stage2Rho_ST_pos hr_lt him
  refine ⟨(⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    stage2CollarV_ST side s_im p.1 p.2.im,
    by change (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2; linarith,
    hdist1, hv_le, ?_, rfl⟩
  unfold stage2CollarV_ST
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;> linarith

set_option maxHeartbeats 1600000 in
/-- **Universal Cap Collar Extension Across the Torus-Outlet Seam (`extend_cap_across_torus_collar_ST`)**:
Extends ANY `SmoothCap4D` (embedded OR balanced kinky!) attached to `(S₁, E₁)` at outlet `(j, f)`
across the `stage2CollarH_ST` torus collar into a `CInfFramedDisc` (`f_ext`) matching
`E₁.Ψ ∘ C₁.outletChart p_j f 1` identically on `𝓝ˢ attachingCircle`, preserving regularity,
embeddedness (`Injective framing`), double points, transversality, no-triple-points, and exact
`discSelfInterSignSum`, while keeping every interior core point in `C.disc.framing '' {p.1 ∈ OpenD2}`
or the signed outer torus collar (hence automatically disjoint from `E₁.Ψ '' C₁.zeroSection` and
across all outlets `(j, f)`). -/
theorem extend_cap_across_torus_collar_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) {s_im₁ : Bool}
    (E₁ : IntrinsicStageAtlas_ST S₁ (1 / 8) (by norm_num) (by norm_num) s_im₁)
    (j : Fin S₁.toThickened.genus) (f : TorusFactor)
    (C : SmoothCap4D (match f with
      | .first => S₁.toThickened.basisA j
      | .second => S₁.toThickened.basisB j))
    (h_open_disj_torus : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S₁.torusMap j '' modelPuncturedTorus4D))
    (orient : SmoothOrientation4D M)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let C₁ := oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) (by norm_num)
    let p_j := oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) j
    let side : Bool := match f with | .first => false | .second => true
    ∃ (K_col : Set M) (b_col : FramedDiskBoundary M K_col) (f_ext : CInfFramedDisc b_col),
      (E₁.Ψ ∘ C₁.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle]
        (f_ext.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (f_ext.extMap (handleToEuc4 p)) ∘ f_ext.extMap) (handleToEuc4 p))) ∧
      (Function.Injective C.disc.framing → Function.Injective f_ext.framing) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D f_ext u = discCoreMap4D f_ext v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D f_ext u = discCoreMap4D f_ext v →
        IsManifoldTransverseAt 4 (discCoreMap4D f_ext) (discCoreMap4D f_ext) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D f_ext u = discCoreMap4D f_ext v →
        discCoreMap4D f_ext u = discCoreMap4D f_ext w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient f_ext = discSelfInterSignSum orient C.disc ∧
      (orderedDPSet4D (discCoreMap4D f_ext)).ncard = (orderedDPSet4D (discCoreMap4D C.disc)).ncard ∧
      Set.range f_ext.core ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          S₁.torusMap j '' modelPuncturedTorus4D ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        f_ext.extMap (euc2ProdToEuc4 (u, 0)) ∈
          C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∨
        ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
          θφ ∈ torusPunctured2D ∧
          1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
          ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
          f_ext.extMap (euc2ProdToEuc4 (u, 0)) = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) := by
  classical
  intro C₁ p_j side
  let ori : Bool := E₁.oriPos j
  -- Step 1: Extract double-point radius `r_dp`, boundary injectivity radius `r_inj`,
  -- and separating radii `r_sep_z < r_lo_z < 3/4` with compact normal separation `R_disj`.
  obtain ⟨r_dp, r_inj, hrdp_pos, hrdp_lt_rinj, hrinj_lt1, hdp_rad, hbdy_inj⟩ :=
    C.exists_dp_radius_and_bdy_inj_ST
  have hrdp_lt1 : r_dp < 1 := hrdp_lt_rinj.trans hrinj_lt1
  obtain ⟨hrm_half, hrdp_lt_rm, hrm_lt1⟩ := capRadMid_ST_bounds hrdp_pos.le hrdp_lt1
  let r_mid := capRadMid_ST r_dp
  let ρ_min := max r_mid r_inj
  have hρmin_lt1 : ρ_min < 1 := max_lt hrm_lt1 hrinj_lt1
  have hrm_le_ρmin : r_mid ≤ ρ_min := le_max_left _ _
  have hrinj_le_ρmin : r_inj ≤ ρ_min := le_max_right _ _
  let ρ₁ : ℝ := (ρ_min + 1) / 2
  let ρ₂ : ℝ := (ρ₁ + 1) / 2
  have hρ₁_gt_dp : r_dp < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_gt_rm : r_mid < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_gt_inj : r_inj < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₂_lt1 : ρ₂ < 1 := by dsimp [ρ₁, ρ₂]; linarith
  have h1mrm_pos : 0 < 1 - r_mid := by dsimp [r_mid]; linarith
  let r_sep_z : ℝ := 3 / 4 - (1 - ρ₁) / (2 * (1 - r_mid))
  let r_lo_z : ℝ := 3 / 4 - (1 - ρ₂) / (2 * (1 - r_mid))
  have hr_sep_z_gt : 1 / 4 < r_sep_z := by
    dsimp [r_sep_z]
    have hlt : (1 - ρ₁) / (2 * (1 - r_mid)) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hr_sep_lt_lo : r_sep_z < r_lo_z := by
    dsimp [r_sep_z, r_lo_z]
    have hlt : (1 - ρ₂) / (2 * (1 - r_mid)) < (1 - ρ₁) / (2 * (1 - r_mid)) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    linarith
  have hr_lo_z_lt : r_lo_z < 3 / 4 := by
    dsimp [r_lo_z]; linarith [div_pos (show 0 < 1 - ρ₂ by linarith) (show 0 < 2 * (1 - r_mid) by linarith)]
  have hcap_rsep : capRadFun_ST r_dp r_sep_z = ρ₁ := by
    rw [capRadFun_ST_eq_outer hrdp_pos.le hrdp_lt1 hr_sep_z_gt.le]
    dsimp only [r_sep_z, r_mid]
    have hne : (2 * (1 - capRadMid_ST r_dp) : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hcap_rlo : capRadFun_ST r_dp r_lo_z = ρ₂ := by
    rw [capRadFun_ST_eq_outer hrdp_pos.le hrdp_lt1 (hr_sep_z_gt.trans hr_sep_lt_lo).le]
    dsimp only [r_lo_z, r_mid]
    have hne : (2 * (1 - capRadMid_ST r_dp) : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  obtain ⟨R_disj, hRdisj_pos, hRdisj_le1, hRdisj_prop⟩ :=
    C.exists_collar_disjoint_normal_radius_ST hrdp_pos.le hρ₁_gt_dp hρ₁_lt_ρ₂ hρ₂_lt1 hdp_rad
  -- Step 2: Uniform normal scale `R_w` small enough for `R_ρ`, `E₁.R_dom`, `1/256`, and `R_disj / 512`.
  obtain ⟨R_ρ, hRρ_pos, hRρ_le, hRρ_deriv⟩ := exists_stage2Rho_ST_strict_deriv
  let R_w : ℝ := min (min (R_ρ / 4) (E₁.R_dom / 8)) (min (1 / 512) (R_disj / 512))
  have hRw_pos : 0 < R_w :=
    lt_min (lt_min (div_pos hRρ_pos (by norm_num)) (div_pos E₁.R_dom_pos (by norm_num)))
      (lt_min (by norm_num) (div_pos hRdisj_pos (by norm_num)))
  have hRw_ρ : 2 * R_w < R_ρ := by
    have : R_w ≤ R_ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRw_dom : 2 * R_w < E₁.R_dom := by
    have : R_w ≤ E₁.R_dom / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hRw_512 : R_w ≤ 1 / 512 := (min_le_right _ _).trans (min_le_left _ _)
  have hRw_disj : 256 * R_w ≤ R_disj := by
    have : R_w ≤ R_disj / 512 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hRw_le1 : R_w ≤ 1 := by linarith
  -- Step 3: Define `L_cap : Euc4 → complexTwoSpace`, `F_in`, `F_out` on `u' = (4/3) • u`, `v' = v`!
  let L_cap : Euc4 → complexTwoSpace := fun q =>
    ((3 / 4 : ℝ) • euc2ToComplex_A9 (euc4ToEuc2Prod q).1,
     normalSquashMap_ST R_w (euc2ToComplex_A9 (euc4ToEuc2Prod q).2))
  have hLcap_cd : ContDiff ℝ ∞ L_cap :=
    ((contDiff_const (c := (3 / 4 : ℝ))).smul (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp
      (contDiff_fst.comp euc2ProdToEuc4CLE_ST.symm.contDiff))).prodMk
      ((normalSquashMap_ST_contDiff hRw_pos).comp
        (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp
          (contDiff_snd.comp euc2ProdToEuc4CLE_ST.symm.contDiff)))
  have hLcap_inj : Function.Injective L_cap := by
    intro q₁ q₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hu := euc2ToComplex_A9.injective (smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0) h1)
    have hv := euc2ToComplex_A9.injective (normalSquashMap_ST_injective hRw_pos hRw_le1 h2)
    have hp : euc4ToEuc2Prod q₁ = euc4ToEuc2Prod q₂ := Prod.ext hu hv
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂, hp]
  have hLcap_bij : ∀ q : Euc4, Function.Bijective (fderiv ℝ L_cap q) := fun q => by
    let A1 : ℂ → ℂ := fun z => (3 / 4 : ℝ) • z
    let L0 : Euc4 ≃L[ℝ] complexTwoSpace :=
      euc2ProdToEuc4CLE_ST.symm.trans
        (euc2ToComplex_A9.toContinuousLinearEquiv.prodCongr euc2ToComplex_A9.toContinuousLinearEquiv)
    have hEq : L_cap = (Prod.map A1 (normalSquashMap_ST R_w)) ∘ L0 := by funext x; rfl
    have hA1_fd : HasFDerivAt A1 ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (L0 q).1 :=
      (hasFDerivAt_id (L0 q).1).fun_const_smul (3 / 4 : ℝ)
    have hA1_bij : Function.Bijective (fderiv ℝ A1 (L0 q).1) := by
      rw [hA1_fd.fderiv]
      have hinj : Function.Injective ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        simp only [smul_apply, ContinuousLinearMap.id_apply] at hv
        exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hpm_fd : HasFDerivAt (Prod.map A1 (normalSquashMap_ST R_w))
        ((fderiv ℝ A1 (L0 q).1).prodMap (fderiv ℝ (normalSquashMap_ST R_w) (L0 q).2)) (L0 q) :=
      HasFDerivAt.prodMap (L0 q) hA1_fd.differentiableAt.hasFDerivAt
        ((normalSquashMap_ST_contDiff hRw_pos).differentiable (by simp) (L0 q).2).hasFDerivAt
    rw [hEq, fderiv_comp q hpm_fd.differentiableAt L0.differentiableAt, hpm_fd.fderiv, L0.fderiv]
    exact (hA1_bij.prodMap (normalSquashMap_ST_bijective_fderiv hRw_pos hRw_le1 (L0 q).2)).comp L0.bijective
  have hLcap_norm1 (q : Euc4) : ‖(L_cap q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := by
    simp [L_cap]
  have hLcap_norm2 (q : Euc4) : ‖(L_cap q).2‖ = normalSquash_ST R_w ‖(euc4ToEuc2Prod q).2‖ := by
    simp [L_cap, normalSquashMap_ST_norm hRw_pos hRw_le1]
  have hLcap_norm2_lt (q : Euc4) (hv : ‖(euc4ToEuc2Prod q).2‖ ≤ 2) : ‖(L_cap q).2‖ < 2 * R_w := by
    rw [hLcap_norm2]; exact normalSquash_ST_lt_two_mul_of_le_two hRw_pos hRw_le1 hv
  have hLcap_norm2_lt1 (q : Euc4) (hv : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) : ‖(L_cap q).2‖ < R_w := by
    rw [hLcap_norm2]; exact normalSquash_ST_lt_of_le_one hRw_pos hRw_le1 hv
  -- Define `g_in : Euc4 → Euc4` and `F_in := C.disc.extMap ∘ g_in`, and `F_out := S₁.torusMap j ∘ stage2CollarH_ST ∘ L_cap`.
  let g_in : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (capDomainMap_ST side ori r_dp (L_cap q).1,
      stage2NormalAdj_ST side ori s_im₁ (L_cap q).2)
  have hg_in_1 (q : Euc4) : (euc4ToEuc2Prod (g_in q)).1 = capDomainMap_ST side ori r_dp (L_cap q).1 := by
    simp [g_in]
  have hg_in_2 (q : Euc4) : (euc4ToEuc2Prod (g_in q)).2 = stage2NormalAdj_ST side ori s_im₁ (L_cap q).2 := by
    simp [g_in]
  let F_in : Euc4 → M := C.disc.extMap ∘ g_in
  let F_out : Euc4 → M := fun q => S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_cap q))
  obtain ⟨ε_reg, hεreg_pos, hεreg_prop⟩ := C.exists_regular_open_nbhd_ST
  -- Open neighborhood `U_in` for `F_in`:
  let U_in : Set Euc4 :=
    {q : Euc4 | capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖) < 1 + ε_reg ∧
      ‖(euc4ToEuc2Prod q).2‖ < 2}
  have hU_in_open : IsOpen U_in :=
    (isOpen_lt ((capRadFun_ST_contDiff r_dp).continuous.comp
      (continuous_const.mul (continuous_norm.comp euc4FstCLM.continuous))) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hSub_in : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_in := by
    intro q ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    have hle : capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖) ≤ capRadFun_ST r_dp (3 / 4) :=
      (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone (by linarith)
    rw [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hle
    linarith
  have hg_in_cd : ContDiffOn ℝ ∞ g_in U_in := by
    intro q hq
    have hw_lt : ‖(L_cap q).2‖ < 1 / 2 := by linarith [hLcap_norm2_lt q hq.2.le]
    have h1 := (capDomainMap_ST_contDiff side ori hrdp_pos.le hrdp_lt1).contDiffAt.comp q
      (contDiffAt_fst.comp q hLcap_cd.contDiffAt)
    have h2 := ((stage2NormalAdj_ST_contDiffOn side ori s_im₁).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt))).comp q
      (contDiffAt_snd.comp q hLcap_cd.contDiffAt)
    exact (euc2ProdToEuc4CLE_ST.contDiff.contDiffAt.comp q (h1.prodMk h2)).contDiffWithinAt
  have hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in :=
    (C.disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp hg_in_cd.contMDiffOn (fun _ _ => trivial)
  have hF_in_bij : ∀ q ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in q) ∘ F_in) q) := by
    intro q hq
    have hw_lt : ‖(L_cap q).2‖ < 2 * R_w := hLcap_norm2_lt q hq.2.le
    have hg_bij : Function.Bijective (fderiv ℝ g_in q) := by
      let H : complexTwoSpace → Euc4 := fun p =>
        euc2ProdToEuc4 (capDomainMap_ST side ori r_dp p.1, stage2NormalAdj_ST side ori s_im₁ p.2)
      have hEq : g_in = H ∘ L_cap := rfl
      have hH_fd : HasFDerivAt H
          (euc2ProdToEuc4CLE_ST.toContinuousLinearMap.comp
            ((fderiv ℝ (capDomainMap_ST side ori r_dp) (L_cap q).1).prodMap
              (fderiv ℝ (stage2NormalAdj_ST side ori s_im₁) (L_cap q).2))) (L_cap q) :=
        euc2ProdToEuc4CLE_ST.hasFDerivAt.comp (L_cap q)
          (HasFDerivAt.prodMap (L_cap q)
            ((capDomainMap_ST_contDiff side ori hrdp_pos.le hrdp_lt1).differentiable (by simp) _).hasFDerivAt
            (((stage2NormalAdj_ST_contDiffOn side ori s_im₁).contDiffAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)).hasFDerivAt)
      rw [hEq, fderiv_comp q hH_fd.differentiableAt (hLcap_cd.differentiable (by simp) q), hH_fd.fderiv]
      exact (euc2ProdToEuc4CLE_ST.bijective.comp
        ((capDomainMap_ST_bijective_fderiv side ori hrdp_pos.le hrdp_lt1 _).prodMap
          (stage2NormalAdj_ST_bijective_fderiv side ori s_im₁ (mem_ball_zero_iff.mpr (by linarith))))).comp
        (hLcap_bij q)
    have hgn1 : ‖(euc4ToEuc2Prod (g_in q)).1‖ < 1 + ε_reg := by
      rw [hg_in_1, capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]; exact hq.1
    have hgn2 : ‖(euc4ToEuc2Prod (g_in q)).2‖ < 1 + ε_reg := by
      rw [hg_in_2]
      have hle : ‖stage2NormalAdj_ST side ori s_im₁ (L_cap q).2‖ ≤ 1 :=
        stage2NormalAdj_ST_norm_le_one side ori s_im₁ (by linarith)
      linarith
    have hc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_in q) ∘ C.disc.extMap) (g_in q) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_in q))
        (mem_chart_source Euc4 (F_in q))).comp (g_in q) C.disc.contMDiff_extMap.contMDiffAt)
    have hEq : chartAt Euc4 (F_in q) ∘ F_in = (chartAt Euc4 (F_in q) ∘ C.disc.extMap) ∘ g_in := rfl
    rw [hEq, fderiv_comp q (hc_cd.differentiableAt (by simp))
      ((hg_in_cd.contDiffAt (hU_in_open.mem_nhds hq)).differentiableAt (by simp))]
    exact (hεreg_prop (g_in q) hgn1 hgn2).comp hg_bij
  -- Step 4: Verify `U_out` and `F_out` on `{5/6 < ‖u'‖ < 4/3 + 1/48, ‖v'‖ < 2}`!
  let U_out : Set Euc4 :=
    {q : Euc4 | 5 / 6 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 + 1 / 48 ∧
      ‖(euc4ToEuc2Prod q).2‖ < 2 ∧ stage2CollarH_ST side ori s_im₁ (L_cap q) ∈ S₁.torusOpenDom j}
  have hU_out_dom : ∀ q : Euc4, 5 / 6 < ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 + 1 / 48 →
      ‖(euc4ToEuc2Prod q).2‖ < 2 → L_cap q ∈ stage2CollarOpenDom_ST (2 * R_w) := by
    intro q h1 h2 hv
    have hw : ‖(L_cap q).2‖ < 2 * R_w := hLcap_norm2_lt q hv.le
    refine ⟨by rw [hLcap_norm1]; linarith, by rw [hLcap_norm1]; linarith,
      (Complex.abs_re_le_norm _).trans_lt (by linarith),
      (Complex.abs_im_le_norm _).trans_lt hw⟩
  have hU_out_open : IsOpen U_out := by
    let V : Set Euc4 :=
      {q | 5 / 6 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 + 1 / 48 ∧
        ‖(euc4ToEuc2Prod q).2‖ < 2}
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hH_cont : ContinuousOn (fun q => stage2CollarH_ST side ori s_im₁ (L_cap q)) V :=
      (stage2CollarH_ST_contDiffOn side ori s_im₁ (by linarith : 2 * R_w ≤ 1 / 4)).continuousOn.comp
        hLcap_cd.continuous.continuousOn (fun q hq => stage2CollarOpenDom_ST_sub (2 * R_w) (hU_out_dom q hq.1 hq.2.1 hq.2.2))
    convert hH_cont.isOpen_inter_preimage hVo (S₁.isOpen_torusOpenDom j) using 1
    ext q; simp [U_out, V, and_assoc]
  have hSub_out_big : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 + 1 / 96 ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_out := by
    intro q ⟨h1, h2, hv⟩
    have hw : ‖(L_cap q).2‖ < R_w := hLcap_norm2_lt1 q hv
    refine ⟨by linarith, by linarith, by linarith, S₁.torus_subset_dom j ?_⟩
    exact stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
      (by rw [hLcap_norm1]; linarith) (by rw [hLcap_norm1]; linarith)
      ((Complex.abs_re_le_norm _).trans_lt (by linarith))
      ((Complex.abs_im_le_norm _).trans (by linarith))
  have hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have hHL : ContDiffOn ℝ ∞ (fun q => stage2CollarH_ST side ori s_im₁ (L_cap q)) U_out :=
      (stage2CollarH_ST_contDiffOn side ori s_im₁ (by linarith : 2 * R_w ≤ 1 / 4)).comp
        hLcap_cd.contDiffOn (fun q hq => stage2CollarOpenDom_ST_sub (2 * R_w) (hU_out_dom q hq.1 hq.2.1 hq.2.2.1))
    exact (S₁.contMDiffOn_torusMap j).comp hHL.contMDiffOn (fun q hq => hq.2.2.2)
  have hF_out_bij : ∀ q ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out q) ∘ F_out) q) := by
    intro q hq
    have hdom := hU_out_dom q hq.1 hq.2.1 hq.2.2.1
    have hH_bij := stage2CollarH_ST_bijective_fderiv side ori s_im₁ (R_w := 2 * R_w)
      (by linarith) (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans hRw_ρ.le)) hdom
    have hH_diff : DifferentiableAt ℝ (stage2CollarH_ST side ori s_im₁) (L_cap q) :=
      ((stage2CollarH_ST_contDiffOn side ori s_im₁ (by linarith)).contDiffAt
        ((stage2CollarDom_ST_open (2 * R_w)).mem_nhds (stage2CollarOpenDom_ST_sub (2 * R_w) hdom))).differentiableAt (by simp)
    have hHL_diff : DifferentiableAt ℝ (stage2CollarH_ST side ori s_im₁ ∘ L_cap) q :=
      hH_diff.comp q (hLcap_cd.differentiable (by simp) q)
    have hT_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out q) ∘ S₁.torusMap j) (stage2CollarH_ST side ori s_im₁ (L_cap q)) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_out q))
        (mem_chart_source Euc4 (F_out q))).comp (stage2CollarH_ST side ori s_im₁ (L_cap q))
        ((S₁.contMDiffOn_torusMap j).contMDiffAt ((S₁.isOpen_torusOpenDom j).mem_nhds hq.2.2.2)))
    have hEq : chartAt Euc4 (F_out q) ∘ F_out =
        (chartAt Euc4 (F_out q) ∘ S₁.torusMap j) ∘ (stage2CollarH_ST side ori s_im₁ ∘ L_cap) := rfl
    rw [hEq, fderiv_comp q (hT_cd.differentiableAt (by simp)) hHL_diff,
      fderiv_comp q hH_diff (hLcap_cd.differentiable (by simp) q)]
    exact (S₁.bij_fderiv_torusMap j _ hq.2.2.2).comp (hH_bij.comp (hLcap_bij q))
  have hF_out_inj_big : InjOn F_out
      {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 + 1 / 96 ∧
        ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hm1 : stage2CollarH_ST side ori s_im₁ (L_cap q₁) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hLcap_norm1]; linarith [hq₁.1]) (by rw [hLcap_norm1]; linarith [hq₁.2.1])
        ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 q₁ hq₁.2.2]))
        ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 q₁ hq₁.2.2]))
    have hm2 : stage2CollarH_ST side ori s_im₁ (L_cap q₂) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hLcap_norm1]; linarith [hq₂.1]) (by rw [hLcap_norm1]; linarith [hq₂.2.1])
        ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 q₂ hq₂.2.2]))
        ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 q₂ hq₂.2.2]))
    have hH_eq := S₁.injOn_torus j hm1 hm2 hEq
    have hdom1 : L_cap q₁ ∈ stage2CollarOpenDom_ST (2 * R_w) := hU_out_dom q₁ (by linarith [hq₁.1]) (by linarith [hq₁.2.1]) (by linarith [hq₁.2.2])
    have hdom2 : L_cap q₂ ∈ stage2CollarOpenDom_ST (2 * R_w) := hU_out_dom q₂ (by linarith [hq₂.1]) (by linarith [hq₂.2.1]) (by linarith [hq₂.2.2])
    exact hLcap_inj (stage2CollarH_ST_injOn side ori s_im₁ (R_w := 2 * R_w)
      (by linarith) (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans hRw_ρ.le)) hdom1 hdom2 hH_eq)
  -- Step 5: Seam equality & disjointness between `F_in` and `F_out`!
  have hSeam : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ = 1 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → F_in q = F_out q := by
    intro q h1 hv
    have hnz : ‖(L_cap q).1‖ = 3 / 4 := by rw [hLcap_norm1, h1, mul_one]
    have hw_lt : ‖(L_cap q).2‖ < R_w := hLcap_norm2_lt1 q hv
    have hadj_le : ‖stage2NormalAdj_ST side ori s_im₁ (L_cap q).2‖ ≤ 1 :=
      stage2NormalAdj_ST_norm_le_one side ori s_im₁ (by linarith)
    have hcd_eq : capDomainMap_ST side ori r_dp (L_cap q).1 = stage2CollarDir_ST side ori (L_cap q).1 :=
      capDomainMap_ST_at_three_quarters side ori hrdp_pos.le hrdp_lt1 hnz
    have hdir_norm : ‖stage2CollarDir_ST side ori (L_cap q).1‖ = 1 :=
      stage2CollarDir_ST_norm side ori (norm_ne_zero_iff.mp (by linarith))
    let u_dir : BoundaryS1 := ⟨stage2CollarDir_ST side ori (L_cap q).1, mem_sphere_zero_iff_norm.mpr hdir_norm⟩
    let v_adj : ClosedD2 := ⟨stage2NormalAdj_ST side ori s_im₁ (L_cap q).2, mem_closedBall_zero_iff.mpr hadj_le⟩
    let qa : attachingRegion := ⟨(boundaryS1ToD2 u_dir, v_adj), u_dir.2⟩
    have hFin_eq : F_in q = (match f with | .first => S₁.toThickened.basisA j | .second => S₁.toThickened.basisB j).map qa := by
      have h1' : g_in q = handleToEuc4 qa.1 := by dsimp only [g_in, qa, u_dir, v_adj]; rw [hcd_eq]; rfl
      change C.disc.extMap (g_in q) = _
      rw [h1', C.disc.extMap_eq qa.1, C.disc.agrees_boundary qa]
    rw [hFin_eq]
    dsimp only [F_out]
    have hseam := stage2CollarH_ST_at_seam side ori s_im₁ hnz hadj_le ((Complex.abs_im_le_norm _).trans (by linarith))
    dsimp only [side] at hseam ⊢
    cases f
    · rw [S₁.basisA_eq j qa]; exact congrArg (S₁.torusMap j) hseam.symm
    · rw [S₁.basisB_eq j qa]; exact congrArg (S₁.torusMap j) hseam.symm
  have hF_in_open_mem : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ < 1 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      F_in q ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro q hlt hv
    have hu_lt : ‖capDomainMap_ST side ori r_dp (L_cap q).1‖ < 1 := by
      rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
      calc capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖)
          < capRadFun_ST r_dp (3 / 4) := capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1 (by linarith)
        _ = 1 := capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1
    have hv_le : ‖stage2NormalAdj_ST side ori s_im₁ (L_cap q).2‖ ≤ 1 :=
      stage2NormalAdj_ST_norm_le_one side ori s_im₁ (by linarith [hLcap_norm2_lt1 q hv])
    let p : StandardHandle := (⟨_, mem_closedBall_zero_iff.mpr hu_lt.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hv_le⟩)
    exact ⟨p, mem_ball_zero_iff.mpr hu_lt, (C.disc.extMap_eq p).symm⟩
  -- Step 6: Choose `r_lo := if Injective C.disc.framing then 0 else (4/3) * r_lo_z` and glue on `[r_lo, 5/4]`!
  let r_lo_imm : ℝ := (4 / 3 : ℝ) * r_lo_z
  let r_lo : ℝ := if Function.Injective C.disc.framing then 0 else r_lo_imm
  have hr_lo0 : 0 ≤ r_lo := by
    dsimp [r_lo, r_lo_imm]; split_ifs
    · exact le_rfl
    · linarith
  have hr_lo1 : r_lo < 1 := by
    dsimp [r_lo, r_lo_imm]; split_ifs
    · exact zero_lt_one
    · linarith
  have hF_in_inj : InjOn F_in {q : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hgn1 : ‖(euc4ToEuc2Prod (g_in q₁)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (g_in q₁)).2‖ ≤ 1 := by
      refine ⟨?_, ?_⟩
      · rw [hg_in_1, capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
        calc capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q₁).1‖)
            ≤ capRadFun_ST r_dp (3 / 4) := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone (by linarith [hq₁.2.1])
          _ = 1 := capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1
      · rw [hg_in_2]; exact stage2NormalAdj_ST_norm_le_one side ori s_im₁ (by linarith [hLcap_norm2_lt1 q₁ hq₁.2.2])
    have hgn2 : ‖(euc4ToEuc2Prod (g_in q₂)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (g_in q₂)).2‖ ≤ 1 := by
      refine ⟨?_, ?_⟩
      · rw [hg_in_1, capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
        calc capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q₂).1‖)
            ≤ capRadFun_ST r_dp (3 / 4) := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone (by linarith [hq₂.2.1])
          _ = 1 := capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1
      · rw [hg_in_2]; exact stage2NormalAdj_ST_norm_le_one side ori s_im₁ (by linarith [hLcap_norm2_lt1 q₂ hq₂.2.2])
    have hg_eq : g_in q₁ = g_in q₂ := by
      by_cases hinj : Function.Injective C.disc.framing
      · let p₁ : StandardHandle := (⟨_, mem_closedBall_zero_iff.mpr hgn1.1⟩, ⟨_, mem_closedBall_zero_iff.mpr hgn1.2⟩)
        let p₂ : StandardHandle := (⟨_, mem_closedBall_zero_iff.mpr hgn2.1⟩, ⟨_, mem_closedBall_zero_iff.mpr hgn2.2⟩)
        have hfp : C.disc.framing p₁ = C.disc.framing p₂ := by
          rw [← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]
          simpa [F_in, p₁, p₂, handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod] using hEq
        have hp := hinj hfp
        have := congrArg handleToEuc4 hp
        simpa [p₁, p₂, handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod] using this
      · have hrlo_eq : r_lo = r_lo_imm := by simp [r_lo, hinj]
        have hlo1 : r_inj ≤ ‖(euc4ToEuc2Prod (g_in q₁)).1‖ := by
          rw [hg_in_1, capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
          have hge : r_lo_z ≤ (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q₁).1‖ := by
            have := hq₁.1; rw [hrlo_eq] at this; dsimp [r_lo_imm] at this; linarith
          have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hge
          rw [hcap_rlo] at hm; linarith
        have hlo2 : r_inj ≤ ‖(euc4ToEuc2Prod (g_in q₂)).1‖ := by
          rw [hg_in_1, capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
          have hge : r_lo_z ≤ (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q₂).1‖ := by
            have := hq₂.1; rw [hrlo_eq] at this; dsimp [r_lo_imm] at this; linarith
          have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hge
          rw [hcap_rlo] at hm; linarith
        exact hbdy_inj ⟨hlo1, hgn1.1, hgn1.2⟩ ⟨hlo2, hgn2.1, hgn2.2⟩ hEq
    have hg1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hg_eq
    have hg2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hg_eq
    simp only [g_in, euc4ToEuc2Prod_euc2ProdToEuc4] at hg1 hg2
    have hL1 := capDomainMap_ST_injective side ori hrdp_pos.le hrdp_lt1 hg1
    have hL2 := stage2NormalAdj_ST_injOn side ori s_im₁
      (mem_ball_zero_iff.mpr (by linarith [hLcap_norm2_lt1 q₁ hq₁.2.2]))
      (mem_ball_zero_iff.mpr (by linarith [hLcap_norm2_lt1 q₂ hq₂.2.2])) hg2
    exact hLcap_inj (Prod.ext hL1 hL2)
  have hSub54 : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆
      {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 + 1 / 96 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} :=
    fun _ hq => ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
  have hF_out_inj_54 : InjOn F_out
      {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} :=
    hF_out_inj_big.mono hSub54
  obtain ⟨δ, ε_hi, W_glued, F_glued, F_inv, hδ0, hδ8, hδ_rlo, hεhi0, hεhi_lt,
    hWg_o, hKall_Wg, hFg_cd, hFg_bij, hFg_inj, _, _, _, _,
    hFg_eq_in, hFg_eq_out, hFg_core_in, hFg_out_img⟩ :=
    exists_glued_4d_annulus_seam_A9 (r_lo := r_lo) (r_hi := 5 / 4)
      hr_lo0 hr_lo1 (by norm_num) hU_in_open hU_out_open
      (fun q hq => hSub_in ⟨hq.2.1, hq.2.2⟩)
      (fun q hq => hSub_out_big ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩)
      hF_in_cd hF_in_bij hF_in_inj
      hF_out_cd hF_out_bij
      hF_out_inj_54
      hSeam
      (fun q₁ q₂ _ hq₁_lt hq₁_v hq₂_lo hq₂_hi hq₂_v hEq => by
        refine Set.disjoint_left.mp h_open_disj_torus (hF_in_open_mem q₁ hq₁_lt hq₁_v) ?_
        rw [hEq]
        exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
          (by rw [hLcap_norm1]; linarith) (by rw [hLcap_norm1]; linarith)
          ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 q₂ hq₂_v]))
          ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 q₂ hq₂_v])), rfl⟩)
  -- Step 7: Compactness separation of `F_glued '' {‖u'‖ ≤ 1 + ε_hi, v' = 0}` (when `r_lo = 0`)
  -- from `K_B := F_out '' {5/4 ≤ ‖u'‖ ≤ 4/3, ‖v'‖ ≤ 1}` to get `r_v ∈ (0, 1]`!
  let K_B : Set M := F_out '' {q : Euc4 | 5 / 4 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
    ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
  have hKB_cpt : IsCompact K_B := by
    let D_B : Set Euc4 := {q : Euc4 | 5 / 4 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
    have hDB_cpt : IsCompact D_B := by
      have hbox : IsCompact (euc2ProdToEuc4 '' (closedBall (0 : Euc2) (4 / 3) ×ˢ ClosedD2)) :=
        ((isCompact_closedBall 0 (4 / 3)).prod (isCompact_closedBall 0 1)).image euc2ProdToEuc4CLE_ST.continuous
      refine hbox.of_isClosed_subset
        ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
          ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))) ?_
      intro q ⟨_, hhi, hv⟩
      exact ⟨euc4ToEuc2Prod q, ⟨mem_closedBall_zero_iff.mpr hhi, mem_closedBall_zero_iff.mpr hv⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod q⟩
    exact hDB_cpt.image_of_continuousOn (hF_out_cd.continuousOn.mono fun q hq =>
      hSub_out_big ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2⟩)
  -- Helper: `F_glued q₁ ∉ K_B` whenever `r_lo ≤ ‖u₁'‖ ≤ 1 + ε_hi` and `v₁' = 0`!
  have hFg_core_disj_KB : ∀ q₁ : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod q₁).1‖ →
      ‖(euc4ToEuc2Prod q₁).1‖ ≤ 1 + ε_hi → (euc4ToEuc2Prod q₁).2 = 0 → F_glued q₁ ∉ K_B := by
    intro q₁ hlo hhi hv0 hmem
    rcases hmem with ⟨q₂, ⟨hq₂_lo, hq₂_hi, hq₂_v⟩, hEq⟩
    by_cases hlt1 : ‖(euc4ToEuc2Prod q₁).1‖ < 1
    · obtain ⟨w, ⟨_, hw_lt, hw_v⟩, hw_eq⟩ := hFg_core_in q₁ hlo hlt1 hv0
      have h1 : F_glued q₁ ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        hw_eq ▸ hF_in_open_mem w hw_lt hw_v
      have h2 : F_out q₂ ∈ S₁.torusMap j '' modelPuncturedTorus4D :=
        ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
          (by rw [hLcap_norm1]; linarith) (by rw [hLcap_norm1]; linarith)
          ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 q₂ hq₂_v]))
          ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 q₂ hq₂_v])), rfl⟩
      exact Set.disjoint_left.mp h_open_disj_torus h1 (hEq ▸ h2)
    · push Not at hlt1
      obtain ⟨w, ⟨hw_lo, hw_hi, hw_v⟩, hw_eq⟩ :=
        hFg_out_img q₁ hlt1 (hhi.trans hεhi_lt.le) (by rw [hv0, norm_zero]; exact zero_le_one)
      have hFout_eq : F_out w = F_out q₂ := hw_eq.trans hEq.symm
      have hw_eq_q₂ : w = q₂ := hF_out_inj_big ⟨hw_lo, by linarith, hw_v⟩ ⟨by linarith, by linarith, hq₂_v⟩ hFout_eq
      have hq₂_54 : ‖(euc4ToEuc2Prod q₂).1‖ = 5 / 4 := by linarith [hw_eq_q₂ ▸ hw_hi]
      have hq₂_Wg : q₂ ∈ W_glued := hKall_Wg ⟨by linarith, hq₂_54.le, hq₂_v⟩
      have hq₁_Wg : q₁ ∈ W_glued := hKall_Wg ⟨hlo, hhi.trans hεhi_lt.le, by rw [hv0, norm_zero]; exact zero_le_one⟩
      have hFg_q₂ : F_glued q₂ = F_out q₂ := hFg_eq_out q₂ hq₂_Wg (by linarith)
      have hq_eq := hFg_inj hq₁_Wg hq₂_Wg (hEq.symm.trans hFg_q₂.symm)
      rw [hq_eq, hq₂_54] at hhi
      linarith
  -- Extract `r_v ∈ (0, 1]` so that if `Injective C.disc.framing` (`r_lo = 0`), `F_glued '' {‖u'‖ ≤ 1 + ε_hi, ‖v'‖ ≤ r_v}` misses `K_B`!
  have hr_v_ex : ∃ r_v : ℝ, 0 < r_v ∧ r_v ≤ 1 ∧
      (Function.Injective C.disc.framing →
        ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ ≤ 1 + ε_hi → ‖(euc4ToEuc2Prod q).2‖ ≤ r_v →
          F_glued q ∉ K_B) := by
    by_cases hinj : Function.Injective C.disc.framing
    · have hrlo0' : r_lo = 0 := by simp [r_lo, hinj]
      let D_A : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ 1 + ε_hi ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
      have hDA_cpt : IsCompact D_A := by
        have heq : D_A = euc2ProdToEuc4 '' (closedBall (0 : Euc2) (1 + ε_hi) ×ˢ ClosedD2) := by
          ext q; constructor
          · intro ⟨h1, h2⟩
            exact ⟨euc4ToEuc2Prod q, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod q⟩
          · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
            simp [D_A, mem_closedBall_zero_iff.mp hu, mem_closedBall_zero_iff.mp hv]
        rw [heq]
        exact ((isCompact_closedBall 0 (1 + ε_hi)).prod (isCompact_closedBall 0 1)).image euc2ProdToEuc4CLE_ST.continuous
      have hDA_Wg : D_A ⊆ W_glued := fun q hq =>
        hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, hq.1.trans hεhi_lt.le, hq.2⟩
      let F_bad : Set Euc4 := {q ∈ D_A | F_glued q ∈ K_B}
      have hFbad_cpt : IsCompact F_bad :=
        hDA_cpt.of_isClosed_subset
          ((hFg_cd.continuousOn.mono hDA_Wg).preimage_isClosed_of_isClosed hDA_cpt.isClosed hKB_cpt.isClosed)
          (fun q h => h.1)
      by_cases hne : F_bad.Nonempty
      · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hFbad_cpt.exists_isMinOn hne
          (continuous_norm.comp euc4SndCLM.continuous).continuousOn
        have hq₀_pos : 0 < ‖(euc4ToEuc2Prod q₀).2‖ := by
          apply lt_of_le_of_ne (norm_nonneg _)
          intro h0v
          exact hFg_core_disj_KB q₀ (by rw [hrlo0']; exact norm_nonneg _) hq₀_mem.1.1
            (norm_eq_zero.mp h0v.symm) hq₀_mem.2
        refine ⟨min 1 (‖(euc4ToEuc2Prod q₀).2‖ / 2), lt_min zero_lt_one (half_pos hq₀_pos),
          min_le_left _ _, fun _ q h1 hv hKB => ?_⟩
        have hle : ‖(euc4ToEuc2Prod q₀).2‖ ≤ ‖(euc4ToEuc2Prod q).2‖ :=
          isMinOn_iff.mp hq₀_min q ⟨⟨h1, hv.trans (min_le_left _ _)⟩, hKB⟩
        have hlt : ‖(euc4ToEuc2Prod q).2‖ < ‖(euc4ToEuc2Prod q₀).2‖ :=
          hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hq₀_pos))
        linarith
      · refine ⟨1, zero_lt_one, le_rfl, fun _ q h1 hv hKB => hne ⟨q, ⟨h1, hv⟩, hKB⟩⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun h => (hinj h).elim⟩
  obtain ⟨r_v, hrv_pos, hrv_le1, hrv_prop⟩ := hr_v_ex
  -- Step 8: Patch `F_in`, `F_glued`, `F_out` into `F_patch`, pull back by `((4/3) • u, normalSquashMap_ST r_v v)`,
  -- and extend globally via `extendLocalSmoothToGlobal_ST`!
  let F_patch : Euc4 → M := fun q =>
    if ‖(euc4ToEuc2Prod q).1‖ < 1 - 2 * δ then F_in q
    else if ‖(euc4ToEuc2Prod q).1‖ ≤ 5 / 4 then F_glued q
    else F_out q
  -- Open thickening `δ_v > 0` around `{‖u'‖ ≤ 4/3 + 1/96, ‖v'‖ ≤ 1}` inside `U_in`, `W_glued`, `U_out`!
  have hδv_ex : ∃ δ_v : ℝ, 0 < δ_v ∧ δ_v ≤ 1 / 2 ∧
      (∀ q : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 5 / 4 →
        ‖(euc4ToEuc2Prod q).2‖ < 1 + δ_v → q ∈ W_glued) ∧
      (∀ q : Euc4, 1 ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 + 1 / 96 →
        ‖(euc4ToEuc2Prod q).2‖ < 1 + δ_v → q ∈ U_out) := by
    have htube (r₁ r₂ : ℝ) (U : Set Euc4) (hUo : IsOpen U)
        (hsub : {q : Euc4 | r₁ ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r₂ ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U) :
        ∃ d > 0, d ≤ 1 / 2 ∧ ∀ q : Euc4, r₁ ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ r₂ →
          ‖(euc4ToEuc2Prod q).2‖ < 1 + d → q ∈ U := by
      let B : Set Euc4 := {q | r₁ ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r₂ ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 3 / 2} \ U
      have hB_cpt : IsCompact B := by
        have hbox : IsCompact (euc2ProdToEuc4 '' (closedBall (0 : Euc2) (max 0 r₂) ×ˢ closedBall (0 : Euc2) (3 / 2))) :=
          ((isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)).image euc2ProdToEuc4CLE_ST.continuous
        refine (hbox.of_isClosed_subset
          ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
            ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
              (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))) ?_).diff hUo
        intro q ⟨_, hhi, hv⟩
        exact ⟨euc4ToEuc2Prod q, ⟨mem_closedBall_zero_iff.mpr (hhi.trans (le_max_right _ _)),
          mem_closedBall_zero_iff.mpr hv⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩
      by_cases hne : B.Nonempty
      · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hB_cpt.exists_isMinOn hne
          (continuous_norm.comp euc4SndCLM.continuous).continuousOn
        have hgt1 : 1 < ‖(euc4ToEuc2Prod q₀).2‖ := by
          by_contra hle; push Not at hle
          exact hq₀_mem.2 (hsub ⟨hq₀_mem.1.1, hq₀_mem.1.2.1, hle⟩)
        refine ⟨min (1 / 2) (‖(euc4ToEuc2Prod q₀).2‖ - 1), lt_min (by norm_num) (by linarith),
          min_le_left _ _, fun q h1 h2 hv => ?_⟩
        by_contra hnot
        have hv32 : ‖(euc4ToEuc2Prod q).2‖ ≤ 3 / 2 := by linarith [min_le_left (1 / 2) (‖(euc4ToEuc2Prod q₀).2‖ - 1)]
        have hle : ‖(euc4ToEuc2Prod q₀).2‖ ≤ ‖(euc4ToEuc2Prod q).2‖ :=
          isMinOn_iff.mp hq₀_min q ⟨⟨h1, h2, hv32⟩, hnot⟩
        linarith [min_le_right (1 / 2) (‖(euc4ToEuc2Prod q₀).2‖ - 1)]
      · refine ⟨1 / 2, by norm_num, le_rfl, fun q h1 h2 hv => ?_⟩
        by_contra hnot; exact hne ⟨q, ⟨h1, h2, by linarith⟩, hnot⟩
    obtain ⟨d₁, hd₁0, hd₁le, hd₁⟩ := htube r_lo (5 / 4) W_glued hWg_o hKall_Wg
    obtain ⟨d₂, hd₂0, hd₂le, hd₂⟩ := htube 1 (4 / 3 + 1 / 96) U_out hU_out_open hSub_out_big
    exact ⟨min d₁ d₂, lt_min hd₁0 hd₂0, (min_le_left _ _).trans hd₁le,
      fun q h1 h2 hv => hd₁ q h1 h2 (hv.trans_le (by linarith [min_le_left d₁ d₂])),
      fun q h1 h2 hv => hd₂ q h1 h2 (hv.trans_le (by linarith [min_le_right d₁ d₂]))⟩
  obtain ⟨δ_v, hδv_pos, hδv_le, hδv_Wg, hδv_Uo⟩ := hδv_ex
  let U_patch : Set Euc4 :=
    {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 + 1 / 96 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1 + δ_v}
  have hUpatch_open : IsOpen U_patch :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hFpatch_smooth_bij : ∀ q ∈ U_patch,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch q ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_patch q) ∘ F_patch) q) := by
    intro q ⟨hq1, hq2⟩
    by_cases hA : ‖(euc4ToEuc2Prod q).1‖ < 1 - 2 * δ
    · have hev : F_patch =ᶠ[𝓝 q] F_in :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hA)
          fun x (hx : ‖(euc4ToEuc2Prod x).1‖ < 1 - 2 * δ) => by simp [F_patch, hx]
      have hq_Uin : q ∈ U_in := by
        refine ⟨?_, by linarith⟩
        have hle : capRadFun_ST r_dp ((3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖) ≤ capRadFun_ST r_dp (3 / 4) :=
          (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone (by linarith)
        rw [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hle; linarith
      refine ⟨(hF_in_cd.contMDiffAt (hU_in_open.mem_nhds hq_Uin)).congr_of_eventuallyEq hev, ?_⟩
      have hevc : (chartAt Euc4 (F_patch q) ∘ F_patch) =ᶠ[𝓝 q] (chartAt Euc4 (F_in q) ∘ F_in) := by
        rw [hev.self_of_nhds]; exact hev.mono fun _ h => congrArg _ h
      rw [hevc.fderiv_eq]; exact hF_in_bij q hq_Uin
    · push Not at hA
      by_cases hB : ‖(euc4ToEuc2Prod q).1‖ < 5 / 4
      · have hq_Wg : q ∈ W_glued := hδv_Wg q (by linarith) hB.le hq2
        have hV_open : IsOpen (W_glued ∩ {x : Euc4 | r_lo < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 5 / 4}) :=
          hWg_o.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
            (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
        have hev : F_patch =ᶠ[𝓝 q] F_glued :=
          Filter.eventually_of_mem (hV_open.mem_nhds ⟨hq_Wg, by linarith, hB⟩) fun x hx => by
            dsimp only [F_patch]
            split_ifs with h1 h2
            · exact (hFg_eq_in x hx.1 h1.le).symm
            · rfl
            · exfalso; exact h2 hx.2.2.le
        refine ⟨(hFg_cd.contMDiffAt (hWg_o.mem_nhds hq_Wg)).congr_of_eventuallyEq hev, ?_⟩
        have hevc : (chartAt Euc4 (F_patch q) ∘ F_patch) =ᶠ[𝓝 q] (chartAt Euc4 (F_glued q) ∘ F_glued) := by
          rw [hev.self_of_nhds]; exact hev.mono fun _ h => congrArg _ h
        rw [hevc.fderiv_eq]; exact hFg_bij q hq_Wg
      · push Not at hB
        have hq_Uo : q ∈ U_out := hδv_Uo q (by linarith) hq1.le hq2
        have hV_open : IsOpen ({x : Euc4 | 1 + ε_hi < ‖(euc4ToEuc2Prod x).1‖ ∧
            ‖(euc4ToEuc2Prod x).1‖ < 4 / 3 + 1 / 96 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 + δ_v}) :=
          (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
            ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
              (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
        have hev : F_patch =ᶠ[𝓝 q] F_out :=
          Filter.eventually_of_mem (hV_open.mem_nhds ⟨by linarith, hq1, hq2⟩) fun x hx => by
            dsimp only [F_patch]
            simp only [show ¬ ‖(euc4ToEuc2Prod x).1‖ < 1 - 2 * δ by linarith [hx.1, hεhi0, hδ0], ↓reduceIte]
            split_ifs with h2
            · exact hFg_eq_out x (hδv_Wg x (by linarith [hx.1, hεhi0, hr_lo1]) h2 hx.2.2) hx.1.le
            · rfl
        refine ⟨(hF_out_cd.contMDiffAt (hU_out_open.mem_nhds hq_Uo)).congr_of_eventuallyEq hev, ?_⟩
        have hevc : (chartAt Euc4 (F_patch q) ∘ F_patch) =ᶠ[𝓝 q] (chartAt Euc4 (F_out q) ∘ F_out) := by
          rw [hev.self_of_nhds]; exact hev.mono fun _ h => congrArg _ h
        rw [hevc.fderiv_eq]; exact hF_out_bij q hq_Uo
  -- Pull back `F_patch` via `P_map (u, v) = ((4/3) • u, euc2ToComplex.symm (normalSquashMap_ST r_v (euc2ToComplex v)))`!
  let P_map : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 ((4 / 3 : ℝ) • (euc4ToEuc2Prod q).1,
      euc2ToComplex_A9.symm (normalSquashMap_ST r_v (euc2ToComplex_A9 (euc4ToEuc2Prod q).2)))
  have hP_cd : ContDiff ℝ ∞ P_map :=
    euc2ProdToEuc4CLE_ST.contDiff.comp
      (((contDiff_const (c := (4 / 3 : ℝ))).smul (contDiff_fst.comp euc2ProdToEuc4CLE_ST.symm.contDiff)).prodMk
        (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
          ((normalSquashMap_ST_contDiff hrv_pos).comp
            (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp
              (contDiff_snd.comp euc2ProdToEuc4CLE_ST.symm.contDiff)))))
  have hP_inj : Function.Injective P_map := by
    intro q₁ q₂ hEq
    have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have h2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    simp only [P_map, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hu := smul_right_injective Euc2 (by norm_num : (4 / 3 : ℝ) ≠ 0) h1
    have hv := euc2ToComplex_A9.injective
      (normalSquashMap_ST_injective hrv_pos hrv_le1 (euc2ToComplex_A9.symm.injective h2))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂, Prod.ext hu hv]
  have hP_bij : ∀ q : Euc4, Function.Bijective (fderiv ℝ P_map q) := fun q => by
    let B1 : Euc2 → Euc2 := fun u => (4 / 3 : ℝ) • u
    let B2 : Euc2 → Euc2 := fun v => euc2ToComplex_A9.symm (normalSquashMap_ST r_v (euc2ToComplex_A9 v))
    have hEq : P_map = euc2ProdToEuc4CLE_ST ∘ (Prod.map B1 B2) ∘ euc2ProdToEuc4CLE_ST.symm := by funext x; rfl
    have hB1_fd : HasFDerivAt B1 ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ Euc2) (euc4ToEuc2Prod q).1 :=
      (hasFDerivAt_id _).fun_const_smul (4 / 3 : ℝ)
    have hB1_bij : Function.Bijective (fderiv ℝ B1 (euc4ToEuc2Prod q).1) := by
      rw [hB1_fd.fderiv]
      have hinj : Function.Injective ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ Euc2) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        simp only [smul_apply, ContinuousLinearMap.id_apply] at hv
        exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hB2_cd : ContDiff ℝ ∞ B2 :=
      euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
        ((normalSquashMap_ST_contDiff hrv_pos).comp euc2ToComplex_A9.toContinuousLinearEquiv.contDiff)
    have hB2_bij : Function.Bijective (fderiv ℝ B2 (euc4ToEuc2Prod q).2) := by
      have hEq2 : B2 = euc2ToComplex_A9.symm.toContinuousLinearEquiv ∘
          normalSquashMap_ST r_v ∘ euc2ToComplex_A9.toContinuousLinearEquiv := rfl
      rw [hEq2, fderiv_comp _ euc2ToComplex_A9.symm.toContinuousLinearEquiv.differentiableAt
        (((normalSquashMap_ST_contDiff hrv_pos).differentiable (by simp) _).comp _
          euc2ToComplex_A9.toContinuousLinearEquiv.differentiableAt),
        fderiv_comp _ ((normalSquashMap_ST_contDiff hrv_pos).differentiable (by simp) _)
          euc2ToComplex_A9.toContinuousLinearEquiv.differentiableAt,
        euc2ToComplex_A9.symm.toContinuousLinearEquiv.fderiv,
        euc2ToComplex_A9.toContinuousLinearEquiv.fderiv]
      exact euc2ToComplex_A9.symm.bijective.comp
        ((normalSquashMap_ST_bijective_fderiv hrv_pos hrv_le1 _).comp euc2ToComplex_A9.bijective)
    have hpm_fd : HasFDerivAt (Prod.map B1 B2)
        ((fderiv ℝ B1 (euc4ToEuc2Prod q).1).prodMap (fderiv ℝ B2 (euc4ToEuc2Prod q).2))
        (euc2ProdToEuc4CLE_ST.symm q) :=
      HasFDerivAt.prodMap (euc4ToEuc2Prod q) hB1_fd.differentiableAt.hasFDerivAt
        (hB2_cd.differentiable (by simp) _).hasFDerivAt
    have hP_fd : HasFDerivAt P_map
        (euc2ProdToEuc4CLE_ST.toContinuousLinearMap.comp
          (((fderiv ℝ B1 (euc4ToEuc2Prod q).1).prodMap (fderiv ℝ B2 (euc4ToEuc2Prod q).2)).comp
            euc2ProdToEuc4CLE_ST.symm.toContinuousLinearMap)) q := by
      rw [hEq]
      exact euc2ProdToEuc4CLE_ST.hasFDerivAt.comp q
        (hpm_fd.comp q euc2ProdToEuc4CLE_ST.symm.hasFDerivAt)
    rw [hP_fd.fderiv]
    exact euc2ProdToEuc4CLE_ST.bijective.comp ((hB1_bij.prodMap hB2_bij).comp euc2ProdToEuc4CLE_ST.symm.bijective)
  have hP_norm1 (q : Euc4) : ‖(euc4ToEuc2Prod (P_map q)).1‖ = (4 / 3 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := by
    simp [P_map, norm_smul]
  have hP_norm2 (q : Euc4) : ‖(euc4ToEuc2Prod (P_map q)).2‖ = normalSquash_ST r_v ‖(euc4ToEuc2Prod q).2‖ := by
    simp [P_map, normalSquashMap_ST_norm hrv_pos hrv_le1]
  let U_pre : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 + 1 / 192 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1 + δ_v / 2}
  have hP_maps : MapsTo P_map U_pre U_patch := by
    intro q ⟨h1, h2⟩
    refine ⟨by rw [hP_norm1]; linarith, ?_⟩
    rw [hP_norm2]
    by_cases hle : ‖(euc4ToEuc2Prod q).2‖ ≤ 1
    · linarith [normalSquash_ST_lt_of_le_one hrv_pos hrv_le1 hle]
    · push Not at hle
      have hval : normalSquash_ST r_v ‖(euc4ToEuc2Prod q).2‖ =
          3 * r_v / 4 + (r_v / 4) * (‖(euc4ToEuc2Prod q).2‖ - 3 * r_v / 4) := by
        unfold normalSquash_ST; dsimp only
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        ring
      nlinarith
  have hFpre_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_patch ∘ P_map) U_pre :=
    (show ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch U_patch from
      fun q hq => (hFpatch_smooth_bij q hq).1.contMDiffWithinAt).comp hP_cd.contMDiff.contMDiffOn hP_maps
  obtain ⟨F_glob, hFglob_cd, hFglob_eq⟩ :=
    extendLocalSmoothToGlobal_ST (a := 1 + 1 / 256) (b := 1 + 1 / 192)
      (c := 1 + δ_v / 4) (d := 1 + δ_v / 2)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (fun _ h => h) hFpre_cd
  -- Step 9: Package boundary `b_col` and `f_ext : CInfFramedDisc b_col`!
  let b_map : attachingRegion → M := fun qa => F_glob (handleToEuc4 qa.1)
  have hb_map_eq : ∀ qa : attachingRegion, b_map qa = F_out (P_map (handleToEuc4 qa.1)) := fun qa => by
    have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 qa.1)).1‖ = 1 := by
      simp [handleToEuc4, mem_sphere_zero_iff_norm.mp qa.2]
    have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 qa.1)).2‖ ≤ 1 := by
      simp [handleToEuc4, mem_closedBall_zero_iff.mp qa.1.2.2]
    change F_glob (handleToEuc4 qa.1) = _
    rw [hFglob_eq _ (by linarith) (by linarith)]
    change F_patch (P_map (handleToEuc4 qa.1)) = F_out (P_map (handleToEuc4 qa.1))
    dsimp only [F_patch]
    rw [hP_norm1, h1, mul_one]
    simp only [show ¬ (4 / 3 : ℝ) < 1 - 2 * δ by linarith, show ¬ (4 / 3 : ℝ) ≤ 5 / 4 by norm_num, ↓reduceIte]
  have hb_inj : Function.Injective b_map := by
    intro q₁ q₂ hEq
    rw [hb_map_eq q₁, hb_map_eq q₂] at hEq
    have hm (qa : attachingRegion) : P_map (handleToEuc4 qa.1) ∈
        {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 + 1 / 96 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
      have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 qa.1)).1‖ = 1 := by
        simp [handleToEuc4, mem_sphere_zero_iff_norm.mp qa.2]
      refine ⟨by rw [hP_norm1, h1]; norm_num, by rw [hP_norm1, h1]; norm_num, ?_⟩
      rw [hP_norm2]
      have hv : ‖(euc4ToEuc2Prod (handleToEuc4 qa.1)).2‖ ≤ 1 := by
        simp [handleToEuc4, mem_closedBall_zero_iff.mp qa.1.2.2]
      exact (normalSquash_ST_lt_of_le_one hrv_pos hrv_le1 hv).le.trans hrv_le1
    have hp := hP_inj (hF_out_inj_big (hm q₁) (hm q₂) hEq)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective hp)
  have hb_cont : Continuous b_map :=
    hFglob_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hb_emb : Topology.IsEmbedding b_map := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc2) ∈ BoundaryS1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact (hb_cont.isClosedEmbedding hb_inj).isEmbedding
  let V_reg : Set Euc4 :=
    {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 + 1 / 256 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 + δ_v / 4}
  have hVreg_open : IsOpen V_reg :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have h_reg_Vreg : ∀ q ∈ V_reg, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_glob q) ∘ F_glob) q) := by
    intro q hq
    have hev : F_glob =ᶠ[𝓝 q] F_patch ∘ P_map :=
      Filter.eventually_of_mem (hVreg_open.mem_nhds hq) fun x hx => hFglob_eq x hx.1.le hx.2.le
    have hq_Upre : q ∈ U_pre := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hPq_Upatch : P_map q ∈ U_patch := hP_maps hq_Upre
    have hFpq := hFpatch_smooth_bij (P_map q) hPq_Upatch
    have hch_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_patch (P_map q)) ∘ F_patch) (P_map q) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_patch (P_map q)))
        (mem_chart_source Euc4 (F_patch (P_map q)))).comp (P_map q) hFpq.1)
    have hevc : (chartAt Euc4 (F_glob q) ∘ F_glob) =ᶠ[𝓝 q]
        (chartAt Euc4 (F_patch (P_map q)) ∘ F_patch) ∘ P_map := by
      rw [hev.self_of_nhds]; exact hev.mono fun _ h => congrArg _ h
    rw [hevc.fderiv_eq, fderiv_comp q (hch_cd.differentiableAt (by simp)) (hP_cd.differentiable (by simp) q)]
    exact hFpq.2.comp (hP_bij q)
  let b_col : FramedDiskBoundary M (∅ : Set M) :=
    { map := b_map
      isEmbedding := hb_emb
      disjoint_obstacle := disjoint_empty _ }
  let f_ext : CInfFramedDisc b_col :=
    { framing := ⟨fun p => F_glob (handleToEuc4 p), hFglob_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_empty _
      locally_injective := fun p => by
        have hp_V : handleToEuc4 p ∈ V_reg :=
          ⟨by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
           by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
        obtain ⟨W_p, _, hWp_open, hp_Wp, _, hWp_inj, _, _, _, _⟩ :=
          exists_open_diffeo_of_compact_injOn hVreg_open isCompact_singleton
            (singleton_subset_iff.mpr hp_V)
            (hFglob_cd.contMDiffOn (s := V_reg)) h_reg_Vreg (injOn_singleton _ _)
        refine ⟨handleToEuc4 ⁻¹' W_p,
          (hWp_open.preimage isEmbedding_handleToEuc4.continuous).mem_nhds
            (Set.mem_preimage.mpr (singleton_subset_iff.mp hp_Wp)),
          fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hWp_inj hx hy hEq)⟩
      extMap := F_glob
      contMDiff_extMap := hFglob_cd
      extMap_eq := fun _ => rfl }
  -- Step 10: Prove ALL 10 conclusions cleanly!
  -- 10a. Exact collar match `(E₁.Ψ ∘ C₁.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle] (f_ext.extMap ∘ complexTwoToEuc4CLE_A8)`:
  have h_collar : (E₁.Ψ ∘ C₁.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle]
      (f_ext.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have h1 := atlas_outletChart_eventuallyEq_collarH_ST E₁ j f
    let r_n : ℝ := min (r_v / 2) (R_w / 2)
    have hrn_pos : 0 < r_n := lt_min (half_pos hrv_pos) (half_pos hRw_pos)
    let V_att : Set complexTwoSpace :=
      {p : complexTwoSpace | 31 / 32 < ‖p.1‖ ∧ ‖p.1‖ < 1 + 1 / 256 ∧ ‖p.2‖ < r_n}
    have hV_open : IsOpen V_att :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
    have hV_sub : attachingCircle ⊆ V_att := by
      rintro ⟨z, w⟩ hp
      rw [attachingCircle_iff] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.1], by rw [hp.2, norm_zero]; exact hrn_pos⟩
    have h2 : (S₁.torusMap j ∘ stage2CollarH_ST side ori s_im₁) =ᶠ[𝓝ˢ attachingCircle]
        (f_ext.extMap ∘ complexTwoToEuc4CLE_A8) := by
      refine Filter.eventually_of_mem (hV_open.mem_nhdsSet.mpr hV_sub) fun p hp => ?_
      change S₁.torusMap j (stage2CollarH_ST side ori s_im₁ p) = F_glob (complexTwoToEuc4CLE_A8 p)
      have hq1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ = ‖p.1‖ := by
        rw [euc4ToEuc2Prod_complexTwoToEuc4CLE_A8]; simp
      have hq2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).2‖ = ‖p.2‖ := by
        rw [euc4ToEuc2Prod_complexTwoToEuc4CLE_A8]; simp
      rw [hFglob_eq _ (by rw [hq1]; exact hp.2.1.le) (by rw [hq2]; linarith [hp.2.2, min_le_left (r_v / 2) (R_w / 2)])]
      change _ = F_patch (P_map (complexTwoToEuc4CLE_A8 p))
      dsimp only [F_patch]
      rw [hP_norm1, hq1, ite_eq_right (by linarith [hp.1, hδ0]), ite_eq_right (by linarith [hp.1])]
      dsimp only [F_out]
      congr 1
      have hL_eq : L_cap (P_map (complexTwoToEuc4CLE_A8 p)) = p := by
        apply Prod.ext
        · dsimp only [L_cap, P_map]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_complexTwoToEuc4CLE_A8]
          dsimp only
          rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
        · dsimp only [L_cap, P_map]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_complexTwoToEuc4CLE_A8]
          dsimp only
          rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
            normalSquashMap_ST_eq_id hrv_pos (hp.2.2.le.trans (min_le_left _ _)),
            normalSquashMap_ST_eq_id hRw_pos (hp.2.2.le.trans (min_le_right _ _))]
      rw [hL_eq]
    have h1' : (E₁.Ψ ∘ C₁.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle]
        (S₁.torusMap j ∘ stage2CollarH_ST side ori s_im₁) := by
      refine h1.trans (Filter.EventuallyEq.of_eq ?_)
      apply congrArg (fun b => S₁.torusMap j ∘ stage2CollarH_ST b ori s_im₁)
      cases f <;> rfl
    exact h1'.trans h2
  -- 10b. Regularity on `StandardHandle`:
  have h_reg : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f_ext.extMap (handleToEuc4 p)) ∘ f_ext.extMap) (handleToEuc4 p)) := by
    intro p
    let q := handleToEuc4 p
    have hq1 : ‖(euc4ToEuc2Prod q).1‖ ≤ 1 := by simp [q, handleToEuc4, mem_closedBall_zero_iff.mp p.1.2]
    have hq2 : ‖(euc4ToEuc2Prod q).2‖ ≤ 1 := by simp [q, handleToEuc4, mem_closedBall_zero_iff.mp p.2.2]
    let V_q : Set Euc4 := {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 + 1 / 256 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 + δ_v / 4}
    have hVq_open : IsOpen V_q :=
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hq_Vq : q ∈ V_q := ⟨by linarith, by linarith⟩
    have hev : F_glob =ᶠ[𝓝 q] F_patch ∘ P_map :=
      Filter.eventually_of_mem (hVq_open.mem_nhds hq_Vq) fun x hx => hFglob_eq x hx.1.le hx.2.le
    have hq_Upre : q ∈ U_pre := ⟨by linarith, by linarith⟩
    have hPq_Upatch : P_map q ∈ U_patch := hP_maps hq_Upre
    have hFpq := hFpatch_smooth_bij (P_map q) hPq_Upatch
    have hch_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_patch (P_map q)) ∘ F_patch) (P_map q) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_patch (P_map q)))
        (mem_chart_source Euc4 (F_patch (P_map q)))).comp (P_map q) hFpq.1)
    have hevc : (chartAt Euc4 (F_glob q) ∘ F_glob) =ᶠ[𝓝 q]
        (chartAt Euc4 (F_patch (P_map q)) ∘ F_patch) ∘ P_map := by
      rw [hev.self_of_nhds]; exact hev.mono fun _ h => congrArg _ h
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glob q) ∘ F_glob) q)
    rw [hevc.fderiv_eq, fderiv_comp q (hch_cd.differentiableAt (by simp)) (hP_cd.differentiable (by simp) q)]
    exact hFpq.2.comp (hP_bij q)
  -- 10c. Embeddedness preservation (`Function.Injective C.disc.framing → Function.Injective f_ext.framing`):
  have h_inj_pres : Function.Injective C.disc.framing → Function.Injective f_ext.framing := by
    intro hC_inj p₁ p₂ hEq
    have hrlo0' : r_lo = 0 := by simp [r_lo, hC_inj]
    let q₁ := handleToEuc4 p₁
    let q₂ := handleToEuc4 p₂
    have hq1_1 : ‖(euc4ToEuc2Prod q₁).1‖ ≤ 1 := by simp [q₁, handleToEuc4, mem_closedBall_zero_iff.mp p₁.1.2]
    have hq1_2 : ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 := by simp [q₁, handleToEuc4, mem_closedBall_zero_iff.mp p₁.2.2]
    have hq2_1 : ‖(euc4ToEuc2Prod q₂).1‖ ≤ 1 := by simp [q₂, handleToEuc4, mem_closedBall_zero_iff.mp p₂.1.2]
    have hq2_2 : ‖(euc4ToEuc2Prod q₂).2‖ ≤ 1 := by simp [q₂, handleToEuc4, mem_closedBall_zero_iff.mp p₂.2.2]
    change F_glob q₁ = F_glob q₂ at hEq
    rw [hFglob_eq q₁ (by linarith) (by linarith), hFglob_eq q₂ (by linarith) (by linarith)] at hEq
    change F_patch (P_map q₁) = F_patch (P_map q₂) at hEq
    have hP_v (q : Euc4) (hv : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) : ‖(euc4ToEuc2Prod (P_map q)).2‖ ≤ r_v := by
      rw [hP_norm2]; exact (normalSquash_ST_lt_of_le_one hrv_pos hrv_le1 hv).le
    have hP_le43 (q : Euc4) (hu : ‖(euc4ToEuc2Prod q).1‖ ≤ 1) : ‖(euc4ToEuc2Prod (P_map q)).1‖ ≤ 4 / 3 := by
      rw [hP_norm1]; linarith
    have hPatch_eq_gl (q : Euc4) (hu : ‖(euc4ToEuc2Prod (P_map q)).1‖ ≤ 5 / 4) (hv : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
        F_patch (P_map q) = F_glued (P_map q) := by
      dsimp only [F_patch]
      split_ifs with h1
      · exact (hFg_eq_in (P_map q)
          (hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, hu, (hP_v q hv).trans hrv_le1⟩) h1.le).symm
      · rfl
    have hPatch_eq_out (q : Euc4) (hu : 5 / 4 < ‖(euc4ToEuc2Prod (P_map q)).1‖) :
        F_patch (P_map q) = F_out (P_map q) := by
      dsimp only [F_patch]
      rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hu)]
    have hPq_eq : P_map q₁ = P_map q₂ := by
      by_cases h1 : ‖(euc4ToEuc2Prod (P_map q₁)).1‖ ≤ 5 / 4
      · by_cases h2 : ‖(euc4ToEuc2Prod (P_map q₂)).1‖ ≤ 5 / 4
        · rw [hPatch_eq_gl q₁ h1 hq1_2, hPatch_eq_gl q₂ h2 hq2_2] at hEq
          exact hFg_inj
            (hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, h1, (hP_v q₁ hq1_2).trans hrv_le1⟩)
            (hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, h2, (hP_v q₂ hq2_2).trans hrv_le1⟩) hEq
        · push Not at h2
          rw [hPatch_eq_gl q₁ h1 hq1_2, hPatch_eq_out q₂ h2] at hEq
          by_cases h1e : ‖(euc4ToEuc2Prod (P_map q₁)).1‖ ≤ 1 + ε_hi
          · exfalso
            exact hrv_prop hC_inj (P_map q₁) h1e (hP_v q₁ hq1_2)
              ⟨P_map q₂, ⟨h2.le, hP_le43 q₂ hq2_1, (hP_v q₂ hq2_2).trans hrv_le1⟩, hEq.symm⟩
          · push Not at h1e
            rw [hFg_eq_out (P_map q₁)
              (hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, h1, (hP_v q₁ hq1_2).trans hrv_le1⟩) h1e.le] at hEq
            exact hF_out_inj_big
              ⟨by linarith, by linarith, (hP_v q₁ hq1_2).trans hrv_le1⟩
              ⟨by linarith, by linarith [hP_le43 q₂ hq2_1], (hP_v q₂ hq2_2).trans hrv_le1⟩ hEq
      · push Not at h1
        by_cases h2 : ‖(euc4ToEuc2Prod (P_map q₂)).1‖ ≤ 5 / 4
        · rw [hPatch_eq_out q₁ h1, hPatch_eq_gl q₂ h2 hq2_2] at hEq
          by_cases h2e : ‖(euc4ToEuc2Prod (P_map q₂)).1‖ ≤ 1 + ε_hi
          · exfalso
            exact hrv_prop hC_inj (P_map q₂) h2e (hP_v q₂ hq2_2)
              ⟨P_map q₁, ⟨h1.le, hP_le43 q₁ hq1_1, (hP_v q₁ hq1_2).trans hrv_le1⟩, hEq⟩
          · push Not at h2e
            rw [hFg_eq_out (P_map q₂)
              (hKall_Wg ⟨by rw [hrlo0']; exact norm_nonneg _, h2, (hP_v q₂ hq2_2).trans hrv_le1⟩) h2e.le] at hEq
            exact hF_out_inj_big
              ⟨by linarith, by linarith [hP_le43 q₁ hq1_1], (hP_v q₁ hq1_2).trans hrv_le1⟩
              ⟨by linarith, by linarith, (hP_v q₂ hq2_2).trans hrv_le1⟩ hEq
        · push Not at h2
          rw [hPatch_eq_out q₁ h1, hPatch_eq_out q₂ h2] at hEq
          exact hF_out_inj_big
            ⟨by linarith, by linarith [hP_le43 q₁ hq1_1], (hP_v q₁ hq1_2).trans hrv_le1⟩
            ⟨by linarith, by linarith [hP_le43 q₂ hq2_1], (hP_v q₂ hq2_2).trans hrv_le1⟩ hEq
    exact isEmbedding_handleToEuc4.injective (hP_inj hPq_eq)
  -- Helper: core evaluation `discCoreMap4D f_ext u` for `u ∈ ClosedD2`!
  have hP_core (u : Euc2) : P_map (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 ((4 / 3 : ℝ) • u, 0) := by
    simp [P_map, normalSquashMap_ST_eq_id hrv_pos (by rw [norm_zero]; linarith : (‖(0 : ℂ)‖ : ℝ) ≤ r_v / 2)]
  have hL_core (u : Euc2) : L_cap (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, 0)) = (euc2ToComplex_A9 u, 0) := by
    apply Prod.ext
    · change (3 / 4 : ℝ) • euc2ToComplex_A9 ((4 / 3 : ℝ) • u) = euc2ToComplex_A9 u
      rw [map_smul, smul_smul]; norm_num
    · change normalSquashMap_ST R_w (euc2ToComplex_A9 0) = 0
      rw [map_zero]; exact normalSquashMap_ST_eq_id hRw_pos (by rw [norm_zero]; linarith)
  have hcore_eq_patch (u : Euc2) (hu : ‖u‖ ≤ 1) :
      discCoreMap4D f_ext u = F_patch (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, 0)) := by
    change F_glob (euc2ProdToEuc4 (u, 0)) = _
    rw [hFglob_eq _ (by simpa using (by linarith : ‖u‖ ≤ 1 + 1 / 256)) (by simp; linarith)]
    change F_patch (P_map (euc2ProdToEuc4 (u, 0))) = _
    rw [hP_core]
  have hFin_core_eq (u : Euc2) :
      F_in (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, 0)) =
        discCoreMap4D C.disc (capDomainMap_ST side ori r_dp (euc2ToComplex_A9 u)) := by
    change C.disc.extMap (euc2ProdToEuc4 (capDomainMap_ST side ori r_dp (L_cap _).1,
      stage2NormalAdj_ST side ori s_im₁ (L_cap _).2)) = _
    rw [hL_core, stage2NormalAdj_ST_zero]; rfl
  have hcore_in_open (u : Euc2) (hu : ‖u‖ < 3 / 4) :
      discCoreMap4D f_ext u ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rw [hcore_eq_patch u (by linarith)]
    dsimp only [F_patch]
    have h43 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖u‖ := by
      simp [norm_smul]
    split_ifs with h1 h2
    · exact hF_in_open_mem _ (by rw [h43]; linarith) (by simp)
    · obtain ⟨w, ⟨_, hw_lt, hw_v⟩, hw_eq⟩ :=
        hFg_core_in _ (by rw [h43]; linarith [not_lt.mp h1, hδ_rlo]) (by rw [h43]; linarith) (by simp)
      exact hw_eq ▸ hF_in_open_mem w hw_lt hw_v
    · exfalso; rw [h43] at h2; linarith
  -- 10d. Core containment `Set.range f_ext.core ⊆ ...` & interior classification!
  have h_int_class : ∀ u : Euc2, ‖u‖ < 1 →
      f_ext.extMap (euc2ProdToEuc4 (u, 0)) ∈
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∨
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
        f_ext.extMap (euc2ProdToEuc4 (u, 0)) = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    intro u hu
    by_cases h34 : ‖u‖ < 3 / 4
    · exact Or.inl (hcore_in_open u h34)
    · push Not at h34
      right
      change ∃ θφ v, _ ∧ _ ∧ _ ∧ _ ∧ discCoreMap4D f_ext u = _
      rw [hcore_eq_patch u hu.le]
      dsimp only [F_patch]
      have h43 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖u‖ := by
        simp [norm_smul]
      rw [ite_eq_right (by rw [h43]; linarith [hδ0])]
      by_cases h54 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ ≤ 5 / 4
      · rw [ite_eq_left h54]
        obtain ⟨w, ⟨hw_lo, hw_hi, hw_v⟩, hw_eq⟩ :=
          hFg_out_img _ (by rw [h43]; linarith) h54 (by simp)
        rw [← hw_eq]
        have hprop := stage2CollarH_ST_torus_prop_cap side ori s_im₁ (p := L_cap w)
          (by rw [hLcap_norm1]; linarith) (by rw [hLcap_norm1]; linarith)
          ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 w hw_v]))
          ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 w hw_v]))
        rcases hprop with ⟨θφ, v, h1, h2, h3, h4, h5⟩
        exact ⟨θφ, v, h1, h2, h3, h4, congrArg (S₁.torusMap j) h5⟩
      · rw [ite_eq_right h54]
        have hprop := stage2CollarH_ST_torus_prop_cap side ori s_im₁
          (p := L_cap (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, 0)))
          (by rw [hL_core]; simp [h34]) (by rw [hL_core]; simp [hu])
          (by rw [hL_core]; simp) (by rw [hL_core]; simp)
        rcases hprop with ⟨θφ, v, h1, h2, h3, h4, h5⟩
        exact ⟨θφ, v, h1, h2, h3, h4, congrArg (S₁.torusMap j) h5⟩
  have h_core_sub : Set.range f_ext.core ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
        S₁.torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨u, rfl⟩
    have hu : ‖(u : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    rcases hu.eq_or_lt with hu1 | hult
    · right
      change discCoreMap4D f_ext u.1 ∈ _
      rw [hcore_eq_patch u.1 hu]
      dsimp only [F_patch]
      have h43 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u.1, (0 : Euc2)))).1‖ = 4 / 3 := by
        simp [norm_smul, hu1]
      rw [ite_eq_right (by rw [h43]; linarith [hδ0]), ite_eq_right (by rw [h43]; norm_num)]
      exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hL_core]; simp [hu1]; norm_num) (by rw [hL_core]; simp [hu1])
        (by rw [hL_core]; simp) (by rw [hL_core]; simp), rfl⟩
    · rcases h_int_class u.1 hult with hin | ⟨θφ, v, h1, _, h3, _, h5⟩
      · exact Or.inl hin
      · right
        change f_ext.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ _
        rw [h5]
        exact ⟨torusThickMap θφ.1.1 θφ.2.1 v, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr h3⟩), ⟨h1, trivial⟩, rfl⟩, rfl⟩
  -- 10e. Exact double-point characterization on `ClosedD2`!
  let c_lin : ℝ := 4 * capRadMid_ST r_dp
  have hc_lin_pos : 0 < c_lin := by dsimp [c_lin]; linarith
  let A_lin : Euc2 ≃L[ℝ] Euc2 := signedScale2D_ST (side && !ori) c_lin hc_lin_pos
  have hcore_lin_eq : ∀ u : Euc2, ‖u‖ ≤ capRadLinearEnd_ST r_dp →
      discCoreMap4D f_ext u = discCoreMap4D C.disc (A_lin u) := by
    intro u hu
    have hle1 : ‖u‖ ≤ 1 := by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2]
    have hlt_cut : (4 / 3 : ℝ) * ‖u‖ < 1 - 2 * δ := by
      linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2, hδ8]
    rw [hcore_eq_patch u hle1]
    dsimp only [F_patch]
    have h43 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖u‖ := by
      simp [norm_smul]
    rw [ite_eq_left (by rw [h43]; exact hlt_cut), hFin_core_eq]
    rw [capDomainMap_ST_eq_linear side ori hrdp_pos.le hrdp_lt1 (by simpa using hu),
      LinearIsometryEquiv.symm_apply_apply]
  -- Helper: on `[3/4, 1]`, `discCoreMap4D f_ext` is injective AND lands in `S₁.torusMap j '' modelPuncturedTorus4D`!
  have hcore_outer_mem (u : Euc2) (h34 : 3 / 4 ≤ ‖u‖) (hu : ‖u‖ ≤ 1) :
      discCoreMap4D f_ext u ∈ S₁.torusMap j '' modelPuncturedTorus4D := by
    rw [hcore_eq_patch u hu]
    dsimp only [F_patch]
    have h43 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖u‖ := by
      simp [norm_smul]
    rw [ite_eq_right (by rw [h43]; linarith [hδ0])]
    split_ifs with h54
    · obtain ⟨w, ⟨hw_lo, hw_hi, hw_v⟩, hw_eq⟩ := hFg_out_img _ (by rw [h43]; linarith) h54 (by simp)
      rw [← hw_eq]
      exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hLcap_norm1]; linarith) (by rw [hLcap_norm1]; linarith)
        ((Complex.abs_re_le_norm _).trans_lt (by linarith [hLcap_norm2_lt1 w hw_v]))
        ((Complex.abs_im_le_norm _).trans (by linarith [hLcap_norm2_lt1 w hw_v])), rfl⟩
    · exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hL_core]; simp [h34]) (by rw [hL_core]; simp; linarith)
        (by rw [hL_core]; simp) (by rw [hL_core]; simp), rfl⟩
  have hcore_outer_inj : InjOn (discCoreMap4D f_ext) {u : Euc2 | 3 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hcore_eq_patch u₁ hu₁.2, hcore_eq_patch u₂ hu₂.2] at hEq
    let q₁ : Euc4 := euc2ProdToEuc4 ((4 / 3 : ℝ) • u₁, 0)
    let q₂ : Euc4 := euc2ProdToEuc4 ((4 / 3 : ℝ) • u₂, 0)
    have hq1_n : ‖(euc4ToEuc2Prod q₁).1‖ = (4 / 3 : ℝ) * ‖u₁‖ := by simp [q₁, norm_smul]
    have hq2_n : ‖(euc4ToEuc2Prod q₂).1‖ = (4 / 3 : ℝ) * ‖u₂‖ := by simp [q₂, norm_smul]
    have hq1_v : (euc4ToEuc2Prod q₁).2 = 0 := by simp [q₁]
    have hq2_v : (euc4ToEuc2Prod q₂).2 = 0 := by simp [q₂]
    have hq_eq : q₁ = q₂ := by
      by_cases h1 : ‖(euc4ToEuc2Prod q₁).1‖ ≤ 5 / 4
      · have hp1 : F_patch q₁ = F_glued q₁ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq1_n]; linarith [hu₁.1, hδ0]), ite_eq_left h1]
        by_cases h2 : ‖(euc4ToEuc2Prod q₂).1‖ ≤ 5 / 4
        · have hp2 : F_patch q₂ = F_glued q₂ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq2_n]; linarith [hu₂.1, hδ0]), ite_eq_left h2]
          rw [hp1, hp2] at hEq
          exact hFg_inj (hKall_Wg ⟨by rw [hq1_n]; linarith [hu₁.1, hr_lo1], h1, by rw [hq1_v, norm_zero]; exact zero_le_one⟩)
            (hKall_Wg ⟨by rw [hq2_n]; linarith [hu₂.1, hr_lo1], h2, by rw [hq2_v, norm_zero]; exact zero_le_one⟩) hEq
        · push Not at h2
          have hp2 : F_patch q₂ = F_out q₂ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq2_n]; linarith [hu₂.1, hδ0]), ite_eq_right (not_le.mpr h2)]
          rw [hp1, hp2] at hEq
          by_cases h1e : ‖(euc4ToEuc2Prod q₁).1‖ ≤ 1 + ε_hi
          · exfalso
            exact hFg_core_disj_KB q₁ (by rw [hq1_n]; linarith [hu₁.1, hr_lo1]) h1e hq1_v
              ⟨q₂, ⟨h2.le, by rw [hq2_n]; linarith [hu₂.2], by rw [hq2_v, norm_zero]; exact zero_le_one⟩, hEq.symm⟩
          · push Not at h1e
            rw [hFg_eq_out q₁ (hKall_Wg ⟨by rw [hq1_n]; linarith [hu₁.1, hr_lo1], h1, by rw [hq1_v, norm_zero]; exact zero_le_one⟩) h1e.le] at hEq
            exact hF_out_inj_big ⟨by rw [hq1_n]; linarith [hu₁.1], by linarith, by rw [hq1_v, norm_zero]; exact zero_le_one⟩
              ⟨by linarith, by rw [hq2_n]; linarith [hu₂.2], by rw [hq2_v, norm_zero]; exact zero_le_one⟩ hEq
      · push Not at h1
        have hp1 : F_patch q₁ = F_out q₁ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq1_n]; linarith [hu₁.1, hδ0]), ite_eq_right (not_le.mpr h1)]
        by_cases h2 : ‖(euc4ToEuc2Prod q₂).1‖ ≤ 5 / 4
        · have hp2 : F_patch q₂ = F_glued q₂ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq2_n]; linarith [hu₂.1, hδ0]), ite_eq_left h2]
          rw [hp1, hp2] at hEq
          by_cases h2e : ‖(euc4ToEuc2Prod q₂).1‖ ≤ 1 + ε_hi
          · exfalso
            exact hFg_core_disj_KB q₂ (by rw [hq2_n]; linarith [hu₂.1, hr_lo1]) h2e hq2_v
              ⟨q₁, ⟨h1.le, by rw [hq1_n]; linarith [hu₁.2], by rw [hq1_v, norm_zero]; exact zero_le_one⟩, hEq⟩
          · push Not at h2e
            rw [hFg_eq_out q₂ (hKall_Wg ⟨by rw [hq2_n]; linarith [hu₂.1, hr_lo1], h2, by rw [hq2_v, norm_zero]; exact zero_le_one⟩) h2e.le] at hEq
            exact hF_out_inj_big ⟨by linarith, by rw [hq1_n]; linarith [hu₁.2], by rw [hq1_v, norm_zero]; exact zero_le_one⟩
              ⟨by rw [hq2_n]; linarith [hu₂.1], by linarith, by rw [hq2_v, norm_zero]; exact zero_le_one⟩ hEq
        · push Not at h2
          have hp2 : F_patch q₂ = F_out q₂ := by dsimp [F_patch]; rw [ite_eq_right (by rw [hq2_n]; linarith [hu₂.1, hδ0]), ite_eq_right (not_le.mpr h2)]
          rw [hp1, hp2] at hEq
          exact hF_out_inj_big ⟨by linarith, by rw [hq1_n]; linarith [hu₁.2], by rw [hq1_v, norm_zero]; exact zero_le_one⟩
            ⟨by linarith, by rw [hq2_n]; linarith [hu₂.2], by rw [hq2_v, norm_zero]; exact zero_le_one⟩ hEq
    have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq
    simp only [q₁, q₂, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    exact smul_right_injective Euc2 (by norm_num : (4 / 3 : ℝ) ≠ 0) h1
  -- Exact double-point equivalence!
  have hdp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (discCoreMap4D f_ext u = discCoreMap4D f_ext v ↔
        ‖u‖ < capRadLinearEnd_ST r_dp ∧ ‖v‖ < capRadLinearEnd_ST r_dp ∧
        discCoreMap4D C.disc (A_lin u) = discCoreMap4D C.disc (A_lin v)) := by
    intro u hu v hv hne
    constructor
    · intro hEq
      by_cases hC_inj : Function.Injective C.disc.framing
      · exfalso
        let pu : StandardHandle := (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let pv : StandardHandle := (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hfp : f_ext.framing pu = f_ext.framing pv := hEq
        exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (h_inj_pres hC_inj hfp))
      · have hrlo_eq : r_lo = r_lo_imm := by simp [r_lo, hC_inj]
        have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
        -- Neither `u` nor `v` can have `norm ≥ 3/4`:
        have hu_lt34 : ‖u‖ < 3 / 4 := by
          by_contra hge; push Not at hge
          by_cases hv34 : ‖v‖ < 3 / 4
          · exact Set.disjoint_left.mp h_open_disj_torus (hcore_in_open v hv34)
              (hEq ▸ hcore_outer_mem u hge hu1)
          · push Not at hv34
            exact hne (hcore_outer_inj ⟨hge, hu1⟩ ⟨hv34, hv1⟩ hEq)
        have hv_lt34 : ‖v‖ < 3 / 4 := by
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp h_open_disj_torus (hcore_in_open u hu_lt34)
            (hEq.symm ▸ hcore_outer_mem v hge hv1)
        -- Helper: cannot have `‖a‖ < 3/4`, `‖b‖ < 3/4`, `a ≠ b`, `discCoreMap4D f_ext a = discCoreMap4D f_ext b`,
        -- and `(3/4) * (1 - 2 * δ) ≤ ‖a‖`!
        have hnot_zone3 : ∀ a b : Euc2, ‖a‖ < 3 / 4 → ‖b‖ < 3 / 4 → a ≠ b →
            discCoreMap4D f_ext a = discCoreMap4D f_ext b → (4 / 3 : ℝ) * ‖a‖ < 1 - 2 * δ := by
          intro a b ha hb hab hEq_ab
          by_contra hge; push Not at hge
          rw [hcore_eq_patch a (by linarith), hcore_eq_patch b (by linarith)] at hEq_ab
          let qa : Euc4 := euc2ProdToEuc4 ((4 / 3 : ℝ) • a, 0)
          let qb : Euc4 := euc2ProdToEuc4 ((4 / 3 : ℝ) • b, 0)
          have hqa_n : ‖(euc4ToEuc2Prod qa).1‖ = (4 / 3 : ℝ) * ‖a‖ := by simp [qa, norm_smul]
          have hqb_n : ‖(euc4ToEuc2Prod qb).1‖ = (4 / 3 : ℝ) * ‖b‖ := by simp [qb, norm_smul]
          have hqa_gl : F_patch qa = F_glued qa := by
            dsimp [F_patch]; rw [ite_eq_right (by rw [hqa_n]; linarith), ite_eq_left (by rw [hqa_n]; linarith)]
          have hqa_lo : r_lo ≤ ‖(euc4ToEuc2Prod qa).1‖ := by rw [hqa_n]; linarith [hδ_rlo]
          have hqa_lt1 : ‖(euc4ToEuc2Prod qa).1‖ < 1 := by rw [hqa_n]; linarith
          have hqa_Wg : qa ∈ W_glued := hKall_Wg ⟨hqa_lo, hqa_lt1.le.trans (by norm_num), by simp [qa]⟩
          by_cases hgb : 1 - 2 * δ ≤ (4 / 3 : ℝ) * ‖b‖
          · have hqb_gl : F_patch qb = F_glued qb := by
              dsimp [F_patch]; rw [ite_eq_right (by rw [hqb_n]; linarith), ite_eq_left (by rw [hqb_n]; linarith)]
            rw [hqa_gl, hqb_gl] at hEq_ab
            have hqb_Wg : qb ∈ W_glued := hKall_Wg ⟨by rw [hqb_n]; linarith [hδ_rlo], by rw [hqb_n]; linarith, by simp [qb]⟩
            have hq_eq := hFg_inj hqa_Wg hqb_Wg hEq_ab
            have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq
            simp only [qa, qb, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
            exact hab (smul_right_injective Euc2 (by norm_num : (4 / 3 : ℝ) ≠ 0) h1)
          · push Not at hgb
            have hqb_in : F_patch qb = F_in qb := by dsimp [F_patch]; rw [ite_eq_left (by rw [hqb_n]; exact hgb)]
            rw [hqa_gl, hqb_in] at hEq_ab
            obtain ⟨w, ⟨hw_lo, hw_lt, hw_v⟩, hw_eq⟩ := hFg_core_in qa hqa_lo hqa_lt1 (by simp [qa])
            rw [← hw_eq] at hEq_ab
            -- `F_in w = F_in qb` where `r_lo_imm ≤ ‖w.1‖ < 1, ‖w.2‖ ≤ 1`, and `qb = ((4/3)•b, 0)`!
            have hwx_lo : ρ₂ ≤ ‖capDomainMap_ST side ori r_dp (L_cap w).1‖ := by
              rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
              have hge_w : r_lo_z ≤ (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ := by
                rw [hrlo_eq] at hw_lo; dsimp [r_lo_imm] at hw_lo; linarith
              have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hge_w
              rwa [hcap_rlo] at hm
            have hwx_le1 : ‖capDomainMap_ST side ori r_dp (L_cap w).1‖ ≤ 1 := by
              rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, hLcap_norm1]
              have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone (show (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 4 by linarith)
              rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
            have hwv_le : ‖stage2NormalAdj_ST side ori s_im₁ (L_cap w).2‖ ≤ R_disj := by
              have h1 := stage2NormalAdj_ST_norm_le_128_mul side ori s_im₁ (w := (L_cap w).2)
                (by linarith [hLcap_norm2_lt1 w hw_v, hRw_512])
              linarith [hLcap_norm2_lt1 w hw_v, hRw_disj]
            by_cases hb_sep : ‖b‖ ≤ r_sep_z
            · have hbx_le : ‖capDomainMap_ST side ori r_dp (euc2ToComplex_A9 b)‖ ≤ ρ₁ := by
                rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map]
                have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hb_sep
                rwa [hcap_rsep] at hm
              have hEq' : C.disc.extMap (euc2ProdToEuc4 (capDomainMap_ST side ori r_dp (euc2ToComplex_A9 b), 0)) =
                  C.disc.extMap (euc2ProdToEuc4 (capDomainMap_ST side ori r_dp (L_cap w).1,
                    stage2NormalAdj_ST side ori s_im₁ (L_cap w).2)) :=
                (hFin_core_eq b).symm.trans hEq_ab.symm
              exact hRdisj_prop _ _ _ hbx_le hwx_lo hwx_le1 hwv_le hEq'
            · push Not at hb_sep
              have hbx_ge : r_inj ≤ ‖capDomainMap_ST side ori r_dp (euc2ToComplex_A9 b)‖ := by
                rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map]
                have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hb_sep.le
                rw [hcap_rsep] at hm; linarith
              have hbx_le1 : ‖capDomainMap_ST side ori r_dp (euc2ToComplex_A9 b)‖ ≤ 1 := by
                rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map]
                have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hb.le
                rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
              have hg_eq : g_in w = g_in qb := hbdy_inj
                ⟨by rw [hg_in_1]; linarith,
                 by rw [hg_in_1]; exact hwx_le1,
                 by rw [hg_in_2]; linarith [hRdisj_le1]⟩
                ⟨by rw [hg_in_1, hL_core]; exact hbx_ge,
                 by rw [hg_in_1, hL_core]; exact hbx_le1,
                 by rw [hg_in_2, hL_core, stage2NormalAdj_ST_zero, norm_zero]; exact zero_le_one⟩
                hEq_ab
              have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hg_eq
              simp only [g_in, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
              have hLw_eq := capDomainMap_ST_injective side ori hrdp_pos.le hrdp_lt1 h1
              have hqb_lo : r_lo ≤ ‖(euc4ToEuc2Prod qb).1‖ := by
                have := congrArg norm hLw_eq
                rw [hLcap_norm1, hLcap_norm1] at this
                linarith
              have hqb_Wg : qb ∈ W_glued := hKall_Wg ⟨hqb_lo, by rw [hqb_n]; linarith, by simp [qb]⟩
              have hFg_qb : F_glued qb = F_in qb := hFg_eq_in qb hqb_Wg (by rw [hqb_n]; exact hgb.le)
              have hq_eq := hFg_inj hqa_Wg hqb_Wg (hw_eq.symm.trans (hEq_ab.trans hFg_qb.symm))
              have h2 := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq
              simp only [qa, qb, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
              exact hab (smul_right_injective Euc2 (by norm_num : (4 / 3 : ℝ) ≠ 0) h2)
        have hu_in : (4 / 3 : ℝ) * ‖u‖ < 1 - 2 * δ := hnot_zone3 u v hu_lt34 hv_lt34 hne hEq
        have hv_in : (4 / 3 : ℝ) * ‖v‖ < 1 - 2 * δ := hnot_zone3 v u hv_lt34 hu_lt34 hne.symm hEq.symm
        rw [hcore_eq_patch u hu1, hcore_eq_patch v hv1] at hEq
        dsimp only [F_patch] at hEq
        have h43u : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • u, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖u‖ := by
          simp [norm_smul]
        have h43v : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((4 / 3 : ℝ) • v, (0 : Euc2)))).1‖ = (4 / 3 : ℝ) * ‖v‖ := by
          simp [norm_smul]
        rw [ite_eq_left (by rw [h43u]; exact hu_in), ite_eq_left (by rw [h43v]; exact hv_in),
          hFin_core_eq u, hFin_core_eq v] at hEq
        let xu := capDomainMap_ST side ori r_dp (euc2ToComplex_A9 u)
        let xv := capDomainMap_ST side ori r_dp (euc2ToComplex_A9 v)
        have hxu_ne : xu ≠ xv := fun h =>
          hne (euc2ToComplex_A9.injective (capDomainMap_ST_injective side ori hrdp_pos.le hrdp_lt1 h))
        have hxu_le : ‖xu‖ ≤ 1 := by
          dsimp [xu]; rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map]
          have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hu_lt34.le
          rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
        have hxv_le : ‖xv‖ ≤ 1 := by
          dsimp [xv]; rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map]
          have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone hv_lt34.le
          rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
        have hlt_dp := hdp_rad xu (mem_closedBall_zero_iff.mpr hxu_le) xv (mem_closedBall_zero_iff.mpr hxv_le) hxu_ne hEq
        have hu_lin : ‖u‖ < capRadLinearEnd_ST r_dp := by
          have h1 : capRadFun_ST r_dp ‖u‖ < capRadFun_ST r_dp (capRadLinearEnd_ST r_dp) := by
            have := hlt_dp.1
            dsimp [xu] at this
            rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map] at this
            exact this.trans (capRadFun_ST_at_linearEnd_gt hrdp_pos.le hrdp_lt1)
          exact (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).lt_iff_lt.mp h1
        have hv_lin : ‖v‖ < capRadLinearEnd_ST r_dp := by
          have h1 : capRadFun_ST r_dp ‖v‖ < capRadFun_ST r_dp (capRadLinearEnd_ST r_dp) := by
            have := hlt_dp.2
            dsimp [xv] at this
            rw [capDomainMap_ST_norm side ori hrdp_pos.le hrdp_lt1, LinearIsometryEquiv.norm_map] at this
            exact this.trans (capRadFun_ST_at_linearEnd_gt hrdp_pos.le hrdp_lt1)
          exact (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).lt_iff_lt.mp h1
        refine ⟨hu_lin, hv_lin, ?_⟩
        have hxu_eq : xu = A_lin u := by
          dsimp [xu, A_lin, c_lin]
          rw [capDomainMap_ST_eq_linear side ori hrdp_pos.le hrdp_lt1 (by simpa using hu_lin.le),
            LinearIsometryEquiv.symm_apply_apply]
        have hxv_eq : xv = A_lin v := by
          dsimp [xv, A_lin, c_lin]
          rw [capDomainMap_ST_eq_linear side ori hrdp_pos.le hrdp_lt1 (by simpa using hv_lin.le),
            LinearIsometryEquiv.symm_apply_apply]
        rwa [← hxu_eq, ← hxv_eq]
    · rintro ⟨hu_lin, hv_lin, hEq⟩
      rw [hcore_lin_eq u hu_lin.le, hcore_lin_eq v hv_lin.le]
      exact hEq
  -- 10f. Deduce `h_dp_open`, `h_dp_transv'`, `h_no_triple'`, `h_sign_eq`, `h_dp_card` from `hdp_iff`!
  have hC_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLE_ST.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have h_lin_ev : ∀ u : Euc2, ‖u‖ < capRadLinearEnd_ST r_dp →
      discCoreMap4D f_ext =ᶠ[𝓝 u] (discCoreMap4D C.disc) ∘ A_lin := fun u hu =>
    Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hu)
      fun x hx => hcore_lin_eq x hx.le
  have h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f_ext u = discCoreMap4D f_ext v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv hne hEq
    obtain ⟨hu_lin, hv_lin, _⟩ := (hdp_iff u hu v hv hne).mp hEq
    exact ⟨hu_lin.trans (by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2]),
      hv_lin.trans (by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])⟩
  have h_dp_transv' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f_ext u = discCoreMap4D f_ext v →
      IsManifoldTransverseAt 4 (discCoreMap4D f_ext) (discCoreMap4D f_ext) u v := by
    intro u hu v hv hne hEq
    obtain ⟨hu_lin, hv_lin, hCEq⟩ := (hdp_iff u hu v hv hne).mp hEq
    have hAu : A_lin u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, signedScale2D_ST_norm]
      have h1 : c_lin * ‖u‖ = capRadFun_ST r_dp ‖u‖ := (capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 hu_lin.le).symm
      rw [h1]
      have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone
        (show ‖u‖ ≤ 3 / 4 by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
      rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
    have hAv : A_lin v ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, signedScale2D_ST_norm]
      have h1 : c_lin * ‖v‖ = capRadFun_ST r_dp ‖v‖ := (capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 hv_lin.le).symm
      rw [h1]
      have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone
        (show ‖v‖ ≤ 3 / 4 by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
      rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
    exact (isManifoldTransverseAt_and_sign_comp_signedScale_ST orient hC_core_cd (side && !ori) hc_lin_pos
      (h_lin_ev u hu_lin) (h_lin_ev v hv_lin) hCEq).1.mpr
      (h_dp_transv (A_lin u) hAu (A_lin v) hAv (fun h => hne (A_lin.injective h)) hCEq)
  have h_no_triple' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f_ext u = discCoreMap4D f_ext v →
      discCoreMap4D f_ext u = discCoreMap4D f_ext w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw huv huw
    by_cases h1 : u = v
    · exact Or.inl h1
    · by_cases h2 : u = w
      · exact Or.inr (Or.inl h2)
      · obtain ⟨hu_lin, hv_lin, hCEq1⟩ := (hdp_iff u hu v hv h1).mp huv
        obtain ⟨_, hw_lin, hCEq2⟩ := (hdp_iff u hu w hw h2).mp huw
        have hA_in (x : Euc2) (hx : ‖x‖ < capRadLinearEnd_ST r_dp) : A_lin x ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, signedScale2D_ST_norm]
          have : c_lin * ‖x‖ = capRadFun_ST r_dp ‖x‖ := (capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 hx.le).symm
          rw [this]
          have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone
            (show ‖x‖ ≤ 3 / 4 by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
          rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
        rcases h_no_triple (A_lin u) (hA_in u hu_lin) (A_lin v) (hA_in v hv_lin) (A_lin w) (hA_in w hw_lin) hCEq1 hCEq2 with
          h | h | h
        · exact Or.inl (A_lin.injective h)
        · exact Or.inr (Or.inl (A_lin.injective h))
        · exact Or.inr (Or.inr (A_lin.injective h))
  -- Exact bijection `Prod.map A_lin A_lin : orderedDPSet4D f_ext → orderedDPSet4D C.disc`!
  let Φ_dp : Euc2 × Euc2 → Euc2 × Euc2 := Prod.map A_lin A_lin
  have hΦdp_inj : Function.Injective Φ_dp := A_lin.injective.prodMap A_lin.injective
  have hΦdp_img : Φ_dp '' orderedDPSet4D (discCoreMap4D f_ext) = orderedDPSet4D (discCoreMap4D C.disc) := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, hne, hEq⟩, hxy⟩
      obtain ⟨hu_lin, hv_lin, hCEq⟩ := (hdp_iff u hu v hv hne).mp hEq
      have hx : A_lin u = x := congrArg Prod.fst hxy
      have hy : A_lin v = y := congrArg Prod.snd hxy
      rw [← hx, ← hy]
      have hA_in (z : Euc2) (hz : ‖z‖ < capRadLinearEnd_ST r_dp) : A_lin z ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, signedScale2D_ST_norm]
        have : c_lin * ‖z‖ = capRadFun_ST r_dp ‖z‖ := (capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 hz.le).symm
        rw [this]
        have hm := (capRadFun_ST_strictMono hrdp_pos.le hrdp_lt1).monotone
          (show ‖z‖ ≤ 3 / 4 by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
        rwa [capRadFun_ST_at_three_quarters hrdp_pos.le hrdp_lt1] at hm
      exact ⟨hA_in u hu_lin, hA_in v hv_lin, fun h => hne (A_lin.injective h), hCEq⟩
    · rintro ⟨hx, hy, hne, hEq⟩
      obtain ⟨hxr, hyr⟩ := hdp_rad x hx y hy hne hEq
      let u := A_lin.symm x
      let v := A_lin.symm y
      have hAu : A_lin u = x := A_lin.apply_symm_apply x
      have hAv : A_lin v = y := A_lin.apply_symm_apply y
      have hu_lin : ‖u‖ < capRadLinearEnd_ST r_dp := by
        have h1 : c_lin * ‖u‖ = ‖x‖ := by rw [← signedScale2D_ST_norm (side && !ori) hc_lin_pos u]; exact congrArg norm hAu
        have h2 := capRadFun_ST_at_linearEnd_gt hrdp_pos.le hrdp_lt1
        rw [capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 le_rfl] at h2
        dsimp [c_lin] at h1; nlinarith
      have hv_lin : ‖v‖ < capRadLinearEnd_ST r_dp := by
        have h1 : c_lin * ‖v‖ = ‖y‖ := by rw [← signedScale2D_ST_norm (side && !ori) hc_lin_pos v]; exact congrArg norm hAv
        have h2 := capRadFun_ST_at_linearEnd_gt hrdp_pos.le hrdp_lt1
        rw [capRadFun_ST_eq_linear hrdp_pos.le hrdp_lt1 le_rfl] at h2
        dsimp [c_lin] at h1; nlinarith
      have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
      have hv_in : v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [(capRadLinearEnd_ST_bounds hrdp_pos.le hrdp_lt1).2])
      have huv_ne : u ≠ v := fun h => hne (by rw [← hAu, ← hAv, h])
      refine ⟨(u, v), ⟨hu_in, hv_in, huv_ne, (hdp_iff u hu_in v hv_in huv_ne).mpr ⟨hu_lin, hv_lin, by rwa [hAu, hAv]⟩⟩,
        Prod.ext hAu hAv⟩
  have h_dp_card : (orderedDPSet4D (discCoreMap4D f_ext)).ncard = (orderedDPSet4D (discCoreMap4D C.disc)).ncard := by
    rw [← hΦdp_img, Set.ncard_image_of_injective _ hΦdp_inj]
  have h_sign_eq : discSelfInterSignSum orient f_ext = discSelfInterSignSum orient C.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    have hfin_iff : (orderedDPSet4D (discCoreMap4D f_ext)).Finite ↔ (orderedDPSet4D (discCoreMap4D C.disc)).Finite := by
      rw [← hΦdp_img, Set.finite_image_iff hΦdp_inj.injOn]
    change (if h : (orderedDPSet4D (discCoreMap4D f_ext)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D f_ext) (discCoreMap4D f_ext) p.1 p.2) / 2
      else 0) =
      (if h : (orderedDPSet4D (discCoreMap4D C.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) p.1 p.2) / 2
      else 0)
    by_cases hfin : (orderedDPSet4D (discCoreMap4D f_ext)).Finite
    · have hfinC : (orderedDPSet4D (discCoreMap4D C.disc)).Finite := hfin_iff.mp hfin
      rw [dite_eq_left hfin, dite_eq_left hfinC]
      congr 1
      have hset_eq : hfinC.toFinset = hfin.toFinset.image Φ_dp := by
        ext xy
        simp only [Set.Finite.mem_toFinset, Finset.mem_image, ← hΦdp_img, Set.mem_image]
      rw [hset_eq, Finset.sum_image (fun a _ b _ h => hΦdp_inj h)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_mem : p ∈ orderedDPSet4D (discCoreMap4D f_ext) := hfin.mem_toFinset.mp hp
      obtain ⟨hu_lin, hv_lin, hCEq⟩ := (hdp_iff p.1 hp_mem.1 p.2 hp_mem.2.1 hp_mem.2.2.1).mp hp_mem.2.2.2
      exact (isManifoldTransverseAt_and_sign_comp_signedScale_ST orient hC_core_cd (side && !ori) hc_lin_pos
        (h_lin_ev p.1 hu_lin) (h_lin_ev p.2 hv_lin) hCEq).2
    · have hfinC : ¬ (orderedDPSet4D (discCoreMap4D C.disc)).Finite := fun h => hfin (hfin_iff.mpr h)
      rw [dite_eq_right hfin, dite_eq_right hfinC]
  exact ⟨∅, b_col, f_ext, h_collar, h_reg, h_inj_pres, h_dp_open, h_dp_transv',
    h_no_triple', h_sign_eq, h_dp_card, h_core_sub, h_int_class⟩

end TorusCollarCapExtension

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.extendLocalSmoothToGlobal_ST
#print axioms Poincare4DModern.Core.isManifoldTransverseAt_and_sign_comp_signedScale_ST
#print axioms Poincare4DModern.Core.extend_cap_across_torus_collar_ST
