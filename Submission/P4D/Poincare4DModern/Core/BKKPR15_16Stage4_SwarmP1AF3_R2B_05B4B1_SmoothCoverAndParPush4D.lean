import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4A_StraightenedStage1Caps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module R2B_05B4B1: Smooth Global Transversality Covers & `b_B`-Free Trimmed Torus Push-Down
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D`)

Compact reusable engines shared by BOTH Pass 1 (Stage-1 clear) and Pass 2 (Stage-2 clear):
1. `r2bClampDisk2D`: smooth global `Euc 2 → Euc 2` agreeing with `r • u` on `‖u‖ ≤ 2` with norm `< 3 * r`.
2. `r2b_chart_local_transv_cover`: finite global `C^∞` disc cover of any compact `A ⊆ U_A` in a 2D
   smooth chart `g : Euc 2 → M`, lifting `IsManifoldTransverseAt 4 f (surf b) p u` (`u ∈ closedBall 0 1`)
   to `IsManifoldTransverseAt 4 g f x p` for ALL `x ∈ A`.
3. `r2b_torus_local_transv_cover`: finite global `C^∞` disc cover of any compact `S ⊆ torusPunctured2D`
   for `G : Euc4 → M`, lifting `IsManifoldTransverseAt 4 f (surf b) p u` (`u ∈ closedBall 0 1`) to
   `IsManifoldTransverseAt 4 (fun u => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p`.
4. `r2b_parTorus_trimmed_pushdown_nobB`: wall-guarded upgrade of
   `S32C_06A0.s32c_trimmed_torus_transverse_pushdown_cap` preserving disjointness from ANY set
   `K_wallBad` (specifically `v6StepDKbB Qv`) when `f` avoids `{|α| ≤ α_mid} × closedBall 0 (1 + 2 * ε)`
   and `G` avoids `K_wallBad` on `{α₁ ≤ |α|} × closedBall 0 (1 + 2 * ε)`.
5. `r2b_wCore_contMDiffOn` & `r2b_wCore_bdry_eq`: smoothness and boundary agreement of
   `FramedWhitneyDiscOnCollar4D.wCore`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section SmoothTransvCovers

/-- Globally `C^∞` radial clamp `Euc 2 → Euc 2`: equals `r • u` on `‖u‖ ≤ 2` and stays in `ball 0 (3 * r)`. -/
def r2bClampDisk2D (r : ℝ) (u : Euc 2) : Euc 2 :=
  (2 * r / Real.sqrt (4 + Real.smoothTransition (‖u‖ ^ 2 - 4) * (‖u‖ ^ 2 - 4))) • u

lemma r2bClampDisk2D_den_ge (u : Euc 2) :
    (4 : ℝ) ≤ 4 + Real.smoothTransition (‖u‖ ^ 2 - 4) * (‖u‖ ^ 2 - 4) := by
  by_cases h : ‖u‖ ^ 2 - 4 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
  · push Not at h; linarith [mul_nonneg (Real.smoothTransition.nonneg (‖u‖ ^ 2 - 4)) h.le]

lemma contDiff_r2bClampDisk2D (r : ℝ) : ContDiff ℝ ∞ (r2bClampDisk2D r) := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hsub : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2 - 4) := hnsq.sub contDiff_const
  have hden : ContDiff ℝ ∞ (fun u : Euc 2 => 4 + Real.smoothTransition (‖u‖ ^ 2 - 4) * (‖u‖ ^ 2 - 4)) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp hsub).mul hsub)
  have hsqrt : ContDiff ℝ ∞ (fun u : Euc 2 => Real.sqrt (4 + Real.smoothTransition (‖u‖ ^ 2 - 4) * (‖u‖ ^ 2 - 4))) :=
    hden.sqrt fun u => by linarith [r2bClampDisk2D_den_ge u]
  exact (contDiff_const.div hsqrt fun u =>
    (Real.sqrt_pos.mpr (by linarith [r2bClampDisk2D_den_ge u])).ne').smul contDiff_id

lemma r2bClampDisk2D_eq_of_le_two (r : ℝ) {u : Euc 2} (hu : ‖u‖ ≤ 2) :
    r2bClampDisk2D r u = r • u := by
  unfold r2bClampDisk2D
  have hle : ‖u‖ ^ 2 - 4 ≤ 0 := by nlinarith [norm_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, add_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

lemma norm_r2bClampDisk2D_lt {r : ℝ} (hr : 0 < r) (u : Euc 2) :
    ‖r2bClampDisk2D r u‖ < 3 * r := by
  unfold r2bClampDisk2D
  set d := 4 + Real.smoothTransition (‖u‖ ^ 2 - 4) * (‖u‖ ^ 2 - 4)
  have hd4 : 4 ≤ d := r2bClampDisk2D_den_ge u
  have hsd2 : 2 ≤ Real.sqrt d := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd4
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  by_cases h5 : ‖u‖ ^ 2 ≤ 5
  · have hdiv : 2 * r / Real.sqrt d ≤ r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hu_lt : ‖u‖ < 3 := by nlinarith [norm_nonneg u]
    calc (2 * r / Real.sqrt d) * ‖u‖ ≤ r * ‖u‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg u)
      _ < 3 * r := by nlinarith
  · push Not at h5
    have hst1 : Real.smoothTransition (‖u‖ ^ 2 - 4) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hdeq : d = ‖u‖ ^ 2 := by dsimp only [d]; rw [hst1]; ring
    have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
    rw [hdeq, Real.sqrt_sq hu_pos.le, div_mul_cancel₀ _ hu_pos.ne']; linarith

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: swap + reparameterize `IsManifoldTransverseAt 4` by a locally-linear scaling `u ↦ u₀ + r • u`. -/
lemma r2b_transv_of_clampDisk2D {g f : Euc 2 → M} {u₀ v p : Euc 2} {r : ℝ} (hr : 0 < r)
    (hv : ‖v‖ ≤ 1)
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (u₀ + r • v))
    (htr : IsManifoldTransverseAt 4 f (fun u => g (u₀ + r2bClampDisk2D r u)) p v) :
    IsManifoldTransverseAt 4 g f (u₀ + r • v) p := fun hmeet => by
  have hcl_v : r2bClampDisk2D r v = r • v := r2bClampDisk2D_eq_of_le_two r (by linarith)
  have hsp := htr (by dsimp only; rw [hcl_v]; exact hmeet.symm)
  let e := chartAt Euc4 (g (u₀ + r • v))
  have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hg_diff : DifferentiableAt ℝ (e ∘ g) (u₀ + r • v) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))).comp _ hg)).differentiableAt (by simp)
  let L : Euc 2 → Euc 2 := fun u => u₀ + r • u
  have hL_diff : DifferentiableAt ℝ L v :=
    ((hasFDerivAt_const u₀ v).add ((hasFDerivAt_id v).const_smul r)).differentiableAt
  have hev : (e ∘ fun u => g (u₀ + r2bClampDisk2D r u)) =ᶠ[𝓝 v] (e ∘ g) ∘ L := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show v ∈ Metric.ball (0 : Euc 2) 2 by
      rw [Metric.mem_ball, dist_zero_right]; linarith)] with u hu
    change e (g (u₀ + r2bClampDisk2D r u)) = e (g (u₀ + r • u))
    rw [r2bClampDisk2D_eq_of_le_two r (mem_ball_zero_iff.mp hu).le]
  have hfd : fderiv ℝ (e ∘ fun u => g (u₀ + r2bClampDisk2D r u)) v =
      (fderiv ℝ (e ∘ g) (u₀ + r • v)).comp (fderiv ℝ L v) := by
    rw [hev.fderiv_eq]; exact fderiv_comp v hg_diff hL_diff
  have hL_fderiv : fderiv ℝ L v = r • ContinuousLinearMap.id ℝ (Euc 2) := by
    have h1 : HasFDerivAt L (r • ContinuousLinearMap.id ℝ (Euc 2)) v :=
      ((hasFDerivAt_const u₀ v).add ((hasFDerivAt_id v).const_smul r)).congr_fderiv (by simp)
    exact h1.fderiv
  have hrng : LinearMap.range (fderiv ℝ (e ∘ fun u => g (u₀ + r2bClampDisk2D r u)) v).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ g) (u₀ + r • v)).toLinearMap := by
    rw [hfd, hL_fderiv]; ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨r • x, hx⟩,
      fun ⟨x, hx⟩ => ⟨r⁻¹ • x, by rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩⟩
  change _ ⊔ _ = ⊤
  rw [sup_comm]
  have hce : chartAt Euc4 (f p) = e := congrArg (chartAt Euc4) hmeet.symm
  change LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ g) (u₀ + r • v)).toLinearMap = ⊤
  rw [← hrng, ← hce]
  exact hsp

/-- **Finite Global Smooth Disc Cover of a Compact Chart Subset (`r2b_chart_local_transv_cover`)**. -/
theorem r2b_chart_local_transv_cover
    {g : Euc 2 → M} {U_g A : Set (Euc 2)}
    (hU_open : IsOpen U_g) (hA_cpt : IsCompact A) (hAU : A ⊆ U_g)
    (hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g) :
    ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b)) ∧
      (∀ (f : Euc 2 → M) (p : Euc 2),
        (∀ b : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf b) p u) →
        ∀ x ∈ A, IsManifoldTransverseAt 4 g f x p) := by
  have hloc : ∀ x ∈ A, ∃ r > 0, Metric.ball x (3 * r) ⊆ U_g := fun x hx => by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hU_open x (hAU hx)
    exact ⟨δ / 3, by positivity, by rwa [show 3 * (δ / 3) = δ by ring]⟩
  choose r hr0 hr_sub using fun x : A => hloc x.1 x.2
  obtain ⟨s, hs_cov⟩ := hA_cpt.elim_finite_subcover (fun x : A => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩)
  let e := s.equivFin
  refine ⟨s.card, fun b u => g ((e.symm b).1.1 + r2bClampDisk2D (r (e.symm b).1) u),
    fun b => ?_, fun f p htr x hx => ?_⟩
  · have hmap : ∀ u : Euc 2, (e.symm b).1.1 + r2bClampDisk2D (r (e.symm b).1) u ∈ U_g := fun u =>
      hr_sub (e.symm b).1 (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact norm_r2bClampDisk2D_lt (hr0 _) u)
    exact hg_cd.comp_contMDiff
      (contDiff_const.add (contDiff_r2bClampDisk2D _)).contMDiff hmap
  · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    let b : Fin s.card := e ⟨y, hys⟩
    have hby : (e.symm b).1 = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hys⟩)
    let v : Euc 2 := (r y)⁻¹ • (x - y.1)
    have hvn : ‖v‖ ≤ 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr0 y).le)]
      have hd : ‖x - y.1‖ < r y := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
      rw [inv_mul_le_iff₀ (hr0 y)]; linarith
    have hx_eq : y.1 + r y • v = x := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hr0 y).ne', one_smul, add_sub_cancel]
    have htr_b := htr b v (mem_closedBall_zero_iff.mpr hvn)
    dsimp only at htr_b; rw [hby] at htr_b
    rw [← hx_eq]
    exact r2b_transv_of_clampDisk2D (hr0 y) hvn
      (hg_cd.contMDiffAt (hU_open.mem_nhds (by rw [hx_eq]; exact hAU hx))) htr_b

lemma r2b_s32cRotS1_add (a b : ℝ) (θ : BoundaryS1) :
    s32cRotS1 a (s32cRotS1 b θ) = s32cRotS1 (a + b) θ := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [s32cRotS1, rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

lemma r2b_exists_small_rot_angle {θ θ' : BoundaryS1} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hd : ‖θ'.1 - θ.1‖ < r / 2) :
    ∃ t : ℝ, |t| < r ∧ θ' = s32cRotS1 t θ := by
  have hθ2 : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq θ.1; rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hθ'2 : (θ'.1 0) ^ 2 + (θ'.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq θ'.1; rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ'] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  set c : ℝ := θ.1 0 * θ'.1 0 + θ.1 1 * θ'.1 1
  set s : ℝ := θ.1 0 * θ'.1 1 - θ.1 1 * θ'.1 0
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    calc (θ.1 0 * θ'.1 0 + θ.1 1 * θ'.1 1) ^ 2 + (θ.1 0 * θ'.1 1 - θ.1 1 * θ'.1 0) ^ 2
        = ((θ.1 0) ^ 2 + (θ.1 1) ^ 2) * ((θ'.1 0) ^ 2 + (θ'.1 1) ^ 2) := by ring
      _ = 1 := by rw [hθ2, hθ'2, mul_one]
  have hd2 : ‖θ'.1 - θ.1‖ ^ 2 = 2 - 2 * c := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    dsimp only [c]; linarith [hθ2, hθ'2]
  have hc_pos : (0 : ℝ) < c := by nlinarith [norm_nonneg (θ'.1 - θ.1)]
  have hs_le_d : |s| ≤ ‖θ'.1 - θ.1‖ := by
    have hsq : s ^ 2 ≤ ‖θ'.1 - θ.1‖ ^ 2 := by nlinarith [hc_pos, hcs, hd2]
    exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
  have hs_lt : |s| < r / 2 := hs_le_d.trans_lt hd
  have hs_1 : -1 ≤ s ∧ s ≤ 1 := abs_le.mp (hs_lt.le.trans (by linarith))
  refine ⟨Real.arcsin s, ?_, ?_⟩
  · have hpi := Real.pi_gt_three
    have hsin1 : (1 / 2 : ℝ) ≤ Real.sin 1 := by
      have h1 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
      rw [← h1]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith [Real.pi_lt_four])
    have habs_eq : |Real.arcsin s| = Real.arcsin |s| := by
      rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
      · rw [abs_of_nonpos h, Real.arcsin_neg, abs_of_nonpos (Real.arcsin_nonpos.mpr h)]
    have hlt1 : Real.arcsin |s| ≤ 1 := by
      rw [← Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ 1) (by linarith : (1 : ℝ) ≤ Real.pi / 2)]
      exact Real.arcsin_le_arcsin (by linarith)
    -- Use `sin x ≥ x * (1 - x^2 / 6)`? Even simpler: `|arcsin s| ≤ (π/2) * |s| < 2 * |s| < r` via concavity of `sin` on `[0, π/2]`!
    have hconc : (2 / Real.pi) * Real.arcsin |s| ≤ Real.sin (Real.arcsin |s|) :=
      Real.mul_le_sin (Real.arcsin_nonneg.mpr (abs_nonneg s)) (Real.arcsin_le_pi_div_two _)
    rw [Real.sin_arcsin (by linarith [abs_nonneg s]) (by linarith)] at hconc
    rw [habs_eq]
    have hdiv : Real.arcsin |s| ≤ (Real.pi / 2) * |s| := by
      have hpos : 0 < Real.pi := Real.pi_pos
      have h2 := mul_le_mul_of_nonneg_left hconc (show 0 ≤ Real.pi / 2 by positivity)
      have hmul : Real.pi / 2 * (2 / Real.pi * Real.arcsin |s|) = Real.arcsin |s| := by field_simp
      linarith
    nlinarith [Real.pi_lt_four, abs_nonneg s]
  · have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin hs_1.1 hs_1.2
    have hcos_nn : 0 ≤ Real.cos (Real.arcsin s) := Real.cos_arcsin_nonneg s
    have hcos : Real.cos (Real.arcsin s) = c := by
      have := Real.cos_sq_add_sin_sq (Real.arcsin s); rw [hsin] at this; nlinarith
    apply Subtype.ext; ext i; fin_cases i
    · change θ'.1 0 = Real.cos (Real.arcsin s) * θ.1 0 - Real.sin (Real.arcsin s) * θ.1 1
      rw [hcos, hsin]; dsimp only [c, s]
      symm
      calc (θ.1 0 * θ'.1 0 + θ.1 1 * θ'.1 1) * θ.1 0 - (θ.1 0 * θ'.1 1 - θ.1 1 * θ'.1 0) * θ.1 1
          = ((θ.1 0) ^ 2 + (θ.1 1) ^ 2) * θ'.1 0 := by ring
        _ = θ'.1 0 := by rw [hθ2, one_mul]
    · change θ'.1 1 = Real.sin (Real.arcsin s) * θ.1 0 + Real.cos (Real.arcsin s) * θ.1 1
      rw [hcos, hsin]; dsimp only [c, s]
      symm
      calc (θ.1 0 * θ'.1 1 - θ.1 1 * θ'.1 0) * θ.1 0 + (θ.1 0 * θ'.1 0 + θ.1 1 * θ'.1 1) * θ.1 1
          = ((θ.1 0) ^ 2 + (θ.1 1) ^ 2) * θ'.1 1 := by ring
        _ = θ'.1 1 := by rw [hθ2, one_mul]

/-- **Finite Global Smooth Disc Cover of a Compact Punctured-Torus Core Subset
(`r2b_torus_local_transv_cover`)**. -/
theorem r2b_torus_local_transv_cover
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    {S : Set (BoundaryS1 × BoundaryS1)} (hS_cpt : IsCompact S)
    (hS_sub : ∀ q ∈ S, torusThickMap q.1.1 q.2.1 0 ∈ UG) :
    ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b)) ∧
      (∀ (f : Euc 2 → M) (p : Euc 2),
        (∀ b : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf b) p u) →
        ∀ θ φ : BoundaryS1, (θ, φ) ∈ S →
          IsManifoldTransverseAt 4
            (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) := by
  have hloc : ∀ q : S, ∃ r > 0, r ≤ 1 / 2 ∧
      ∀ u : Euc 2, ‖u‖ < 3 * r → r2bTorusLocalMap q.1.1 q.1.2 (euc2ProdToEuc4 (u, 0)) ∈ UG := by
    intro q
    let h_q : Euc 2 → Euc4 := fun u => r2bTorusLocalMap q.1.1 q.1.2 (euc2ProdToEuc4 (u, 0))
    have h_cont : Continuous h_q :=
      (contDiff_r2bTorusLocalMap q.1.1 q.1.2).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : h_q 0 ∈ UG := by
      dsimp only [h_q]; rw [r2bTorusLocalMap_zero_left]; exact hS_sub q.1 q.2
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp (hUG_open.preimage h_cont) 0 h0
    refine ⟨min (1 / 2) (δ / 3), lt_min (by norm_num) (by positivity), min_le_left _ _, fun u hu => hδ ?_⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith [min_le_right (1 / 2 : ℝ) (δ / 3)]
  choose r hr0 hr_half hr_sub using hloc
  let U_cov : S → Set (BoundaryS1 × BoundaryS1) := fun q =>
    {p | ‖p.1.1 - q.1.1.1‖ < r q / 4 ∧ ‖p.2.1 - q.1.2.1‖ < r q / 4}
  have hU_open : ∀ q : S, IsOpen (U_cov q) := fun q =>
    (isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const)
  obtain ⟨s, hs_cov⟩ := hS_cpt.elim_finite_subcover U_cov hU_open (fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, by simp [U_cov, hr0]⟩)
  let e := s.equivFin
  let g_b : Fin s.card → Euc 2 → M := fun b u =>
    G (r2bTorusLocalMap (e.symm b).1.1.1 (e.symm b).1.1.2 (euc2ProdToEuc4 (u, 0)))
  refine ⟨s.card, fun b u => g_b b (r2bClampDisk2D (r (e.symm b).1) u), fun b => ?_, fun f p htr θ φ hq => ?_⟩
  · have h_in : ContDiff ℝ ∞ (fun u : Euc 2 =>
        r2bTorusLocalMap (e.symm b).1.1.1 (e.symm b).1.1.2
          (euc2ProdToEuc4 (r2bClampDisk2D (r (e.symm b).1) u, 0))) :=
      (contDiff_r2bTorusLocalMap _ _).comp
        (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_r2bClampDisk2D _).prodMk contDiff_const))
    exact hG_cd.comp_contMDiff h_in.contMDiff fun u =>
      hr_sub (e.symm b).1 _ (norm_r2bClampDisk2D_lt (hr0 _) u)
  · obtain ⟨y, hys, hθd, hφd⟩ := Set.mem_iUnion₂.mp (hs_cov hq)
    have hθd' : ‖θ.1 - y.1.1.1‖ < r y / 2 / 2 := by change ‖θ.1 - y.1.1.1‖ < r y / 4 at hθd; linarith
    have hφd' : ‖φ.1 - y.1.2.1‖ < r y / 2 / 2 := by change ‖φ.1 - y.1.2.1‖ < r y / 4 at hφd; linarith
    obtain ⟨t₀, ht₀, hθ_eq⟩ := r2b_exists_small_rot_angle (θ := y.1.1) (θ' := θ) (half_pos (hr0 y))
      (by linarith [hr_half y]) hθd'
    obtain ⟨t₁, ht₁, hφ_eq⟩ := r2b_exists_small_rot_angle (θ := y.1.2) (θ' := φ) (half_pos (hr0 y))
      (by linarith [hr_half y]) hφd'
    let w : Euc 2 := WithLp.toLp 2 ![t₀, t₁]
    have hwn : ‖w‖ ≤ r y := by
      have hsq : ‖w‖ ^ 2 ≤ (r y) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs t₀, sq_abs t₁, abs_nonneg t₀, abs_nonneg t₁]
      nlinarith [norm_nonneg w, hr0 y]
    let b : Fin s.card := e ⟨y, hys⟩
    have hby : (e.symm b).1 = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hys⟩)
    let v : Euc 2 := (r y)⁻¹ • w
    have hvn : ‖v‖ ≤ 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr0 y).le),
        inv_mul_le_iff₀ (hr0 y)]; linarith
    have hw_eq : 0 + r y • v = w := by
      dsimp only [v]; rw [zero_add, smul_smul, mul_inv_cancel₀ (hr0 y).ne', one_smul]
    have hgb_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g_b b) w := by
      refine ContMDiffAt.comp (g := G) w (hG_cd.contMDiffAt (hUG_open.mem_nhds ?_)) ?_
      · rw [hby]; exact hr_sub y w (by linarith [hr0 y])
      · exact ((contDiff_r2bTorusLocalMap _ _).comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff.contMDiffAt
    have htr_w : IsManifoldTransverseAt 4 (g_b b) f w p := by
      rw [← hw_eq]
      refine r2b_transv_of_clampDisk2D (hr0 y) hvn (by rwa [hw_eq]) ?_
      have h := htr b v (mem_closedBall_zero_iff.mpr hvn)
      simpa [hby] using h
    have hshift : (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) =
        fun u : Euc 2 => g_b b (u + w) := by
      funext u; dsimp only [g_b]; rw [hby, hθ_eq, hφ_eq]
      congr 1; unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1
      · simpa [s32cRotS1, w] using congrArg Subtype.val (r2b_s32cRotS1_add (u 0) t₀ y.1.1)
      · simpa [s32cRotS1, w] using congrArg Subtype.val (r2b_s32cRotS1_add (u 1) t₁ y.1.2)
    intro hmeet
    have h0w : (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) 0 = g_b b w := by
      rw [hshift]; dsimp only; rw [zero_add]
    have hsp := htr_w (h0w.symm.trans hmeet)
    let ec := chartAt Euc4 (g_b b w)
    have he_mem : ec ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hdiff : DifferentiableAt ℝ (ec ∘ g_b b) w :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
          (ec.open_source.mem_nhds (mem_chart_source _ _))).comp w hgb_cd)).differentiableAt (by simp)
    have hfd : fderiv ℝ (ec ∘ fun u : Euc 2 => g_b b (u + w)) 0 = fderiv ℝ (ec ∘ g_b b) w := by
      have htr_has : HasFDerivAt (fun u : Euc 2 => u + w) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
        ((hasFDerivAt_id (0 : Euc 2)).add (hasFDerivAt_const w 0)).congr_fderiv (by simp)
      have hc := fderiv_comp (0 : Euc 2) (f := fun u : Euc 2 => u + w) (g := ec ∘ g_b b)
        (by simpa using hdiff) htr_has.differentiableAt
      change fderiv ℝ ((ec ∘ g_b b) ∘ fun u : Euc 2 => u + w) 0 = _
      rw [hc, htr_has.fderiv, ContinuousLinearMap.comp_id, zero_add]
    change _ ⊔ _ = ⊤
    rw [show chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) = ec from congrArg _ h0w,
        hshift, hfd]
    exact hsp

end SmoothTransvCovers

section ParTorusWallGuardedPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Wall-Guarded Trimmed-Torus Transverse Push-Down (`r2b_parTorus_trimmed_pushdown_nobB`)**:
Exact wall-band-preserving upgrade of `S32C_06A0.s32c_trimmed_torus_transverse_pushdown_cap`:
given `0 < α₁ < α_mid`, when `f` avoids `K_wallBad` AND avoids the closed wall band
`{r2bThetaAbsAlphaClamped θ ≤ α_mid} × S¹ × closedBall 0 (1 + 2 * ε)`, and `G` avoids `K_wallBad`
on `{α₁ ≤ r2bThetaAbsAlphaClamped θ} × S¹ × closedBall 0 (1 + 2 * ε)`, pushes `f` off
`G '' modelPuncturedTorus4D` while preserving disjointness from **`K_avoid ∪ K_wallBad`**! -/
theorem r2b_parTorus_trimmed_pushdown_nobB
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q ε α₁ α_mid : ℝ} (hηQ0 : 0 < η_Q) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hα₁lt : α₁ < α_mid)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid K_wallBad U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ K_wallBad))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNtrim_avoid : Disjoint (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNtrim_shell : G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hWallFree : ∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 →
      (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      G (torusThickMap θ.1 φ.1 v) ∉ K_wallBad)
    (hNoWall : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_mid → ‖v‖ ≤ 1 + 2 * ε →
      f p ≠ G (torusThickMap θ.1 φ.1 v))
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoSeam : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      f p ≠ G (torusThickMap θ.1 φ.1 v.1))
    (hHit_strictQ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p)
    (hCap : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      α₁ < r2bThetaAbsAlphaClamped θ.1 →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = G (torusThickMap θ.1 φ.1 ((1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ K_wallBad ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ K_wallBad ∪ G '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let N_trim : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hmem_Nfull : ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ N_full := fun θ φ hq v hv => ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hmem_Ntrim : ∀ θ φ : BoundaryS1, 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → torusThickMap θ.1 φ.1 v ∈ N_trim := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hUnpack : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v ∧
      r2bTorusUnpackTheta (torusThickMap θ.1 φ.1 v) = θ.1 ∧
      r2bTorusUnpackPhi (torusThickMap θ.1 φ.1 v) = φ.1 := fun θ φ v hv => by
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 0).trans hv
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 1).trans hv
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
      (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).2
  have hLocChart : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      α₁ < r2bThetaAbsAlphaClamped θ.1 →
      let V_ang : Set (Euc 2) := {u : Euc 2 |
        1 / 16 + η_Q < ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
        α₁ < r2bThetaAbsAlphaClamped (s32cRotS1 (u 0) θ).1}
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
      IsOpen V_ang ∧ (0 : Euc 2) ∈ V_ang ∧ IsOpen U_loc ∧ euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) ∧
      (∀ u ∈ V_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D ∧
        r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v ∧
        euc2ProdToEuc4 (u, v) ∈ U_loc) := by
    intro θ φ hQ hα
    have hrot_c : ∀ ψ : BoundaryS1, Continuous (fun t : ℝ => (s32cRotS1 t ψ : Euc 2)) := fun ψ =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
        · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
    have hrot0_c : Continuous (fun u : Euc 2 => (s32cRotS1 (u 0) θ : Euc 2)) :=
      (hrot_c θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hrot1_c : Continuous (fun u : Euc 2 => (s32cRotS1 (u 1) φ : Euc 2)) :=
      (hrot_c φ).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hα_c : Continuous (fun u : Euc 2 => r2bThetaAbsAlphaClamped (s32cRotS1 (u 0) θ).1) :=
      continuousOn_r2bThetaAbsAlphaClamped.comp_continuous hrot0_c fun u => (s32cRotS1 (u 0) θ).2
    have hV_open : IsOpen {u : Euc 2 | 1 / 16 + η_Q < ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2 ∧ α₁ < r2bThetaAbsAlphaClamped (s32cRotS1 (u 0) θ).1} :=
      (isOpen_lt continuous_const (((hrot0_c.sub continuous_const).norm.pow 2).add
        ((hrot1_c.sub continuous_const).norm.pow 2))).inter (isOpen_lt continuous_const hα_c)
    have hr0_eq : ∀ ψ : BoundaryS1, (s32cRotS1 0 ψ : Euc 2) = ψ.1 := fun ψ => by
      ext i; fin_cases i <;> simp [s32cRotS1, rotAngle2D]
    have h0_V : (0 : Euc 2) ∈ {u : Euc 2 |
        1 / 16 + η_Q < ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
        α₁ < r2bThetaAbsAlphaClamped (s32cRotS1 (u 0) θ).1} :=
      ⟨by simpa [hr0_eq] using hQ, by simpa [hr0_eq] using hα⟩
    have h0_eq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) = torusThickMap θ.1 φ.1 0 :=
      r2bTorusLocalMap_zero_left θ φ 0
    have h0_UG : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ UG := by
      rw [h0_eq]; exact hFull_sub (hmem_Nfull θ φ (by show (1 / 16 : ℝ) ≤ _; linarith) 0 (by simp; linarith))
    have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) := by
      have hz0 : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hz0] at h0_UG ⊢
      let e := chartAt Euc4 (G (r2bTorusLocalMap θ φ 0))
      have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
      have heG : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source _ _))).comp _
          (hG_cd.contMDiffAt (hUG_open.mem_nhds h0_UG)))).differentiableAt (by simp)
      have hc := fderiv_comp (0 : Euc4) heG ((contDiff_r2bTorusLocalMap θ φ).differentiable (by simp) 0)
      change Function.Bijective (fderiv ℝ ((e ∘ G) ∘ r2bTorusLocalMap θ φ) 0)
      rw [hc]; exact (hG_bij _ h0_UG).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
    refine ⟨hV_open, h0_V, hUG_open.preimage (contDiff_r2bTorusLocalMap θ φ).continuous, h0_UG,
      hG_cd.comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn (fun _ h => h), hbij,
      fun u hu v hv => ?_⟩
    have hqm : (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ _; linarith [hu.1]
    have hEq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) =
        torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v := by
      unfold r2bTorusLocalMap s32cRotS1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hqm, hEq, by change r2bTorusLocalMap θ φ _ ∈ UG; rw [hEq]; exact hFull_sub (hmem_Nfull _ _ hqm v (by linarith))⟩
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let S_hit : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧ f p = G (torusThickMap θ.1 φ.1 0)}
  have hHit_α : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, f p = G (torusThickMap θ.1 φ.1 0) →
      α₁ < r2bThetaAbsAlphaClamped θ.1 := fun p hp θ φ hfp => by
    by_contra hle; push Not at hle
    exact hNoWall p hp θ φ 0 (hle.trans hα₁lt.le) (by simp; linarith) hfp
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso; have hQ := hHit_strictQ p hpL θ φ hq hfp
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨_, hmem_Ntrim θ φ (by linarith) 0 (by simp; linarith), hfp.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 fun habs => hbd ⟨hpL.1, Or.inl (by
          have : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
          linarith [hpL.2.1, hpL.2.2])⟩,
        lt_of_le_of_ne hpL.2.1 fun h => hbd ⟨hpL.1, Or.inl h.symm⟩,
        lt_of_le_of_ne hpL.2.2 fun h => hbd ⟨hpL.1, Or.inr h⟩⟩
  have hShit_cpt : IsCompact S_hit := by
    have hT0_cpt : IsCompact (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (v0_isCompact_torusPunctured2D.prod isCompact_singleton).image hmkT_c
    have hT0_sub : mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, rfl⟩, rfl⟩; exact hmem_Nfull q.1 q.2 hq 0 (by simp; linarith)
    have hCore_cl : IsClosed (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hT0_cpt.image_of_continuousOn (hG_cd.continuousOn.mono (hT0_sub.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; constructor
      · rintro ⟨hp, θ, φ, hq, hfp⟩; exact ⟨hp, _, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hfp.symm⟩
      · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, _⟩, ⟨hq, rfl⟩, rfl⟩, hfp⟩; exact ⟨hp, θ, φ, hq, hfp.symm⟩
    exact isCompact_parabLens2D.of_isClosed_subset
      (hEq ▸ hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl) fun _ h => h.1
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt fun p ⟨hpL, θ, φ, hq, hfp⟩ => by
    obtain ⟨hVo, h0V, hUo, h0U, hcd, hbij, hlm⟩ := hLocChart θ φ (hHit_strictQ p hpL θ φ hq hfp) (hHit_α p hpL θ φ hfp)
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p (hShit_int ⟨hpL, θ, φ, hq, hfp⟩)
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUo h0U hcd hbij hUf_open (hLens_Uf hpL) hf_cd
        (by change f p = G (r2bTorusLocalMap θ φ _); rw [r2bTorusLocalMap_zero_left]; exact hfp)
        (hHit_tr p hpL θ φ hq hfp) hVo h0V (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hlm u hu v hv).2.2)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp; rcases hqS with ⟨_, θ', φ', hq', hfq⟩
    obtain ⟨u, huV, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    obtain ⟨huq, hleq, _⟩ := hlm u huV v (hv1.trans hr₀1)
    have hze := hFull_inj (hmem_Nfull θ' φ' hq' 0 (by simp; linarith))
      (hmem_Nfull _ _ huq v (by linarith)) (hfq.symm.trans (by simpa [Function.comp_apply, hleq] using hfquv))
    have hvz : (0 : Euc 2) = v := by
      have := congrArg r2bTorusUnpackV hze
      rwa [(hUnpack θ' φ' 0 (by simp; linarith)).1, (hUnpack _ _ v (by linarith)).1] at this
    rw [← hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
  let e := hShit_fin.equivFin
  let N := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_mem : ∀ a, p_hit a ∈ S_hit := fun a => (e.symm a).2
  choose θ_hit φ_hit hq_hit hfp_hit using fun a => (hp_mem a).2
  have hQ_hit : ∀ a, 1 / 16 + η_Q < ‖(θ_hit a).1 - torusBaseE0‖ ^ 2 + ‖(φ_hit a).1 - torusBaseE0‖ ^ 2 :=
    fun a => hHit_strictQ (p_hit a) (hp_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a)
  have hα_hit : ∀ a, α₁ < r2bThetaAbsAlphaClamped (θ_hit a).1 :=
    fun a => hHit_α (p_hit a) (hp_mem a).1 (θ_hit a) (φ_hit a) (hfp_hit a)
  obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open (fun a b h => e.symm.injective (Subtype.ext h))
      isOpen_parabLensInt2D (fun a => hShit_int (hp_mem a))
  have hLocal : ∀ a : Fin N, ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
      0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
      (∀ z : BoundaryS1, H (1, z) = G (torusThickMap (θ_hit a).1 (φ_hit a).1
        (r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
      (∀ t z, ∃ θ φ : BoundaryS1,
        1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
        α₁ ≤ r2bThetaAbsAlphaClamped θ.1 ∧
        ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = G (torusThickMap θ.1 φ.1 v)) := fun a => by
    obtain ⟨hVo, h0V, hUo, h0U, hcd, hbij, hlm⟩ := hLocChart (θ_hit a) (φ_hit a) (hQ_hit a) (hα_hit a)
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUo h0U hcd hbij hUf_open (hLens_Uf (hp_mem a).1) hf_cd
        (by change f (p_hit a) = G (r2bTorusLocalMap _ _ _); rw [r2bTorusLocalMap_zero_left]; exact hfp_hit a)
        (hHit_tr (p_hit a) (hp_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a))
        hVo h0V (hrmax0 a) zero_lt_one ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => (hlm u hu v hv).2.2)
    refine ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, fun z => by
      rw [hH1 z]; change G (r2bTorusLocalMap _ _ _) = _; rw [r2bTorusLocalMap_zero_left], fun t z => ?_⟩
    obtain ⟨u, huV, v, hv0, hv1, hHuv⟩ := hHimg t z
    obtain ⟨_, hleq, _⟩ := hlm u huV v (hv1.trans hr₀1)
    exact ⟨s32cRotS1 (u 0) (θ_hit a), s32cRotS1 (u 1) (φ_hit a), huV.1.le, huV.2.le, v, hv0, hv1,
      by simpa [Function.comp_apply, hleq] using hHuv⟩
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDm_b hDm_d hDm_s using fun a => hCap (θ_hit a) (φ_hit a) (hQ_hit a) (hα_hit a)
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem := isCompact_parabLens2D.of_isClosed_subset
    (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl) sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot := (hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed.union
    (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hT0_disj : ∀ q ∈ torusPunctured2D, G (torusThickMap q.1.1 q.2.1 0) ∉ K_tot := by
    rintro q hq (⟨p, hpK, hfp⟩ | hH)
    · have ha : p_hit (e ⟨p, hpK.1, q.1, q.2, hq, hfp⟩) = p := congrArg Subtype.val (e.symm_apply_apply _)
      exact hpK.2 (Set.mem_iUnion.mpr ⟨e ⟨p, hpK.1, q.1, q.2, hq, hfp⟩, by
        rw [ha]; exact Metric.mem_ball_self (hρ0 _)⟩)
    · rcases Set.mem_iUnion.mp hH with ⟨a, ⟨t, z⟩, hEq⟩
      obtain ⟨θ', φ', hQ', _, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hze := hFull_inj (hmem_Nfull q.1 q.2 hq 0 (by simp; linarith))
        (hmem_Nfull θ' φ' (by show (1 / 16 : ℝ) ≤ _; linarith) v (by linarith [hr₀1 a])) (hEq.symm.trans hHuv)
      have hvz : (0 : Euc 2) = v := by
        have := congrArg r2bTorusUnpackV hze
        rwa [(hUnpack q.1 q.2 0 (by simp; linarith)).1, (hUnpack θ' φ' v (by linarith [hr₀1 a])).1] at this
      rw [← hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
  let r_cap : ℝ := if h : (Finset.univ : Finset (Fin N)).Nonempty then
    min 1 ((Finset.univ.image r₀).min' (h.image r₀)) else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_; rw [Finset.lt_min'_iff]
      rintro _ hm; rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le_r0 : ∀ a, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  obtain ⟨r_lo, hrlo0, hrlo_lt, hrlo_disj⟩ := s32c_exists_torus_normal_clearance_radius hUG_open
    hG_cd.continuousOn hrcap0 (fun q hq v hv => hFull_sub (hmem_Nfull q.1 q.2 hq v (by linarith [hrcap_le1]))) hKtot_cl hT0_disj
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt hrcap_le1
  let Q_set : Set (BoundaryS1 × BoundaryS1) :=
    {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  let V_ann : Set (Euc 2) := {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε}
  let B_tor : Set Euc4 := mkT '' (Q_set ×ˢ V_ann)
  have hB_sub_Nt : B_tor ⊆ N_trim := by rintro _ ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩; exact hmem_Ntrim q.1 q.2 hq v hv2
  have hNt_sub_Nf : N_trim ⊆ N_full := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact ⟨(q, v), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], hv⟩, rfl⟩
  have hB_dom : B_tor ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _, hv2⟩, rfl⟩
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 0).trans hv2
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 1).trans hv2
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
      (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).1
  have hB_cpt : IsCompact B_tor := by
    have hQ_cl : IsClosed Q_set := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hV_cpt : IsCompact V_ann :=
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun v hv => mem_closedBall_zero_iff.mpr hv.2
    exact (hQ_cl.isCompact.prod hV_cpt).image hmkT_c
  let χ_Q : Euc4 → ℝ := fun z => r2bUnitClamp ((r2bTorusQ z - (1 / 16 + η_Q / 2)) / (η_Q / 2))
  let χ_v : ℝ → ℝ := fun r =>
    min (r2bUnitClamp ((r - r_lo / 2) / (r_lo / 2))) (r2bUnitClamp ((1 + 2 * ε - r) / ε))
  let rNew : Euc4 → ℝ := fun z =>
    let v := r2bTorusUnpackV z
    ‖v‖ + χ_Q z * χ_v ‖v‖ * max 0 (1 + ε - ‖v‖)
  let T : Euc4 → Euc4 := fun z =>
    let v := r2bTorusUnpackV z
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) ((rNew z / ‖v‖) • v)
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ_Q z * χ_v ‖r2bTorusUnpackV z‖ ∧ χ_Q z * χ_v ‖r2bTorusUnpackV z‖ ≤ 1 := fun z => by
    have h1 : 0 ≤ χ_Q z ∧ χ_Q z ≤ 1 := r2bUnitClamp_bounds ((r2bTorusQ z - (1 / 16 + η_Q / 2)) / (η_Q / 2))
    have h2 := r2bUnitClamp_bounds ((‖r2bTorusUnpackV z‖ - r_lo / 2) / (r_lo / 2))
    have h3 := r2bUnitClamp_bounds ((1 + 2 * ε - ‖r2bTorusUnpackV z‖) / ε)
    have hv0 : 0 ≤ χ_v ‖r2bTorusUnpackV z‖ := le_min h2.1 h3.1
    have hv1 : χ_v ‖r2bTorusUnpackV z‖ ≤ 1 := (min_le_left _ _).trans h2.2
    exact ⟨mul_nonneg h1.1 hv0, by nlinarith [h1.1, h1.2, hv0, hv1]⟩
  have hT_on : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      r_lo / 2 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε →
      let rn := rNew (torusThickMap θ.1 φ.1 v)
      let v' := (rn / ‖v‖) • v
      ‖v‖ ≤ rn ∧ rn ≤ 1 + 2 * ε ∧ ‖v'‖ = rn ∧ T (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
    intro θ φ v _ hv1 hv2
    have hu := hUnpack θ φ v hv2
    have hχ := hχ_bounds (torusThickMap θ.1 φ.1 v)
    rw [hu.1] at hχ
    have hge : ‖v‖ ≤ rNew (torusThickMap θ.1 φ.1 v) := by
      dsimp only [rNew]; rw [hu.1]; linarith [mul_nonneg hχ.1 (le_max_left (0 : ℝ) (1 + ε - ‖v‖))]
    have hle : rNew (torusThickMap θ.1 φ.1 v) ≤ 1 + 2 * ε := by
      dsimp only [rNew]; rw [hu.1]
      by_cases hcmp : ‖v‖ ≤ 1 + ε
      · rw [max_eq_right (by linarith)]; nlinarith [hχ.2]
      · rw [max_eq_left (by linarith), mul_zero, add_zero]; exact hv2
    have hvpos : 0 < ‖v‖ := by linarith
    refine ⟨hge, hle, by rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvpos.le), div_mul_cancel₀ _ hvpos.ne'],
      by dsimp only [T]; rw [hu.1, hu.2.1, hu.2.2]⟩
  have hT_full : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
      T (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v) := by
    intro θ φ v hQ hv1 hv2
    have hu := hUnpack θ φ v (by linarith)
    have hχQ1 : χ_Q (torusThickMap θ.1 φ.1 v) = 1 := by
      have hQeq : r2bTorusQ (torusThickMap θ.1 φ.1 v) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        unfold r2bTorusQ; rw [hu.2.1, hu.2.2]
      dsimp only [χ_Q]; rw [hQeq, r2bUnitClamp_eq_one (by rw [one_le_div (by linarith)]; linarith)]
    have hχv1 : χ_v ‖v‖ = 1 := by
      dsimp only [χ_v]
      rw [r2bUnitClamp_eq_one (by rw [one_le_div (by linarith)]; linarith),
        r2bUnitClamp_eq_one (by rw [one_le_div hε0]; linarith), min_self]
    have hrn : rNew (torusThickMap θ.1 φ.1 v) = 1 + ε := by
      dsimp only [rNew]; rw [hu.1, hχQ1, hχv1, one_mul, one_mul, max_eq_right (by linarith)]; ring
    dsimp only [T]; rw [hu.1, hu.2.1, hu.2.2, hrn]
  have hT_maps : ∀ z ∈ B_tor, T z ∈ B_tor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩
    obtain ⟨hge, hle, hnv', hTeq⟩ := hT_on θ φ v hQ hv1 hv2
    exact ⟨((θ, φ), (rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v),
      ⟨hQ, by change r_lo / 2 ≤ ‖(rNew _ / ‖v‖) • v‖; rw [hnv']; linarith,
        by change ‖(rNew _ / ‖v‖) • v‖ ≤ 1 + 2 * ε; rw [hnv']; exact hle⟩, hTeq.symm⟩
  have hV_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have hT_cont : ContinuousOn T B_tor := by
    have hχQ_c : ContinuousOn χ_Q r2bTorusUnpackDom :=
      continuous_r2bUnitClamp.comp_continuousOn ((continuousOn_r2bTorusQ.sub continuousOn_const).div_const (η_Q / 2))
    have hχv_c : Continuous χ_v :=
      (continuous_r2bUnitClamp.comp ((continuous_id.sub continuous_const).div_const (r_lo / 2))).min
        (continuous_r2bUnitClamp.comp ((continuous_const.sub continuous_id).div_const ε))
    have hrNew_c : ContinuousOn rNew r2bTorusUnpackDom :=
      hV_c.norm.add ((hχQ_c.mul (hχv_c.comp_continuousOn hV_c.norm)).mul
        ((continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub hV_c.norm)))
    have hvn : ContinuousOn (fun z => (rNew z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z) B_tor :=
      ((hrNew_c.mono hB_dom).div ((hV_c.mono hB_dom).norm) fun z hz => by
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv1, hv2⟩, rfl⟩
        rw [(hUnpack θ φ v hv2).1]; linarith).smul (hV_c.mono hB_dom)
    exact euc2ProdToEuc4CLM.continuous.comp_continuousOn
      (((continuousOn_const.add (continuousOn_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hvn))).smul
          (continuousOn_r2bTorusUnpackTheta.mono hB_dom)).prodMk
        ((continuousOn_const.add (continuousOn_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hvn))).smul
          (continuousOn_r2bTorusUnpackPhi.mono hB_dom)))
  let W_int : Set Euc4 :=
    r2bTorusUnpackDom ∩ {z : Euc4 | 1 / 16 + η_Q / 2 < r2bTorusQ z ∧
      r_lo / 2 < ‖r2bTorusUnpackV z‖ ∧ ‖r2bTorusUnpackV z‖ < 1 + 2 * ε}
  have hWint_open : IsOpen W_int := by
    have hEq : W_int = (r2bTorusUnpackDom ∩ {z | 1 / 16 + η_Q / 2 < r2bTorusQ z}) ∩
        ((r2bTorusUnpackDom ∩ {z | r_lo / 2 < ‖r2bTorusUnpackV z‖}) ∩
         (r2bTorusUnpackDom ∩ {z | ‖r2bTorusUnpackV z‖ < 1 + 2 * ε})) := by
      ext z; exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, ⟨a, c⟩, ⟨a, d⟩⟩, fun ⟨⟨a, b⟩, ⟨_, c⟩, ⟨_, d⟩⟩ => ⟨a, b, c, d⟩⟩
    rw [hEq]
    exact (continuousOn_r2bTorusQ.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi).inter
      ((hV_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi).inter
       (hV_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio))
  have hWint_sub_B : W_int ⊆ B_tor := fun z hz => by
    have hθ_n : ‖r2bTorusUnpackTheta z‖ = 1 := by
      unfold r2bTorusUnpackTheta
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.1)]
    have hφ_n : ‖r2bTorusUnpackPhi z‖ = 1 := by
      unfold r2bTorusUnpackPhi
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.2)]
    exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ_n⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ_n⟩), r2bTorusUnpackV z),
      ⟨hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩, r2bTorusUnpack_reconstruct hz.1⟩
  have hT_id : ∀ z ∈ B_tor, z ∉ W_int → T z = z := fun z hz hnot => by
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩
    have hu := hUnpack θ φ v hv2
    have hQeq : r2bTorusQ (torusThickMap θ.1 φ.1 v) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      unfold r2bTorusQ; rw [hu.2.1, hu.2.2]
    have hdom := hB_dom ⟨((θ, φ), v), ⟨hQ, hv1, hv2⟩, rfl⟩
    have hχ0 : χ_Q (torusThickMap θ.1 φ.1 v) * χ_v ‖v‖ = 0 := by
      have hnot' : ¬ (1 / 16 + η_Q / 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
          r_lo / 2 < ‖v‖ ∧ ‖v‖ < 1 + 2 * ε) := fun h => hnot ⟨hdom, by
        change 1 / 16 + η_Q / 2 < r2bTorusQ _ ∧ r_lo / 2 < ‖r2bTorusUnpackV _‖ ∧ ‖r2bTorusUnpackV _‖ < 1 + 2 * ε
        rw [hQeq, hu.1]; exact h⟩
      by_cases h1 : 1 / 16 + η_Q / 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      · by_cases h2 : r_lo / 2 < ‖v‖
        · have h3 : 1 + 2 * ε ≤ ‖v‖ := le_of_not_gt fun hlt => hnot' ⟨h1, h2, hlt⟩
          have hc : χ_v ‖v‖ = 0 := le_antisymm ((min_le_right _ _).trans
            (by unfold r2bUnitClamp; exact max_le le_rfl ((min_le_right _ _).trans
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le))))
            (le_min (r2bUnitClamp_bounds _).1 (r2bUnitClamp_bounds _).1)
          rw [hc, mul_zero]
        · have h2' : ‖v‖ ≤ r_lo / 2 := le_of_not_gt h2
          have hc : χ_v ‖v‖ = 0 := le_antisymm ((min_le_left _ _).trans
            (by unfold r2bUnitClamp; exact max_le le_rfl ((min_le_right _ _).trans
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))))
            (le_min (r2bUnitClamp_bounds _).1 (r2bUnitClamp_bounds _).1)
          rw [hc, mul_zero]
      · have h1' : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q / 2 := le_of_not_gt h1
        have hc : χ_Q (torusThickMap θ.1 φ.1 v) = 0 := by
          dsimp only [χ_Q]; rw [hQeq]; unfold r2bUnitClamp
          exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
        rw [hc, zero_mul]
    have hvpos : 0 < ‖v‖ := by linarith
    have hrn : rNew (torusThickMap θ.1 φ.1 v) = ‖v‖ := by dsimp only [rNew]; rw [hu.1, hχ0, zero_mul, add_zero]
    dsimp only [T]; rw [hu.1, hu.2.1, hu.2.2, hrn, div_self hvpos.ne', one_smul]
  obtain ⟨f_p, hfp_c, hfp_on, hfp_out⟩ := r2b_push_in_immersion_chart hUG_open hB_cpt
    ((hB_sub_Nt.trans hNt_sub_Nf).trans hFull_sub) hWint_open hWint_sub_B hG_cd hG_bij
    (hFull_inj.mono (hB_sub_Nt.trans hNt_sub_Nf)) hT_cont hT_maps hT_id hf_cont
  have : CompactSpace B_tor := isCompact_iff_compactSpace.mp hB_cpt
  let gB : B_tor → G '' B_tor := fun z => ⟨G z.1, z.1, z.2, rfl⟩
  let homeoB : B_tor ≃ₜ G '' B_tor :=
    (((hG_cd.continuousOn.mono ((hB_sub_Nt.trans hNt_sub_Nf).trans hFull_sub)).comp_continuous
      continuous_subtype_val fun z => z.2).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective gB ⟨fun a b h => Subtype.ext ((hFull_inj.mono (hB_sub_Nt.trans hNt_sub_Nf))
        a.2 b.2 (congrArg Subtype.val h)), fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
  have hB_inv : ∀ z (hz : z ∈ B_tor), (homeoB.symm ⟨G z, z, hz, rfl⟩).1 = z :=
    fun z hz => congrArg Subtype.val (homeoB.symm_apply_apply ⟨z, hz⟩)
  have hPatch : ∀ a : Fin N, ∃ D_p : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_p (boundaryS1ToD2 z) = f_p (p_hit a + ρ a • z.1)) ∧
      Disjoint (Set.range D_p) (K_avoid ∪ K_wallBad ∪ G '' modelPuncturedTorus4D) ∧
      Set.range D_p ⊆ U_shell := fun a => by
    have hHa_B : ∀ tz : unitInterval × BoundaryS1, H a tz ∈ G '' B_tor := fun ⟨t, z⟩ => by
      obtain ⟨θ, φ, hQ, _, v, _, hv1, hHuv⟩ := hHimg a t z
      have hge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (θ, φ) (by show (1 / 16 : ℝ) ≤ _; linarith) v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      exact ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v),
        ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith, by linarith, by linarith [hr₀1 a]⟩, rfl⟩, hHuv.symm⟩
    let PH : C(unitInterval × BoundaryS1, M) :=
      ⟨fun tz => G (T (homeoB.symm ⟨H a tz, hHa_B tz⟩).1),
        (hG_cd.continuousOn.mono ((hB_sub_Nt.trans hNt_sub_Nf).trans hFull_sub)).comp_continuous
          (hT_cont.comp_continuous (continuous_subtype_val.comp (homeoB.symm.continuous.comp
            ((H a).continuous.subtype_mk hHa_B))) fun tz => (homeoB.symm _).2)
          fun tz => hT_maps _ (homeoB.symm _).2⟩
    have hPH_eq : ∀ tz, ∀ z ∈ B_tor, H a tz = G z → PH tz = G (T z) := fun tz z hz heq => by
      change G (T (homeoB.symm ⟨H a tz, hHa_B tz⟩).1) = G (T z)
      have hs : (⟨H a tz, hHa_B tz⟩ : G '' B_tor) = ⟨G z, z, hz, rfl⟩ := Subtype.ext heq
      rw [hs, hB_inv z hz]
    obtain ⟨D_p, hDp_b, hDp_sub⟩ := r2b_transverse_hit_meridian_cap_glue
      (Ψ := G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (x₀ := (0 : Euc 2)) (r₀ := 1 + ε) (sgn := sgn a) (f := f_p) PH
      (fun z => by
        rcases hHa_B (0, z) with ⟨z₀, hz₀, heq⟩
        rw [hPH_eq (0, z) z₀ hz₀ heq.symm, hfp_on _ z₀ hz₀ ((hH0 a z).symm.trans heq.symm)])
      (fun z => by
        let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
        have hnv : ‖r₀ a • w.1‖ = r₀ a := by
          rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, norm_eq_one_of_boundaryS1 w, mul_one]
        have hzB : torusThickMap (θ_hit a).1 (φ_hit a).1 (r₀ a • w.1) ∈ B_tor :=
          ⟨((θ_hit a, φ_hit a), r₀ a • w.1), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith [hQ_hit a],
            by rw [hnv]; linarith [hrlo_lt.le.trans (hrcap_le_r0 a)], by rw [hnv]; linarith [hr₀1 a]⟩, rfl⟩
        rw [hPH_eq (1, z) _ hzB (hH1 a z),
          hT_full (θ_hit a) (φ_hit a) _ (hQ_hit a).le (by rw [hnv]; exact hrlo_lt.le.trans (hrcap_le_r0 a))
            (by rw [hnv]; linarith [hr₀1 a]), hnv, smul_smul, div_mul_cancel₀ _ (hr₀0 a).ne']
        change _ = G (r2bTorusLocalMap _ _ _); rw [r2bTorusLocalMap_zero_left])
      (D_mer a) (fun z => by change D_mer a _ = G (r2bTorusLocalMap _ _ _); rw [r2bTorusLocalMap_zero_left]; exact hDm_b a z)
    have hPH_r : ∀ t z, ∃ θ φ : BoundaryS1,
        1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
        α₁ ≤ r2bThetaAbsAlphaClamped θ.1 ∧ ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = G (torusThickMap θ.1 φ.1 v') := by
      intro t z; obtain ⟨θ, φ, hQ, hα, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (θ, φ) (by show (1 / 16 : ℝ) ≤ _; linarith) v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hzB : torusThickMap θ.1 φ.1 v ∈ B_tor :=
        ⟨((θ, φ), v), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith, by linarith, by linarith [hr₀1 a]⟩, rfl⟩
      refine ⟨θ, φ, hQ, hα, ((1 + ε) / ‖v‖) • v,
        by rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne'],
        by rw [hPH_eq (t, z) _ hzB hHuv, hT_full θ φ v hQ hge (hv1.trans ((hr₀1 a).trans (by linarith)))]⟩
    refine ⟨D_p, hDp_b, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y hy hK
      rcases hDp_sub hy with hDm | ⟨⟨t, z⟩, rfl⟩
      · exact Set.disjoint_left.mp (hDm_d a) hDm hK
      · obtain ⟨θ, φ, hQ, hα, v', hv', hEq⟩ := hPH_r t z
        rcases hK with (hKa | hKw) | ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
        · exact Set.disjoint_left.mp hNtrim_avoid ⟨_, hmem_Ntrim θ φ (by linarith) v' (by linarith), hEq.symm⟩ hKa
        · exact hWallFree θ φ hα (by show (1 / 16 : ℝ) ≤ _; linarith) v' (by linarith) (hEq ▸ hKw)
        · have hv₂_le := mem_closedBall_zero_iff.mp v₂.2
          have hze := hFull_inj (hmem_Nfull θ φ (by show (1 / 16 : ℝ) ≤ _; linarith) v' (by linarith))
            (hmem_Nfull θ₂ φ₂ hq₂ v₂.1 (by linarith)) (hEq.symm.trans hE2.symm)
          have : v' = v₂.1 := by
            have := congrArg r2bTorusUnpackV hze
            rwa [(hUnpack θ φ v' (by linarith)).1, (hUnpack θ₂ φ₂ v₂.1 (by linarith)).1] at this
          linarith [this ▸ hv₂_le]
    · rintro y hy; rcases hDp_sub hy with hDm | ⟨⟨t, z⟩, rfl⟩
      · exact hDm_s a hDm
      · obtain ⟨θ, φ, hQ, _, v', hv', hEq⟩ := hPH_r t z
        exact hNtrim_shell ⟨_, hmem_Ntrim θ φ (by linarith) v' (by linarith), hEq.symm⟩
  choose D_p hDp_b hDp_d hDp_s using hPatch
  obtain ⟨f', hf'_c, _, hf'_b, hf'_sub⟩ := s32c_parabLens_cut_and_cap_many hfp_c hρ0
    (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
    (fun a b hab => (hrmax_pw hab).mono (Metric.closedBall_subset_closedBall (hρlt a).le)
      (Metric.closedBall_subset_closedBall (hρlt b).le))
    D_p hDp_b
  refine ⟨f', hf'_c, fun p hpB => by
      rw [hf'_b p hpB]
      exact hfp_out p fun hm => Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩
        (Set.image_mono (hWint_sub_B.trans hB_sub_Nt) hm),
    ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
    · rcases hK with (hKa | hKw) | hKM
      · by_cases hB : f p ∈ G '' B_tor
        · rcases hB with ⟨z, hzB, hzeq⟩
          rw [hfp_on p z hzB hzeq.symm] at hKa
          exact Set.disjoint_left.mp hNtrim_avoid ⟨_, hB_sub_Nt (hT_maps z hzB), rfl⟩ hKa
        · rw [hfp_out p fun hm => hB (Set.image_mono hWint_sub_B hm)] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpK.1, rfl⟩ (Or.inl hKa)
      · by_cases hB : f p ∈ G '' B_tor
        · rcases hB with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩, hzeq⟩
          have hzB : torusThickMap θ.1 φ.1 v ∈ B_tor := ⟨((θ, φ), v), ⟨hQ, hv1, hv2⟩, rfl⟩
          have hα_gt : α_mid < r2bThetaAbsAlphaClamped θ.1 := by
            by_contra hle; push Not at hle; exact hNoWall p hpK.1 θ φ v hle hv2 hzeq.symm
          obtain ⟨_, hle, hnv', hTeq⟩ := hT_on θ φ v hQ hv1 hv2
          rw [hfp_on p _ hzB hzeq.symm, hTeq] at hKw
          exact hWallFree θ φ (by linarith) (by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hQ])
            _ (by rw [hnv']; exact hle) hKw
        · rw [hfp_out p fun hm => hB (Set.image_mono hWint_sub_B hm)] at hKw
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpK.1, rfl⟩ (Or.inr hKw)
      · rcases hKM with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
        have hv₂_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
        by_cases hB : f p ∈ G '' B_tor
        · rcases hB with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩, hzeq⟩
          have hzB : torusThickMap θ.1 φ.1 v ∈ B_tor := ⟨((θ, φ), v), ⟨hQ, hv1, hv2⟩, rfl⟩
          have hq : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hQ]
          obtain ⟨hge, hle, hnv', hTeq⟩ := hT_on θ φ v hQ hv1 hv2
          have hfp_eq : f_p p = G (torusThickMap θ.1 φ.1 ((rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v)) := by
            rw [hfp_on p _ hzB hzeq.symm, hTeq]
          have hze := hFull_inj (hmem_Nfull θ φ hq _ (by rw [hnv']; exact hle))
            (hmem_Nfull θ₂ φ₂ hq₂ v₂.1 (by linarith)) (hfp_eq.symm.trans hE2.symm)
          have hveq : (rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v = v₂.1 := by
            have := congrArg r2bTorusUnpackV hze
            rwa [(hUnpack θ φ _ (by rw [hnv']; exact hle)).1, (hUnpack θ₂ φ₂ v₂.1 (by linarith)).1] at this
          have hrn_le1 : rNew (torusThickMap θ.1 φ.1 v) ≤ 1 := by rw [← hnv', hveq]; exact hv₂_le
          have hv_le1 : ‖v‖ ≤ 1 := hge.trans hrn_le1
          have hQ_ge : 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
            by_contra hlt; push Not at hlt
            exact hNoSeam p hpK.1 θ φ ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩ hq hlt hzeq.symm
          have hv_ge : r_lo ≤ ‖v‖ := by
            by_contra hlt; push Not at hlt
            exact hrlo_disj (θ, φ) hq v hlt (Or.inl ⟨p, hpK, hzeq.symm⟩)
          have hTf := hT_full θ φ v hQ_ge hv_ge (by linarith)
          rw [hTeq] at hTf
          have hv_eq2 : (rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v = ((1 + ε) / ‖v‖) • v := by
            have := congrArg r2bTorusUnpackV hTf
            have hns : ‖((1 + ε) / ‖v‖) • v‖ = 1 + ε := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), div_mul_cancel₀ _ (by linarith)]
            rwa [(hUnpack θ φ _ (by rw [hnv']; exact hle)).1, (hUnpack θ φ _ (by rw [hns]; linarith)).1] at this
          have : rNew (torusThickMap θ.1 φ.1 v) = 1 + ε := by
            rw [← hnv', hv_eq2, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          linarith
        · rw [hfp_out p fun hm => hB (Set.image_mono hWint_sub_B hm)] at hE2
          have hQ_ge : 1 / 16 + η_Q ≤ ‖θ₂.1 - torusBaseE0‖ ^ 2 + ‖φ₂.1 - torusBaseE0‖ ^ 2 := by
            by_contra hlt; push Not at hlt; exact hNoSeam p hpK.1 θ₂ φ₂ v₂ hq₂ hlt hE2.symm
          have hv_ge : r_lo ≤ ‖v₂.1‖ := by
            by_contra hlt; push Not at hlt; exact hrlo_disj (θ₂, φ₂) hq₂ v₂.1 hlt (Or.inl ⟨p, hpK, hE2.symm⟩)
          exact hB ⟨torusThickMap θ₂.1 φ₂.1 v₂.1,
            ⟨((θ₂, φ₂), v₂.1), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith, by linarith, by linarith⟩, rfl⟩, hE2⟩
    · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩; exact Set.disjoint_left.mp (hDp_d a) ha hK
  · rintro y hyf'; rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
    · by_cases hB : f p ∈ G '' B_tor
      · rcases hB with ⟨z, hzB, hzeq⟩; rw [hfp_on p z hzB hzeq.symm]
        exact hNtrim_shell ⟨_, hB_sub_Nt (hT_maps z hzB), rfl⟩
      · rw [hfp_out p fun hm => hB (Set.image_mono hWint_sub_B hm)]; exact hf_shell ⟨p, hpK.1, rfl⟩
    · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩; exact hDp_s a ha

end ParTorusWallGuardedPushDown

section WCoreHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smoothness of `W.wCore` on the open lift preimage containing `parabLens2D`. -/
lemma r2b_wCore_contMDiffOn {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    let U_f : Set (Euc 2) := (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
      Metric.thickening W.r_W parabLens4D
    IsOpen U_f ∧ parabLens2D ⊆ U_f ∧ ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore U_f := by
  have hlift_cd : ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const)
  refine ⟨Metric.isOpen_thickening.preimage hlift_cd.continuous, fun p hp =>
      Metric.self_subset_thickening W.hrW_pos parabLens4D (by
        refine ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩),
    W.contMDiffOn_Ψ.comp hlift_cd.contMDiff.contMDiffOn fun _ hz => hz⟩

/-- Boundary agreement `W.wCore p = Φ_col (0, p 0, p 1, 0)` on `parabLensBdry2D`. -/
lemma r2b_wCore_bdry_eq {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp : p ∈ parabLensBdry2D) :
    W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
  unfold FramedWhitneyDiscOnCollar4D.wCore
  rcases hp.2 with hlo | hhi
  · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
      ext i; fin_cases i <;> simp [parabSheetF, hlo]
    rw [h1]; exact W.eq_parabSheetF (p 0) 0 (by linarith [hp.1, W.hrtop_pos])
      (by simpa using div_pos W.hrtop_pos (by norm_num : (0 : ℝ) < 2))
  · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
      ext i; fin_cases i <;> simp [parabSheetG, hhi]
    rw [h1]; exact W.eq_parabSheetG 0 (p 0) (by linarith [hp.1, W.hrtop_pos])
      (by simpa using div_pos W.hrtop_pos (by norm_num : (0 : ℝ) < 2))

end WCoreHelpers

#print axioms r2b_chart_local_transv_cover
#print axioms r2b_torus_local_transv_cover
#print axioms r2b_parTorus_trimmed_pushdown_nobB
#print axioms r2b_wCore_contMDiffOn
#print axioms r2b_wCore_bdry_eq

end Poincare4DModern.Core
