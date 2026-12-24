import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_04_MultiPatchRealWallReframe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# SwBBPush Module 05: Pure-2D-Core Auto-Pullback, Global Ball Angle Lift, and Full-Contact-Segment `V3B` Bridge (`GPT-V3B-40`)

Directly discharges `GPT-V3B-40` (`#355`) and removes EVERY remaining 4D normal-bundle / pullback
/ orientation / angle hypothesis from `SwBBPush_03` and `SwBBPush_04`:

1. **`swBBPush05_exists_smooth_angle_lift_ball`**:
   On ANY ball `ball c R_out` (`0 < R_mid < R_out`) and ANY nonvanishing `C^∞` vector field
   `(p, q) : Euc 2 → ℝ × ℝ`, constructs an explicit finite-sum telescoping `arctan` `C^∞` angle
   lift `φ : Euc 2 → ℝ` on `ball c ((R_mid + R_out) / 2)` with `(cos (φ u), sin (φ u)) = (p u, q u) / ρ u`.
   Eliminates the constant-`φ₀` (`hw₀`) restriction on ARBITRARILY LARGE balls (including balls
   holding the entire contact segment `[-a_i, a_i]`!).
2. **`swBBPush05_auto_pullback_of_injOn`**:
   From ANY regular injective chart `(U_wall, F_wall)` (`ContMDiffOn ∞`, `Bijective fderiv`,
   `Set.InjOn F_wall U_wall`) matching ONLY the **2D core** `C.disc.extMap (u, 0)` on `ball c R_out`,
   automatically builds via the 4D `C^∞` Inverse Function Theorem (`ContDiffAt.to_localInverse`) a
   radius `r_G > 0`, pullback `G : Euc4 → Euc4` satisfying **`hG_eq` on the ENTIRE tube
   `ball c R_out' × ball 0 r_G`**, and constant orientation sign `sgn_n ∈ {1, -1}`!
3. **`swBBPush05_reframe_of_pure2DCore_injChart`**:
   Pre-rotates `C` by the global `C^∞` normal-bundle rotation `Rot (u, v) = (u, rotAngle2D (-ψ u) v)`
   (supported strictly inside `ball c R_out`, fixing `C.disc.core` and `‖u - c‖ ≥ R_out` verbatim)
   so `φ₀ = 0` holds globally on `closedBall c R_mid`, then applies compiled `SwBBPush_03`!
   **Caller supplies ZERO `G`, ZERO `r_G`, ZERO `sgn_n`, ZERO `φ₀`, ZERO `hw₀`!**
4. **`swBBPush05_affineRealWall_regular_embedding`** &
   **`swBBPush05_pure2DCore_realWall_to_prePuncture_v3b_base`**:
   Instantiates compiled `Sub24Seal_06.sub24Seal06_realWallChart_regular_embedding` on
   `swBBPush04AffineRealWall`, proving BOTH `GPT-V3B-40` obligations simultaneously on the same
   crossing (full-tube `hG_eq` AND contact-segment-enclosing radius `a_i < r_wall i`, with canonical
   admissible scales `s_r = 1 / (3 * r_wall)`, `s_w = 3 / (2 * r_wall)`, `R_mid = (7/6) * r_wall`,
   `R_out = (5/4) * r_wall`), and upgrades pure 2D-core agreement across `Fin m` disjoint patches
   directly into ALL THREE pre-reparam `SwAlphaBody_03` / `Sub24_07B` `V3B` base invariants!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma swBBPush05_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush05_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush05_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swBBPush05_fst p.1.1 p.2.1

private lemma swBBPush05_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swBBPush05_snd p.1.1 p.2.1

/-! ## Section 1: Global Telescoping `C^∞` Angle Lift on Any Ball `ball c R_out` -/

section SmoothAngleLift

private lemma swBBPush05_angle_step {α c₁ s₁ c₂ s₂ : ℝ}
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hcos : Real.cos α = c₁) (hsin : Real.sin α = s₁)
    (hdot : 0 < c₁ * c₂ + s₁ * s₂) :
    let d := c₁ * c₂ + s₁ * s₂
    let cr := c₁ * s₂ - s₁ * c₂
    Real.cos (α + Real.arctan (cr / d)) = c₂ ∧ Real.sin (α + Real.arctan (cr / d)) = s₂ := by
  intro d cr
  have hdcr : d ^ 2 + cr ^ 2 = 1 := by
    have hEq : d ^ 2 + cr ^ 2 = (c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by dsimp only [d, cr]; ring
    rw [hEq, h1, h2, mul_one]
  have hden : Real.sqrt (1 + (cr / d) ^ 2) = 1 / d := by
    have hEq : 1 + (cr / d) ^ 2 = 1 / d ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hdot.ne'), hdcr]
    rw [hEq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hdot.le]
  have hd0 : d ≠ 0 := hdot.ne'
  have hcos_at : Real.cos (Real.arctan (cr / d)) = d := by
    rw [Real.cos_arctan, hden, one_div_one_div]
  have hsin_at : Real.sin (Real.arctan (cr / d)) = cr := by
    rw [Real.sin_arctan, hden]
    have hcalc : cr / d / (1 / d) = cr := by field_simp [hd0]
    exact hcalc
  constructor
  · rw [Real.cos_add, hcos, hsin, hcos_at, hsin_at]
    dsimp only [d, cr]; linear_combination c₂ * h1
  · rw [Real.sin_add, hcos, hsin, hcos_at, hsin_at]
    dsimp only [d, cr]; linear_combination s₂ * h1

/-- **Global `C^∞` Angle Lift on Any Ball (`swBBPush05_exists_smooth_angle_lift_ball`)**:
For any `C^∞` nonvanishing `(p, q)` on `ball c R_out` and any `0 < R_mid < R_out`, produces a
`C^∞` angle function `φ : Euc 2 → ℝ` on `ball c ((R_mid + R_out) / 2)` satisfying
`cos (φ u) = p u / √(p u ^ 2 + q u ^ 2)` and `sin (φ u) = q u / √(p u ^ 2 + q u ^ 2)`. -/
theorem swBBPush05_exists_smooth_angle_lift_ball
    {c : Euc 2} {R_mid R_out : ℝ} (hRm0 : 0 < R_mid) (hRo : R_mid < R_out)
    {p q : Euc 2 → ℝ}
    (hp_cd : ContDiffOn ℝ ∞ p (Metric.ball c R_out))
    (hq_cd : ContDiffOn ℝ ∞ q (Metric.ball c R_out))
    (hpq : ∀ u ∈ Metric.ball c R_out, 0 < p u ^ 2 + q u ^ 2) :
    let R' := (R_mid + R_out) / 2
    ∃ φ : Euc 2 → ℝ,
      ContDiffOn ℝ ∞ φ (Metric.ball c R') ∧
      ∀ u ∈ Metric.ball c R',
        Real.cos (φ u) = p u / Real.sqrt (p u ^ 2 + q u ^ 2) ∧
        Real.sin (φ u) = q u / Real.sqrt (p u ^ 2 + q u ^ 2) := by
  intro R'
  have hR'0 : 0 < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < R_out := by dsimp only [R']; linarith
  let ρ : Euc 2 → ℝ := fun u => Real.sqrt (p u ^ 2 + q u ^ 2)
  let cx : Euc 2 → ℝ := fun u => p u / ρ u
  let sx : Euc 2 → ℝ := fun u => q u / ρ u
  have hρ_pos : ∀ u ∈ Metric.ball c R_out, 0 < ρ u := fun u hu => Real.sqrt_pos.mpr (hpq u hu)
  have hρ_cd : ContDiffOn ℝ ∞ ρ (Metric.ball c R_out) :=
    ((hp_cd.pow 2).add (hq_cd.pow 2)).sqrt fun u hu => (hpq u hu).ne'
  have hcx_cd : ContDiffOn ℝ ∞ cx (Metric.ball c R_out) :=
    hp_cd.div hρ_cd fun u hu => (hρ_pos u hu).ne'
  have hsx_cd : ContDiffOn ℝ ∞ sx (Metric.ball c R_out) :=
    hq_cd.div hρ_cd fun u hu => (hρ_pos u hu).ne'
  have hunit : ∀ u ∈ Metric.ball c R_out, cx u ^ 2 + sx u ^ 2 = 1 := fun u hu => by
    dsimp only [cx, sx, ρ]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (hpq u hu).le, div_self (hpq u hu).ne']
  -- Uniform continuity on compact `K := closedBall c R' ⊂ ball c R_out`:
  let K : Set (Euc 2) := Metric.closedBall c R'
  have hK_sub : K ⊆ Metric.ball c R_out := Metric.closedBall_subset_ball hR'_lt
  let hvec : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![cx u, sx u]
  have hh_cont : ContinuousOn hvec K := by
    have hcd : ContDiffOn ℝ ∞ hvec (Metric.ball c R_out) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact hcx_cd
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hsx_cd
    exact hcd.continuousOn.mono hK_sub
  have hh_uc : UniformContinuousOn hvec K :=
    (isCompact_closedBall c R').uniformContinuousOn_of_continuous hh_cont
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp hh_uc 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R' / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : R' / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : R' / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
    have h2 := (div_lt_iff₀ hδ0).mp h1
    linarith
  let seg : ℕ → Euc 2 → Euc 2 := fun k u => c + ((k : ℝ) / (N : ℝ)) • (u - c)
  have hseg_K : ∀ k ≤ N, ∀ u ∈ K, seg k u ∈ K := fun k hk u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    change ‖c + ((k : ℝ) / (N : ℝ)) • (u - c) - c‖ ≤ R'
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    nlinarith [norm_nonneg (u - c)]
  have hseg_dot : ∀ k < N, ∀ u ∈ K,
      0 < cx (seg k u) * cx (seg (k + 1) u) + sx (seg k u) * sx (seg (k + 1) u) := by
    intro k hk u hu
    have hu1 : seg k u ∈ K := hseg_K k hk.le u hu
    have hu2 : seg (k + 1) u ∈ K := hseg_K (k + 1) hk u hu
    have hdist : dist (seg k u) (seg (k + 1) u) < δ := by
      rw [dist_eq_norm]
      have hsub : seg k u - seg (k + 1) u = (-(1 / (N : ℝ))) • (u - c) := by
        dsimp only [seg]
        have h1 : ((k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) := by
          push_cast; ring
        rw [add_sub_add_left_eq_sub, ← sub_smul, h1]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
      have huR' : ‖u - c‖ ≤ R' := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hu
      have hle : (1 / (N : ℝ)) * ‖u - c‖ ≤ R' / (N : ℝ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right huR' hN_pos.le
      exact lt_of_le_of_lt hle hstep_lt
    have hnorm_lt : ‖hvec (seg k u) - hvec (seg (k + 1) u)‖ < 1 := by
      simpa [dist_eq_norm] using hδ (seg k u) hu1 (seg (k + 1) u) hu2 hdist
    have hsq : ‖hvec (seg k u) - hvec (seg (k + 1) u)‖ ^ 2 =
        2 - 2 * (cx (seg k u) * cx (seg (k + 1) u) + sx (seg k u) * sx (seg (k + 1) u)) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [hvec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      linear_combination hunit (seg k u) (hK_sub hu1) + hunit (seg (k + 1) u) (hK_sub hu2)
    have hlt1 : ‖hvec (seg k u) - hvec (seg (k + 1) u)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (hvec (seg k u) - hvec (seg (k + 1) u))]
    linarith
  obtain ⟨φ_c, hcos_c, hsin_c⟩ :=
    swBBPush03_exists_angle_of_unit (hunit c (Metric.mem_ball_self (hRm0.trans hRo)))
  let stepAng : ℕ → Euc 2 → ℝ := fun k u =>
    Real.arctan ((cx (seg k u) * sx (seg (k + 1) u) - sx (seg k u) * cx (seg (k + 1) u)) /
      (cx (seg k u) * cx (seg (k + 1) u) + sx (seg k u) * sx (seg (k + 1) u)))
  let φ : Euc 2 → ℝ := fun u => φ_c + ∑ k ∈ Finset.range N, stepAng k u
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball c R') := by
    refine contDiffOn_const.add (ContDiffOn.sum fun k hk => ?_)
    have hkN : k < N := Finset.mem_range.mp hk
    have hseg_cd : ∀ j : ℕ, ContDiff ℝ ∞ (seg j) := fun j =>
      contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul ((j : ℝ) / (N : ℝ)))
    have hmap : ∀ j ≤ N, ∀ u ∈ Metric.ball c R', seg j u ∈ Metric.ball c R_out := fun j hj u hu =>
      hK_sub (hseg_K j hj u (Metric.ball_subset_closedBall hu))
    have hc1 := hcx_cd.comp (hseg_cd k).contDiffOn (hmap k hkN.le)
    have hs1 := hsx_cd.comp (hseg_cd k).contDiffOn (hmap k hkN.le)
    have hc2 := hcx_cd.comp (hseg_cd (k + 1)).contDiffOn (hmap (k + 1) hkN)
    have hs2 := hsx_cd.comp (hseg_cd (k + 1)).contDiffOn (hmap (k + 1) hkN)
    exact Real.contDiff_arctan.comp_contDiffOn
      (((hc1.mul hs2).sub (hs1.mul hc2)).div ((hc1.mul hc2).add (hs1.mul hs2))
        fun u hu => (hseg_dot k hkN u (Metric.ball_subset_closedBall hu)).ne')
  refine ⟨φ, hφ_cd, fun u hu => ?_⟩
  have huK : u ∈ K := Metric.ball_subset_closedBall hu
  have htel : ∀ m ≤ N,
      Real.cos (φ_c + ∑ k ∈ Finset.range m, stepAng k u) = cx (seg m u) ∧
      Real.sin (φ_c + ∑ k ∈ Finset.range m, stepAng k u) = sx (seg m u) := by
    intro m
    induction m with
    | zero =>
      intro _; simpa [seg] using ⟨hcos_c, hsin_c⟩
    | succ m ih =>
      intro hm
      obtain ⟨hc_m, hs_m⟩ := ih (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ, ← add_assoc]
      exact swBBPush05_angle_step
        (hunit (seg m u) (hK_sub (hseg_K m (Nat.le_of_succ_le hm) u huK)))
        (hunit (seg (m + 1) u) (hK_sub (hseg_K (m + 1) hm u huK)))
        hc_m hs_m (hseg_dot m hm u huK)
  have hsegN : seg N u = u := by
    dsimp only [seg]; rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
  simpa [φ, hsegN, cx, sx, ρ] using htel N (le_refl N)

end SmoothAngleLift

/-! ## Section 2: Automatic 4D IFT Pullback (`swBBPush05_auto_pullback_of_injOn`) -/

section AutoPullbackIFT

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Automatic 4D IFT Local Pullback (`swBBPush05_auto_pullback_of_injOn`)**:
Given ANY `C : SmoothCap4D b`, ANY regular injective chart `(U_wall, F_wall)`, and **PURE 2D CORE
AGREEMENT ONLY** on `ball c R_out` (`F_wall (u, 0) = C.disc.extMap (u, 0)`), automatically constructs
on `ball c R_out'` (for ANY `R_mid < R_out' < R_out`) a radius `r_G > 0`, a `C^∞` pullback `G`
satisfying **`hG_eq` on the ENTIRE tube `{‖u - c‖ < R_out' ∧ ‖w‖ < r_G}`**, and a constant
orientation sign `sgn_n ∈ {1, -1}`! -/
theorem swBBPush05_auto_pullback_of_injOn
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {c : Euc 2} {R_mid R_out : ℝ} (hRm0 : 0 < R_mid) (hRo : R_mid < R_out)
    (hRout_lt1 : ‖c‖ + R_out < 1)
    {U_wall : Set Euc4} {F_wall : Euc4 → M}
    (hUw_open : IsOpen U_wall)
    (hFw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_wall U_wall)
    (hFw_bij : ∀ z ∈ U_wall, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall z) ∘ F_wall) z))
    (hFw_inj : Set.InjOn F_wall U_wall)
    (hcore_in : ∀ u : Euc 2, ‖u - c‖ < R_out → euc2ProdToEuc4 (u, 0) ∈ U_wall)
    (hcore_eq : ∀ u : Euc 2, ‖u - c‖ < R_out →
      F_wall (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0))) :
    let R_out' := (R_mid + R_out) / 2
    ∃ (r_G : ℝ) (G : Euc4 → Euc4) (sgn_n : ℝ),
      0 < r_G ∧
      ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out' ∧ ‖euc4SndCLM z‖ < r_G} ∧
      (∀ z, ‖euc4FstCLM z - c‖ < R_out' → ‖euc4SndCLM z‖ < r_G → G z ∈ U_wall) ∧
      (∀ z, ‖euc4FstCLM z - c‖ < R_out' → ‖euc4SndCLM z‖ < r_G → F_wall (G z) = C.disc.extMap z) ∧
      (∀ u : Euc 2, ‖u - c‖ < R_out' → G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (sgn_n = 1 ∨ sgn_n = -1) ∧
      (∀ u : Euc 2, ‖u - c‖ < R_out' →
        0 < sgn_n * swBBPush03Det2 (swBBPush03NormJac G u)) := by
  intro R_out'
  have hRo'_pos : 0 < R_out' := by dsimp only [R_out']; linarith
  have hRo'_lt : R_out' < R_out := by dsimp only [R_out']; linarith
  let V_wall : Set M := F_wall '' U_wall
  have hVw_open : IsOpen V_wall :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUw_open hFw_cd hFw_bij hUw_open Subset.rfl
  let invF : M → Euc4 := Function.invFunOn F_wall U_wall
  have hinv_mem : ∀ y ∈ V_wall, invF y ∈ U_wall := fun y hy => Function.invFunOn_mem hy
  have hinv_right : ∀ y ∈ V_wall, F_wall (invF y) = y := fun y hy => Function.invFunOn_eq hy
  have hinv_left : ∀ w ∈ U_wall, invF (F_wall w) = w := fun w hw =>
    hFw_inj (hinv_mem _ ⟨w, hw, rfl⟩) hw (hinv_right _ ⟨w, hw, rfl⟩)
  let G : Euc4 → Euc4 := invF ∘ C.disc.extMap
  -- Compact core `closedBall c R_out' × {0}` maps into open `V_wall`, yielding uniform `r_G > 0`!
  let K_core : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' Metric.closedBall c R_out'
  have hK_cpt : IsCompact K_core :=
    (isCompact_closedBall c R_out').image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hPre_open : IsOpen (C.disc.extMap ⁻¹' V_wall) :=
    hVw_open.preimage C.disc.contMDiff_extMap.continuous
  have hK_sub : K_core ⊆ C.disc.extMap ⁻¹' V_wall := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_lt : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hRo'_lt
    change C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_wall
    rw [← hcore_eq u hu_lt]
    exact ⟨euc2ProdToEuc4 (u, 0), hcore_in u hu_lt, rfl⟩
  obtain ⟨r_G, hrG0, hrG_sub⟩ := hK_cpt.exists_thickening_subset_open hPre_open hK_sub
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out' ∧ ‖euc4SndCLM z‖ < r_G}
  have hUdom_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUdom_maps : ∀ z ∈ U_dom, C.disc.extMap z ∈ V_wall := fun z hz => by
    apply hrG_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (euc4FstCLM z, 0),
      ⟨euc4FstCLM z, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.1.le), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - euc2ProdToEuc4 (euc4FstCLM z, 0) = euc2ProdToEuc4 (0, euc4SndCLM z) := by
      ext k; fin_cases k <;>
        simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod,
          mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
          mkEuc2_apply_0, mkEuc2_apply_1]
    rw [hsub]
    have hn : ‖euc2ProdToEuc4 (0, euc4SndCLM z)‖ = ‖euc4SndCLM z‖ := by
      have hsq : ‖euc2ProdToEuc4 (0, euc4SndCLM z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, euc4SndCLM z)), norm_nonneg (euc4SndCLM z)]
    rw [hn]; exact hz.2
  have hG_maps : ∀ z, ‖euc4FstCLM z - c‖ < R_out' → ‖euc4SndCLM z‖ < r_G → G z ∈ U_wall :=
    fun z hu hw => hinv_mem _ (hUdom_maps z ⟨hu, hw⟩)
  have hG_eq : ∀ z, ‖euc4FstCLM z - c‖ < R_out' → ‖euc4SndCLM z‖ < r_G →
      F_wall (G z) = C.disc.extMap z :=
    fun z hu hw => hinv_right _ (hUdom_maps z ⟨hu, hw⟩)
  have hG_core : ∀ u : Euc 2, ‖u - c‖ < R_out' →
      G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u hu => by
    dsimp only [G, Function.comp]
    rw [← hcore_eq u (hu.trans hRo'_lt)]
    exact hinv_left _ (hcore_in u (hu.trans hRo'_lt))
  -- Prove `ContDiffOn ℝ ∞ G U_dom` via 4D `ContDiffAt.to_localInverse`!
  have hG_cd : ContDiffOn ℝ ∞ G U_dom := by
    intro z₀ hz₀
    let w₀ : Euc4 := G z₀
    have hw₀ : w₀ ∈ U_wall := hG_maps z₀ hz₀.1 hz₀.2
    have hFw₀ : F_wall w₀ = C.disc.extMap z₀ := hG_eq z₀ hz₀.1 hz₀.2
    let e := chartAt Euc4 (F_wall w₀)
    let Ω₁ : Set Euc4 := U_wall ∩ F_wall ⁻¹' e.source
    have hΩ₁_open : IsOpen Ω₁ := hFw_cd.continuousOn.isOpen_inter_preimage hUw_open e.open_source
    have hw₀_Ω₁ : w₀ ∈ Ω₁ := ⟨hw₀, mem_chart_source Euc4 (F_wall w₀)⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (e ∘ F_wall) Ω₁ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_wall w₀))).comp
          (hFw_cd.mono inter_subset_left) fun _ hz => hz.2)
    have hcomp_at : ContDiffAt ℝ ∞ (e ∘ F_wall) w₀ := hcomp_cd.contDiffAt (hΩ₁_open.mem_nhds hw₀_Ω₁)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F_wall) w₀).toLinearMap (hFw_bij w₀ hw₀)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ F_wall) (L : Euc4 →L[ℝ] Euc4) w₀ := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F_wall) w₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ F_wall) hfd (by simp)
    have hloc_cd : ContDiffAt ℝ ∞ (hcomp_at.localInverse hfd (by simp)) (e (F_wall w₀)) :=
      hcomp_at.to_localInverse hfd (by simp)
    have hC_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_wall w₀))).contMDiffAt
          (e.open_source.mem_nhds (by rw [← hFw₀]; exact mem_chart_source Euc4 (F_wall w₀)))).comp z₀
          C.disc.contMDiff_extMap.contMDiffAt)
    have hVloc_open : IsOpen (F_wall '' (ph.source ∩ Ω₁)) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv hUw_open hFw_cd hFw_bij
        (ph.open_source.inter hΩ₁_open) (inter_subset_right.trans inter_subset_left)
    have hWz_nhds : C.disc.extMap ⁻¹' (F_wall '' (ph.source ∩ Ω₁)) ∈ 𝓝 z₀ :=
      (hVloc_open.preimage C.disc.contMDiff_extMap.continuous).mem_nhds
        (show C.disc.extMap z₀ ∈ F_wall '' (ph.source ∩ Ω₁) by
          rw [← hFw₀]
          exact ⟨w₀, ⟨hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp), hw₀_Ω₁⟩, rfl⟩)
    have hEv : G =ᶠ[𝓝 z₀] (hcomp_at.localInverse hfd (by simp)) ∘ (e ∘ C.disc.extMap) := by
      filter_upwards [hWz_nhds] with z hz
      rcases hz with ⟨w, ⟨hw_src, hw_Ω₁⟩, hEq⟩
      change invF (C.disc.extMap z) = ph.symm (e (C.disc.extMap z))
      rw [← hEq, hinv_left w hw_Ω₁.1]
      exact (ph.left_inv hw_src).symm
    have hcomp_loc : ContDiffAt ℝ ∞ ((hcomp_at.localInverse hfd (by simp)) ∘ (e ∘ C.disc.extMap)) z₀ := by
      have h1 : ContDiffAt ℝ ∞ (hcomp_at.localInverse hfd (by simp)) ((e ∘ C.disc.extMap) z₀) := by
        simpa [Function.comp, hFw₀] using hloc_cd
      exact h1.comp z₀ hC_cd
    exact (hcomp_loc.congr_of_eventuallyEq hEv).contDiffWithinAt
  -- Prove `Bijective (fderiv ℝ G (u, 0))` along the core → auto `sgn_n` via `SwBBPush_04`!
  have hG_bij_core : ∀ u : Euc 2, ‖u - c‖ < R_out' →
      Function.Bijective (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    have hu_lt1 : ‖u‖ < 1 := by
      have h1 := norm_add_le (u - c) c; rw [sub_add_cancel] at h1; linarith
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
    let p0 : StandardHandle := (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    let z0 : Euc4 := euc2ProdToEuc4 (u, 0)
    have hz0_dom : z0 ∈ U_dom :=
      ⟨by rw [swBBPush05_fst]; exact hu, by rw [swBBPush05_snd, norm_zero]; exact hrG0⟩
    have hz0_uw : z0 ∈ U_wall := hcore_in u (hu.trans hRo'_lt)
    let e := chartAt Euc4 (C.disc.extMap z0)
    have hEv : ((e ∘ F_wall) ∘ G) =ᶠ[𝓝 z0] (e ∘ C.disc.extMap) :=
      Filter.eventually_of_mem (hUdom_open.mem_nhds hz0_dom) fun z hz => by
        change e (F_wall (G z)) = e (C.disc.extMap z); rw [hG_eq z hz.1 hz.2]
    have hG_diff : DifferentiableAt ℝ G z0 :=
      (hG_cd.contDiffAt (hUdom_open.mem_nhds hz0_dom)).differentiableAt (by simp)
    have hGz0 : G z0 = z0 := hG_core u hu
    have hFw_z0 : F_wall z0 = C.disc.extMap z0 := hcore_eq u (hu.trans hRo'_lt)
    have hFw_diff : DifferentiableAt ℝ (e ∘ F_wall) (G z0) := by
      rw [hGz0]
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.extMap z0))).contMDiffAt
          (e.open_source.mem_nhds (by rw [hFw_z0]; exact mem_chart_source Euc4 (C.disc.extMap z0)))).comp z0
          (hFw_cd.contMDiffAt (hUw_open.mem_nhds hz0_uw)))).differentiableAt (by simp)
    have hcomp_fd : (fderiv ℝ (e ∘ F_wall) (G z0)).comp (fderiv ℝ G z0) =
        fderiv ℝ (e ∘ C.disc.extMap) z0 := by
      rw [← fderiv_comp z0 hFw_diff hG_diff]
      exact hEv.fderiv_eq
    have hinj : Function.Injective (fderiv ℝ G z0) := fun v₁ v₂ hEq => by
      have hC_bij := C.bij_fderiv p0
      have h1 : (fderiv ℝ (e ∘ C.disc.extMap) z0) v₁ = (fderiv ℝ (e ∘ C.disc.extMap) z0) v₂ := by
        rw [← hcomp_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hEq]
      exact hC_bij.1 h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨sgn_n, hsgn, hdet⟩ := swBBPush04_auto_sgn hRo'_pos hrG0 hG_cd hG_core hG_bij_core
  exact ⟨r_G, G, sgn_n, hrG0, hG_cd, hG_maps, hG_eq, hG_core, hsgn, hdet⟩

end AutoPullbackIFT

/-! ## Section 3: Pure-2D-Core Single-Patch & Multi-Patch Re-Framing (Zero `G`, Zero `sgn_n`, Zero `φ₀`!) -/

section Pure2DCoreReframe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swBBPush05Rot4D (ψ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, rotAngle2D (ψ (euc4FstCLM z)) (euc4SndCLM z))

private lemma swBBPush05Rot4D_contDiff {ψ : Euc 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (swBBPush05Rot4D ψ) := by
  have hcoord (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    (EuclideanSpace.proj k : Euc4 →L[ℝ] ℝ).contDiff
  have hψz : ContDiff ℝ ∞ (fun z : Euc4 => ψ (euc4FstCLM z)) := hψ.comp euc4FstCLM.contDiff
  have hcos : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (ψ (euc4FstCLM z))) := Real.contDiff_cos.comp hψz
  have hsin : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (ψ (euc4FstCLM z))) := Real.contDiff_sin.comp hψz
  have hEq : swBBPush05Rot4D ψ = fun z =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1,
        Real.cos (ψ (euc4FstCLM z)) * z 2 - Real.sin (ψ (euc4FstCLM z)) * z 3,
        Real.sin (ψ (euc4FstCLM z)) * z 2 + Real.cos (ψ (euc4FstCLM z)) * z 3] := by
    funext z; ext k; fin_cases k <;>
      simp [swBBPush05Rot4D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, rotAngle2D,
        mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
        mkEuc2_apply_0, mkEuc2_apply_1]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using hcoord 0
  · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using hcoord 1
  · simpa only [Fin.reduceFinMk, Matrix.cons_val] using
      (hcos.mul (hcoord 2)).sub (hsin.mul (hcoord 3))
  · simpa only [Fin.reduceFinMk, Matrix.cons_val] using
      (hsin.mul (hcoord 2)).add (hcos.mul (hcoord 3))

private lemma swBBPush05Rot4D_zero (ψ : Euc 2 → ℝ) (u : Euc 2) :
    swBBPush05Rot4D ψ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
  unfold swBBPush05Rot4D; rw [swBBPush05_fst, swBBPush05_snd]
  congr 1; exact Prod.ext rfl (by ext i; fin_cases i <;> simp [rotAngle2D])

private lemma swBBPush05Rot4D_inv (ψ : Euc 2 → ℝ) (z : Euc4) :
    swBBPush05Rot4D (fun u => -ψ u) (swBBPush05Rot4D ψ z) = z := by
  unfold swBBPush05Rot4D
  rw [swBBPush05_fst, swBBPush05_snd]
  have hadd : rotAngle2D (-ψ (euc4FstCLM z)) (rotAngle2D (ψ (euc4FstCLM z)) (euc4SndCLM z)) =
      euc4SndCLM z := by
    ext i; fin_cases i
    · change Real.cos (-ψ _) * (Real.cos (ψ _) * euc4SndCLM z 0 - Real.sin (ψ _) * euc4SndCLM z 1) -
          Real.sin (-ψ _) * (Real.sin (ψ _) * euc4SndCLM z 0 + Real.cos (ψ _) * euc4SndCLM z 1) =
          euc4SndCLM z 0
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination euc4SndCLM z 0 * Real.cos_sq_add_sin_sq (ψ (euc4FstCLM z))
    · change Real.sin (-ψ _) * (Real.cos (ψ _) * euc4SndCLM z 0 - Real.sin (ψ _) * euc4SndCLM z 1) +
          Real.cos (-ψ _) * (Real.sin (ψ _) * euc4SndCLM z 0 + Real.cos (ψ _) * euc4SndCLM z 1) =
          euc4SndCLM z 1
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination euc4SndCLM z 1 * Real.cos_sq_add_sin_sq (ψ (euc4FstCLM z))
  rw [hadd]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma swBBPush05_normJac_rot {c : Euc 2} {R_out r_G : ℝ} (hrG : 0 < r_G)
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    {ψ : Euc 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {u : Euc 2} (hu : ‖u - c‖ < R_out) :
    let G₁ := G ∘ swBBPush05Rot4D (fun x => -ψ x)
    let A := swBBPush03NormJac G u
    swBBPush03NormJac G₁ u 0 0 = A 0 0 * Real.cos (ψ u) - A 0 1 * Real.sin (ψ u) ∧
    swBBPush03NormJac G₁ u 0 1 = A 0 0 * Real.sin (ψ u) + A 0 1 * Real.cos (ψ u) ∧
    swBBPush03NormJac G₁ u 1 0 = A 1 0 * Real.cos (ψ u) - A 1 1 * Real.sin (ψ u) ∧
    swBBPush03NormJac G₁ u 1 1 = A 1 0 * Real.sin (ψ u) + A 1 1 * Real.cos (ψ u) := by
  intro G₁ A
  let R := swBBPush05Rot4D (fun x => -ψ x)
  have hR_cd : ContDiff ℝ ∞ R := swBBPush05Rot4D_contDiff hψ.neg
  have hR0 : R (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) :=
    swBBPush05Rot4D_zero (fun x => -ψ x) u
  have hU_open : IsOpen {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hG_diff : DifferentiableAt ℝ G (R (euc2ProdToEuc4 (u, 0))) := by
    rw [hR0]
    exact (hG_cd.contDiffAt (hU_open.mem_nhds
      ⟨by rw [swBBPush05_fst]; exact hu, by rw [swBBPush05_snd, norm_zero]; exact hrG⟩)).differentiableAt (by simp)
  have hR_diff : DifferentiableAt ℝ R (euc2ProdToEuc4 (u, 0)) := hR_cd.differentiable (by simp) _
  have hfc : fderiv ℝ G₁ (euc2ProdToEuc4 (u, 0)) =
      (fderiv ℝ G (euc2ProdToEuc4 (u, 0))).comp (fderiv ℝ R (euc2ProdToEuc4 (u, 0))) := by
    dsimp only [G₁]; rw [fderiv_comp _ hG_diff hR_diff, hR0]
  have hRw : ∀ w : Euc 2, fderiv ℝ R (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w)) =
      euc2ProdToEuc4 (0, rotAngle2D (-ψ u) w) := by
    intro w
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, w)
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (0, w)) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
    have hγ0 : γ 0 = euc2ProdToEuc4 (u, 0) := by simp [γ]
    have hRγ : (R ∘ γ) = fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, rotAngle2D (-ψ u) w) := by
      funext t
      have hγt : γ t = euc2ProdToEuc4 (u, t • w) := by ext k; fin_cases k <;> simp [γ, euc2ProdToEuc4]
      change R (γ t) = _; rw [hγt]
      unfold R swBBPush05Rot4D; rw [swBBPush05_fst, swBBPush05_snd]
      ext k; fin_cases k <;> (simp [euc2ProdToEuc4, rotAngle2D]; try ring)
    have hd1 : HasDerivAt (R ∘ γ) (fderiv ℝ R (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w))) (0 : ℝ) :=
      (by rw [hγ0]; exact hR_diff.hasFDerivAt : HasFDerivAt R _ (γ 0)).comp_hasDerivAt (0 : ℝ) hγ_d
    have hd2 : HasDerivAt (R ∘ γ) (euc2ProdToEuc4 (0, rotAngle2D (-ψ u) w)) (0 : ℝ) := by
      rw [hRγ]; exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
    exact hd1.unique hd2
  have hbasis0 : euc2ProdToEuc4 (0, rotAngle2D (-ψ u) (EuclideanSpace.single 0 (1 : ℝ))) =
      Real.cos (ψ u) • euc2ProdToEuc4 (0, EuclideanSpace.single 0 (1 : ℝ)) +
      (-Real.sin (ψ u)) • euc2ProdToEuc4 (0, EuclideanSpace.single 1 (1 : ℝ)) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4, rotAngle2D, EuclideanSpace.single, Real.cos_neg, Real.sin_neg]
  have hbasis1 : euc2ProdToEuc4 (0, rotAngle2D (-ψ u) (EuclideanSpace.single 1 (1 : ℝ))) =
      Real.sin (ψ u) • euc2ProdToEuc4 (0, EuclideanSpace.single 0 (1 : ℝ)) +
      Real.cos (ψ u) • euc2ProdToEuc4 (0, EuclideanSpace.single 1 (1 : ℝ)) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4, rotAngle2D, EuclideanSpace.single, Real.cos_neg, Real.sin_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold swBBPush03NormJac; rw [hfc, ContinuousLinearMap.comp_apply, hRw, hbasis0]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp only [A, swBBPush03NormJac]; ring
  · unfold swBBPush03NormJac; rw [hfc, ContinuousLinearMap.comp_apply, hRw, hbasis1]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp only [A, swBBPush03NormJac]; ring
  · unfold swBBPush03NormJac; rw [hfc, ContinuousLinearMap.comp_apply, hRw, hbasis0]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp only [A, swBBPush03NormJac]; ring
  · unfold swBBPush03NormJac; rw [hfc, ContinuousLinearMap.comp_apply, hRw, hbasis1]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp only [A, swBBPush03NormJac]; ring

/-- **PURE-2D-CORE SINGLE-PATCH RE-FRAMING (`swBBPush05_reframe_of_pure2DCore_injChart`)**:
Given ONLY `C : SmoothCap4D b` (`IsClosed K`), an injective regular chart `(U_wall, F_wall)`,
**pure 2D-core agreement** on `ball c R_out`, and closed `wall` disjoint from the collar 2D core:
automatically constructs `G`, `sgn_n ∈ {1, -1}`, global ball angle lift `φ`, normal rotation, and
a new `C' : SmoothCap4D b` matching `F_wall` on `closedBall c D × ClosedD2`, clearing `wall` on
`closedBall c R_mid \ ball c D × ClosedD2`, preserving `C.disc.core` verbatim, and agreeing with
`C.disc.extMap (u, ρ u • w)` for ALL `R_out ≤ ‖u - c‖` (and rotated-scaled inside `R_mid ≤ ‖u - c‖`)! -/
theorem swBBPush05_reframe_of_pure2DCore_injChart
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {c : Euc 2} {D R_mid R_out R_bdy : ℝ}
    (hD0 : 0 < D) (hDR : D < R_mid) (hRo : R_mid < R_out)
    (hR_in : ‖c‖ + R_out < R_bdy) (hRb1 : R_bdy < 1)
    {U_wall : Set Euc4} {F_wall : Euc4 → M}
    (hUw_open : IsOpen U_wall)
    (hFw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_wall U_wall)
    (hFw_bij : ∀ z ∈ U_wall, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall z) ∘ F_wall) z))
    (hFw_inj : Set.InjOn F_wall U_wall)
    (hcore_in : ∀ u : Euc 2, ‖u - c‖ < R_out → euc2ProdToEuc4 (u, 0) ∈ U_wall)
    (hcore_eq : ∀ u : Euc 2, ‖u - c‖ < R_out →
      F_wall (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    {wall : Set M} (hwall_cl : IsClosed wall)
    (hwall_collar : ∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (sgn_n ε : ℝ) (ρ : Euc 2 → ℝ),
      (sgn_n = 1 ∨ sgn_n = -1) ∧ 0 < ε ∧ ε ≤ 1 ∧
      ContDiff ℝ ∞ ρ ∧
      (∀ u : Euc 2, ε ≤ ρ u ∧ ρ u ≤ 1) ∧
      (∀ u : Euc 2, R_bdy ≤ ‖u‖ → ρ u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![sgn_n * (ε * v.1 0), ε * v.1 1]))) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ u : ClosedD2, R_mid ≤ ‖u.1 - c‖ → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, R_out ≤ ‖euc4FstCLM z - c‖ →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z))) := by
  have hRm0 : 0 < R_mid := hD0.trans hDR
  obtain ⟨r_G, G, sgn_n, hrG0, hG_cd, hG_maps, hG_eq, hG_core, hsgn, hdet⟩ :=
    swBBPush05_auto_pullback_of_injOn C hRm0 hRo (hR_in.trans hRb1)
      hUw_open hFw_cd hFw_bij hFw_inj hcore_in hcore_eq
  let R₁ : ℝ := (R_mid + R_out) / 2
  have hRmR₁ : R_mid < R₁ := by dsimp only [R₁]; linarith
  have hR₁Ro : R₁ < R_out := by dsimp only [R₁]; linarith
  -- Global `C^∞` angle lift `φ` for `A_pos = diag(sgn_n, 1) · NormJac G` on `ball c R₂`:
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R₁ ∧ ‖euc4SndCLM z‖ < r_G}
  have hUdom_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hA_cd : ∀ i j, ContDiffOn ℝ ∞ (fun u => swBBPush03NormJac G u i j) (Metric.ball c R₁) :=
    swBBPush03_normJac_contDiffOn hUdom_open hG_cd fun u hu =>
      ⟨by rw [swBBPush05_fst]; simpa [Metric.mem_ball, dist_eq_norm] using hu,
       by rw [swBBPush05_snd, norm_zero]; exact hrG0⟩
  let p_fn : Euc 2 → ℝ := fun u => sgn_n * swBBPush03NormJac G u 0 0 + swBBPush03NormJac G u 1 1
  let q_fn : Euc 2 → ℝ := fun u => swBBPush03NormJac G u 1 0 - sgn_n * swBBPush03NormJac G u 0 1
  have hp_cd : ContDiffOn ℝ ∞ p_fn (Metric.ball c R₁) :=
    (contDiffOn_const.mul (hA_cd 0 0)).add (hA_cd 1 1)
  have hq_cd : ContDiffOn ℝ ∞ q_fn (Metric.ball c R₁) :=
    (hA_cd 1 0).sub (contDiffOn_const.mul (hA_cd 0 1))
  have hpq : ∀ u ∈ Metric.ball c R₁, 0 < p_fn u ^ 2 + q_fn u ^ 2 := fun u hu => by
    have hu' : ‖u - c‖ < R₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    let M : Fin 2 → Fin 2 → ℝ := fun i j => match i with
      | 0 => sgn_n * swBBPush03NormJac G u 0 j
      | 1 => swBBPush03NormJac G u 1 j
    have hM_det : 0 < swBBPush03Det2 M := by
      have hEq : swBBPush03Det2 M = sgn_n * swBBPush03Det2 (swBBPush03NormJac G u) := by
        dsimp only [swBBPush03Det2, M]; ring
      rw [hEq]; exact hdet u hu'
    exact swBBPush03_polar_pq_pos hM_det
  obtain ⟨φ, hφ_cd, hφ_eq⟩ := swBBPush05_exists_smooth_angle_lift_ball hRm0 hRmR₁ hp_cd hq_cd hpq
  let R₂ : ℝ := (R_mid + R₁) / 2
  let R_m' : ℝ := (R_mid + R₂) / 2
  let R_c' : ℝ := (R_m' + R₂) / 2
  have hRm_m' : R_mid < R_m' := by dsimp only [R_m', R₂, R₁]; linarith
  have hm'_c' : R_m' < R_c' := by dsimp only [R_c', R_m', R₂, R₁]; linarith
  have hc'_R₂ : R_c' < R₂ := by dsimp only [R_c', R_m', R₂, R₁]; linarith
  have hR₂_R₁ : R₂ < R₁ := by dsimp only [R₂, R₁]; linarith
  -- Global `C^∞` cutoff angle `ψ` equal to `φ` on `closedBall c R_m'` and `0` on `R_c' ≤ ‖u - c‖`:
  let ψ : Euc 2 → ℝ := fun u =>
    if ‖u - c‖ < R₂ then swBBPush03RadCut R_m' R_c' (u - c) * φ u else 0
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : ‖u - c‖ < R₂
    · have hEv : ψ =ᶠ[𝓝 u] (fun x => swBBPush03RadCut R_m' R_c' (x - c) * φ x) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hu))
          fun x hx => by
            have hx' : ‖x - c‖ < R₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            simp [ψ, hx']
      have hprod : ContDiffOn ℝ ∞ (fun x => swBBPush03RadCut R_m' R_c' (x - c) * φ x) (Metric.ball c R₂) :=
        ((swBBPush03RadCut_contDiff R_m' R_c').comp (contDiff_id.sub contDiff_const)).contDiffOn.mul hφ_cd
      exact (hprod.contDiffAt (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).congr_of_eventuallyEq hEv
    · have hu_gt : R_c' < ‖u - c‖ := by linarith
      have hO : IsOpen {x : Euc 2 | R_c' < ‖x - c‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hEv : ψ =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hO.mem_nhds hu_gt) fun x hx => by
          dsimp only [ψ]
          split_ifs
          · rw [swBBPush03RadCut_zero_of_ge (by linarith) hm'_c' hx.le, zero_mul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  -- Pre-rotate `C` globally by `Rot := swBBPush05Rot4D (-ψ)`!
  let Rot : Euc4 → Euc4 := swBBPush05Rot4D (fun u => -ψ u)
  let RotInv : Euc4 → Euc4 := swBBPush05Rot4D ψ
  have hRot_cd : ContDiff ℝ ∞ Rot := swBBPush05Rot4D_contDiff hψ_cd.neg
  have hRotInv_cd : ContDiff ℝ ∞ RotInv := swBBPush05Rot4D_contDiff hψ_cd
  have hRot_left : ∀ z : Euc4, RotInv (Rot z) = z := fun z => by
    have h := swBBPush05Rot4D_inv (fun u => -ψ u) z
    simpa [Rot, RotInv, neg_neg] using h
  have hRot_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Rot z) := fun z => by
    have hcomp : (fderiv ℝ RotInv (Rot z)).comp (fderiv ℝ Rot z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hRotInv_cd.differentiable (by simp) _) (hRot_cd.differentiable (by simp) _)]
      have hEq : (RotInv ∘ Rot) = id := funext hRot_left
      rw [hEq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Rot z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      have h3 := congrArg (fderiv ℝ RotInv (Rot z)) h
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let rotHandle : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨rotAngle2D (-ψ p.1.1) p.2.1, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
  have hRot_handle : ∀ p : StandardHandle, Rot (handleToEuc4 p) = handleToEuc4 (rotHandle p) := fun p => by
    unfold Rot swBBPush05Rot4D; rw [swBBPush05_fst_handle, swBBPush05_snd_handle]; rfl
  let ext₁ : Euc4 → M := C.disc.extMap ∘ Rot
  have hext₁_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext₁ :=
    C.disc.contMDiff_extMap.comp hRot_cd.contMDiff
  let framing₁ : C(StandardHandle, M) :=
    ⟨fun p => ext₁ (handleToEuc4 p), hext₁_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hψ_zero_out : ∀ u : Euc 2, R_c' ≤ ‖u - c‖ → ψ u = 0 := fun u hu => by
    dsimp only [ψ]
    split_ifs
    · rw [swBBPush03RadCut_zero_of_ge (by linarith) hm'_c' hu, zero_mul]
    · rfl
  have hRot_id_out : ∀ z : Euc4, R_c' ≤ ‖euc4FstCLM z - c‖ → Rot z = z := fun z hz => by
    unfold Rot swBBPush05Rot4D; dsimp only; rw [hψ_zero_out _ hz, neg_zero]
    have h0 : rotAngle2D 0 (euc4SndCLM z) = euc4SndCLM z := by
      ext i; fin_cases i <;> simp [rotAngle2D]
    rw [h0]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hC₁_agree : ∀ p : attachingRegion, framing₁ p.1 = b.map p := fun p => by
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hge : R_c' ≤ ‖(p.1.1 : Euc 2) - c‖ := by
      have h1 := norm_add_le ((p.1.1 : Euc 2) - c) c; rw [sub_add_cancel, hnorm] at h1; linarith
    change C.disc.extMap (Rot (handleToEuc4 p.1)) = b.map p
    rw [hRot_id_out _ (by rw [swBBPush05_fst_handle]; exact hge), C.disc.extMap_eq, C.disc.agrees_boundary]
  have hC₁_disjK : Disjoint (Set.range framing₁) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    change C.disc.extMap (Rot (handleToEuc4 p)) ∈ K at hK
    rw [hRot_handle p, C.disc.extMap_eq] at hK
    exact Set.disjoint_left.mp C.disc.disjoint_K ⟨rotHandle p, rfl⟩ hK
  have hC₁_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ext₁ (handleToEuc4 p)) ∘ ext₁) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    have hC_d : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (Rot z)) ∘ C.disc.extMap) (Rot z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (Rot z)) ∘ C.disc.extMap) ∘ Rot) z)
    rw [fderiv_comp z hC_d (hRot_cd.differentiable (by simp) z), hRot_handle p]
    exact (C.bij_fderiv (rotHandle p)).comp (hRot_bij z)
  have hC₁_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn framing₁ U := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (ext₁ z₀)
    have hcomp_at : ContDiffAt ℝ ∞ (e ∘ ext₁) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (ext₁ z₀))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 (ext₁ z₀)))).comp z₀ hext₁_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ ext₁) z₀).toLinearMap (hC₁_bij p)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ ext₁) (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ ext₁) z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ ext₁) hfd (by simp)
    refine ⟨handleToEuc4 ⁻¹' ph.source,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
        (ph.open_source.mem_nhds (hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp))),
      fun q₁ hq₁ q₂ hq₂ hEq => isEmbedding_handleToEuc4.injective
        (ph.injOn hq₁ hq₂ (by change e (ext₁ (handleToEuc4 q₁)) = e (ext₁ (handleToEuc4 q₂)); exact congrArg e hEq))⟩
  have hC₁_open_disj : Disjoint (framing₁ '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    change C.disc.extMap (Rot (handleToEuc4 p)) ∈ Set.range b.map at hb
    rw [hRot_handle p, C.disc.extMap_eq] at hb
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨rotHandle p, hp, rfl⟩ hb
  let C₁ : SmoothCap4D b :=
    { disc := ⟨⟨framing₁, hC₁_agree, hC₁_disjK, hC₁_loc_inj⟩, ext₁, hext₁_cd, fun _ => rfl⟩
      bij_fderiv := hC₁_bij
      open_disj_bdy := hC₁_open_disj }
  have hC₁_core : ∀ u : ClosedD2, C₁.disc.core u = C.disc.core u := fun u => by
    change C.disc.extMap (Rot (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hRot_handle, C.disc.extMap_eq]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp [rotHandle, rotAngle2D]))
  -- Apply `SwBBPush_03` to `C₁` on `ball c R_m'` with `G₁ := G ∘ Rot` and **`φ₀ = 0`**!
  let G₁ : Euc4 → Euc4 := G ∘ Rot
  have hG₁_maps_dom : ∀ z ∈ {z : Euc4 | ‖euc4FstCLM z - c‖ < R_m' ∧ ‖euc4SndCLM z‖ < r_G},
      Rot z ∈ U_dom := fun z hz => by
    refine ⟨by unfold Rot swBBPush05Rot4D; rw [swBBPush05_fst]; exact hz.1.trans (hm'_c'.trans (hc'_R₂.trans hR₂_R₁)),
      by unfold Rot swBBPush05Rot4D; rw [swBBPush05_snd, norm_rotAngle2D]; exact hz.2⟩
  have hG₁_cd : ContDiffOn ℝ ∞ G₁ {z : Euc4 | ‖euc4FstCLM z - c‖ < R_m' ∧ ‖euc4SndCLM z‖ < r_G} :=
    hG_cd.comp hRot_cd.contDiffOn hG₁_maps_dom
  have hG₁_maps : ∀ z, ‖euc4FstCLM z - c‖ < R_m' → ‖euc4SndCLM z‖ < r_G → G₁ z ∈ U_wall :=
    fun z hu hw => hG_maps _ (hG₁_maps_dom z ⟨hu, hw⟩).1 (hG₁_maps_dom z ⟨hu, hw⟩).2
  have hG₁_eq : ∀ z, ‖euc4FstCLM z - c‖ < R_m' → ‖euc4SndCLM z‖ < r_G →
      F_wall (G₁ z) = C₁.disc.extMap z :=
    fun z hu hw => hG_eq _ (hG₁_maps_dom z ⟨hu, hw⟩).1 (hG₁_maps_dom z ⟨hu, hw⟩).2
  have hG₁_core : ∀ u : Euc 2, ‖u - c‖ < R_m' →
      G₁ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u hu => by
    dsimp only [G₁, Function.comp]
    have hR0 : Rot (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) :=
      swBBPush05Rot4D_zero (fun x => -ψ x) u
    rw [hR0]; exact hG_core u (hu.trans (hm'_c'.trans (hc'_R₂.trans hR₂_R₁)))
  have hG₁_det : ∀ u : Euc 2, ‖u - c‖ < R_m' →
      0 < sgn_n * swBBPush03Det2 (swBBPush03NormJac G₁ u) := fun u hu => by
    have hu₁ : ‖u - c‖ < R₁ := hu.trans (hm'_c'.trans (hc'_R₂.trans hR₂_R₁))
    obtain ⟨h00, h01, h10, h11⟩ := swBBPush05_normJac_rot hrG0 hG_cd hψ_cd hu₁
    have hEq : sgn_n * swBBPush03Det2 (swBBPush03NormJac G₁ u) =
        (Real.cos (ψ u) ^ 2 + Real.sin (ψ u) ^ 2) *
          (sgn_n * swBBPush03Det2 (swBBPush03NormJac G u)) := by
      unfold swBBPush03Det2; rw [h00, h01, h10, h11]; ring
    rw [hEq, Real.cos_sq_add_sin_sq, one_mul]; exact hdet u hu₁
  have hG₁_w₀ : ∀ u : Euc 2, ‖u - c‖ < R_m' →
      let A := swBBPush03NormJac G₁ u
      0 < Real.cos 0 * (sgn_n * A 0 0 + A 1 1) + Real.sin 0 * (A 1 0 - sgn_n * A 0 1) := fun u hu => by
    have hu₂ : u ∈ Metric.ball c R₂ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hu.trans (hm'_c'.trans hc'_R₂)
    have hu₁ : ‖u - c‖ < R₁ := hu.trans (hm'_c'.trans (hc'_R₂.trans hR₂_R₁))
    have hψ_eq : ψ u = φ u := by
      have hu₂' : ‖u - c‖ < R₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hu₂
      simp only [ψ, hu₂', ↓reduceIte, swBBPush03RadCut_one_of_le (by linarith) hm'_c' hu.le, one_mul]
    obtain ⟨h00, h01, h10, h11⟩ := swBBPush05_normJac_rot hrG0 hG_cd hψ_cd hu₁
    obtain ⟨hcosφ, hsinφ⟩ := hφ_eq u hu₂
    dsimp only
    rw [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, h00, h11, hψ_eq, hcosφ, hsinφ]
    have hEq :
        sgn_n * (swBBPush03NormJac G u 0 0 * (p_fn u / Real.sqrt (p_fn u ^ 2 + q_fn u ^ 2)) -
          swBBPush03NormJac G u 0 1 * (q_fn u / Real.sqrt (p_fn u ^ 2 + q_fn u ^ 2))) +
        (swBBPush03NormJac G u 1 0 * (q_fn u / Real.sqrt (p_fn u ^ 2 + q_fn u ^ 2)) +
          swBBPush03NormJac G u 1 1 * (p_fn u / Real.sqrt (p_fn u ^ 2 + q_fn u ^ 2))) =
        (p_fn u ^ 2 + q_fn u ^ 2) / Real.sqrt (p_fn u ^ 2 + q_fn u ^ 2) := by
      dsimp only [p_fn, q_fn]; ring
    rw [hEq]
    have hpq_u := hpq u (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hu₁))
    exact div_pos hpq_u (Real.sqrt_pos.mpr hpq_u)
  obtain ⟨C', ε, ρ, hε0, hε1, hρ_cd, hρ_bd, hρ_bdy, hcore', halign', hcol', hext'⟩ :=
    swBBPush03_reframe_smoothCap_to_localChart hK_cl C₁ hD0 hDR hRm_m'
      (by linarith) hRb1 hrG0 hUw_open hFw_cd hFw_bij hG₁_cd hG₁_maps hG₁_eq hG₁_core
      hsgn hG₁_det hG₁_w₀ hwall_cl (fun u hu => by rw [hC₁_core u]; exact hwall_collar u hu)
  refine ⟨C', sgn_n, ε, ρ, hsgn, hε0, hε1, hρ_cd, hρ_bd, hρ_bdy,
    fun u => (hcore' u).trans (hC₁_core u), halign', hcol', ?_, ?_⟩
  · intro u hu v
    have hρ0 : 0 < ρ u.1 := lt_of_lt_of_le hε0 (hρ_bd u.1).1
    let w_sc : ClosedD2 := ⟨ρ u.1 • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρ_bd u.1).2]⟩
    refine ⟨(rotHandle (u, w_sc)).2, ?_⟩
    rw [← C'.disc.extMap_eq (u, v), hext' (handleToEuc4 (u, v)) (by rw [swBBPush05_fst_handle]; exact hu),
      swBBPush05_fst_handle, swBBPush05_snd_handle]
    change C.disc.extMap (Rot (handleToEuc4 (u, w_sc))) = _
    rw [hRot_handle, C.disc.extMap_eq]
  · intro z hz
    have hge_mid : R_mid ≤ ‖euc4FstCLM z - c‖ := le_trans hRo.le hz
    have hge_c' : R_c' ≤ ‖euc4FstCLM z - c‖ := le_trans (by linarith) hz
    rw [hext' z hge_mid]
    change C.disc.extMap (Rot (euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z))) = _
    rw [hRot_id_out _ (by rw [swBBPush05_fst]; exact hge_c')]

end Pure2DCoreReframe

/-! ## Section 4: `Sub24Seal_06` Affine Real-Wall Embedding & Full-Contact-Segment `V3B` Bridge (`GPT-V3B-40`) -/

section RealWallPure2DBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Open affine preimage of `sub24Seal06WallBox` for `swBBPush04AffineRealWall`. -/
def swBBPush05AffineWallBox (s_r s_w : ℝ) (c : Euc 2) : Set Euc4 :=
  {z : Euc4 | 0 < 1 + s_r * (z 0 - c 0) ∧ 1 + s_r * (z 0 - c 0) < 3 / 2 ∧
    |s_w * (z 1 - c 1)| < 2 ∧ |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}

/-- **Affine Real-Wall Regular Embedding (`swBBPush05_affineRealWall_regular_embedding`)**:
Lifts compiled `Sub24Seal_06.sub24Seal06_realWallChart_regular_embedding` onto
`swBBPush04AffineRealWall Qv l θ θ₀ e s_r s_w c` on `swBBPush05AffineWallBox s_r s_w c`. -/
theorem swBBPush05_affineRealWall_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) {θ θ₀ e s_r s_w : ℝ} (c : Euc 2)
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    (hsr0 : 0 < s_r) (hsw0 : 0 < s_w) :
    let U := swBBPush05AffineWallBox s_r s_w c
    let Fw := swBBPush04AffineRealWall Qv l θ θ₀ e s_r s_w c
    IsOpen U ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Fw U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Fw z) ∘ Fw) z)) ∧
    Set.InjOn Fw U := by
  intro U Fw
  let A : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![1 + s_r * (z 0 - c 0), s_w * (z 1 - c 1), z 2, z 3]
  let Ainv : Euc4 → Euc4 := fun y =>
    WithLp.toLp 2 ![(y 0 - 1) / s_r + c 0, y 1 / s_w + c 1, y 2, y 3]
  have hA_cd : ContDiff ℝ ∞ A := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul ((hc 0).sub contDiff_const))
    · exact contDiff_const.mul ((hc 1).sub contDiff_const)
    · exact hc 2
    · exact hc 3
  have hAinv_cd : ContDiff ℝ ∞ Ainv := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun y : Euc4 => y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (((hc 0).sub contDiff_const).div_const s_r).add contDiff_const
    · exact ((hc 1).div_const s_w).add contDiff_const
    · exact hc 2
    · exact hc 3
  have hA_left : ∀ z : Euc4, Ainv (A z) = z := fun z => by
    ext k; fin_cases k
    · change (1 + s_r * (z 0 - c 0) - 1) / s_r + c 0 = z 0; field_simp [hsr0.ne']; ring
    · change (s_w * (z 1 - c 1)) / s_w + c 1 = z 1; field_simp [hsw0.ne']; ring
    · rfl
    · rfl
  have hA_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ A z) := fun z => by
    have hcomp : (fderiv ℝ Ainv (A z)).comp (fderiv ℝ A z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hAinv_cd.differentiable (by simp) _) (hA_cd.differentiable (by simp) _)]
      have hEq : (Ainv ∘ A) = id := funext hA_left
      rw [hEq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      have h3 := congrArg (fderiv ℝ Ainv (A z)) h
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hU_eq : U = A ⁻¹' sub24Seal06WallBox := by ext z; rfl
  have hU_open : IsOpen U := hU_eq ▸ sub24Seal06WallBox_isOpen.preimage hA_cd.continuous
  obtain ⟨hCD, hBij, hInj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l hθ he0 he
  have hFw_eq : Fw = swCaseAAltRealWallChart Qv l θ θ₀ e ∘ A := rfl
  refine ⟨hU_open, ?_, ?_, ?_⟩
  · rw [hFw_eq]; exact hCD.comp hA_cd.contMDiff.contMDiffOn fun z hz => hz
  · intro z hz
    have hAz : A z ∈ sub24Seal06WallBox := hz
    have hW_d : DifferentiableAt ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (A z)) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) (A z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hCD.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds hAz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (A z)) ∘
      swCaseAAltRealWallChart Qv l θ θ₀ e) ∘ A) z)
    rw [fderiv_comp z hW_d (hA_cd.differentiable (by simp) z)]
    exact (hBij (A z) hAz).comp (hA_bij_fd z)
  · intro x hx y hy hxy
    have hAxy : A x = A y := hInj hx hy hxy
    exact (hA_left x).symm.trans ((congrArg Ainv hAxy).trans (hA_left y))

/-- **Canonical Contact-Segment-Enclosing Real-Wall Scales (`GPT-V3B-40`)**:
For ANY radius `r_wall > 0` and ANY `|θ| ≤ 3/4`, setting `s_r = 1 / (3 * r_wall)`,
`s_w = 3 / (2 * r_wall)`, `R_mid = (7 / 6) * r_wall`, `R_out = (5 / 4) * r_wall` simultaneously
guarantees:
1. Full contact segment fits strictly inside `ball c r_wall` (`√(1 - sin² θ) / s_w < r_wall`), AND
2. Entire 2D ball `ball c R_out × {0}` lands strictly inside `swBBPush05AffineWallBox s_r s_w c`! -/
theorem swBBPush05_canonical_contactSegment_box_fit
    {c : Euc 2} {r_wall θ : ℝ} (hr0 : 0 < r_wall) :
    let s_r := 1 / (3 * r_wall)
    let s_w := 3 / (2 * r_wall)
    let R_mid := (7 / 6) * r_wall
    let R_out := (5 / 4) * r_wall
    0 < s_r ∧ 0 < s_w ∧ r_wall < R_mid ∧ R_mid < R_out ∧
    Real.sqrt (1 - Real.sin θ ^ 2) / s_w < r_wall ∧
    (∀ u : Euc 2, ‖u - c‖ < R_out →
      euc2ProdToEuc4 (u, 0) ∈ swBBPush05AffineWallBox s_r s_w c) := by
  intro s_r s_w R_mid R_out
  have hsr0 : 0 < s_r := by dsimp only [s_r]; positivity
  have hsw0 : 0 < s_w := by dsimp only [s_w]; positivity
  refine ⟨hsr0, hsw0, by dsimp only [R_mid]; linarith, by dsimp only [R_mid, R_out]; linarith, ?_, ?_⟩
  · have hsq_le : 1 - Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ)]
    have hsqrt_le : Real.sqrt (1 - Real.sin θ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq Real.sqrt_one
    rw [div_lt_iff₀ hsw0]
    have h1 : r_wall * s_w = 3 / 2 := by dsimp only [s_w]; field_simp [hr0.ne']
    linarith
  · intro u hu
    have hu0 : |u 0 - c 0| < R_out := by
      have h1 : |u 0 - c 0| ≤ ‖u - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - c) 0
      exact lt_of_le_of_lt h1 hu
    have hu1 : |u 1 - c 1| < R_out := by
      have h1 : |u 1 - c 1| ≤ ‖u - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - c) 1
      exact lt_of_le_of_lt h1 hu
    have hmul0 : |s_r * (u 0 - c 0)| < 5 / 12 := by
      rw [abs_mul, abs_of_pos hsr0]
      have h1 : s_r * R_out = 5 / 12 := by dsimp only [s_r, R_out]; field_simp [hr0.ne']; ring
      nlinarith
    have hmul1 : |s_w * (u 1 - c 1)| < 15 / 8 := by
      rw [abs_mul, abs_of_pos hsw0]
      have h1 : s_w * R_out = 15 / 8 := by dsimp only [s_w, R_out]; field_simp [hr0.ne']; ring
      nlinarith
    rcases abs_lt.mp hmul0 with ⟨hlo, hhi⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 < 1 + s_r * (u 0 - c 0); linarith
    · change 1 + s_r * (u 0 - c 0) < 3 / 2; linarith
    · change |s_w * (u 1 - c 1)| < 2; linarith
    · change |(0 : ℝ)| < 3 / 2; norm_num
    · change |(0 : ℝ)| < 3 / 2; norm_num

omit [SecondCountableTopology M] in
/-- **Multi-Patch Pure-2D-Core Iteration (`swBBPush05_iter_pure2DCore_reframe_fin`)**:
Iterates `swBBPush05_reframe_of_pure2DCore_injChart` across `Fin m` pairwise-disjoint interior
balls `closedBall (c i) (R_out i) ⊂ ball 0 R_bdy` with **ZERO `G`, ZERO `sgn_n`, ZERO `φ₀`**! -/
theorem swBBPush05_iter_pure2DCore_reframe_fin
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {R_bdy : ℝ} (hRb1 : R_bdy < 1)
    {wall : Set M} (hwall_cl : IsClosed wall)
    (m : ℕ)
    (c : Fin m → Euc 2) (D R_mid R_out : Fin m → ℝ)
    (hD0 : ∀ i, 0 < D i) (hDR : ∀ i, D i < R_mid i) (hRo : ∀ i, R_mid i < R_out i)
    (hR_in : ∀ i, ‖c i‖ + R_out i < R_bdy)
    (hc_disj : Pairwise fun i j : Fin m => R_out i + R_out j < ‖c i - c j‖)
    (U_wall : Fin m → Set Euc4) (F_wall : Fin m → Euc4 → M)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_wall i) (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall i z) ∘ F_wall i) z))
    (hFw_inj : ∀ i, Set.InjOn (F_wall i) (U_wall i))
    (hcore_in : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i → euc2ProdToEuc4 (u, 0) ∈ U_wall i)
    (hcore_eq : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      F_wall i (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    (hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (sgn_n : Fin m → ℝ) (scale : Fin m → Euc 2 → ℝ) (ρ_ext : Euc 2 → ℝ),
      (∀ i, sgn_n i = 1 ∨ sgn_n i = -1) ∧
      (∀ i u, 0 < scale i u ∧ scale i u ≤ 1) ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall i (euc2ProdToEuc4 (u.1,
            WithLp.toLp 2 ![sgn_n i * (scale i u.1 * v.1 0), scale i u.1 * v.1 1]))) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ (u : ClosedD2), (∀ i : Fin m, R_mid i ≤ ‖u.1 - c i‖) → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) := by
  induction m with
  | zero =>
    refine ⟨C, Fin.elim0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0,
      fun _ => ⟨zero_lt_one, le_refl 1⟩, fun _ _ => rfl, fun _ => rfl,
      fun i => i.elim0, fun i => i.elim0, fun u _ v => ⟨v, rfl⟩, fun z _ => ?_⟩
    rw [one_smul]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  | succ m ih =>
    let cs : Fin m → Fin (m + 1) := Fin.castSucc
    have hcs_inj : Function.Injective cs := Fin.castSucc_injective m
    obtain ⟨C_prev, sgn_prev, scale_prev, ρ_prev, hsgn_p, hsc_p, hρp_bd, hρp_bdy,
      hcore_p, halign_p, hcol_p, hout_p, hext_p⟩ :=
      ih (c ∘ cs) (D ∘ cs) (R_mid ∘ cs) (R_out ∘ cs)
        (fun j => hD0 (cs j)) (fun j => hDR (cs j)) (fun j => hRo (cs j)) (fun j => hR_in (cs j))
        (fun j₁ j₂ hne => hc_disj (fun h => hne (hcs_inj h)))
        (U_wall ∘ cs) (F_wall ∘ cs)
        (fun j => hUw_open (cs j)) (fun j => hFw_cd (cs j)) (fun j => hFw_bij (cs j))
        (fun j => hFw_inj (cs j)) (fun j => hcore_in (cs j)) (fun j => hcore_eq (cs j))
        (fun j => hwall_collar (cs j))
    let last : Fin (m + 1) := Fin.last m
    have hj_out_last : ∀ (j : Fin m) (u : Euc 2), ‖u - c (cs j)‖ ≤ R_mid (cs j) →
        R_out last ≤ ‖u - c last‖ := by
      intro j u hu
      have hdisj := hc_disj (Fin.castSucc_ne_last j)
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hRo (cs j)]
    have hcore_last_eq : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        F_wall last (euc2ProdToEuc4 (u, 0)) = C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
      intro u hu
      have hu_lt1 : ‖u‖ < 1 := by
        have h1 := norm_add_le (u - c last) (c last); rw [sub_add_cancel] at h1
        linarith [hR_in last]
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
      have h1 : C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
        change C_prev.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [C_prev.disc.extMap_eq, C.disc.extMap_eq]; exact hcore_p uD
      rw [h1]; exact hcore_eq last u hu
    obtain ⟨C', sgn_last, ε_last, ρ_last, hsgn_l, hεl0, hεl1, _, hρl_bd, hρl_bdy,
      hcore_l, halign_l, hcol_l, hout_l, hext_l⟩ :=
      swBBPush05_reframe_of_pure2DCore_injChart hK_cl C_prev
        (hD0 last) (hDR last) (hRo last) (hR_in last) hRb1
        (hUw_open last) (hFw_cd last) (hFw_bij last) (hFw_inj last)
        (hcore_in last) hcore_last_eq hwall_cl
        (fun u hu => by rw [hcore_p u]; exact hwall_collar last u hu)
    have hρl_pos : ∀ u : Euc 2, 0 < ρ_last u := fun u => lt_of_lt_of_le hεl0 (hρl_bd u).1
    let sgn' : Fin (m + 1) → ℝ := Fin.lastCases sgn_last sgn_prev
    let scale' : Fin (m + 1) → Euc 2 → ℝ :=
      Fin.lastCases (fun _ => ε_last) (fun j u => scale_prev j u * ρ_last u)
    let ρ_ext' : Euc 2 → ℝ := fun u => ρ_prev u * ρ_last u
    have hframing_out : ∀ (u : ClosedD2) (v : ClosedD2), R_out last ≤ ‖u.1 - c last‖ →
        C'.disc.framing (u, v) =
          C_prev.disc.framing (u, ⟨ρ_last u.1 • v.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρl_pos u.1).le]
            nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρl_bd u.1).2]⟩) := by
      intro u v hu
      rw [← C'.disc.extMap_eq, ← C_prev.disc.extMap_eq,
        hext_l (handleToEuc4 (u, v)) (by rw [swBBPush05_fst_handle]; exact hu),
        swBBPush05_fst_handle, swBBPush05_snd_handle]; rfl
    have hsgn' : ∀ i, sgn' i = 1 ∨ sgn' i = -1 := fun i =>
      Fin.lastCases (by simpa [sgn'] using hsgn_l) (fun j => by simpa [sgn'] using hsgn_p j) i
    have hsc' : ∀ i u, 0 < scale' i u ∧ scale' i u ≤ 1 := fun i u =>
      Fin.lastCases
        (by simpa [scale'] using And.intro hεl0 hεl1)
        (fun j => by
          simpa [scale'] using And.intro
            (mul_pos (hsc_p j u).1 (hρl_pos u))
            (by nlinarith [(hsc_p j u).1, (hsc_p j u).2, hρl_pos u, (hρl_bd u).2])) i
    refine ⟨C', sgn', scale', ρ_ext', hsgn', hsc',
      fun u => ⟨mul_pos (hρp_bd u).1 (hρl_pos u),
        by nlinarith [(hρp_bd u).1, (hρp_bd u).2, hρl_pos u, (hρl_bd u).2]⟩,
      fun u hRb => by dsimp only [ρ_ext']; rw [hρp_bdy u hRb, hρl_bdy u hRb, one_mul],
      fun u => (hcore_l u).trans (hcore_p u), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v; simpa [sgn', scale', last] using halign_l u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) :=
          le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) (hDR (cs j)).le
        rw [hframing_out u v (hj_out_last j u.1 hu_le), halign_p j u hu]
        simp only [sgn', scale', Fin.lastCases_castSucc, Function.comp_apply, cs]
        congr 1; ext k; fin_cases k
        · rfl
        · rfl
        · change sgn_prev j * (scale_prev j u.1 * (ρ_last u.1 • v.1) 0) =
            sgn_prev j * (scale_prev j u.1 * ρ_last u.1 * v.1 0)
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
        · change scale_prev j u.1 * (ρ_last u.1 • v.1) 1 =
            scale_prev j u.1 * ρ_last u.1 * v.1 1
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v; exact hcol_l u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
        rw [hframing_out u v (hj_out_last j u.1 hu_le)]
        exact hcol_p j u hu _
    · intro u hge v
      obtain ⟨v₁, hv₁⟩ := hout_l u (hge last) v
      obtain ⟨v₂, hv₂⟩ := hout_p u (fun j => hge (cs j)) v₁
      exact ⟨v₂, hv₁.trans hv₂⟩
    · intro z hge
      rw [hext_l z (hge last), hext_p _ (fun j => by rw [swBBPush05_fst]; exact hge (cs j)),
        swBBPush05_fst, swBBPush05_snd, smul_smul]

/-- **ULTIMATE PURE-2D-CORE → FULL-4D `SwAlphaBody_03` / `V3B` BASE UPGRADE (`GPT-V3B-40`)**:
Takes ANY `C : SmoothCap4D b` (`IsClosed L`) and `Fin m` disjoint patches where **ONLY THE 2D CORE**
`C.disc.core` matches `swBBPush04AffineRealWall` on `ball (c i) (R_out i)` (with contact-segment-enclosing
`a_i < r_wall i`, `e_of i ≠ 0`, and exterior clearance of `C` outside `⋃ i, ball (c i) (R_mid i)`).
With **ZERO `G`, ZERO `r_G`, ZERO `hG_eq`, ZERO `hFw_cd/bij`, ZERO `sgn_n`, ZERO `φ₀`, ZERO `hw₀`,
ZERO `hwall_collar`**: produces `C' : SmoothCap4D b` satisfying ALL THREE pre-reparam `SwAlphaBody_03`
/ `Sub24_07B` `V3B` base invariants (`hOuter_pre`, full `ClosedD2` `hFiber_pre`, `hPath_pre`)! -/
theorem swBBPush05_pure2DCore_realWall_to_prePuncture_v3b_base
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he0_of : ∀ i, e_of i ≠ 0) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hbox_in : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush05AffineWallBox (s_r i) (s_w i) (c i))
    (hseg_strict : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i < r_wall i)
    (hcore_eq : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i)
        (euc2ProdToEuc4 (u', 0)) = C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D b) (ρ_ext : Euc 2 → ℝ),
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  have hreg (i : Fin m) := swBBPush05_affineRealWall_regular_embedding Qv hLift hCorner_pw
    (l_of i) (θ₀ := θ₀_of i) (c i) (hθ_of i) (he0_of i) (he_of i) (hsr0 i) (hsw0 i)
  have hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 0 < 1 + s_r i * (u' 0 - c i 0) := by
    intro i u' hu'
    exact (hbox_in i u' (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu') (hMo i))).1
  have hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2 := by
    intro i u' hu'
    exact (hbox_in i u' (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu') (hMo i))).2.1.le
  have hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → |s_w i * (u' 1 - c i 1)| ≤ 2 := by
    intro i u' hu'
    exact (hbox_in i u' (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu') (hMo i))).2.2.1.le
  have hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) →
      C.disc.core u ∉ v6StepDKbB Qv := by
    intro i u hu hmem
    have hu_out : ‖u.1 - c i‖ < R_out i :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) (hMo i)
    have hcore_eq' : C.disc.core u =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u.1 0 - c i 0), s_w i * (u.1 1 - c i 1), 0, 0]) := by
      have h1 : C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = C.disc.core u :=
        C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← h1, ← hcore_eq i u.1 hu_out]
      unfold swBBPush04AffineRealWall; congr 1
    rw [hcore_eq'] at hmem
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hiff := swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
      (θ₀ := θ₀_of i) (hθ_of i) (he_of i) (hru_pos i u.1 hu.1) (hru_le i u.1 hu.1) (hw_le i u.1 hu.1) z0
    have hvseg := (swAlphaBody03_affineWall_iff_vseg (c i) (hsr0 i) (hsw0 i) u.1).mp (hiff.mp hmem)
    have hle_a : ‖u.1 - c i‖ ≤ Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using swAlphaBody03_vseg_sub_closedBall (c i) (le_refl _) hvseg
    have hge_r : r_wall i ≤ ‖u.1 - c i‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.2
    linarith [hseg_strict i]
  obtain ⟨C', sgn_n, scale, ρ_ext, hsgn, hsc_bd, hρ_bd, hρ_bdy, hcore', halign', hcol', hout', hext'⟩ :=
    swBBPush05_iter_pure2DCore_reframe_fin hL_cl C hRb1 (bdyV2_v6StepDKbB_isClosed Qv) m
      c r_wall R_mid R_out hr0 hrM hMo
      (fun i => lt_of_le_of_lt (by linarith [hoW i]) ((hc_in i).trans hRsrc_lt))
      (fun i₁ i₂ hne => lt_of_le_of_lt (add_le_add (hoW i₁) (hoW i₂)) (hc_disj hne))
      (fun i => swBBPush05AffineWallBox (s_r i) (s_w i) (c i))
      (fun i => swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i))
      (fun i => (hreg i).1) (fun i => (hreg i).2.1) (fun i => (hreg i).2.2.1) (fun i => (hreg i).2.2.2)
      hbox_in hcore_eq hwall_collar
  let n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose
  have hn_spec : ∀ i u' v,
      (n_map i u' v).1 0 = sgn_n i * (scale i u' * v.1 0) ∧
      (n_map i u' v).1 1 = scale i u' * v.1 1 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose_spec
  have hPatch_eq : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1),
            (n_map i u' v).1 0, (n_map i u' v).1 1]) := by
    intro i u' hu' v
    have hu'_lt1 : ‖u'‖ < 1 := by
      have h1 : ‖u' - c i‖ ≤ r_wall i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
      have h2 := norm_add_le (u' - c i) (c i); rw [sub_add_cancel] at h2
      linarith [hrM i, hMo i, hoW i, hc_in i]
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
    have hfr := halign' i uD hu' v
    rw [← C'.disc.extMap_eq (uD, v)] at hfr
    change C'.disc.extMap (handleToEuc4 (uD, v)) = _
    rw [hfr]; unfold swBBPush04AffineRealWall
    congr 1; ext k; fin_cases k
    · simp [euc2ProdToEuc4, uD]
    · simp [euc2ProdToEuc4, uD]
    · simp [euc2ProdToEuc4, (hn_spec i u' v).1, uD]
    · simp [euc2ProdToEuc4, (hn_spec i u' v).2, uD]
  have hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    intro u' hu'1 hu'p hu'out v
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
    by_cases hmid : ∃ i : Fin m, ‖u' - c i‖ ≤ R_mid i
    · rcases hmid with ⟨i, hi⟩
      have hcol_mem : uD.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) :=
        ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,
         fun hb => hu'out i (Metric.ball_subset_closedBall hb)⟩
      have h1 := hcol' i uD hcol_mem v
      rwa [← C'.disc.extMap_eq (uD, v)] at h1
    · push Not at hmid
      have hge : ∀ i : Fin m, R_mid i ≤ ‖u' - c i‖ := fun i => (hmid i).le
      obtain ⟨v', hv'⟩ := hout' uD hge v
      rw [← C'.disc.extMap_eq (uD, v), ← C.disc.extMap_eq (uD, v')] at hv'
      change C'.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
      rw [hv']
      exact hOutside_C u' hu'1 hu'p hge v'
  have hbase := swAlphaBody03_prePuncture_realChart_v3b_base Qv hLift hCorner_pw C'.disc.extMap
    (hRsrc_lt.trans hRb1) u_p δ hδ0 hu_in hu_disj c r_wall R_wall hr0
    (fun i => (hrM i).trans ((hMo i).trans_le (hoW i))) hc_in hc_disj hc_avoid_u
    l_of θ_of θ₀_of e_of s_r s_w hθ_of he_of hsr0 hsw0
    (fun i u' hu' => hru_pos i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i u' hu' => hru_le i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i u' hu' => hw_le i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i => (hseg_strict i).le) n_map hPatch_eq hOutside_full
  exact ⟨C', ρ_ext, hρ_bd, hρ_bdy, hcore', hext', hbase.1, hbase.2.1, hbase.2.2⟩

end RealWallPure2DBridge

#print axioms swBBPush05_exists_smooth_angle_lift_ball
#print axioms swBBPush05_auto_pullback_of_injOn
#print axioms swBBPush05_reframe_of_pure2DCore_injChart
#print axioms swBBPush05_affineRealWall_regular_embedding
#print axioms swBBPush05_canonical_contactSegment_box_fit
#print axioms swBBPush05_iter_pure2DCore_reframe_fin
#print axioms swBBPush05_pure2DCore_realWall_to_prePuncture_v3b_base

end Poincare4DModern.Core
