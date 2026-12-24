import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal — Part 1E: Domain-Localized Ribbon Push-Off Engine (`W_l` off `S_sym k`)

Constructs the domain-localized push-off engine removing EVERY transverse intersection of a regular
framed Whitney disc `W` with the parallel-cap symmetric contraction spheres `S_sym k` (from Part 1B)
while preserving `{R_cut ≤ ‖p.1‖}` and `{0, x_keep}` verbatim, keeping `W'` globally `C^∞` and
regular (`bij_fderiv`), avoiding all obstacles, and keeping `Set.range W'.framing` inside the
star-union `Set.range W.framing ∪ ⋃_h Supp h`:

1. **Section 1 — Straight Collar Slide, Local Disc Radial Thinning, and Piecewise Diffeomorphism
   Gluing on `ClosedD2`**:
   - `swarmW13_exists_straightCollarSlide_euc4`: Sub-step 1b moving `(-9/16, 0) ↦ (-3/4, 0)` straight
     along `{u 1 = 0}` inside `[-7/8, -1/2] × [-δ_u, δ_u] × closedBall 0 (2 * ρ_c)`, proving
     `-3/4 ≤ Φ z 0 ≤ -9/16` for ALL `v : Euc 2` and `Φ z 0 = -3/4` for `‖v‖ ≤ ρ_c`.
   - `swarmW13_thin_disc_in_balls`: smooth radial normal-fiber thinning on finitely many
     pairwise-disjoint open balls `U j ⊂ ball 0 R_cut`, preserving `.core`, `bij_fderiv`, and
     `{R_cut ≤ ‖p.1‖}` verbatim.
   - `swarmW13_piecewise_diffeo_disc`: glues independent ambient diffeomorphisms `Φ j` on
     pairwise-disjoint open balls `U j ⊂ OpenD2` directly on the domain `ClosedD2` (eliminating
     any interaction between `Φ_B` and `Φ_A` supports!).
2. **Section 2 — `ε`-Independent Single-Hit Stage 0–1 Preparation (`swarmW13_singleHit_stage01`)**:
   - Straightens a single transverse intersection `(x_h, u_h)` of `W` with `M_cap` (`M_B` or `M_A`),
     slides `u_h` inside `ball 0 (19/32) \ F_bad` to `u_mid = (-9/16, 0)` (Sub-step 1a), and slides
     straight along `{u 1 = 0}` to `symRibEntryU = (-3/4, 0)` (Sub-step 1b), returning `r₁ > 0`
     independent of `ε` so `ε` can be chosen uniformly below `min r₁ / 4` before building `S_sym`!
3. **Section 3 — Stage 2 Ribbon Completion (`swarmW13_singleHit_finishB`, `swarmW13_singleHit_finishA`)**:
   - Lifts Part 1C's `swarmW13_exists_ribPushoffB_euc4` / `swarmW13_exists_ribPushoffA_euc4` into `C`
     at any `0 < ε` with `4 * ε ≤ r₁` and proves that `Φ_h (W.core x)` avoids ALL of
     `Set.range S.sphere.core` (caps AND model neck!) for every `x ∈ U_h`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Straight Collar Slide, Local Disc Thinning, and Piecewise Diffeomorphism Gluing -/

section HelpersAndPiecewise

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW13_euc4Fst_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma swarmW13_euc4Snd_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  ext i; fin_cases i <;> rfl

private lemma swarmW13_euc2Prod_fst_snd (z : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := by
  ext i; fin_cases i <;> rfl

private lemma swarmW13_exists_straightCollarSlide_step {δ_u ρ_c : ℝ}
    (hδu : 0 < δ_u) (hρc : 0 < ρ_c) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ η →
      ∃ Φ : Euc4 ≃ₜ Euc4,
        (∀ z : Euc4, Φ z = z + (-(δ * symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (z 0) *
          symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (z 1) *
          symRadBump2D 0 (2 * ρ_c) (euc4SndCLM z))) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ∧
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ z : Euc4, Φ z 1 = z 1 ∧ Φ z 2 = z 2 ∧ Φ z 3 = z 3 ∧
          Φ.symm z 1 = z 1 ∧ Φ.symm z 2 = z 2 ∧ Φ.symm z 3 = z 3) ∧
        (∀ z : Euc4, (z 0 ≤ -(7 / 8 : ℝ) ∨ -(1 / 2 : ℝ) ≤ z 0 ∨ δ_u ≤ |z 1| ∨ 2 * ρ_c ≤ ‖euc4SndCLM z‖) →
          Φ z = z ∧ Φ.symm z = z) := by
  let b0 : ℝ → ℝ := symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ))
  let b1 : ℝ → ℝ := symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u
  let bv : Euc 2 → ℝ := symRadBump2D 0 (2 * ρ_c)
  obtain ⟨B, hB_pos, hB⟩ := symBump1D_deriv_bounded (a := -(7 / 8 : ℝ)) (a' := -(3 / 4 : ℝ))
    (b' := -(9 / 16 : ℝ)) (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hLip0 : ∀ s₁ s₂ : ℝ, |b0 s₁ - b0 s₂| ≤ B * |s₁ - s₂| := by
    have hL : LipschitzWith (⟨B, hB_pos.le⟩ : NNReal) b0 :=
      lipschitzWith_of_nnnorm_deriv_le ((contDiff_symBump1D _ _ _ _).differentiable (by simp))
        fun t => by change ‖deriv b0 t‖ ≤ B; rw [Real.norm_eq_abs]; exact hB t
    intro s₁ s₂
    have h := hL.dist_le_mul s₁ s₂
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  refine ⟨1 / (2 * B), by positivity, fun δ hδ0 hδle => ?_⟩
  let rest (z : Euc4) : ℝ := b1 (z 1) * bv (euc4SndCLM z)
  have hrest_Icc : ∀ z, 0 ≤ rest z ∧ rest z ≤ 1 := fun z => by
    have h1 := symBump1D_mem_Icc (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (z 1)
    have h2 := symRadBump2D_mem_Icc 0 (2 * ρ_c) (euc4SndCLM z)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  let F : Euc4 → Euc4 := fun z =>
    z + (-(δ * b0 (z 0) * rest z)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hF_cd : ContDiff ℝ ∞ F := by
    have h0 : ContDiff ℝ ∞ (fun z : Euc4 => b0 (z 0)) :=
      (contDiff_symBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => b1 (z 1)) :=
      (contDiff_symBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have hv : ContDiff ℝ ∞ (fun z : Euc4 => bv (euc4SndCLM z)) :=
      (contDiff_symRadBump2D 0 (2 * ρ_c)).comp euc4SndCLM.contDiff
    exact contDiff_id.add (((contDiff_const.mul h0).mul (h1.mul hv)).neg.smul contDiff_const)
  have hF_0 : ∀ z, F z 0 = z 0 - δ * b0 (z 0) * rest z := fun z => by
    simp [F, EuclideanSpace.single, sub_eq_add_neg]
  have hF_oth : ∀ z (j : Fin 4), j ≠ 0 → F z j = z j := fun z j hj => by
    simp [F, EuclideanSpace.single, hj]
  have hδB : δ * B ≤ 1 / 2 := by
    calc δ * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right hδle hB_pos.le
      _ = 1 / 2 := by field_simp [hB_pos.ne']
  have hF_out : ∀ z, (z 0 ≤ -(7 / 8 : ℝ) ∨ -(1 / 2 : ℝ) ≤ z 0 ∨ δ_u ≤ |z 1| ∨ 2 * ρ_c ≤ ‖euc4SndCLM z‖) →
      F z = z := fun z hz => by
    have hzero : b0 (z 0) * rest z = 0 := by
      rcases hz with h | h | h | h
      · dsimp only [b0]; rw [symBump1D_eq_zero_of_le (by norm_num) h, zero_mul]
      · dsimp only [b0]; rw [symBump1D_eq_zero_of_ge (by norm_num) h, zero_mul]
      · rcases le_abs.mp h with h1 | h1
        · have hb1 : b1 (z 1) = 0 := symBump1D_eq_zero_of_ge (by linarith) h1
          simp [rest, hb1]
        · have hb1 : b1 (z 1) = 0 := symBump1D_eq_zero_of_le (by linarith) (by linarith)
          simp [rest, hb1]
      · have hbv : bv (euc4SndCLM z) = 0 := symRadBump2D_eq_zero (by positivity) (by simpa using h)
        simp [rest, hbv]
    simp [F, mul_assoc, hzero]
  have hrest_eq : ∀ z₁ z₂ : Euc4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → rest z₁ = rest z₂ :=
    fun z₁ z₂ h1 h2 h3 => by
      have hsnd : euc4SndCLM z₁ = euc4SndCLM z₂ := by
        ext i; fin_cases i
        · exact h2
        · exact h3
      simp [rest, h1, hsnd]
  have hmono : ∀ z₁ z₂ : Euc4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → z₁ 0 < z₂ 0 →
      (1 / 2 : ℝ) * (z₂ 0 - z₁ 0) ≤ F z₂ 0 - F z₁ 0 := by
    intro z₁ z₂ h1 h2 h3 hlt
    rw [hF_0, hF_0, hrest_eq z₁ z₂ h1 h2 h3]
    have hdiff : |δ * b0 (z₂ 0) * rest z₂ - δ * b0 (z₁ 0) * rest z₂| ≤ (1 / 2 : ℝ) * (z₂ 0 - z₁ 0) := by
      have hf : δ * b0 (z₂ 0) * rest z₂ - δ * b0 (z₁ 0) * rest z₂ =
          δ * rest z₂ * (b0 (z₂ 0) - b0 (z₁ 0)) := by ring
      rw [hf, abs_mul, abs_mul, abs_of_nonneg hδ0, abs_of_nonneg (hrest_Icc z₂).1]
      have hl := hLip0 (z₂ 0) (z₁ 0)
      rw [abs_of_pos (sub_pos.mpr hlt)] at hl
      calc δ * rest z₂ * |b0 (z₂ 0) - b0 (z₁ 0)|
          ≤ (δ * 1) * (B * (z₂ 0 - z₁ 0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hrest_Icc z₂).2 hδ0) hl (abs_nonneg _) (by positivity)
        _ = (δ * B) * (z₂ 0 - z₁ 0) := by ring
        _ ≤ (1 / 2 : ℝ) * (z₂ 0 - z₁ 0) := by nlinarith
    linarith [(abs_le.mp hdiff).2]
  have hF_inj : Function.Injective F := fun z₁ z₂ hEq => by
    have h1 : z₁ 1 = z₂ 1 := by simpa [hF_oth _ 1 (by decide)] using congrArg (fun w : Euc4 => w 1) hEq
    have h2 : z₁ 2 = z₂ 2 := by simpa [hF_oth _ 2 (by decide)] using congrArg (fun w : Euc4 => w 2) hEq
    have h3 : z₁ 3 = z₂ 3 := by simpa [hF_oth _ 3 (by decide)] using congrArg (fun w : Euc4 => w 3) hEq
    have h0 : z₁ 0 = z₂ 0 := by
      rcases lt_trichotomy (z₁ 0) (z₂ 0) with hlt | heq | hgt
      · have := hmono z₁ z₂ h1 h2 h3 hlt; have h0e := congrArg (fun w : Euc4 => w 0) hEq; linarith
      · exact heq
      · have := hmono z₂ z₁ h1.symm h2.symm h3.symm hgt; have h0e := congrArg (fun w : Euc4 => w 0) hEq; linarith
    ext i; fin_cases i <;> assumption
  have hF_surj : Function.Surjective F := fun y => by
    let g : ℝ → ℝ := fun s => s - δ * b0 s * rest y
    have hg_cont : Continuous g :=
      continuous_id.sub ((continuous_const.mul (contDiff_symBump1D _ _ _ _).continuous).mul continuous_const)
    have hlo_v : g (min (y 0) (-1)) ≤ y 0 := by
      have hle : min (y 0) (-1) ≤ -(7 / 8 : ℝ) := (min_le_right _ _).trans (by norm_num)
      dsimp only [g, b0]; rw [symBump1D_eq_zero_of_le (by norm_num) hle]; simp
    have hhi_v : y 0 ≤ g (max (y 0) 0) := by
      have hge : -(1 / 2 : ℝ) ≤ max (y 0) 0 := le_trans (by norm_num) (le_max_right _ _)
      dsimp only [g, b0]; rw [symBump1D_eq_zero_of_ge (by norm_num) hge]; simp
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc
      (show min (y 0) (-1) ≤ max (y 0) 0 from (min_le_left _ _).trans (le_max_left _ _))
      hg_cont.continuousOn ⟨hlo_v, hhi_v⟩
    let z : Euc4 := WithLp.toLp 2 ![s, y 1, y 2, y 3]
    refine ⟨z, ?_⟩
    have hr : rest z = rest y := hrest_eq z y rfl rfl rfl
    ext i; fin_cases i
    · change F z 0 = y 0; rw [hF_0, hr]; exact hs
    · exact hF_oth z 1 (by decide)
    · exact hF_oth z 2 (by decide)
    · exact hF_oth z 3 (by decide)
  have hF_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    suffices hinj : Function.Injective (fderiv ℝ F z).toLinearMap from
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hfd_F : HasFDerivAt F (fderiv ℝ F z) z := (hF_cd.differentiable (by simp) z).hasFDerivAt
    have hcoord_zero : ∀ j : Fin 4, j ≠ 0 → v j = 0 := fun j hj => by
      have hp : HasFDerivAt (fun w : Euc4 => F w j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hfd_F
      have heq : (fun w : Euc4 => F w j) = fun w => w j := funext fun w => hF_oth w j hj
      rw [heq] at hp
      have hsame := hp.unique (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hsame
      have h0 : fderiv ℝ F z v = 0 := hv
      simp only [ContinuousLinearMap.comp_apply, h0, map_zero, EuclideanSpace.proj, PiLp.proj_apply] at this
      exact this.symm
    have h0v : v 0 = 0 := by
      by_contra hne
      have hsc : HasDerivAt (fun t : ℝ => F (z + t • v) 0) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have h2 : HasFDerivAt (fun w : Euc4 => F w 0)
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ F z)) (z + (0 : ℝ) • v) := by
          have h2' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z hfd_F
          simpa [Function.comp_def] using h2'
        have h3 := h2.comp_hasDerivAt 0 h1
        have hhv : fderiv ℝ F z v = 0 := hv
        simpa [Function.comp_def, hhv] using h3
      have hpos : ∀ t : ℝ, 0 < t → (1 / 2 : ℝ) * (t * |v 0|) ≤ |F (z + t • v) 0 - F z 0| := fun t ht => by
        have h1 : (z + t • v) 1 = z 1 := by simp [hcoord_zero 1 (by decide)]
        have h2 : (z + t • v) 2 = z 2 := by simp [hcoord_zero 2 (by decide)]
        have h3 : (z + t • v) 3 = z 3 := by simp [hcoord_zero 3 (by decide)]
        rcases lt_or_gt_of_ne hne with hneg | hgt
        · have hm := hmono (z + t • v) z h1 h2 h3 (by simp; nlinarith)
          rw [abs_of_neg hneg]; have : F (z + t • v) 0 - F z 0 ≤ -(1 / 2) * (t * (-v 0)) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm; linarith
          have ha : -(F (z + t • v) 0 - F z 0) ≤ |F (z + t • v) 0 - F z 0| := neg_le_abs _
          linarith
        · have hm := hmono z (z + t • v) h1.symm h2.symm h3.symm (by simp; nlinarith)
          rw [abs_of_pos hgt]; have : (1 / 2) * (t * v 0) ≤ F (z + t • v) 0 - F z 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm; linarith
          exact this.trans (le_abs_self _)
      have hlim := hsc.tendsto_slope_zero_right
      rw [Metric.tendsto_nhds] at hlim
      have hev := hlim ((1 / 4 : ℝ) * |v 0|) (by positivity)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have ht : 0 < r / 2 := half_pos hr
      have hspec := hball (by rw [dist_zero_right, Real.norm_of_nonneg ht.le]; linarith) ht
      rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht,
        zero_add, zero_smul, add_zero, inv_mul_lt_iff₀ ht] at hspec
      nlinarith [hpos (r / 2) ht, ht, abs_nonneg (v 0)]
    ext j; fin_cases j
    · exact h0v
    · exact hcoord_zero 1 (by decide)
    · exact hcoord_zero 2 (by decide)
    · exact hcoord_zero 3 (by decide)
  let eqF : Euc4 ≃ Euc4 := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hF_inv_cd : ContDiff ℝ ∞ eqF.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let z := eqF.symm y
    have hFz : F z = y := eqF.apply_symm_apply y
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (hF_bij_fd z)).toContinuousLinearEquiv
    have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z :=
      (hF_cd.differentiable (by simp) z).hasFDerivAt
    let ph := hF_cd.contDiffAt.toOpenPartialHomeomorph F hfd (by simp)
    have hz_src : z ∈ ph.source := hF_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hy_tgt : y ∈ ph.target := by rw [← hFz]; exact ph.map_source hz_src
    have hcd_inv : ContDiffAt ℝ ∞ ph.symm y := by
      have hz_eq : ph.symm y = z := by rw [← hFz]; exact ph.left_inv hz_src
      exact ph.contDiffAt_symm hy_tgt (by rw [hz_eq]; exact hfd) (by rw [hz_eq]; exact hF_cd.contDiffAt)
    refine hcd_inv.congr_of_eventuallyEq ?_
    filter_upwards [ph.open_target.mem_nhds hy_tgt] with w hw
    have h1 : F (ph.symm w) = w := ph.right_inv hw
    exact hF_inj (by rw [show F (eqF.symm w) = w from eqF.apply_symm_apply w, h1])
  let Φ : Euc4 ≃ₜ Euc4 := {
    toEquiv := eqF
    continuous_toFun := hF_cd.continuous
    continuous_invFun := hF_inv_cd.continuous }
  refine ⟨Φ, fun z => by change F z = _; dsimp only [F, rest, b0, b1, bv]; congr 2; ring, hF_cd, hF_inv_cd, fun z => ?_, fun z hz => ?_⟩
  · have h1 := hF_oth z 1 (by decide)
    have h2 := hF_oth z 2 (by decide)
    have h3 := hF_oth z 3 (by decide)
    have hs1 : Φ.symm z 1 = z 1 := by
      have := hF_oth (Φ.symm z) 1 (by decide)
      change Φ (Φ.symm z) 1 = Φ.symm z 1 at this
      rw [Φ.apply_symm_apply] at this; exact this.symm
    have hs2 : Φ.symm z 2 = z 2 := by
      have := hF_oth (Φ.symm z) 2 (by decide)
      change Φ (Φ.symm z) 2 = Φ.symm z 2 at this
      rw [Φ.apply_symm_apply] at this; exact this.symm
    have hs3 : Φ.symm z 3 = z 3 := by
      have := hF_oth (Φ.symm z) 3 (by decide)
      change Φ (Φ.symm z) 3 = Φ.symm z 3 at this
      rw [Φ.apply_symm_apply] at this; exact this.symm
    exact ⟨h1, h2, h3, hs1, hs2, hs3⟩
  · have hf : Φ z = z := hF_out z hz
    exact ⟨hf, by conv_lhs => rw [← hf]; exact Φ.symm_apply_apply z⟩

/-- **Sub-step 1b: Straight horizontal collar slide (`(-9/16, 0) ↦ (-3/4, 0)`)**:
Slides `u₀` straight left from `-9/16` to `-3/4` along `{u₁ = 0}` with radial `v`-cutoff
`[ρ_c, 2 * ρ_c]`, giving BOTH `Φ((-9/16, 0), v) = ((-3/4, 0), v)` for `‖v‖ ≤ ρ_c` AND
`-(3/4) ≤ Φ((-9/16, 0), v) 0 ≤ -(9/16)` for EVERY `v : Euc 2`! -/
theorem swarmW13_exists_straightCollarSlide_euc4 {δ_u ρ_c : ℝ}
    (hδu : 0 < δ_u) (hρc : 0 < ρ_c) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, Φ z 1 = z 1 ∧ Φ z 2 = z 2 ∧ Φ z 3 = z 3 ∧
        Φ.symm z 1 = z 1 ∧ Φ.symm z 2 = z 2 ∧ Φ.symm z 3 = z 3) ∧
      (∀ v : Euc 2, ‖v‖ ≤ ρ_c →
        Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0], v)) ∧
      (∀ v : Euc 2,
        -(3 / 4 : ℝ) ≤ Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) 0 ∧
        Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) 0 ≤ -(9 / 16 : ℝ)) ∧
      (∀ z : Euc4,
        (z 0 ≤ -(7 / 8 : ℝ) ∨ -(1 / 2 : ℝ) ≤ z 0 ∨ δ_u ≤ |z 1| ∨ 2 * ρ_c ≤ ‖euc4SndCLM z‖) →
        Φ z = z ∧ Φ.symm z = z) := by
  obtain ⟨η, hη_pos, hstep⟩ := swarmW13_exists_straightCollarSlide_step hδu hρc
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 16 : ℝ) / η)
  have hN_pos : 0 < (N : ℝ) := by
    have : 0 < (3 / 16 : ℝ) / η := by positivity
    linarith
  let δ : ℝ := (3 / 16 : ℝ) / (N : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδle : δ ≤ η := by
    dsimp only [δ]; rw [div_le_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hη_pos).mp hN
    linarith
  obtain ⟨ψ, hψ_eq, hψ_cd, hψ_scd, hψ_oth, hψ_out⟩ := hstep δ hδ0 hδle
  -- Iterate `ψ` `m` times by induction!
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ Φ : Euc4 ≃ₜ Euc4,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ z : Euc4, Φ z 1 = z 1 ∧ Φ z 2 = z 2 ∧ Φ z 3 = z 3 ∧
          Φ.symm z 1 = z 1 ∧ Φ.symm z 2 = z 2 ∧ Φ.symm z 3 = z 3) ∧
        (∀ v : Euc 2, ‖v‖ ≤ ρ_c →
          Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) 0 = -(9 / 16 : ℝ) - (m : ℝ) * δ) ∧
        (∀ v : Euc 2,
          -(9 / 16 : ℝ) - (m : ℝ) * δ ≤ Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) 0 ∧
          Φ (euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)) 0 ≤ -(9 / 16 : ℝ)) ∧
        (∀ z : Euc4,
          (z 0 ≤ -(7 / 8 : ℝ) ∨ -(1 / 2 : ℝ) ≤ z 0 ∨ δ_u ≤ |z 1| ∨ 2 * ρ_c ≤ ‖euc4SndCLM z‖) →
          Φ z = z ∧ Φ.symm z = z) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun v _ => by simp [euc2ProdToEuc4, mkEuc4],
        fun v => by simp [euc2ProdToEuc4, mkEuc4],
        fun _ _ => ⟨rfl, rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨Φ, hcd, hscd, hoth, hmv, hbd, hout⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨Φ.trans ψ, hψ_cd.comp hcd, hscd.comp hψ_scd, fun z => ?_, fun v hv => ?_, fun v => ?_, fun z hz => ?_⟩
      · exact ⟨by change ψ (Φ z) 1 = z 1; rw [(hψ_oth _).1, (hoth z).1],
          by change ψ (Φ z) 2 = z 2; rw [(hψ_oth _).2.1, (hoth z).2.1],
          by change ψ (Φ z) 3 = z 3; rw [(hψ_oth _).2.2.1, (hoth z).2.2.1],
          by change Φ.symm (ψ.symm z) 1 = z 1; rw [(hoth _).2.2.2.1, (hψ_oth z).2.2.2.1],
          by change Φ.symm (ψ.symm z) 2 = z 2; rw [(hoth _).2.2.2.2.1, (hψ_oth z).2.2.2.2.1],
          by change Φ.symm (ψ.symm z) 3 = z 3; rw [(hoth _).2.2.2.2.2, (hψ_oth z).2.2.2.2.2]⟩
      · let z0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)
        have h0eq : Φ z0 0 = -(9 / 16 : ℝ) - (m : ℝ) * δ := hmv v hv
        have h1eq : Φ z0 1 = 0 := by rw [(hoth z0).1]; rfl
        have hsnd : euc4SndCLM (Φ z0) = v := by
          ext i; fin_cases i
          · exact (hoth z0).2.1
          · exact (hoth z0).2.2.1
        have hmδ_le : (m : ℝ) * δ ≤ 3 / 16 := by
          have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hm)
          calc (m : ℝ) * δ ≤ (N : ℝ) * ((3 / 16 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right hmN hδ0
            _ = 3 / 16 := mul_div_cancel₀ _ hN_pos.ne'
        have hb0_1 : symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (Φ z0 0) = 1 :=
          symBump1D_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg m) hδ0])
        have hb1_1 : symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (Φ z0 1) = 1 :=
          symBump1D_eq_one (by linarith) (by linarith) (by linarith) (by linarith)
        have hbv_1 : symRadBump2D 0 (2 * ρ_c) (euc4SndCLM (Φ z0)) = 1 :=
          symRadBump2D_eq_one (by positivity) (by rw [hsnd, sub_zero]; linarith)
        change ψ (Φ z0) 0 = _
        rw [hψ_eq (Φ z0), hb0_1, hb1_1, hbv_1]
        have hsing : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Euc4) 0 = 1 := by
          simp [EuclideanSpace.single]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsing, mul_one, Nat.cast_succ]
        rw [h0eq]; ring
      · let z0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)
        have hprev := hbd v
        have h0I := symBump1D_mem_Icc (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (Φ z0 0)
        have h1I := symBump1D_mem_Icc (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (Φ z0 1)
        have hvI := symRadBump2D_mem_Icc 0 (2 * ρ_c) (euc4SndCLM (Φ z0))
        have hprod0 : 0 ≤ symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (Φ z0 0) *
            symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (Φ z0 1) * symRadBump2D 0 (2 * ρ_c) (euc4SndCLM (Φ z0)) :=
          mul_nonneg (mul_nonneg h0I.1 h1I.1) hvI.1
        have hprod1 : symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (Φ z0 0) *
            symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (Φ z0 1) * symRadBump2D 0 (2 * ρ_c) (euc4SndCLM (Φ z0)) ≤ 1 := by
          have h01 : symBump1D (-(7 / 8 : ℝ)) (-(3 / 4 : ℝ)) (-(9 / 16 : ℝ)) (-(1 / 2 : ℝ)) (Φ z0 0) *
              symBump1D (-δ_u) (-(δ_u / 2)) (δ_u / 2) δ_u (Φ z0 1) ≤ 1 := by nlinarith
          nlinarith [mul_nonneg h0I.1 h1I.1]
        change -(9 / 16 : ℝ) - ((m + 1 : ℕ) : ℝ) * δ ≤ ψ (Φ z0) 0 ∧ ψ (Φ z0) 0 ≤ -(9 / 16 : ℝ)
        rw [hψ_eq (Φ z0)]
        have hsing : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Euc4) 0 = 1 := by
          simp [EuclideanSpace.single]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsing, mul_one, Nat.cast_succ]
        constructor <;> nlinarith
      · exact ⟨by change ψ (Φ z) = z; rw [(hout z hz).1, (hψ_out z hz).1],
          by change Φ.symm (ψ.symm z) = z; rw [(hψ_out z hz).2, (hout z hz).2]⟩
  obtain ⟨Φ, hcd, hscd, hoth, hmv, hbd, hout⟩ := hind N le_rfl
  have hNδ : (N : ℝ) * δ = 3 / 16 := mul_div_cancel₀ _ hN_pos.ne'
  refine ⟨Φ, hcd, hscd, hoth, fun v hv => ?_, fun v => ?_, hout⟩
  · let z0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![-(9 / 16 : ℝ), 0], v)
    have h0 := hmv v hv; rw [hNδ] at h0
    ext i; fin_cases i
    · change Φ z0 0 = -(3 / 4 : ℝ); linarith
    · simpa [z0, euc2ProdToEuc4, mkEuc4] using (hoth z0).1
    · simpa [z0, euc2ProdToEuc4, mkEuc4] using (hoth z0).2.1
    · simpa [z0, euc2ProdToEuc4, mkEuc4] using (hoth z0).2.2.1
  · have h := hbd v; rw [hNδ] at h; exact ⟨by linarith, h.2⟩

/-- **Local Radial Normal-Fiber Thinning on Pairwise-Disjoint Open Balls**:
Given a regular `W : CInfFramedDisc b` and finitely many pairwise-disjoint open balls
`Metric.ball (c j) (r j) ⊂ OpenD2` with target thinness scales `s j ∈ (0, 1]`, produces a regular
`W' : CInfFramedDisc b` with:
- `W'.core = W.core` verbatim,
- `W'.framing p = W.framing p` for all `p` with `p.1.1 ∉ ⋃ j, Metric.ball (c j) (r j)`,
- `W'.extMap (euc2ProdToEuc4 (u, v)) = W.extMap (euc2ProdToEuc4 (u, (lam u) • v))` with
  `lam u ∈ (0, 1]` everywhere and `lam u = s j` on `Metric.closedBall (c j) (r j / 2)`,
- full `bij_fderiv` and `Set.range W'.framing ⊆ Set.range W.framing`! -/
theorem swarmW13_thin_disc_in_balls {K : Set M} {b : FramedDiskBoundary M K}
    (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    {N : ℕ} (c : Fin N → Euc 2) (rad s : Fin N → ℝ)
    (hrad_pos : ∀ j, 0 < rad j)
    (hrad_sub : ∀ j, Metric.ball (c j) (rad j) ⊆ OpenD2)
    (hpw : Pairwise fun i j : Fin N => Disjoint (Metric.ball (c i) (rad i)) (Metric.ball (c j) (rad j)))
    (hs_pos : ∀ j, 0 < s j) (hs_le : ∀ j, s j ≤ 1) :
    ∃ (W' : CInfFramedDisc b) (lam : Euc 2 → ℝ),
      ContDiff ℝ ∞ lam ∧
      (∀ u, 0 < lam u ∧ lam u ≤ 1) ∧
      (∀ u, (∀ j, rad j ≤ ‖u - c j‖) → lam u = 1) ∧
      (∀ j u, ‖u - c j‖ ≤ rad j / 2 → lam u = s j) ∧
      (∀ z : Euc4, W'.extMap z = W.extMap (euc2ProdToEuc4 (euc4FstCLM z, lam (euc4FstCLM z) • euc4SndCLM z))) ∧
      W'.core = W.core ∧
      Set.range W'.framing ⊆ Set.range W.framing ∧
      (∀ p : StandardHandle, (∀ j, rad j ≤ ‖(p.1 : Euc 2) - c j‖) → W'.framing p = W.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) := by
  let lam : Euc 2 → ℝ := fun u => 1 - ∑ j : Fin N, (1 - s j) * symRadBump2D (c j) (rad j) u
  have hlam_cd : ContDiff ℝ ∞ lam :=
    contDiff_const.sub (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_symRadBump2D (c j) (rad j)))
  have hlam_out : ∀ u, (∀ j, rad j ≤ ‖u - c j‖) → lam u = 1 := fun u hu => by
    dsimp only [lam]
    have h0 : ∑ j : Fin N, (1 - s j) * symRadBump2D (c j) (rad j) u = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [symRadBump2D_eq_zero (hrad_pos j) (hu j), mul_zero]
    linarith
  have hlam_in : ∀ j u, ‖u - c j‖ < rad j →
      lam u = 1 - (1 - s j) * symRadBump2D (c j) (rad j) u := fun j u hu => by
    dsimp only [lam]; congr 1
    refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)
    have hi : rad i ≤ ‖u - c i‖ := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (hpw hij)
        (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    rw [symRadBump2D_eq_zero (hrad_pos i) hi, mul_zero]
  have hlam_core : ∀ j u, ‖u - c j‖ ≤ rad j / 2 → lam u = s j := fun j u hu => by
    rw [hlam_in j u (by linarith [hrad_pos j]), symRadBump2D_eq_one (hrad_pos j) hu]; ring
  have hlam_bounds : ∀ u, 0 < lam u ∧ lam u ≤ 1 := fun u => by
    by_cases hex : ∃ j, ‖u - c j‖ < rad j
    · obtain ⟨j, hj⟩ := hex
      rw [hlam_in j u hj]
      have hb := symRadBump2D_mem_Icc (c j) (rad j) u
      exact ⟨by nlinarith [hs_pos j, hs_le j], by nlinarith [hs_le j]⟩
    · push Not at hex; rw [hlam_out u hex]; exact ⟨zero_lt_one, le_rfl⟩
  let scaleMap : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z, lam (euc4FstCLM z) • euc4SndCLM z)
  let scaleMapInv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z, (lam (euc4FstCLM z))⁻¹ • euc4SndCLM z)
  have hsm_cd : ContDiff ℝ ∞ scaleMap :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((hlam_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hsmi_cd : ContDiff ℝ ∞ scaleMapInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hlam_cd.comp euc4FstCLM.contDiff).inv fun z => (hlam_bounds _).1.ne').smul euc4SndCLM.contDiff))
  have hsm_left : ∀ z, scaleMapInv (scaleMap z) = z := fun z => by
    dsimp only [scaleMap, scaleMapInv]
    rw [swarmW13_euc4Fst_prod, swarmW13_euc4Snd_prod, smul_smul, inv_mul_cancel₀ (hlam_bounds _).1.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsm_right : ∀ z, scaleMap (scaleMapInv z) = z := fun z => by
    dsimp only [scaleMap, scaleMapInv]
    rw [swarmW13_euc4Fst_prod, swarmW13_euc4Snd_prod, smul_smul, mul_inv_cancel₀ (hlam_bounds _).1.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsm_bij : ∀ z, Function.Bijective (fderiv ℝ scaleMap z) := fun z => by
    have h1 : (fderiv ℝ scaleMapInv (scaleMap z)).comp (fderiv ℝ scaleMap z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsmi_cd.differentiable (by simp) _) (hsm_cd.differentiable (by simp) _)]
      have heq : scaleMapInv ∘ scaleMap = id := funext hsm_left
      rw [heq, fderiv_id]
    have h2 : (fderiv ℝ scaleMap z).comp (fderiv ℝ scaleMapInv (scaleMap z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hfd := fderiv_comp (scaleMap z) (hsm_cd.differentiable (by simp) (scaleMapInv (scaleMap z)))
        (hsmi_cd.differentiable (by simp) (scaleMap z))
      rw [hsm_left] at hfd
      rw [← hfd]
      have heq : scaleMap ∘ scaleMapInv = id := funext hsm_right
      rw [heq, fderiv_id]
    exact ⟨fun a b hab => by
        have := congrArg (fderiv ℝ scaleMapInv (scaleMap z)) hab
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1).symm.trans (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1)),
      fun b => ⟨fderiv ℝ scaleMapInv (scaleMap z) b,
        by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h2⟩⟩
  let toH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨lam p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam_bounds _).1.le]
      nlinarith [(hlam_bounds p.1.1).1, (hlam_bounds p.1.1).2, norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)])⟩)
  have htoH_cont : Continuous toH :=
    continuous_fst.prodMk (Continuous.subtype_mk
      ((hlam_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) _)
  have htoH_inj : Function.Injective toH := fun p q hEq => by
    have h1 : p.1 = q.1 := by simpa [toH] using congrArg Prod.fst hEq
    have h2 : lam p.1.1 • (p.2 : Euc 2) = lam q.1.1 • (q.2 : Euc 2) :=
      congrArg (fun r : StandardHandle => (r.2 : Euc 2)) hEq
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hlam_bounds q.1.1).1.ne' h2))
  have hsc_toH : ∀ p : StandardHandle, scaleMap (handleToEuc4 p) = handleToEuc4 (toH p) := fun p => by
    simp [scaleMap, handleToEuc4, toH, swarmW13_euc4Fst_prod, swarmW13_euc4Snd_prod]
  let W' : CInfFramedDisc b := {
    framing := W.framing.comp ⟨toH, htoH_cont⟩
    agrees_boundary := fun q => by
      have hlam1 : lam q.1.1.1 = 1 := hlam_out q.1.1.1 fun j => by
        by_contra hlt; push Not at hlt
        have hmem := hrad_sub j (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        rw [mem_ball_zero_iff] at hmem
        have hnorm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        linarith
      change W.framing (toH q.1) = b.map q
      have hto : toH q.1 = q.1 := Prod.ext rfl (Subtype.ext (by simp [toH, hlam1]))
      rw [hto, W.agrees_boundary q]
    disjoint_K := W.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨toH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hinj⟩ := W.locally_injective (toH p)
      exact ⟨toH ⁻¹' U, htoH_cont.continuousAt.preimage_mem_nhds hU,
        fun a ha b' hb hEq => htoH_inj (hinj ha hb hEq)⟩
    extMap := W.extMap ∘ scaleMap
    contMDiff_extMap := W.contMDiff_extMap.comp hsm_cd.contMDiff
    extMap_eq := fun p => by
      change W.extMap (scaleMap (handleToEuc4 p)) = W.framing (toH p)
      rw [hsc_toH p, W.extMap_eq (toH p)] }
  refine ⟨W', lam, hlam_cd, hlam_bounds, hlam_out, hlam_core, fun _ => rfl, ?_,
    (by rintro _ ⟨p, rfl⟩; exact ⟨toH p, rfl⟩), fun p hp => ?_, fun p => ?_⟩
  · ext x; change W.framing (toH (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = W.core x
    have : toH (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext (by simp [toH]))
    rw [this]; rfl
  · change W.framing (toH p) = W.framing p
    have : toH p = p := Prod.ext rfl (Subtype.ext (by simp [toH, hlam_out p.1.1 hp]))
    rw [this]
  · have heq : scaleMap (handleToEuc4 p) = handleToEuc4 (toH p) := hsc_toH p
    have hcomp : (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) =
        (chartAt Euc4 (W.extMap (handleToEuc4 (toH p))) ∘ W.extMap) ∘ scaleMap := by
      funext z; change chartAt Euc4 (W.extMap (scaleMap (handleToEuc4 p))) (W.extMap (scaleMap z)) = _
      rw [heq]; rfl
    rw [hcomp]
    have hW_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap (handleToEuc4 (toH p))) ∘ W.extMap)
        (handleToEuc4 (toH p)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp
          _ W.contMDiff_extMap.contMDiffAt)
    rw [fderiv_comp (handleToEuc4 p) (heq.symm ▸ hW_cd.differentiableAt (by simp))
      (hsm_cd.differentiable (by simp) _), heq]
    exact (hW_bij (toH p)).comp (hsm_bij (handleToEuc4 p))

/-- **Piecewise Domain-Localized Diffeomorphism Gluing on `ClosedD2`**:
Given a regular `W : CInfFramedDisc b`, finitely many pairwise-disjoint open balls
`Metric.ball (c j) (rad j) ⊂ OpenD2`, and ambient diffeomorphisms `Φ j : SmoothDiffeo4D M`
supported in closed sets `Supp j` (disjoint from `K`) such that for each `j`, `W.extMap` maps
every `(u, v)` with `rad j / 2 < ‖u - c j‖` and `‖u - c j‖ < 3 / 2 * rad j` and `‖v‖ < 2`
STRICTLY OUTSIDE `Supp j`, glues `{Φ j}` independently on the domain `ClosedD2` to form a
globally `C^∞`, regular `W' : CInfFramedDisc b` satisfying:
- on `Metric.ball (c j) (rad j)`: `W'.framing p = Φ j (W.framing p)`,
- outside `⋃ j, Metric.ball (c j) (rad j)`: `W'.framing p = W.framing p`,
- `Set.range W'.framing ⊆ Set.range W.framing ∪ ⋃ j, Supp j`,
- full `bij_fderiv`! -/
theorem swarmW13_piecewise_diffeo_disc {K : Set M} {b : FramedDiskBoundary M K}
    (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    {N : ℕ} (c : Fin N → Euc 2) (rad : Fin N → ℝ)
    (hrad_pos : ∀ j, 0 < rad j)
    (hrad_sub : ∀ j, Metric.ball (c j) (rad j) ⊆ OpenD2)
    (hpw : Pairwise fun i j : Fin N => Disjoint (Metric.ball (c i) (rad i)) (Metric.ball (c j) (rad j)))
    (Supp : Fin N → Set M) (Φ : Fin N → SmoothDiffeo4D M)
    (_hSupp_cl : ∀ j, IsClosed (Supp j))
    (hSupp_K : ∀ j, Disjoint (Supp j) K)
    (hΦ_out : ∀ j (x : M), x ∉ Supp j → Φ j x = x ∧ (Φ j).toHomeomorph.symm x = x)
    (hAnn_out : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp j) :
    ∃ W' : CInfFramedDisc b,
      (∀ j (p : StandardHandle), ‖(p.1 : Euc 2) - c j‖ < rad j → W'.framing p = Φ j (W.framing p)) ∧
      (∀ p : StandardHandle, (∀ j, rad j ≤ ‖(p.1 : Euc 2) - c j‖) → W'.framing p = W.framing p) ∧
      (∀ j (x : ClosedD2), ‖(x : Euc 2) - c j‖ < rad j → W'.core x = Φ j (W.core x)) ∧
      (∀ x : ClosedD2, (∀ j, rad j ≤ ‖(x : Euc 2) - c j‖) → W'.core x = W.core x) ∧
      Set.range W'.framing ⊆ Set.range W.framing ∪ ⋃ j, Supp j ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) := by
  classical
  -- Smoothly squash `v` into `‖v‖ < 3/2` outside `‖v‖ ≤ 1` using `swarmW04CSq`? Even simpler:
  -- use a radial `C^∞` squash `v ↦ v / √(1 + ‖v‖²)`? Better: `1/2 * swarmClamp2D v`? No, we need `id` on `‖v‖ ≤ 1`!
  -- Actually `v ↦ ((1 - smoothTransition((‖v‖² - 1) / (1/4))) + smoothTransition((‖v‖² - 1) / (1/4)) * ...)`,
  -- OR simply define `extM` using `v_sq := v / √(1 + ‖v‖²)`? No, on `StandardHandle` `‖v‖ ≤ 1 < 3/2`,
  -- AND we only need `extM` smooth on ALL of `Euc4`!
  -- Wait: on `Euc4`, if `v` is unbounded, `W.extMap (u, v)` could hit `Supp j` at `‖v‖ ≥ 3/2`!
  -- So replace `W.extMap (u, v)` by `W_sq (u, v) := W.extMap (u, sqV v)` where `sqV v = v` for `‖v‖ ≤ 1`
  -- and `‖sqV v‖ < 3/2` for ALL `v : Euc 2`!
  -- Wait: `swarmW07SqWide` or `v / √(1 + Real.smoothTransition((‖v‖² - 1) / (1/4)) * (‖v‖² - 1))`!
  -- Check `t := ‖v‖²`, `f(t) := 1 + Real.smoothTransition((t - 1) * 4) * (t - 1)`:
  --   - For `t ≤ 1`: `f(t) = 1` ⇒ `sqV v = v`!
  --   - For `t ∈ [1, 5/4]`: `f(t) ≥ 1`, so `‖sqV v‖² = t / f(t) ≤ 5/4 < 9/4 = (3/2)²`!
  --   - For `t ≥ 5/4`: `f(t) = t`, so `‖sqV v‖² = t / t = 1 < 9/4`!
  -- GENIUS 4-LINE SQUASH `sqV`!
  let fSq (t : ℝ) : ℝ := 1 + Real.smoothTransition ((t - 1) * 4) * (t - 1)
  have hfSq_cd : ContDiff ℝ ∞ fSq :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
      (contDiff_id.sub contDiff_const))
  have hfSq_ge1 : ∀ t : ℝ, 1 ≤ fSq t := fun t => by
    unfold fSq
    by_cases ht : t ≤ 1
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · push Not at ht; have := Real.smoothTransition.nonneg ((t - 1) * 4); nlinarith
  have hfSq_eq1 : ∀ {t : ℝ}, t ≤ 1 → fSq t = 1 := fun {t} ht => by
    unfold fSq; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  let sqV : Euc 2 → Euc 2 := fun v => (Real.sqrt (fSq (‖v‖ ^ 2)))⁻¹ • v
  have hsqV_cd : ContDiff ℝ ∞ sqV := by
    have hnsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
      have heq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => v 0 ^ 2 + v 1 ^ 2 := by
        funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have hpos : ∀ v : Euc 2, fSq (‖v‖ ^ 2) ≠ 0 := fun v => by linarith [hfSq_ge1 (‖v‖ ^ 2)]
    have hrt_pos : ∀ v : Euc 2, Real.sqrt (fSq (‖v‖ ^ 2)) ≠ 0 := fun v =>
      (Real.sqrt_pos.mpr (by linarith [hfSq_ge1 (‖v‖ ^ 2)])).ne'
    exact (((hfSq_cd.comp hnsq).sqrt hpos).inv hrt_pos).smul contDiff_id
  have hsqV_eq : ∀ {v : Euc 2}, ‖v‖ ≤ 1 → sqV v = v := fun {v} hv => by
    have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    simp [sqV, hfSq_eq1 h1]
  have hsqV_lt : ∀ v : Euc 2, ‖sqV v‖ < 3 / 2 := fun v => by
    have hpos : 0 < fSq (‖v‖ ^ 2) := by linarith [hfSq_ge1 (‖v‖ ^ 2)]
    have hsq : ‖sqV v‖ ^ 2 = ‖v‖ ^ 2 / fSq (‖v‖ ^ 2) := by
      dsimp only [sqV]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hpos.le, inv_mul_eq_div]
    have hlt_sq : ‖sqV v‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [hsq, div_lt_iff₀ hpos]
      by_cases h54 : ‖v‖ ^ 2 ≤ 5 / 4
      · nlinarith [hfSq_ge1 (‖v‖ ^ 2)]
      · push Not at h54
        have hf : fSq (‖v‖ ^ 2) = ‖v‖ ^ 2 := by
          unfold fSq; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
        rw [hf]; linarith
    nlinarith [norm_nonneg (sqV v)]
  let Wsq : Euc4 → M := fun z => W.extMap (euc2ProdToEuc4 (euc4FstCLM z, sqV (euc4SndCLM z)))
  have hWsq_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Wsq :=
    W.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (hsqV_cd.comp euc4SndCLM.contDiff))).contMDiff
  have hWsq_eq_on_ball : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ 1 → Wsq z = W.extMap z := fun z hz => by
    dsimp only [Wsq]; rw [hsqV_eq hz, swarmW13_euc2Prod_fst_snd]
  -- Define `extM` piecewise on the pairwise-disjoint balls `Metric.ball (c j) (rad j)`:
  let extM : Euc4 → M := fun z =>
    if h : ∃ j : Fin N, ‖euc4FstCLM z - c j‖ < rad j then
      Φ h.choose (Wsq z)
    else Wsq z
  have hextM_in : ∀ (j : Fin N) (z : Euc4), ‖euc4FstCLM z - c j‖ < rad j → extM z = Φ j (Wsq z) := fun j z hj => by
    have hex : ∃ i : Fin N, ‖euc4FstCLM z - c i‖ < rad i := ⟨j, hj⟩
    simp only [extM, hex, ↓reduceDIte]
    have hEq : hex.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hpw hne)
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hex.choose_spec))
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj))
    rw [hEq]
  have hextM_out : ∀ z : Euc4, (∀ j : Fin N, rad j ≤ ‖euc4FstCLM z - c j‖) → extM z = Wsq z := fun z hz => by
    have hnot : ¬ ∃ j : Fin N, ‖euc4FstCLM z - c j‖ < rad j := fun ⟨j, hj⟩ => not_lt_of_ge (hz j) hj
    simp only [extM, hnot, ↓reduceDIte]
  -- Global `C^∞` smoothness of `extM` on ALL of `Euc4`!
  have hextM_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
    by_cases hex : ∃ j : Fin N, ‖euc4FstCLM z - c j‖ < rad j
    · obtain ⟨j, hj⟩ := hex
      have hopen : IsOpen {w : Euc4 | ‖euc4FstCLM w - c j‖ < rad j} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      refine ((Φ j).contMDiff_fwd.comp hWsq_md).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hj] with w hw
      exact hextM_in j w hw
    · push Not at hex
      -- `z` is outside every open ball `ball (c j) (rad j)`!
      -- On the open neighborhood `U := ⋂ j, {w | rad j / 2 < ‖euc4FstCLM w - c j‖}` of `z`:
      -- for EVERY `w ∈ U`, either `w` is outside all balls (`extM w = Wsq w`), OR `w` lies in some
      -- open annulus `rad j / 2 < ‖u - c j‖ < rad j`, where `Wsq w ∉ Supp j` so `Φ j (Wsq w) = Wsq w`!
      have hopen : IsOpen (⋂ j : Fin N, {w : Euc4 | rad j / 2 < ‖euc4FstCLM w - c j‖}) :=
        isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hz_in : z ∈ ⋂ j : Fin N, {w : Euc4 | rad j / 2 < ‖euc4FstCLM w - c j‖} :=
        Set.mem_iInter.mpr fun j => by change rad j / 2 < ‖euc4FstCLM z - c j‖; linarith [hex j, hrad_pos j]
      refine hWsq_md.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz_in] with w hw
      by_cases hw_in : ∃ j : Fin N, ‖euc4FstCLM w - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hw_in
        rw [hextM_in j w hj]
        have hlo : rad j / 2 < ‖euc4FstCLM w - c j‖ := Set.mem_iInter.mp hw j
        exact (hΦ_out j (Wsq w) (hAnn_out j (euc4FstCLM w) (sqV (euc4SndCLM w)) hlo hj (hsqV_lt _))).1
      · push Not at hw_in; exact hextM_out w hw_in
  -- Exact chart-derivative bijectivity on ALL of `StandardHandle`!
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    let z₀ : Euc4 := handleToEuc4 p
    -- Note: on `{w | ‖euc4SndCLM w‖ < 1}`? Wait: `p.2` can have `‖p.2‖ = 1`!
    -- CHECK `fderiv` OF `sqV` AT `‖v‖ = 1`!
    -- For `t = ‖v‖²`, `fSq t = 1 + smoothTransition((t - 1) * 4) * (t - 1)`!
    -- At `t = 1`, `smoothTransition 0 = 0` AND `deriv (smoothTransition) 0 = 0`, so `deriv fSq 1 = 0`,
    -- hence **`fderiv sqV v = id` for EVERY `‖v‖ ≤ 1`** (even on the boundary `‖v‖ = 1`!)!
    have hsqV_fd_id : ∀ v : Euc 2, ‖v‖ ≤ 1 → HasFDerivAt sqV (ContinuousLinearMap.id ℝ (Euc 2)) v := fun v hv => by
      have hfSq_d : HasDerivAt fSq 0 (‖v‖ ^ 2) := by
        by_cases hlt : ‖v‖ < 1
        · have hev : fSq =ᶠ[𝓝 (‖v‖ ^ 2)] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
              (show ‖v‖ ^ 2 < 1 by nlinarith [norm_nonneg v])] with t ht
            exact hfSq_eq1 ht.le
          exact (hasDerivAt_const (‖v‖ ^ 2) (1 : ℝ)).congr_of_eventuallyEq hev
        · have hv1 : ‖v‖ = 1 := le_antisymm hv (not_lt.mp hlt)
          have h1 : ‖v‖ ^ 2 = 1 := by rw [hv1, one_pow]
          rw [h1]
          have hst0 : Real.smoothTransition (((1 : ℝ) - 1) * 4) = 0 := by
            rw [sub_self, zero_mul]; exact Real.smoothTransition.zero_of_nonpos le_rfl
          have hprod : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t - 1) * 4) * (t - 1)) 0 1 := by
            have hst_cd : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - 1) * 4)) :=
              Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
            have hd1 := (hst_cd.differentiable (by simp) 1).hasDerivAt
            have hd2 : HasDerivAt (fun t : ℝ => t - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
            simpa [Pi.mul_def, hst0] using hd1.mul hd2
          simpa [fSq] using hprod.const_add 1
      have hnsq_diff : DifferentiableAt ℝ (fun w : Euc 2 => ‖w‖ ^ 2) v := by
        have hcd : ContDiff ℝ ∞ (fun w : Euc 2 => w 0 ^ 2 + w 1 ^ 2) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
        have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
          funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact hcd.differentiable (by simp) v
      have hcomp_d : HasFDerivAt (fun w : Euc 2 => fSq (‖w‖ ^ 2)) (0 : Euc 2 →L[ℝ] ℝ) v := by
        simpa [Function.comp_def] using hfSq_d.comp_hasFDerivAt v hnsq_diff.hasFDerivAt
      have hf1 : fSq (‖v‖ ^ 2) = 1 := hfSq_eq1 (by nlinarith [norm_nonneg v])
      have hsc_d : HasFDerivAt (fun w : Euc 2 => (Real.sqrt (fSq (‖w‖ ^ 2)))⁻¹) (0 : Euc 2 →L[ℝ] ℝ) v := by
        have hrt : HasFDerivAt (fun w : Euc 2 => Real.sqrt (fSq (‖w‖ ^ 2))) (0 : Euc 2 →L[ℝ] ℝ) v := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_sqrt (by rw [hf1]; exact one_ne_zero)).comp_hasFDerivAt v hcomp_d
        simpa [Function.comp_def] using
          (hasDerivAt_inv (by rw [hf1, Real.sqrt_one]; exact one_ne_zero)).comp_hasFDerivAt v hrt
      have hmul : HasFDerivAt sqV
          ((Real.sqrt (fSq (‖v‖ ^ 2)))⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
            (0 : Euc 2 →L[ℝ] ℝ).smulRight (id v)) v :=
        (hsc_d.smul (hasFDerivAt_id v)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      rw [hf1, Real.sqrt_one, inv_one, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] at hmul
      exact hmul
    have hWsq_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Wsq z₀) ∘ Wsq) z₀) := by
      have hz0_snd : ‖euc4SndCLM z₀‖ ≤ 1 := by
        rw [show euc4SndCLM z₀ = p.2.1 from swarmW13_euc4Snd_prod p.1.1 p.2.1]
        exact norm_le_one_of_closedD2 p.2
      have hz0_eq : Wsq z₀ = W.extMap z₀ := hWsq_eq_on_ball z₀ hz0_snd
      let Ψ : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (euc4FstCLM w, sqV (euc4SndCLM w))
      have hΨ_z0 : Ψ z₀ = z₀ := by
        dsimp only [Ψ]; rw [hsqV_eq hz0_snd, swarmW13_euc2Prod_fst_snd]
      have hΨ_fd : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ Euc4) z₀ := by
        have h1 := euc4FstCLM.hasFDerivAt (x := z₀)
        have h2 := (hsqV_fd_id (euc4SndCLM z₀) hz0_snd).comp z₀ euc4SndCLM.hasFDerivAt
        have h3 := euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (h1.prodMk h2)
        refine h3.congr_fderiv ?_
        ext w i; change (euc2ProdToEuc4 (euc4FstCLM w, euc4SndCLM w)) i = w i
        rw [swarmW13_euc2Prod_fst_snd]
      have hW_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap z₀) ∘ W.extMap) z₀ :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp
            z₀ W.contMDiff_extMap.contMDiffAt)
      have hcomp : chartAt Euc4 (Wsq z₀) ∘ Wsq = (chartAt Euc4 (W.extMap z₀) ∘ W.extMap) ∘ Ψ := by
        funext w; rw [hz0_eq]; rfl
      rw [hcomp, fderiv_comp z₀ (hΨ_z0.symm ▸ hW_cd.differentiableAt (by simp)) hΨ_fd.differentiableAt,
        hΨ_z0, hΨ_fd.fderiv, ContinuousLinearMap.comp_id]
      exact hW_bij p
    by_cases hex : ∃ j : Fin N, ‖euc4FstCLM z₀ - c j‖ < rad j
    · obtain ⟨j, hj⟩ := hex
      have hopen : IsOpen {w : Euc4 | ‖euc4FstCLM w - c j‖ < rad j} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      have hev : extM =ᶠ[𝓝 z₀] (Φ j) ∘ Wsq := by
        filter_upwards [hopen.mem_nhds hj] with w hw; exact hextM_in j w hw
      have heq_z0 : extM z₀ = Φ j (Wsq z₀) := hextM_in j z₀ hj
      rw [heq_z0, (hev.fun_comp (chartAt Euc4 (Φ j (Wsq z₀)))).fderiv_eq]
      exact (Φ j).bijective_fderiv_comp hWsq_md.contMDiffAt hWsq_bij
    · push Not at hex
      have hopen : IsOpen (⋂ j : Fin N, {w : Euc4 | rad j / 2 < ‖euc4FstCLM w - c j‖}) :=
        isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hz_in : z₀ ∈ ⋂ j : Fin N, {w : Euc4 | rad j / 2 < ‖euc4FstCLM w - c j‖} :=
        Set.mem_iInter.mpr fun j => by change rad j / 2 < ‖euc4FstCLM z₀ - c j‖; linarith [hex j, hrad_pos j]
      have hev : extM =ᶠ[𝓝 z₀] Wsq := by
        filter_upwards [hopen.mem_nhds hz_in] with w hw
        by_cases hw_in : ∃ j : Fin N, ‖euc4FstCLM w - c j‖ < rad j
        · obtain ⟨j, hj⟩ := hw_in
          rw [hextM_in j w hj]
          exact (hΦ_out j (Wsq w) (hAnn_out j (euc4FstCLM w) (sqV (euc4SndCLM w))
            (Set.mem_iInter.mp hw j) hj (hsqV_lt _))).1
        · push Not at hw_in; exact hextM_out w hw_in
      have heq_z0 : extM z₀ = Wsq z₀ := hextM_out z₀ hex
      rw [heq_z0, (hev.fun_comp (chartAt Euc4 (Wsq z₀))).fderiv_eq]
      exact hWsq_bij
  -- Local injectivity of `extM` on `StandardHandle` from `hbij`:
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => extM (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (extM z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ extM) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp
          z₀ hextM_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ extM) z₀).toLinearMap (hbij p)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ extM) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      (hcd.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd.toOpenPartialHomeomorph (e ∘ extM) hfd (by simp)
    have hz_src : z₀ ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hcont : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    refine ⟨handleToEuc4 ⁻¹' ph.source, hcont.continuousAt.preimage_mem_nhds (ph.open_source.mem_nhds hz_src),
      fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hz_eq : handleToEuc4 q₁ = handleToEuc4 q₂ := ph.injOn hq₁ hq₂ (congrArg e hEq)
    have h1 := congrArg euc4FstCLM hz_eq
    have h2 := congrArg euc4SndCLM hz_eq
    dsimp only [handleToEuc4] at h1 h2
    rw [swarmW13_euc4Fst_prod, swarmW13_euc4Fst_prod] at h1
    rw [swarmW13_euc4Snd_prod, swarmW13_euc4Snd_prod] at h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hcont_fr : Continuous (fun p : StandardHandle => extM (handleToEuc4 p)) :=
    hextM_md.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hfr_in : ∀ (j : Fin N) (p : StandardHandle), ‖(p.1 : Euc 2) - c j‖ < rad j →
      extM (handleToEuc4 p) = Φ j (W.framing p) := fun j p hp => by
    rw [hextM_in j (handleToEuc4 p) (by simpa [handleToEuc4, swarmW13_euc4Fst_prod] using hp),
      hWsq_eq_on_ball (handleToEuc4 p) (by simpa [handleToEuc4, swarmW13_euc4Snd_prod] using norm_le_one_of_closedD2 p.2),
      W.extMap_eq p]
  have hfr_out : ∀ p : StandardHandle, (∀ j, rad j ≤ ‖(p.1 : Euc 2) - c j‖) →
      extM (handleToEuc4 p) = W.framing p := fun p hp => by
    rw [hextM_out (handleToEuc4 p) (by simpa [handleToEuc4, swarmW13_euc4Fst_prod] using hp),
      hWsq_eq_on_ball (handleToEuc4 p) (by simpa [handleToEuc4, swarmW13_euc4Snd_prod] using norm_le_one_of_closedD2 p.2),
      W.extMap_eq p]
  have hrng : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆
      Set.range W.framing ∪ ⋃ j, Supp j := by
    rintro _ ⟨p, rfl⟩
    dsimp only
    by_cases hex : ∃ j : Fin N, ‖(p.1 : Euc 2) - c j‖ < rad j
    · obtain ⟨j, hj⟩ := hex
      rw [hfr_in j p hj]
      by_cases hS : W.framing p ∈ Supp j
      · by_cases hS' : Φ j (W.framing p) ∈ Supp j
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hS'⟩)
        · have := (hΦ_out j (Φ j (W.framing p)) hS').2
          rw [(Φ j).toHomeomorph.symm_apply_apply] at this
          exact False.elim (hS' (this ▸ hS))
      · rw [(hΦ_out j _ hS).1]; exact Or.inl ⟨p, rfl⟩
    · push Not at hex; rw [hfr_out p hex]; exact Or.inl ⟨p, rfl⟩
  let W' : CInfFramedDisc b := {
    framing := ⟨fun p => extM (handleToEuc4 p), hcont_fr⟩
    agrees_boundary := fun q => by
      have hout : ∀ j, rad j ≤ ‖(q.1.1 : Euc 2) - c j‖ := fun j => by
        by_contra hlt; push Not at hlt
        have hm := hrad_sub j (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        rw [mem_ball_zero_iff] at hm
        have hn : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        linarith
      change extM (handleToEuc4 q.1) = b.map q
      rw [hfr_out q.1 hout, W.agrees_boundary q]
    disjoint_K := by
      refine (W.disjoint_K.union_left (Set.disjoint_iUnion_left.mpr hSupp_K)).mono_left hrng
    locally_injective := hloc_inj
    extMap := extM
    contMDiff_extMap := hextM_md
    extMap_eq := fun _ => rfl }
  exact ⟨W', hfr_in, hfr_out,
    fun j x hx => hfr_in j (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx,
    fun x hx => hfr_out (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx,
    hrng, hbij⟩

end HelpersAndPiecewise

/-! ## Section 2: `ε`-Independent Single-Hit Stage 0–1 Preparation -/

section SingleHitStage01

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compactly supported ambient diffeomorphism bundle from Stage 0 (straightening) + Sub-step 1a
(sliding `u_h ↦ (-9/16, 0)` inside `ball 0 (19/32) \ F_bad`) + Sub-step 1b (straight collar slide
`(-9/16, 0) ↦ (-3/4, 0)` along `{u₁ = 0}`), completely independent of `ε`! -/
structure SwarmW13SingleHitStage01
    {K : Set M} {b_W b_M : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_cap : CInfFramedDisc b_M)
    (x_h u_h : Euc 2) (R_cut : ℝ) where
  r_h : ℝ
  r_h_pos : 0 < r_h
  ball_sub : Metric.ball x_h r_h ⊆ Metric.ball (0 : Euc 2) R_cut
  ρ_cap : ℝ
  ρ_cap_pos : 0 < ρ_cap
  ρ_cap_le : ρ_cap ≤ 1 / 8
  δ_u1 : ℝ
  δ_u1_pos : 0 < δ_u1
  δ_u1_le : δ_u1 ≤ 1 / 32
  K_u_core : Set (Euc 2)
  K_u_core_cpt : IsCompact K_u_core
  K_u_open : Set (Euc 2)
  K_u_open_isOpen : IsOpen K_u_open
  K_u_core_sub_open : K_u_core ⊆ K_u_open
  K_u_big : Set (Euc 2)
  K_u_cpt : IsCompact K_u_big
  K_u_open_sub_big : K_u_open ⊆ K_u_big
  K_u_sub : K_u_big ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ)
  ρ_tube : ℝ
  ρ_tube_pos : 0 < ρ_tube
  ρ_tube_le : ρ_tube ≤ 1
  ρ_cap_lt_tube : 4 * ρ_cap < ρ_tube
  M_inj : ∀ p₁ p₂ : StandardHandle, p₁.1.1 ∈ K_u_big → p₂.1.1 ∈ K_u_big →
    ‖(p₁.2 : Euc 2)‖ ≤ ρ_tube → ‖(p₂.2 : Euc 2)‖ ≤ ρ_tube →
    M_cap.framing p₁ = M_cap.framing p₂ → p₁ = p₂
  core_out_disj : Disjoint
    (M_cap.framing '' {p : StandardHandle | p.1.1 ∈ K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube})
    (M_cap.core '' {u : ClosedD2 | u.1 ∉ K_u_open})
  Supp01 : Set M
  Supp01_cpt : IsCompact Supp01
  Supp01_sub : Supp01 ⊆ M_cap.framing '' {p : StandardHandle | p.1.1 ∈ K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube}
  Φ01 : SmoothDiffeo4D M
  Φ01_out : ∀ y : M, y ∉ Supp01 → Φ01 y = y ∧ Φ01.toHomeomorph.symm y = y
  /-- On the outer annulus `r_h / 2 < ‖x - x_h‖ < r_h`, `W.extMap` (thinned to `s_thin`) stays outside `Supp01`. -/
  s_thin : ℝ
  s_thin_pos : 0 < s_thin
  s_thin_le : s_thin ≤ 1
  ann_outside : ∀ u v : Euc 2, r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < r_h → ‖v‖ < 3 / 2 →
    W.extMap (euc2ProdToEuc4 (u, s_thin • v)) ∉ Supp01
  /-- Every core point `x ∈ ball x_h r_h` maps under `Φ01` into one of four clean regimes:
      (1) flat cap at `(-3/4, 0)` with `‖v‖ ≤ ρ_cap`,
      (2) straight collar wall `(u₀, 0)` with `u₀ ∈ [-3/4, -9/16]` and `ρ_cap ≤ ‖v‖ ≤ 2 * ρ_cap`,
      (3) outside the collar region: `M_cap.framing (u, v)` with `u ∈ K_u_core`, `‖u‖ < 19/32`,
          and `ρ_cap ≤ ‖v‖ ≤ ρ_tube`,
      (4) unchanged outside `Supp01` and avoiding `M_cap.framing '' (ClosedD2 × closedBall 0 ρ_cap)`! -/
  core_trichotomy : ∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < r_h →
    (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_cap ∧
      Φ01 (W.core x) = M_cap.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hsq : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; norm_num
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)])⟩, v) ∧
      (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ K_u_core) ∨
    (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
      ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * ρ_cap ∧
      Φ01 (W.core x) = M_cap.framing (⟨WithLp.toLp 2 ![u₀, 0],
        mem_closedBall_zero_iff.mpr (by
          have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by
            rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
      (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ K_u_core) ∨
    (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
      ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ ρ_tube ∧
      Φ01 (W.core x) = M_cap.framing (u, v)) ∨
    (Φ01 (W.core x) = W.core x ∧ W.core x ∉ Supp01 ∧
      ∀ (u : ClosedD2) (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_cap → W.core x ≠ M_cap.framing (u, v))

/-- Auxiliary lemma: if `M_cap.core '' K_cd` (with `K_cd ⊆ ClosedD2` compact) avoids a closed set
`Avoid`, then for small enough `ρ ∈ (0, 1]`, `M_cap.framing '' (K_cd × closedBall 0 ρ)` avoids
`Avoid`! -/
lemma swarmW13_disc_tube_avoid_closed_on_closedD2 {K : Set M} {b_M : FramedDiskBoundary M K}
    (M_cap : CInfFramedDisc b_M) {K_cd : Set ClosedD2} (hKcd_cpt : IsCompact K_cd)
    {Avoid : Set M} (hAv_cl : IsClosed Avoid)
    (hAv_disj : ∀ x ∈ K_cd, M_cap.core x ∉ Avoid) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      Disjoint (M_cap.framing '' {p : StandardHandle | p.1 ∈ K_cd ∧ ‖(p.2 : Euc 2)‖ ≤ ρ}) Avoid := by
  classical
  have hopen : IsOpen ((fun p : ClosedD2 × Euc 2 => M_cap.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' Avoidᶜ) :=
    hAv_cl.isOpen_compl.preimage
      (M_cap.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hpt : ∀ x ∈ K_cd, ∃ r_x : ℝ, 0 < r_x ∧
      ∀ y : ClosedD2, dist y x < r_x → ∀ v : Euc 2, ‖v‖ < r_x →
        M_cap.extMap (euc2ProdToEuc4 (y.1, v)) ∉ Avoid := fun x hx => by
    have hx0 : (x, (0 : Euc 2)) ∈ (fun p : ClosedD2 × Euc 2 => M_cap.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' Avoidᶜ := by
      change M_cap.extMap (euc2ProdToEuc4 (x.1, 0)) ∉ Avoid
      rw [show M_cap.extMap (euc2ProdToEuc4 (x.1, 0)) = M_cap.core x from
        M_cap.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact hAv_disj x hx
    obtain ⟨r_x, hrx, hball⟩ := Metric.isOpen_iff.mp hopen (x, (0 : Euc 2)) hx0
    exact ⟨r_x, hrx, fun y hy v hv => @hball (y, v) (Metric.mem_ball.mpr (by rw [Prod.dist_eq, dist_zero_right]; exact max_lt hy hv))⟩
  choose r_x hrx_pos hrx_spec using fun x : K_cd => hpt x.1 x.2
  obtain ⟨t, ht⟩ := hKcd_cpt.elim_finite_subcover (fun x : K_cd => Metric.ball x.1 (r_x x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx_pos ⟨x, hx⟩)⟩)
  by_cases hne : t.Nonempty
  · let ρ := min ((t.inf' hne r_x) / 2) 1
    refine ⟨ρ, lt_min (half_pos ((Finset.lt_inf'_iff hne).mpr fun x _ => hrx_pos x)) zero_lt_one,
      min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hAv
    obtain ⟨b, hbt, hpb⟩ := mem_iUnion₂.mp (ht hp1)
    have hlt : ‖(p.2 : Euc 2)‖ < r_x b := by
      have h1 : ρ ≤ r_x b / 2 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le r_x hbt) (by norm_num))
      linarith [hrx_pos b]
    rw [← M_cap.extMap_eq p] at hAv
    exact hrx_spec b p.1 (Metric.mem_ball.mp hpb) p.2.1 hlt hAv
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩ _
    have := ht hp1; simp [hne] at this

/-- Auxiliary lemma: if `M_cap.core` is injective on `K_u_big` and avoids a closed set `Avoid`,
then for small enough `ρ > 0`, `M_cap.framing` is injective on `K_u_big × closedBall 0 ρ` AND
`M_cap.framing '' (K_u_big × closedBall 0 ρ)` is disjoint from `Avoid`! -/
lemma swarmW13_disc_tube_avoid_closed {K : Set M} {b_M : FramedDiskBoundary M K}
    (M_cap : CInfFramedDisc b_M) {K_u : Set (Euc 2)} (hKu_cpt : IsCompact K_u)
    (hKu_sub : K_u ⊆ OpenD2) {Avoid : Set M} (hAv_cl : IsClosed Avoid)
    (hAv_disj : ∀ u (hu : u ∈ K_u), M_cap.core ⟨u, ball_subset_closedBall (hKu_sub hu)⟩ ∉ Avoid) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      Disjoint (M_cap.framing '' {p : StandardHandle | p.1.1 ∈ K_u ∧ ‖(p.2 : Euc 2)‖ ≤ ρ}) Avoid := by
  classical
  let K_cd : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_u}
  have hKcd_cpt : IsCompact K_cd :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKu_cpt.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  obtain ⟨ρ, hρ0, hρ1, hdisj⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 M_cap hKcd_cpt hAv_cl fun x hx => hAv_disj x.1 hx
  exact ⟨ρ, hρ0, hρ1, hdisj⟩

set_option maxHeartbeats 1200000 in
/-- **Single-Hit Stage 0–1 Builder (`swarmW13_exists_singleHit_stage01`)**:
Given a regular `W` intersecting regular `M_cap` transversely at `(x_h, u_h)` (`‖x_h‖ < R_cut`,
`‖u_h‖ < 19/32`), a finite forbidden set `F_bad ⊂ OpenD2` containing ALL self-double points of
`M_cap.core` (and disjoint from `u_h` and the horizontal collar segment `[-7/8, -1/2] × {0}`), and a
closed set `Avoid_extra` disjoint from `M_cap.core '' (OpenD2 \ F_bad)`, constructs a complete
`ε`-independent `SwarmW13SingleHitStage01 W M_cap x_h u_h R_cut` whose `Supp01` is disjoint from
`Avoid_extra`! -/
theorem swarmW13_exists_singleHit_stage01
    {K : Set M} {b_W b_M : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_cap : CInfFramedDisc b_M)
    (_hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    (hM_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_cap.extMap (handleToEuc4 p)) ∘ M_cap.extMap) (handleToEuc4 p)))
    {x_h u_h : Euc 2} {R_cut : ℝ}
    (hxh_lt : ‖x_h‖ < R_cut) (hR_le1 : R_cut ≤ 1)
    (huh_lt : ‖u_h‖ < 19 / 32)
    (hHit : discCoreMap4D W x_h = discCoreMap4D M_cap u_h)
    (hTr : IsManifoldTransverseAt 4 (discCoreMap4D W) (discCoreMap4D M_cap) x_h u_h)
    {F_bad : Set (Euc 2)} (hF_fin : F_bad.Finite)
    (huh_notF : u_h ∉ F_bad)
    (hseg_notF : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) → (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ F_bad)
    (hF_dp : ∀ a b : ClosedD2, a ≠ b → M_cap.core a = M_cap.core b → a.1 ∈ F_bad ∧ b.1 ∈ F_bad)
    {Avoid_extra : Set M} (hAv_cl : IsClosed Avoid_extra)
    (hAv_disj : ∀ u : Euc 2, ∀ hu : ‖u‖ < 15 / 16, u ∉ F_bad →
      M_cap.core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉ Avoid_extra)
    {Avoid_int : Set M} (hAvInt_cl : IsClosed Avoid_int)
    (hAvInt_disj : ∀ u : Euc 2, ∀ hu : ‖u‖ ≤ 1 / 2, u ∉ F_bad →
      M_cap.core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉ Avoid_int)
    (hAvInt_uh : M_cap.core ⟨u_h, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉ Avoid_int)
    {r_max : ℝ} (hrmax_pos : 0 < r_max) :
    ∃ D : SwarmW13SingleHitStage01 W M_cap x_h u_h R_cut,
      D.r_h ≤ r_max ∧
      Disjoint D.Supp01 Avoid_extra ∧
      Disjoint
        (M_cap.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
        Avoid_extra ∧
      Disjoint D.K_u_big F_bad ∧
      Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h}) Avoid_int ∧
      Disjoint
        (M_cap.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
        Avoid_int ∧
      (∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
        W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ Avoid_int) := by
  classical
  have hW_md : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) :=
    W.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have huh_open : u_h ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith)
  -- Step 1: Extract local transverse graph of `W.core` inside `M_cap.framing` near `(x_h, u_h)`:
  obtain ⟨U_t, δ_u0, ρ_g, g, hUt_open, hxh_Ut, hδu0_pos, hρg_pos, hg_cd, hg0, hgraph_uniq, _⟩ :=
    swarmW13_exists_local_graph_of_transverse M_cap hM_bij huh_open hW_md hHit hTr
  -- Step 2: Sub-step 1a — compact slide region `K_1a ⊆ ball 0 (19/32) \ F_bad` moving `u_h ↦ (-9/16, 0)`:
  let u_mid : Euc 2 := WithLp.toLp 2 ![-(9 / 16 : ℝ), 0]
  have humid_ball : u_mid ∈ Metric.ball (0 : Euc 2) (19 / 32 : ℝ) := by
    rw [mem_ball_zero_iff]
    have hsq : ‖u_mid‖ ^ 2 = (9 / 16 : ℝ) ^ 2 := by rw [norm_sq_toLp2]; ring
    nlinarith [norm_nonneg u_mid]
  have humid_notF : u_mid ∉ F_bad := hseg_notF (-(9 / 16 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨K_1a, hK1a_cpt, hK1a_sub, hSlide1a⟩ :=
    exists_euc4_sliceSlide_moving_finite_points (R := (19 / 32 : ℝ)) (by norm_num) hF_fin
      (fun _ : Fin 1 => u_h) (fun _ : Fin 1 => u_mid)
      (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
      (fun _ => mem_ball_zero_iff.mpr huh_lt) (fun _ => humid_ball)
      (fun _ => huh_notF) (fun _ => humid_notF)
  -- Choose `δ_u1 > 0` small enough that the collar rectangle `[-7/8, -1/2] × [-δ_u1, δ_u1]` lies inside
  -- `ball 0 (15/16) \ F_bad`:
  let segCpt : Set (Euc 2) := (fun t : ℝ => (WithLp.toLp 2 ![t, 0] : Euc 2)) '' Set.Icc (-(7 / 8 : ℝ)) (-(1 / 2 : ℝ))
  have hseg_cpt : IsCompact segCpt :=
    isCompact_Icc.image (by
      have hcd : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 ![t, 0] : Euc 2)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i; exact contDiff_id; exact contDiff_const)
      exact hcd.continuous)
  have hOpen_safe : IsOpen (Metric.ball (0 : Euc 2) (15 / 16 : ℝ) \ F_bad) :=
    Metric.isOpen_ball.sdiff hF_fin.isClosed
  have hseg_sub : segCpt ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ) \ F_bad := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨mem_ball_zero_iff.mpr ?_, hseg_notF t ht1 ht2⟩
    have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
  obtain ⟨δ_seg, hδseg_pos, hδseg_sub⟩ := hseg_cpt.exists_thickening_subset_open hOpen_safe hseg_sub
  let δ_u1 : ℝ := min (δ_seg / 2) (1 / 32)
  have hδu1_pos : 0 < δ_u1 := lt_min (by positivity) (by norm_num)
  have hδu1_le : δ_u1 ≤ 1 / 32 := min_le_right _ _
  let K_1b : Set (Euc 2) := {u : Euc 2 | -(7 / 8 : ℝ) ≤ u 0 ∧ u 0 ≤ -(1 / 2 : ℝ) ∧ |u 1| ≤ δ_u1}
  have hK1b_cpt : IsCompact K_1b := by
    have hEq : K_1b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi Set.univ (![Set.Icc (-(7 / 8 : ℝ)) (-(1 / 2 : ℝ)), Set.Icc (-δ_u1) δ_u1]) := by
      ext u; constructor
      · rintro ⟨h0l, h0h, h1⟩
        refine ⟨u.ofLp, fun j _ => by fin_cases j; exact ⟨h0l, h0h⟩; exact abs_le.mp h1, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨(hf 0 (mem_univ _)).1, (hf 0 (mem_univ _)).2, abs_le.mpr (hf 1 (mem_univ _))⟩
    rw [hEq]
    exact (isCompact_univ_pi fun j : Fin 2 => by fin_cases j <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hK1b_sub : K_1b ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ) \ F_bad := fun u hu => by
    refine hδseg_sub (Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![u 0, 0], ⟨u 0, ⟨hu.1, hu.2.1⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖u - WithLp.toLp 2 ![u 0, 0]‖ ^ 2 = u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hab : |u 1| < δ_seg := lt_of_le_of_lt hu.2.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδseg_pos))
    have hsq_lt : u 1 ^ 2 < δ_seg ^ 2 := by rw [← sq_abs (u 1)]; nlinarith [abs_nonneg (u 1)]
    nlinarith [norm_nonneg (u - WithLp.toLp 2 ![u 0, 0])]
  -- Also pick `δ_u ≤ δ_u0` so `closedBall u_h δ_u ⊆ ball 0 (19/32) \ F_bad`!
  have hOpen19 : IsOpen (Metric.ball (0 : Euc 2) (19 / 32 : ℝ) \ F_bad) :=
    Metric.isOpen_ball.sdiff hF_fin.isClosed
  obtain ⟨δ_h, hδh_pos, hδh_sub⟩ := Metric.isOpen_iff.mp hOpen19 u_h ⟨mem_ball_zero_iff.mpr huh_lt, huh_notF⟩
  let δ_u : ℝ := min δ_u0 (δ_h / 2)
  have hδu_pos : 0 < δ_u := lt_min hδu0_pos (by positivity)
  have hBuh_sub : Metric.closedBall u_h δ_u ⊆ Metric.ball (0 : Euc 2) (19 / 32 : ℝ) \ F_bad :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδh_pos))).trans hδh_sub
  -- Combine compact `K_u_core := closedBall u_h δ_u ∪ K_1a ∪ K_1b`, and thicken slightly inside `ball 0 (15/16) \ F_bad`
  -- to `K_u_big` so `M_cap.framing` is injective on an OPEN neighborhood `Ω` of `K_u_core × closedBall 0 ρ_tube`!
  let K_u_core : Set (Euc 2) := Metric.closedBall u_h δ_u ∪ K_1a ∪ K_1b
  have hKcore_cpt : IsCompact K_u_core :=
    ((isCompact_closedBall u_h δ_u).union hK1a_cpt).union hK1b_cpt
  have hKcore_sub : K_u_core ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ) \ F_bad := by
    rintro u ((h | h) | h)
    · exact ⟨Metric.ball_subset_ball (by norm_num) (hBuh_sub h).1, (hBuh_sub h).2⟩
    · exact ⟨Metric.ball_subset_ball (by norm_num) (hK1a_sub h).1, (hK1a_sub h).2⟩
    · exact hK1b_sub h
  obtain ⟨δ_pad, hδpad_pos, hδpad_sub⟩ := hKcore_cpt.exists_thickening_subset_open hOpen_safe hKcore_sub
  let K_u_big : Set (Euc 2) := Metric.cthickening (δ_pad / 2) K_u_core
  have hKbig_cpt : IsCompact K_u_big := hKcore_cpt.cthickening
  have hKbig_sub_safe : K_u_big ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ) \ F_bad :=
    (Metric.cthickening_subset_thickening' (by positivity) (half_lt_self hδpad_pos) K_u_core).trans hδpad_sub
  have hKbig_sub15 : K_u_big ⊆ Metric.ball (0 : Euc 2) (15 / 16 : ℝ) := fun u hu => (hKbig_sub_safe hu).1
  have hKbig_open : K_u_big ⊆ OpenD2 := fun u hu => Metric.ball_subset_ball (by norm_num) (hKbig_sub15 hu)
  have hKbig_disjF : Disjoint K_u_big F_bad :=
    Set.disjoint_left.mpr fun u hu hF => (hKbig_sub_safe hu).2 hF
  -- Step 3: Choose `r_h > 0` FIRST (independent of `ρ_v`!) using isolated transverse intersection &
  -- local injectivity of `W.core` at `x_h`, so the outer annulus `r_h / 2 ≤ ‖x - x_h‖ ≤ r_h` avoids
  -- ALL of `Set.range M_cap.core`!
  have hxh_cd : x_h ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
  let x_h_cd : ClosedD2 := ⟨x_h, hxh_cd⟩
  let u_h_cd : ClosedD2 := ⟨u_h, ball_subset_closedBall huh_open⟩
  have hW_core_xh : W.core x_h_cd = M_cap.core u_h_cd := by
    have h1 : W.core x_h_cd = discCoreMap4D W x_h := (W.extMap_eq (x_h_cd, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have h2 : M_cap.core u_h_cd = discCoreMap4D M_cap u_h := (M_cap.extMap_eq (u_h_cd, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [h1, h2, hHit]
  obtain ⟨U_winj, hUwinj_nhds, hUwinj⟩ := W.locally_injective (x_h_cd, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨r_inj, hrinj_pos, hrinj_ball⟩ := Metric.mem_nhds_iff.mp hUwinj_nhds
  let K_far_M : Set ClosedD2 := {u : ClosedD2 | δ_u ≤ ‖(u : Euc 2) - u_h‖}
  have hKfar_cpt : IsCompact K_far_M :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)) (Set.subset_univ _)
  have hMfar_cl : IsClosed (M_cap.core '' K_far_M) := (hKfar_cpt.image M_cap.core.continuous).isClosed
  have hxh_not_Mfar : discCoreMap4D W x_h ∉ M_cap.core '' K_far_M := by
    rintro ⟨u, hu, hEq⟩
    have hEq' : M_cap.core u = M_cap.core u_h_cd := by
      rw [hEq, ← hW_core_xh]; exact W.extMap_eq (x_h_cd, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hne : u ≠ u_h_cd := fun h => by rw [h] at hu; simp [K_far_M, u_h_cd] at hu; linarith
    exact huh_notF (hF_dp u u_h_cd hne hEq').2
  have hxh_not_AvInt : discCoreMap4D W x_h ∉ Avoid_int := by
    rw [hHit, show discCoreMap4D M_cap u_h = M_cap.core u_h_cd from
      M_cap.extMap_eq (u_h_cd, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hAvInt_uh
  have hOpen_xh : IsOpen (U_t ∩ Metric.ball (0 : Euc 2) R_cut ∩
      (discCoreMap4D W ⁻¹' (M_cap.core '' K_far_M ∪ Avoid_int)ᶜ)) :=
    (hUt_open.inter Metric.isOpen_ball).inter
      ((hMfar_cl.union hAvInt_cl).isOpen_compl.preimage hW_md.continuous)
  have hxh_in_open : x_h ∈ U_t ∩ Metric.ball (0 : Euc 2) R_cut ∩
      (discCoreMap4D W ⁻¹' (M_cap.core '' K_far_M ∪ Avoid_int)ᶜ) :=
    ⟨⟨hxh_Ut, mem_ball_zero_iff.mpr hxh_lt⟩, fun h => h.elim hxh_not_Mfar hxh_not_AvInt⟩
  obtain ⟨r_0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hOpen_xh x_h hxh_in_open
  let r_h : ℝ := min (min (r_0 / 2) (r_inj / 2)) r_max
  have hrh_pos : 0 < r_h := lt_min (lt_min (by positivity) (by positivity)) hrmax_pos
  have hcb_rh_sub : Metric.closedBall x_h r_h ⊆ U_t ∩ Metric.ball (0 : Euc 2) R_cut ∩
      (discCoreMap4D W ⁻¹' (M_cap.core '' K_far_M ∪ Avoid_int)ᶜ) :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr0_pos))).trans hr0_sub
  have hW_ball_sub : Metric.ball x_h r_h ⊆ Metric.ball (0 : Euc 2) R_cut :=
    fun x hx => (hcb_rh_sub (Metric.ball_subset_closedBall hx)).1.2
  have hW_cb_disj_AvInt : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ r_h}) Avoid_int := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hAv
    have hmem : discCoreMap4D W x.1 ∉ M_cap.core '' K_far_M ∪ Avoid_int :=
      (hcb_rh_sub (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))).2
    rw [show discCoreMap4D W x.1 = W.core x from W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)] at hmem
    exact hmem (Or.inr hAv)
  let K_Wcb : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ r_h}
  have hKWcb_cpt : IsCompact K_Wcb :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const) (Set.subset_univ _)
  let K_Wann : Set ClosedD2 := {x : ClosedD2 | r_h / 2 ≤ ‖(x : Euc 2) - x_h‖ ∧ ‖(x : Euc 2) - x_h‖ ≤ r_h}
  have hKWann_cpt : IsCompact K_Wann :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
        (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)) (Set.subset_univ _)
  have hAnn_cl : IsClosed (W.core '' K_Wann) := (hKWann_cpt.image W.core.continuous).isClosed
  have hAnn_disj_Mcore : ∀ u : ClosedD2, M_cap.core u ∉ W.core '' K_Wann := by
    rintro u ⟨x, ⟨hxlo, hxhi⟩, hEq⟩
    have hmem := hcb_rh_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hxhi))
    have hWx_eq : discCoreMap4D W x.1 = W.core x := W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hu_near : ‖(u : Euc 2) - u_h‖ < δ_u := by
      by_contra hge; push Not at hge
      exact hmem.2 (Or.inl ⟨u, hge, by rw [hWx_eq, ← hEq]⟩)
    have hEq_ext : M_cap.extMap (euc2ProdToEuc4 (u.1, 0)) = discCoreMap4D W x.1 :=
      (M_cap.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hEq.symm.trans hWx_eq.symm)
    have hu_g0 : u.1 = g 0 := hgraph_uniq x.1 hmem.1.1 u.1 (0 : Euc 2)
      (lt_of_lt_of_le hu_near (min_le_left _ _)) (by rw [norm_zero]; exact hρg_pos) hEq_ext
    have hu_eq : u = u_h_cd := Subtype.ext (hu_g0.trans hg0)
    have hWx_eq_xh : W.core x = W.core x_h_cd := by rw [hEq, hu_eq, hW_core_xh]
    have hx_in_inj : (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U_winj := by
      refine hrinj_ball (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change dist x.1 x_h < r_inj
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hxhi (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hrinj_pos))
    have hxh_in_inj : (x_h_cd, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U_winj :=
      hrinj_ball (Metric.mem_ball_self hrinj_pos)
    have hEq_p := hUwinj hx_in_inj hxh_in_inj hWx_eq_xh
    have hxx : x.1 = x_h := congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hEq_p
    rw [hxx, sub_self, norm_zero] at hxlo; linarith
  -- Step 4: Global injectivity of `M_cap.framing` on `K_u_big × closedBall 0 ρ_inj` AND all four
  -- tube-clearance radii BEFORE picking `ρ_v`!
  let K_cd : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_u_big}
  have hKcd_cpt : IsCompact K_cd :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKbig_cpt.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  have hKcd_inj : Set.InjOn M_cap.core K_cd := fun a ha b hb hEq => by
    by_contra hne
    exact Set.disjoint_left.mp hKbig_disjF ha (hF_dp a b hne hEq).1
  obtain ⟨ρ_inj, hρinj_pos, hρinj_le1, hM_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj M_cap hKcd_cpt hKcd_inj
  obtain ⟨ρ_av, hρav_pos, hρav_le1, hM_av⟩ :=
    swarmW13_disc_tube_avoid_closed M_cap hKbig_cpt hKbig_open (hAv_cl.union hAnn_cl)
      fun u hu => by
        rintro (h1 | h2)
        · exact hAv_disj u (mem_ball_zero_iff.mp (hKbig_sub15 hu)) (hKbig_sub_safe hu).2 h1
        · exact hAnn_disj_Mcore ⟨u, ball_subset_closedBall (hKbig_open hu)⟩ h2
  let K_core_int : Set (Euc 2) := K_u_core ∩ Metric.closedBall (0 : Euc 2) (1 / 2)
  have hKci_cpt : IsCompact K_core_int := hKcore_cpt.inter_right isClosed_closedBall
  have hKci_open : K_core_int ⊆ OpenD2 := fun u hu => hKbig_open (Metric.self_subset_cthickening _ hu.1)
  obtain ⟨ρ_avInt, hρavInt_pos, _, hM_avInt⟩ :=
    swarmW13_disc_tube_avoid_closed M_cap hKci_cpt hKci_open hAvInt_cl fun u hu =>
      hAvInt_disj u (mem_closedBall_zero_iff.mp hu.2) (hKcore_sub hu.1).2
  let K_u_open : Set (Euc 2) := Metric.thickening (δ_pad / 2) K_u_core
  have hKuopen_open : IsOpen K_u_open := Metric.isOpen_thickening
  have hKcore_sub_open : K_u_core ⊆ K_u_open := Metric.self_subset_thickening (by positivity) K_u_core
  have hKuopen_sub_big : K_u_open ⊆ K_u_big := Metric.thickening_subset_cthickening _ _
  let K_out_cd : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ K_u_open}
  have hKout_cpt : IsCompact K_out_cd :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKuopen_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)
  have hKout_cl : IsClosed (M_cap.core '' K_out_cd) := (hKout_cpt.image M_cap.core.continuous).isClosed
  have hKcore_open : K_u_core ⊆ OpenD2 := fun u hu => hKbig_open (hKuopen_sub_big (hKcore_sub_open hu))
  obtain ⟨ρ_out, hρout_pos, _, hM_out⟩ :=
    swarmW13_disc_tube_avoid_closed M_cap hKcore_cpt hKcore_open hKout_cl fun u hu => by
      rintro ⟨v, hv, hEq⟩
      have hne : v ≠ ⟨u, ball_subset_closedBall (hKcore_open hu)⟩ := fun h =>
        hv (by rw [h]; exact hKcore_sub_open hu)
      exact (hKcore_sub hu).2 (hF_dp v ⟨u, ball_subset_closedBall (hKcore_open hu)⟩ hne hEq).2
  obtain ⟨ρ_far, hρfar_pos, _, hM_far⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 M_cap hKfar_cpt (hKWcb_cpt.image W.core.continuous).isClosed
      fun u hu => by
        rintro ⟨x, hx, hEq⟩
        have hmem := hcb_rh_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx))
        have hWx_eq : discCoreMap4D W x.1 = W.core x := W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact hmem.2 (Or.inl ⟨u, hu, by rw [hWx_eq, ← hEq]⟩)
  let ρ_lim : ℝ := min (min (ρ_inj / 2) (ρ_av / 2)) (min (min (ρ_avInt / 2) (ρ_out / 2)) (min (ρ_far / 2) (1 / 2)))
  have hρlim_pos : 0 < ρ_lim :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num)))
  obtain ⟨ρ_v, S0, hρv_pos, hρv_le, hS0_cd, hS0_scd, hS0_snd, hS0_str, hS0_out⟩ :=
    swarmW13_exists_straighten_graph_euc4 hρg_pos hδu_pos hρlim_pos hg_cd hg0
  have hρv_lt_g : ρ_v < ρ_g := lt_of_le_of_lt (hρv_le.trans (min_le_left _ _)) (half_lt_self hρg_pos)
  have hρv_le_lim : ρ_v ≤ ρ_lim := hρv_le.trans (min_le_right _ _)
  let ρ_1a : ℝ := ρ_v / 2
  let ρ_cap : ℝ := ρ_v / 8
  have hρ1a_eq : ρ_1a = ρ_v / 2 := rfl
  have hρcap_eq : ρ_cap = ρ_v / 8 := rfl
  have hρ1a_pos : 0 < ρ_1a := by positivity
  have hρcap_pos : 0 < ρ_cap := by positivity
  have hρv_le_half : ρ_v ≤ 1 / 2 :=
    hρv_le_lim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρcap_le8 : ρ_cap ≤ 1 / 8 := by linarith [hρcap_eq]
  have hρv_le_inj : ρ_v ≤ ρ_inj / 2 := hρv_le_lim.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρv_le_av : ρ_v ≤ ρ_av / 2 := hρv_le_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρv_le_avInt : ρ_v ≤ ρ_avInt / 2 :=
    hρv_le_lim.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρv_le_out : ρ_v ≤ ρ_out / 2 :=
    hρv_le_lim.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρv_le_far : ρ_v ≤ ρ_far / 2 :=
    hρv_le_lim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨S1a, hS1a_cd, hS1a_scd, hS1a_snd, hS1a_pt, hS1a_out⟩ := hSlide1a hρ1a_pos
  obtain ⟨S1b, hS1b_cd, hS1b_scd, hS1b_oth, hS1b_pt, hS1b_bd, hS1b_out⟩ :=
    swarmW13_exists_straightCollarSlide_euc4 hδu1_pos hρcap_pos
  let S_all : Euc4 ≃ₜ Euc4 := (S0.trans S1a).trans S1b
  have hSall_cd : ContDiff ℝ ∞ S_all := hS1b_cd.comp (hS1a_cd.comp hS0_cd)
  have hSall_scd : ContDiff ℝ ∞ S_all.symm := hS0_scd.comp (hS1a_scd.comp hS1b_scd)
  have hSall_snd : ∀ z : Euc4, euc4SndCLM (S_all z) = euc4SndCLM z := fun z => by
    change euc4SndCLM (S1b (S1a (S0 z))) = euc4SndCLM z
    have h1 : euc4SndCLM (S1b (S1a (S0 z))) = euc4SndCLM (S1a (S0 z)) := by
      ext i; fin_cases i
      · exact (hS1b_oth _).2.1
      · exact (hS1b_oth _).2.2.1
    rw [h1, (hS1a_snd _).1, (hS0_snd _).1]
  let K₀ : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ K_u_core ∧ ‖euc4SndCLM z‖ ≤ ρ_v}
  have hK₀_cpt : IsCompact K₀ := by
    have hEq : K₀ = euc2ProdToEuc4 '' (K_u_core ×ˢ Metric.closedBall (0 : Euc 2) ρ_v) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(euc4FstCLM z, euc4SndCLM z), ⟨h1, mem_closedBall_zero_iff.mpr h2⟩, swarmW13_euc2Prod_fst_snd z⟩
      · rintro ⟨⟨u, v⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa [swarmW13_euc4Fst_prod] using h1,
          by simpa [swarmW13_euc4Snd_prod] using mem_closedBall_zero_iff.mp h2⟩
    rw [hEq]
    exact (hKcore_cpt.prod (isCompact_closedBall (0 : Euc 2) ρ_v)).image euc2ProdToEuc4CLM.continuous
  let Ω : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ K_u_open ∧ ‖euc4SndCLM z‖ < ρ_inj}
  have hΩ_open : IsOpen Ω :=
    (hKuopen_open.preimage euc4FstCLM.continuous).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hK₀_sub_Ω : K₀ ⊆ Ω := fun z ⟨h1, h2⟩ => ⟨hKcore_sub_open h1, by linarith⟩
  have hSall_out : ∀ z : Euc4, z ∉ K₀ → S_all z = z ∧ S_all.symm z = z := fun z hz => by
    have hsplit : euc4FstCLM z ∉ K_u_core ∨ ρ_v < ‖euc4SndCLM z‖ := by
      by_contra hnot; push Not at hnot; exact hz ⟨hnot.1, hnot.2⟩
    have h0_out : S0 z = z ∧ S0.symm z = z := by
      rw [← swarmW13_euc2Prod_fst_snd z]
      refine hS0_out (euc4FstCLM z) (euc4SndCLM z) ?_
      rcases hsplit with hu | hv
      · left; by_contra hlt; push Not at hlt
        exact hu (Or.inl (Or.inl (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))))
      · exact Or.inr hv.le
    have h1a_out : S1a z = z ∧ S1a.symm z = z := by
      rw [← swarmW13_euc2Prod_fst_snd z]
      refine hS1a_out (euc4FstCLM z) (euc4SndCLM z) ?_
      rcases hsplit with hu | hv
      · exact Or.inl fun h => hu (Or.inl (Or.inr h))
      · exact Or.inr (by linarith [hρ1a_eq])
    have h1b_out : S1b z = z ∧ S1b.symm z = z := by
      refine hS1b_out z ?_
      rcases hsplit with hu | hv
      · by_contra hnot; push Not at hnot
        have hK1b_mem : euc4FstCLM z ∈ K_1b := ⟨hnot.1.le, hnot.2.1.le, hnot.2.2.1.le⟩
        exact hu (Or.inr hK1b_mem)
      · exact Or.inr (Or.inr (Or.inr (by linarith [hρcap_eq])))
    exact ⟨by change S1b (S1a (S0 z)) = z; rw [h0_out.1, h1a_out.1, h1b_out.1],
      by change S0.symm (S1a.symm (S1b.symm z)) = z; rw [h1b_out.2, h1a_out.2, h0_out.2]⟩
  have hΩ_handle : ∀ z ∈ Ω, ∃ p : StandardHandle, handleToEuc4 p = z ∧ p.1.1 ∈ K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_inj :=
    fun z ⟨h1, h2⟩ => by
      have hbig : euc4FstCLM z ∈ K_u_big := hKuopen_sub_big h1
      have hopen1 : ‖euc4FstCLM z‖ < 1 := mem_ball_zero_iff.mp (hKbig_open hbig)
      refine ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hopen1.le⟩,
        ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr (by linarith)⟩),
        swarmW13_euc2Prod_fst_snd z, hbig, h2.le⟩
  have hM_bij_Ω : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (M_cap.extMap z) ∘ M_cap.extMap) z) :=
    fun z hz => by obtain ⟨p, hp, _, _⟩ := hΩ_handle z hz; rw [← hp]; exact hM_bij p
  have hM_inj_Ω : Set.InjOn M_cap.extMap Ω := fun z₁ hz₁ z₂ hz₂ hEq => by
    obtain ⟨p₁, hp₁, hb₁, hv₁⟩ := hΩ_handle z₁ hz₁
    obtain ⟨p₂, hp₂, hb₂, hv₂⟩ := hΩ_handle z₂ hz₂
    rw [← hp₁, ← hp₂, M_cap.extMap_eq p₁, M_cap.extMap_eq p₂] at hEq
    have := hM_inj p₁ p₂ hb₁ hb₂ hv₁ hv₂ hEq
    rw [← hp₁, ← hp₂, this]
  obtain ⟨Φ01, hΦ01_on, hΦ01_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold hΩ_open hK₀_cpt hK₀_sub_Ω
    M_cap.contMDiff_extMap.contMDiffOn hM_bij_Ω hM_inj_Ω S_all hSall_cd hSall_scd hSall_out
  let Supp01 : Set M := M_cap.extMap '' K₀
  have hSupp_cpt : IsCompact Supp01 := hK₀_cpt.image M_cap.contMDiff_extMap.continuous
  have hSupp_sub : Supp01 ⊆ M_cap.framing '' {p : StandardHandle | p.1.1 ∈ K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_v} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, _, _⟩ := hΩ_handle z (hK₀_sub_Ω hz)
    refine ⟨p, ⟨?_, ?_⟩, by rw [← M_cap.extMap_eq p, hp]⟩
    · have h1 := hz.1; rw [← hp, handleToEuc4, swarmW13_euc4Fst_prod] at h1; exact h1
    · have h2 := hz.2; rw [← hp, handleToEuc4, swarmW13_euc4Snd_prod] at h2; exact h2
  have hSupp_disj_av_ann : Disjoint Supp01 (Avoid_extra ∪ W.core '' K_Wann) := by
    refine hM_av.mono_left (hSupp_sub.trans ?_)
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p, ⟨hKuopen_sub_big (hKcore_sub_open h1), h2.trans (by linarith)⟩, rfl⟩
  have hSupp_disj_av : Disjoint Supp01 Avoid_extra := hSupp_disj_av_ann.mono_right Set.subset_union_left
  -- Step 5: Pick `s_thin ∈ (0, 1]` so `W.extMap (u, s_thin • v) ∉ Supp01 ∪ Avoid_int` on the outer annulus!
  obtain ⟨ρ_W, hρW_pos, _, hW_ann_av⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 W hKWann_cpt (hSupp_cpt.isClosed.union hAvInt_cl)
      fun x hx => by
        rintro (hS | hI)
        · exact Set.disjoint_left.mp hSupp_disj_av_ann hS (Or.inr ⟨x, hx, rfl⟩)
        · exact Set.disjoint_left.mp hW_cb_disj_AvInt ⟨x, hx.2, rfl⟩ hI
  let s_thin : ℝ := min (ρ_W / 2) (1 / 2)
  have hsthin_pos : 0 < s_thin := lt_min (by positivity) (by norm_num)
  have hsthin_le : s_thin ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hann_out_both : ∀ u v : Euc 2, r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < r_h → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, s_thin • v)) ∉ Supp01 ∪ Avoid_int := by
    intro u v hlo hhi hv
    have hu_in : ‖u‖ < 1 := lt_of_lt_of_le (mem_ball_zero_iff.mp (hW_ball_sub (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))) hR_le1
    have hsv_le : ‖s_thin • v‖ ≤ ρ_W := by
      rw [norm_smul, Real.norm_of_nonneg hsthin_pos.le]
      have hs1 : s_thin ≤ ρ_W / 2 := min_le_left _ _
      nlinarith [norm_nonneg v]
    have hsv_le1 : ‖s_thin • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hsthin_pos.le]
      have hs2 : s_thin ≤ 1 / 2 := min_le_right _ _
      nlinarith [norm_nonneg v]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_in.le⟩, ⟨s_thin • v, mem_closedBall_zero_iff.mpr hsv_le1⟩)
    rw [show W.extMap (euc2ProdToEuc4 (u, s_thin • v)) = W.framing p from W.extMap_eq p]
    exact Set.disjoint_left.mp hW_ann_av ⟨p, ⟨⟨hlo.le, hhi.le⟩, hsv_le⟩, rfl⟩
  -- Step 6: Prove `core_trichotomy` on `Metric.ball x_h r_h`!
  have hcore_tri : ∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < r_h →
      (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_cap ∧
        Φ01 (W.core x) = M_cap.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; norm_num
            nlinarith [norm_nonneg (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ K_u_core) ∨
      (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
        ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * ρ_cap ∧
        Φ01 (W.core x) = M_cap.framing (⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by
              rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ K_u_core) ∨
      (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
        ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ ρ_v ∧
        Φ01 (W.core x) = M_cap.framing (u, v)) ∨
      (Φ01 (W.core x) = W.core x ∧ W.core x ∉ Supp01 ∧
        ∀ (u : ClosedD2) (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_cap → W.core x ≠ M_cap.framing (u, v)) := by
    intro x hx
    have hx_cb : x ∈ K_Wcb := hx.le
    by_cases hS : W.core x ∈ Supp01
    · obtain ⟨z, hzK₀, hzEq⟩ := hS
      obtain ⟨p_z, hpz, _, _⟩ := hΩ_handle z (hK₀_sub_Ω hzK₀)
      set u : Euc 2 := euc4FstCLM z
      set v : Euc 2 := euc4SndCLM z
      have hpz1 : p_z.1.1 = u := by
        have := congrArg euc4FstCLM hpz; rw [handleToEuc4, swarmW13_euc4Fst_prod] at this; exact this
      have hpz2 : p_z.2.1 = v := by
        have := congrArg euc4SndCLM hpz; rw [handleToEuc4, swarmW13_euc4Snd_prod] at this; exact this
      have hv_le : ‖v‖ ≤ ρ_v := hzK₀.2
      have hWx_fr : W.core x = M_cap.framing p_z := by rw [← hzEq, ← M_cap.extMap_eq p_z, hpz]
      have hu_near : ‖u - u_h‖ < δ_u := by
        by_contra hge; push Not at hge
        have hfar : p_z.1 ∈ K_far_M := by change δ_u ≤ ‖p_z.1.1 - u_h‖; rwa [hpz1]
        have hv_far : ‖(p_z.2 : Euc 2)‖ ≤ ρ_far := by rw [hpz2]; linarith
        exact Set.disjoint_left.mp hM_far ⟨p_z, ⟨hfar, hv_far⟩, rfl⟩ ⟨x, hx_cb, hWx_fr⟩
      have hWx_ext : M_cap.extMap (euc2ProdToEuc4 (u, v)) = discCoreMap4D W x.1 := by
        rw [swarmW13_euc2Prod_fst_snd, hzEq]
        exact (W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hu_gv : u = g v := hgraph_uniq x.1 (hcb_rh_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le))).1.1
        u v (lt_of_lt_of_le hu_near (min_le_left _ _)) (lt_of_le_of_lt hv_le hρv_lt_g) hWx_ext
      have hz_gv : z = euc2ProdToEuc4 (g v, v) := by
        rw [← swarmW13_euc2Prod_fst_snd z, ← hu_gv]
      have hΦ_eq : Φ01 (W.core x) = M_cap.extMap (S_all z) := by
        rw [← hzEq]; exact (hΦ01_on z (hK₀_sub_Ω hzK₀)).1
      by_cases hv1 : ‖v‖ ≤ ρ_cap
      · left
        have hS0z : S0 z = euc2ProdToEuc4 (u_h, v) := by
          rw [hz_gv]; exact hS0_str v (by linarith [hρcap_eq])
        have hS1az : S1a (S0 z) = euc2ProdToEuc4 (u_mid, v) := by
          rw [hS0z]; exact hS1a_pt (0 : Fin 1) v (by linarith [hρcap_eq, hρ1a_eq])
        have hSall_z : S_all z = euc2ProdToEuc4 (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0], v) := by
          change S1b (S1a (S0 z)) = _; rw [hS1az]; exact hS1b_pt v hv1
        refine ⟨p_z.2, by rwa [hpz2], ?_, Or.inr ⟨by norm_num, by norm_num, by simp [hδu1_pos.le]⟩⟩
        rw [hΦ_eq, hSall_z, ← M_cap.extMap_eq]; congr 1; simp [handleToEuc4, hpz2]
      · push Not at hv1
        by_cases hv2 : ‖v‖ ≤ 2 * ρ_cap
        · right; left
          have hS0z : S0 z = euc2ProdToEuc4 (u_h, v) := by
            rw [hz_gv]; exact hS0_str v (by linarith [hρcap_eq])
          have hS1az : S1a (S0 z) = euc2ProdToEuc4 (u_mid, v) := by
            rw [hS0z]; exact hS1a_pt (0 : Fin 1) v (by linarith [hρcap_eq, hρ1a_eq])
          let u₀ : ℝ := S1b (euc2ProdToEuc4 (u_mid, v)) 0
          have hu₀_bd := hS1b_bd v
          have hSall_z : S_all z = euc2ProdToEuc4 (WithLp.toLp 2 ![u₀, 0], v) := by
            change S1b (S1a (S0 z)) = _; rw [hS1az]
            have hoth := hS1b_oth (euc2ProdToEuc4 (u_mid, v))
            ext i; fin_cases i
            · rfl
            · simpa [u_mid, euc2ProdToEuc4, mkEuc4] using hoth.1
            · simpa [u_mid, euc2ProdToEuc4, mkEuc4] using hoth.2.1
            · simpa [u_mid, euc2ProdToEuc4, mkEuc4] using hoth.2.2.1
          refine ⟨u₀, p_z.2, hu₀_bd.1, hu₀_bd.2, by rw [hpz2]; exact hv1.le, by rwa [hpz2], ?_,
            Or.inr ⟨by change -(7 / 8 : ℝ) ≤ u₀; linarith [hu₀_bd.1], by change u₀ ≤ -(1 / 2 : ℝ); linarith [hu₀_bd.2],
              by simp [hδu1_pos.le]⟩⟩
          rw [hΦ_eq, hSall_z, ← M_cap.extMap_eq]; congr 1; simp [handleToEuc4, hpz2]
        · push Not at hv2
          right; right; left
          have hS1b_fix : S_all z = S1a (S0 z) := by
            change S1b (S1a (S0 z)) = S1a (S0 z)
            refine (hS1b_out (S1a (S0 z)) (Or.inr (Or.inr (Or.inr ?_)))).1
            rw [(hS1a_snd (S0 z)).1, (hS0_snd z).1]; exact hv2.le
          have hS0_in_cb : euc4FstCLM (S0 z) ∈ Metric.closedBall u_h δ_u := by
            by_contra hnot
            have hgt : δ_u < ‖euc4FstCLM (S0 z) - u_h‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hnot; exact lt_of_not_ge hnot
            have hfix : S0.symm (S0 z) = S0 z := by
              have h := (hS0_out (euc4FstCLM (S0 z)) (euc4SndCLM (S0 z)) (Or.inl hgt.le)).2
              rwa [swarmW13_euc2Prod_fst_snd] at h
            rw [S0.symm_apply_apply] at hfix
            have : u = euc4FstCLM (S0 z) := congrArg euc4FstCLM hfix
            rw [← this] at hgt; linarith
          have hS1a_in : euc4FstCLM (S1a (S0 z)) ∈ Metric.closedBall u_h δ_u ∪ K_1a := by
            by_cases h1a : euc4FstCLM (S1a (S0 z)) ∈ K_1a
            · exact Or.inr h1a
            · left
              have hfix : S1a.symm (S1a (S0 z)) = S1a (S0 z) := by
                have h := (hS1a_out (euc4FstCLM (S1a (S0 z))) (euc4SndCLM (S1a (S0 z))) (Or.inl h1a)).2
                rwa [swarmW13_euc2Prod_fst_snd] at h
              rw [S1a.symm_apply_apply] at hfix
              rwa [← hfix]
          have hu'_lt19 : ‖euc4FstCLM (S1a (S0 z))‖ < 19 / 32 := by
            rcases hS1a_in with h | h
            · exact mem_ball_zero_iff.mp (hBuh_sub h).1
            · exact mem_ball_zero_iff.mp (hK1a_sub h).1
          let u'_cd : ClosedD2 := ⟨euc4FstCLM (S1a (S0 z)), mem_closedBall_zero_iff.mpr (by linarith)⟩
          refine ⟨u'_cd, p_z.2, Or.inl hS1a_in, hu'_lt19, by rw [hpz2]; linarith, by rwa [hpz2], ?_⟩
          rw [hΦ_eq, hS1b_fix, ← M_cap.extMap_eq (u'_cd, p_z.2)]
          congr 1
          have hsnd_eq : euc4SndCLM (S1a (S0 z)) = p_z.2.1 := by
            rw [(hS1a_snd _).1, (hS0_snd z).1, hpz2]
          change S1a (S0 z) = euc2ProdToEuc4 (euc4FstCLM (S1a (S0 z)), p_z.2.1)
          rw [← hsnd_eq]; exact (swarmW13_euc2Prod_fst_snd (S1a (S0 z))).symm
    · right; right; right
      refine ⟨(hΦ01_out (W.core x) hS).1, hS, fun u v hv hEq => ?_⟩
      by_cases hfar : u ∈ K_far_M
      · exact Set.disjoint_left.mp hM_far ⟨(u, v), ⟨hfar, by linarith [hρcap_eq]⟩, rfl⟩ ⟨x, hx_cb, hEq⟩
      · have hu_lt : ‖(u : Euc 2) - u_h‖ < δ_u := lt_of_not_ge hfar
        have hzK : handleToEuc4 (u, v) ∈ K₀ := by
          refine ⟨Or.inl (Or.inl (Metric.mem_closedBall.mpr ?_)), ?_⟩
          · rw [handleToEuc4, swarmW13_euc4Fst_prod, dist_eq_norm]; exact hu_lt.le
          · rw [handleToEuc4, swarmW13_euc4Snd_prod]; linarith [hρcap_eq]
        exact hS ⟨handleToEuc4 (u, v), hzK, by rw [M_cap.extMap_eq (u, v), ← hEq]⟩
  -- Assemble `SwarmW13SingleHitStage01`!
  refine ⟨{
    r_h := r_h
    r_h_pos := hrh_pos
    ball_sub := hW_ball_sub
    ρ_cap := ρ_cap
    ρ_cap_pos := hρcap_pos
    ρ_cap_le := hρcap_le8
    δ_u1 := δ_u1
    δ_u1_pos := hδu1_pos
    δ_u1_le := hδu1_le
    K_u_core := K_u_core
    K_u_core_cpt := hKcore_cpt
    K_u_open := K_u_open
    K_u_open_isOpen := hKuopen_open
    K_u_core_sub_open := hKcore_sub_open
    K_u_big := K_u_big
    K_u_cpt := hKbig_cpt
    K_u_open_sub_big := hKuopen_sub_big
    K_u_sub := hKbig_sub15
    ρ_tube := ρ_v
    ρ_tube_pos := hρv_pos
    ρ_tube_le := hρv_le_half.trans (by norm_num)
    ρ_cap_lt_tube := by dsimp only [ρ_cap]; linarith
    M_inj := fun p₁ p₂ h1 h2 hv1 hv2 hEq => hM_inj p₁ p₂ h1 h2 (by linarith) (by linarith) hEq
    core_out_disj := hM_out.mono_left (by rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p, ⟨h1, by linarith⟩, rfl⟩)
    Supp01 := Supp01
    Supp01_cpt := hSupp_cpt
    Supp01_sub := hSupp_sub
    Φ01 := Φ01
    Φ01_out := hΦ01_out
    s_thin := s_thin
    s_thin_pos := hsthin_pos
    s_thin_le := hsthin_le
    ann_outside := fun u v hlo hhi hv hmem => hann_out_both u v hlo hhi hv (Or.inl hmem)
    core_trichotomy := hcore_tri
  }, min_le_right _ _, hSupp_disj_av,
    hM_av.mono (by
      rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨p, ⟨hKuopen_sub_big (hKcore_sub_open h1), by linarith⟩, rfl⟩) Set.subset_union_left,
    hKbig_disjF, hW_cb_disj_AvInt,
    hM_avInt.mono_left (by
      rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨p, ⟨⟨h1, mem_closedBall_zero_iff.mpr h2⟩, by linarith⟩, rfl⟩),
    fun u v hlo hhi hv hmem => hann_out_both u v hlo hhi hv (Or.inr hmem)⟩

end SingleHitStage01

end Poincare4DModern.Core
