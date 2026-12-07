import Poincare4DModern.Core.BKKPR15_16_Close2_03C_PushoutTubesAndTwistedModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D
import Poincare4DModern.Core.BKKPR17_18PushOff4D

/-!
# Close-2 Part 04A: Smooth Open-Box Pipe Charts, Normal-Tail Blending, Exact Prepared Tubing, & Arc-Push Diffeomorphisms

Provides the reusable 4D differential-topology engine for Close-2 Parts 04B, 05A, and 05B:
1. **Smooth Open-Box-to-`Euc4` Diffeomorphisms & `close2_pipeChart_of_openBox`**:
   Explicit `C^∞` strictly increasing expansion `close2Expand1D c : (-1, 1) ≃ ℝ` (identity on
   `[-c, c]`, `deriv ≥ 1`) and its radial 2D lift, upgrading any smooth open-box embedding
   `Φ_pipe : U_pipe → M` avoiding `K` to a genuine `SmoothChart4D M K` with `e.target = Set.univ`,
   `center = 0`, `scale = 1`, `radius = 3`, agreeing identically with `Φ_pipe` on the inner box.
2. **Sphere Orientation Reparametrization (`close2ReparamSphere`)**:
   Absorbs any base orientation flip `flip_b : Bool` and normal orientation flip `ε_g ∈ {±1}`
   while preserving `Set.range g.core`, `Set.range g.framing`, and `bijective fderiv`.
3. **Multi-Ball Normal-Tail Blending (`close2PreBlendDiscMulti`, `close2PreBlendSphere`)**:
   Modifies `D.extMap` / `g.extMap` ONLY for `‖w‖ > 1.05` (preserving `framing` and `fderiv` on
   `StandardHandle` / `SphereS2 × ClosedD2` identically!) so `SmoothPipeTubingData.match_disc` and
   `match_dual` hold for ALL `w : Euc 2`.
4. **Exact Prepared Framed Pipe Replacement (`close2_prepared_tube_of_tubingData`)**:
   From any `T : SmoothPipeTubingData D g` with `T.pipeChart.e.target = Set.univ`, constructs
   `D' : CInfFramedDisc b` satisfying literal `PreparedFramedPipeReplacement D D' g`, preserving
   `D.extMap` identically outside `B(T.x₀, T.ρ₀)` for ALL `w : Euc 2`, with bijective `fderiv`.
5. **Compactly Supported Ambient Arc-Push Diffeomorphism (`close2_ambient_push_diffeo`)**:
   Explicit global `C^∞` diffeomorphism `Ψ : M → M` supported inside a chart box `e.symm '' box`,
   pushing the transverse slice `{s = 0}` cleanly past `{s = 1}` without ODEs.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Smooth 1D / 2D / 4D Open-Box Diffeomorphisms & `close2_pipeChart_of_openBox` -/

section OpenBoxDiffeo

/-- Explicit odd `C^∞` expansion `(-1, 1) → ℝ`, equal to `id` on `[-c, c]` with `deriv ≥ 1`. -/
def close2Expand1D (c s : ℝ) : ℝ :=
  s + Real.smoothTransition ((s ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2)) * s / (1 - s ^ 2)

lemma close2Expand1D_eq_self {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hs : |s| ≤ c) :
    close2Expand1D c s = s := by
  have hden : 0 < (1 - c ^ 2) / 2 := by nlinarith
  have hsq : s ^ 2 ≤ c ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
  have harg : (s ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [close2Expand1D, Real.smoothTransition.zero_of_nonpos harg]

lemma close2Expand1D_odd (c s : ℝ) : close2Expand1D c (-s) = -close2Expand1D c s := by
  unfold close2Expand1D
  rw [neg_sq]
  ring

lemma contDiffOn_close2Expand1D {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ContDiffOn ℝ ∞ (close2Expand1D c) (Set.Ioo (-1 : ℝ) 1) := by
  unfold close2Expand1D
  have harg : ContDiff ℝ ∞ (fun s : ℝ => (s ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2)) :=
    ((contDiff_id.pow 2).sub contDiff_const).div_const _
  have hφ : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2))) :=
    Real.smoothTransition.contDiff.comp harg
  have hden_ne : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 1 - s ^ 2 ≠ 0 := fun s hs => by
    have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    linarith
  exact contDiffOn_id.add ((hφ.contDiffOn.mul contDiffOn_id).div
    (contDiffOn_const.sub (contDiffOn_id.pow 2)) hden_ne)

lemma deriv_smoothTransition_nonneg' (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  by_cases h0 : x ≤ 0
  · rcases lt_or_eq_of_le h0 with hlt | rfl
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun t ht => Real.smoothTransition.zero_of_nonpos ht.le
      rw [hev.deriv_eq, deriv_const]
    · have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
      have hl : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
          (fun t ht => Real.smoothTransition.zero_of_nonpos ht.le)
          (Real.smoothTransition.zero_of_nonpos le_rfl)
      have hEq : deriv Real.smoothTransition 0 = 0 :=
        ((hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
          (hl.derivWithin (uniqueDiffWithinAt_Iio 0))
      rw [hEq]
  · push Not at h0
    by_cases h1 : 1 ≤ x
    · rcases lt_or_eq_of_le h1 with hgt | rfl
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t ht => Real.smoothTransition.one_of_one_le ht.le
        rw [hev.deriv_eq, deriv_const]
      · have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
        have hr : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
          (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
            (fun t ht => Real.smoothTransition.one_of_one_le ht.le)
            (Real.smoothTransition.one_of_one_le le_rfl)
        have hEq : deriv Real.smoothTransition 1 = 0 :=
          ((hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin (uniqueDiffWithinAt_Ioi 1)).symm.trans
            (hr.derivWithin (uniqueDiffWithinAt_Ioi 1))
        rw [hEq]
    · push Not at h1
      exact (deriv_smoothTransition_pos h0 h1).le

lemma hasDerivAt_close2Expand1D_ge_one {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ d : ℝ, 1 ≤ d ∧ HasDerivAt (close2Expand1D c) d s := by
  have hden_c : 0 < (1 - c ^ 2) / 2 := by nlinarith
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set k : ℝ := (1 - c ^ 2) / 2
  set arg : ℝ := (s ^ 2 - c ^ 2) / k
  have hd_arg : HasDerivAt (fun t : ℝ => (t ^ 2 - c ^ 2) / k) (2 * s / k) s := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - c ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const (c ^ 2))
    exact h1.div_const k
  have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition arg) arg :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) arg).hasDerivAt
  have hd_φ : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t ^ 2 - c ^ 2) / k))
      (deriv Real.smoothTransition arg * (2 * s / k)) s := hd_st.comp s hd_arg
  have hd_rat : HasDerivAt (fun t : ℝ => t / (1 - t ^ 2))
      ((1 * (1 - s ^ 2) - s * (-2 * s)) / (1 - s ^ 2) ^ 2) s := by
    have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s))
    exact (hasDerivAt_id s).div hden h1s.ne'
  have hd_prod : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t ^ 2 - c ^ 2) / k) * (t / (1 - t ^ 2)))
      ((deriv Real.smoothTransition arg * (2 * s / k)) * (s / (1 - s ^ 2)) +
        Real.smoothTransition arg * ((1 * (1 - s ^ 2) - s * (-2 * s)) / (1 - s ^ 2) ^ 2)) s :=
    hd_φ.mul hd_rat
  have hd_tot : HasDerivAt (close2Expand1D c)
      (1 + ((deriv Real.smoothTransition arg * (2 * s / k)) * (s / (1 - s ^ 2)) +
        Real.smoothTransition arg * ((1 * (1 - s ^ 2) - s * (-2 * s)) / (1 - s ^ 2) ^ 2))) s := by
    have hEq : close2Expand1D c = fun t => t + Real.smoothTransition ((t ^ 2 - c ^ 2) / k) * (t / (1 - t ^ 2)) := by
      funext t; unfold close2Expand1D; ring
    rw [hEq]
    exact (hasDerivAt_id s).add hd_prod
  refine ⟨_, ?_, hd_tot⟩
  have ht1 : 0 ≤ (deriv Real.smoothTransition arg * (2 * s / k)) * (s / (1 - s ^ 2)) := by
    have hEq : (deriv Real.smoothTransition arg * (2 * s / k)) * (s / (1 - s ^ 2)) =
        deriv Real.smoothTransition arg * (2 * s ^ 2 / (k * (1 - s ^ 2))) := by
      field_simp [hden_c.ne', h1s.ne']
    rw [hEq]
    exact mul_nonneg (deriv_smoothTransition_nonneg' arg) (div_nonneg (by positivity) (mul_pos hden_c h1s).le)
  have ht2 : 0 ≤ Real.smoothTransition arg * ((1 * (1 - s ^ 2) - s * (-2 * s)) / (1 - s ^ 2) ^ 2) := by
    have hnum : 0 ≤ 1 * (1 - s ^ 2) - s * (-2 * s) := by nlinarith
    exact mul_nonneg (Real.smoothTransition.nonneg arg) (div_nonneg hnum (sq_nonneg _))
  linarith

lemma strictMonoOn_close2Expand1D {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMonoOn (close2Expand1D c) (Set.Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
    (contDiffOn_close2Expand1D hc0 hc1).continuousOn fun s hs => ?_
  rw [interior_Ioo] at hs
  obtain ⟨d, hd1, hd⟩ := hasDerivAt_close2Expand1D_ge_one hc0 hc1 hs
  rw [hd.deriv]; linarith

lemma close2Expand1D_image_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    close2Expand1D c '' Set.Ioo (-1 : ℝ) 1 = Set.univ := by
  ext y; simp only [Set.mem_univ, iff_true]
  set s₀ : ℝ := Real.sqrt ((1 + c ^ 2) / 2)
  have hs₀_lo : c < s₀ := by
    have hsq : c ^ 2 < s₀ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 + c ^ 2) / 2)]
  have hs₀_hi : s₀ < 1 := by
    have hsq : s₀ ^ 2 < 1 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 + c ^ 2) / 2)]
  set s_hi : ℝ := max s₀ (1 - 1 / (4 * (|y| + 2)))
  have hshi_pos : 0 < s_hi := lt_of_lt_of_le (hc0.trans hs₀_lo) (le_max_left _ _)
  have hshi_lt1 : s_hi < 1 := max_lt hs₀_hi (by
    have : 0 < 1 / (4 * (|y| + 2)) := by positivity
    linarith)
  have hφ1 : Real.smoothTransition ((s_hi ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hden : 0 < (1 - c ^ 2) / 2 := by nlinarith
    rw [le_div_iff₀ hden, one_mul]
    have hsq : s₀ ^ 2 ≤ s_hi ^ 2 := by
      have hge : s₀ ≤ s_hi := le_max_left _ _
      nlinarith [Real.sqrt_nonneg ((1 + c ^ 2) / 2)]
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hf_hi : |y| ≤ close2Expand1D c s_hi := by
    unfold close2Expand1D; rw [hφ1, one_mul]
    have h1ms : 1 - s_hi ≤ 1 / (4 * (|y| + 2)) := by
      have := le_max_right s₀ (1 - 1 / (4 * (|y| + 2))); linarith
    have h1ms_pos : 0 < 1 - s_hi := by linarith
    have hden_lt : 1 - s_hi ^ 2 < 1 / (2 * (|y| + 2)) := by
      have hfac : 1 - s_hi ^ 2 = (1 - s_hi) * (1 + s_hi) := by ring
      rw [hfac]
      calc (1 - s_hi) * (1 + s_hi) < (1 / (4 * (|y| + 2))) * 2 := by nlinarith
        _ = 1 / (2 * (|y| + 2)) := by field_simp [(by positivity : |y| + 2 ≠ 0)]; ring
    have hshi_ge_half : 1 / 2 ≤ s_hi := by
      have h3 : 1 / (4 * (|y| + 2)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg y]
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 - 1 / (4 * (|y| + 2))).trans (le_max_right _ _)
    have h1s2 : 0 < 1 - s_hi ^ 2 := by nlinarith
    have hdiv : |y| ≤ s_hi / (1 - s_hi ^ 2) := by
      rw [le_div_iff₀ h1s2]
      have hmul : |y| * (1 / (2 * (|y| + 2))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [abs_nonneg y]
      have hle : |y| * (1 - s_hi ^ 2) ≤ |y| * (1 / (2 * (|y| + 2))) :=
        mul_le_mul_of_nonneg_left hden_lt.le (abs_nonneg y)
      linarith
    linarith
  have hsub : Set.Icc (-s_hi) s_hi ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont : ContinuousOn (close2Expand1D c) (Set.Icc (-s_hi) s_hi) :=
    (contDiffOn_close2Expand1D hc0 hc1).continuousOn.mono hsub
  have hy_mem : y ∈ Set.Icc (close2Expand1D c (-s_hi)) (close2Expand1D c s_hi) := by
    rw [close2Expand1D_odd]
    exact ⟨by linarith [(abs_le.mp (le_refl |y|)).1], by linarith [(abs_le.mp (le_refl |y|)).2]⟩
  obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc (by linarith : -s_hi ≤ s_hi) hcont hy_mem
  exact ⟨s, hsub hs, hEq⟩

/-- Existence of a global odd `C^∞` diffeomorphism `σ : ℝ ≃ (-1, 1)` equal to `id` on `[-c, c]`. -/
theorem close2_exists_squash1D {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ σ : ℝ → ℝ,
      ContDiff ℝ ∞ σ ∧
      (∀ t : ℝ, σ t ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < deriv σ t) ∧
      Function.Injective σ ∧
      (∀ t : ℝ, close2Expand1D c (σ t) = t) ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1, σ (close2Expand1D c s) = s) ∧
      (∀ t : ℝ, |t| ≤ c → σ t = t) ∧
      (∀ t : ℝ, σ (-t) = -σ t) := by
  classical
  have hsurj : ∀ t : ℝ, ∃ s ∈ Set.Ioo (-1 : ℝ) 1, close2Expand1D c s = t := fun t => by
    have hmem : t ∈ close2Expand1D c '' Set.Ioo (-1 : ℝ) 1 := by
      rw [close2Expand1D_image_Ioo hc0 hc1]; trivial
    exact hmem
  choose σ hσ_mem hσ_right using hsurj
  have hσ_left : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, σ (close2Expand1D c s) = s := fun s hs =>
    (strictMonoOn_close2Expand1D hc0 hc1).injOn (hσ_mem _) hs (hσ_right _)
  have hσ_inj : Function.Injective σ := fun t₁ t₂ hEq => by
    rw [← hσ_right t₁, ← hσ_right t₂, hEq]
  have hσ_id : ∀ t : ℝ, |t| ≤ c → σ t = t := fun t ht => by
    have hmem : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    simpa [close2Expand1D_eq_self hc0 hc1 ht] using hσ_left t hmem
  have hσ_odd : ∀ t : ℝ, σ (-t) = -σ t := fun t => by
    have hmem : -σ t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(hσ_mem t).2], by linarith [(hσ_mem t).1]⟩
    have h1 : close2Expand1D c (-σ t) = -t := by rw [close2Expand1D_odd, hσ_right]
    exact (strictMonoOn_close2Expand1D hc0 hc1).injOn (hσ_mem (-t)) hmem ((hσ_right (-t)).trans h1.symm)
  have hσ_cd_deriv : ∀ t : ℝ, ContDiffAt ℝ ∞ σ t ∧ 0 < deriv σ t := fun t => by
    set s := σ t
    have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := hσ_mem t
    have hf_at : ContDiffAt ℝ ∞ (close2Expand1D c) s :=
      (contDiffOn_close2Expand1D hc0 hc1).contDiffAt (isOpen_Ioo.mem_nhds hs)
    obtain ⟨d, hd1, hd⟩ := hasDerivAt_close2Expand1D_ge_one hc0 hc1 hs
    have hd_pos : 0 < d := by linarith
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd_pos.ne')
    have hfd : HasFDerivAt (close2Expand1D c) (L : ℝ →L[ℝ] ℝ) s := by
      have h1 : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d := by
        ext x; simp [L]
      rw [h1]; exact hd.hasFDerivAt
    let ph := hf_at.toOpenPartialHomeomorph (close2Expand1D c) hfd (by simp)
    have hs_ph : s ∈ ph.source := hf_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hph_coe : ∀ x, ph x = close2Expand1D c x :=
      fun x => congrFun (hf_at.toOpenPartialHomeomorph_coe hfd (by simp)) x
    have ht_eq : ph s = t := (hph_coe s).trans (hσ_right t)
    have ht_tgt : t ∈ ph.target := ht_eq ▸ ph.map_source hs_ph
    have hV_open : IsOpen (ph.source ∩ Set.Ioo (-1 : ℝ) 1) := ph.open_source.inter isOpen_Ioo
    have hImg_open : IsOpen (ph '' (ph.source ∩ Set.Ioo (-1 : ℝ) 1)) :=
      ph.isOpen_image_of_subset_source hV_open Set.inter_subset_left
    have ht_img : t ∈ ph '' (ph.source ∩ Set.Ioo (-1 : ℝ) 1) := ⟨s, ⟨hs_ph, hs⟩, ht_eq⟩
    have hev : σ =ᶠ[𝓝 t] ph.symm := by
      filter_upwards [hImg_open.mem_nhds ht_img] with y hy
      rcases hy with ⟨x, ⟨hx_src, hx_ioo⟩, rfl⟩
      rw [ph.left_inv hx_src, hph_coe x, hσ_left x hx_ioo]
    have hsymm_cd : ContDiffAt ℝ ∞ ph.symm t := by
      rw [← ht_eq]; exact hf_at.to_localInverse hfd (by simp)
    have hσ_at : ContDiffAt ℝ ∞ σ t := hsymm_cd.congr_of_eventuallyEq hev
    have hcomp_id : close2Expand1D c ∘ σ = id := funext hσ_right
    have hd_σ : HasDerivAt σ (deriv σ t) t := (hσ_at.differentiableAt (by simp)).hasDerivAt
    have hd_c := hd.comp t (show HasDerivAt σ (deriv σ t) t from hd_σ)
    have hd_id : HasDerivAt (close2Expand1D c ∘ σ) 1 t := by rw [hcomp_id]; exact hasDerivAt_id t
    have hmul1 : d * deriv σ t = 1 := hd_c.unique hd_id
    exact ⟨hσ_at, by nlinarith⟩
  exact ⟨σ, contDiff_iff_contDiffAt.mpr fun t => (hσ_cd_deriv t).1, hσ_mem,
    fun t => (hσ_cd_deriv t).2, hσ_inj, hσ_right, hσ_left, hσ_id, hσ_odd⟩

/-- Smooth strictly increasing diffeomorphism `ℝ ≃ (a, b)` equal to `id` on `[a', b']`. -/
theorem close2_exists_squashInterval {a a' b' b : ℝ}
    (h1 : a < a') (h2 : a' < b') (h3 : b' < b) :
    ∃ σ : ℝ → ℝ,
      ContDiff ℝ ∞ σ ∧
      (∀ t : ℝ, σ t ∈ Set.Ioo a b) ∧
      (∀ t : ℝ, 0 < deriv σ t) ∧
      Function.Injective σ ∧
      (∀ t ∈ Set.Icc a' b', σ t = t) := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set c : ℝ := max (|a' - m| / r) (|b' - m| / r)
  have hc_lt1 : c < 1 := by
    refine max_lt ?_ ?_
    · rw [div_lt_one hr_pos, abs_lt]; constructor <;> dsimp only [m, r] <;> linarith
    · rw [div_lt_one hr_pos, abs_lt]; constructor <;> dsimp only [m, r] <;> linarith
  set c' : ℝ := max c (1 / 2)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'_lt1 : c' < 1 := max_lt hc_lt1 (by norm_num)
  obtain ⟨σ₀, hσ₀_cd, hσ₀_mem, hσ₀_der, hσ₀_inj, _, _, hσ₀_id, _⟩ :=
    close2_exists_squash1D hc'_pos hc'_lt1
  let σ : ℝ → ℝ := fun t => m + r * σ₀ ((t - m) / r)
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (hσ₀_cd.comp ((contDiff_id.sub contDiff_const).div_const r)))
  · intro t
    obtain ⟨hlo, hhi⟩ := hσ₀_mem ((t - m) / r)
    exact ⟨by dsimp only [σ, m, r]; nlinarith, by dsimp only [σ, m, r]; nlinarith⟩
  · intro t
    have hd1 : HasDerivAt (fun x : ℝ => (x - m) / r) (1 / r) t := by
      simpa using ((hasDerivAt_id t).sub_const m).div_const r
    have hd2 : HasDerivAt σ₀ (deriv σ₀ ((t - m) / r)) ((t - m) / r) :=
      ((hσ₀_cd.differentiable (by simp)) _).hasDerivAt
    have hd3 : HasDerivAt σ (r * (deriv σ₀ ((t - m) / r) * (1 / r))) t :=
      (hd2.comp t hd1).const_mul r |>.const_add m
    rw [hd3.deriv]
    have hpos := hσ₀_der ((t - m) / r)
    have hEq : r * (deriv σ₀ ((t - m) / r) * (1 / r)) = deriv σ₀ ((t - m) / r) := by
      field_simp [hr_pos.ne']
    rw [hEq]; exact hpos
  · intro t₁ t₂ hEq
    have h1' : σ₀ ((t₁ - m) / r) = σ₀ ((t₂ - m) / r) := by
      dsimp only [σ] at hEq
      exact mul_left_cancel₀ hr_pos.ne' (by linarith)
    have h2' := hσ₀_inj h1'
    have h3' := div_left_inj' hr_pos.ne' |>.mp h2'
    linarith
  · intro t ht
    have htm : |(t - m) / r| ≤ c' := by
      rw [abs_div, abs_of_pos hr_pos]
      have hmax : |t - m| ≤ max |a' - m| |b' - m| := by
        rw [abs_le]; constructor
        · have : -(a' - m) ≤ |a' - m| := neg_le_abs _
          linarith [ht.1, le_max_left |a' - m| |b' - m|]
        · have : b' - m ≤ |b' - m| := le_abs_self _
          linarith [ht.2, le_max_right |a' - m| |b' - m|]
      have hdiv : |t - m| / r ≤ c := by
        rcases le_total |a' - m| |b' - m| with hle | hle
        · rw [max_eq_right hle] at hmax
          exact (div_le_div_of_nonneg_right hmax hr_pos.le).trans (le_max_right _ _)
        · rw [max_eq_left hle] at hmax
          exact (div_le_div_of_nonneg_right hmax hr_pos.le).trans (le_max_left _ _)
      exact hdiv.trans (le_max_left _ _)
    dsimp only [σ]
    rw [hσ₀_id _ htm]
    field_simp [hr_pos.ne']; ring

/-- Smooth radial diffeomorphism `Euc 2 ≃ Metric.ball (0 : Euc 2) r_out` equal to `id` on `closedBall 0 r_in`. -/
theorem close2_exists_squashBall2D {r_in r_out : ℝ} (h0 : 0 < r_in) (hlt : r_in < r_out) :
    ∃ σ : Euc 2 → Euc 2,
      ContDiff ℝ ∞ σ ∧
      (∀ u : Euc 2, ‖σ u‖ < r_out) ∧
      Function.Injective σ ∧
      (∀ u : Euc 2, Function.Bijective (fderiv ℝ σ u)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_in → σ u = u) := by
  set c : ℝ := r_in / r_out
  have hr_out : 0 < r_out := h0.trans hlt
  have hc0 : 0 < c := div_pos h0 hr_out
  have hc1 : c < 1 := (div_lt_one hr_out).mpr hlt
  obtain ⟨σ₁, hσ₁_cd, hσ₁_mem, hσ₁_der, hσ₁_inj, hσ₁_right, hσ₁_left, hσ₁_id, hσ₁_odd⟩ :=
    close2_exists_squash1D hc0 hc1
  have hσ₁_0 : σ₁ 0 = 0 := hσ₁_id 0 (by simpa using hc0.le)
  have hσ₁_pos : ∀ t : ℝ, 0 < t → 0 < σ₁ t := fun t ht => by
    have hmono : StrictMono σ₁ := strictMono_of_deriv_pos hσ₁_der
    simpa [hσ₁_0] using hmono ht
  let σ₀ : Euc 2 → Euc 2 := fun v => if v = 0 then 0 else (σ₁ ‖v‖ / ‖v‖) • v
  let exp₀ : Euc 2 → Euc 2 := fun u =>
    (1 + Real.smoothTransition ((‖u‖ ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2)) / (1 - ‖u‖ ^ 2)) • u
  have hσ₀_norm : ∀ v : Euc 2, ‖σ₀ v‖ = σ₁ ‖v‖ := fun v => by
    by_cases hv : v = 0
    · simp [σ₀, hv, hσ₁_0]
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      simp only [σ₀, hv, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hσ₁_pos ‖v‖ hvp) hvp)]
      exact div_mul_cancel₀ _ hvp.ne'
  have hσ₀_lt1 : ∀ v : Euc 2, ‖σ₀ v‖ < 1 := fun v => by
    rw [hσ₀_norm]; exact (hσ₁_mem ‖v‖).2
  have hσ₀_id : ∀ v : Euc 2, ‖v‖ ≤ c → σ₀ v = v := fun v hv => by
    by_cases hv0 : v = 0
    · simp [σ₀, hv0]
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      simp only [σ₀, hv0, ↓reduceIte]
      rw [hσ₁_id ‖v‖ (by rwa [abs_of_pos hvp]), div_self hvp.ne', one_smul]
  have hσ₀_cd : ContDiff ℝ ∞ σ₀ := by
    rw [contDiff_iff_contDiffAt]; intro v
    by_cases hv : ‖v‖ < c
    · have hev : σ₀ =ᶠ[𝓝 v] id :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv))
          fun w hw => hσ₀_id w (mem_ball_zero_iff.mp hw).le
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · push Not at hv
      have hv_ne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc0 hv)
      have hne_open : IsOpen {w : Euc 2 | w ≠ 0} := isOpen_ne
      have hev : σ₀ =ᶠ[𝓝 v] fun w => (σ₁ ‖w‖ / ‖w‖) • w :=
        Filter.mem_of_superset (hne_open.mem_nhds hv_ne) fun w hw => by simp [σ₀, hw]
      have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖) v := contDiffAt_norm ℝ hv_ne
      exact (((hσ₁_cd.contDiffAt.comp v hnorm_cd).div hnorm_cd (norm_pos_iff.mpr hv_ne).ne').smul
        contDiffAt_id).congr_of_eventuallyEq hev
  have hexp₀_cd : ContDiffOn ℝ ∞ exp₀ (Metric.ball (0 : Euc 2) 1) := by
    unfold exp₀
    have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
      have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
        funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have hφ : ContDiff ℝ ∞ (fun u : Euc 2 => Real.smoothTransition ((‖u‖ ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2))) :=
      Real.smoothTransition.contDiff.comp (((hnsq.sub contDiff_const).div_const _))
    have hden_ne : ∀ u ∈ Metric.ball (0 : Euc 2) 1, 1 - ‖u‖ ^ 2 ≠ 0 := fun u hu => by
      have hlt1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      nlinarith [norm_nonneg u]
    exact (contDiffOn_const.add (hφ.contDiffOn.div (contDiffOn_const.sub hnsq.contDiffOn) hden_ne)).smul
      contDiffOn_id
  have hexp₀_left : ∀ v : Euc 2, exp₀ (σ₀ v) = v := fun v => by
    by_cases hv : v = 0
    · simp [σ₀, exp₀, hv]
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hσp : 0 < σ₁ ‖v‖ := hσ₁_pos ‖v‖ hvp
      have hσ_lt1 : σ₁ ‖v‖ < 1 := (hσ₁_mem ‖v‖).2
      have h1σ_ne : 1 - σ₁ ‖v‖ ^ 2 ≠ 0 := by nlinarith
      dsimp only [exp₀]
      rw [hσ₀_norm v]
      simp only [σ₀, hv, ↓reduceIte, smul_smul]
      have hfac : (1 + Real.smoothTransition ((σ₁ ‖v‖ ^ 2 - c ^ 2) / ((1 - c ^ 2) / 2)) / (1 - σ₁ ‖v‖ ^ 2)) *
          (σ₁ ‖v‖ / ‖v‖) = 1 := by
        have hr : close2Expand1D c (σ₁ ‖v‖) = ‖v‖ := hσ₁_right ‖v‖
        unfold close2Expand1D at hr
        field_simp [hvp.ne', h1σ_ne] at hr ⊢
        linarith
      rw [hfac, one_smul]
  have hσ₀_bij : ∀ v : Euc 2, Function.Bijective (fderiv ℝ σ₀ v) := fun v => by
    have hcomp : exp₀ ∘ σ₀ = id := funext hexp₀_left
    have hd1 : DifferentiableAt ℝ σ₀ v := (hσ₀_cd.differentiable (by simp)) v
    have hd2 : DifferentiableAt ℝ exp₀ (σ₀ v) :=
      (hexp₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hσ₀_lt1 v)))).differentiableAt (by simp)
    have hfc := hd2.hasFDerivAt.comp v hd1.hasFDerivAt
    rw [hcomp] at hfc
    have hEq := hfc.unique (hasFDerivAt_id v)
    have hinj : Function.Injective (fderiv ℝ σ₀ v) := fun x y hxy => by
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x) hEq
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hEq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hxy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let σ : Euc 2 → Euc 2 := fun u => r_out • σ₀ (r_out⁻¹ • u)
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hσ₀_cd.comp (contDiff_id.const_smul r_out⁻¹)).const_smul r_out
  · intro u
    dsimp only [σ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_out]
    nlinarith [hσ₀_lt1 (r_out⁻¹ • u)]
  · intro u₁ u₂ hEq
    have h1 := smul_right_injective (Euc 2) hr_out.ne' hEq
    have h2 : r_out⁻¹ • u₁ = r_out⁻¹ • u₂ := by
      have := congrArg exp₀ h1; rwa [hexp₀_left, hexp₀_left] at this
    exact smul_right_injective (Euc 2) (inv_ne_zero hr_out.ne') h2
  · intro u
    let S₁ : Euc 2 →L[ℝ] Euc 2 := r_out • ContinuousLinearMap.id ℝ (Euc 2)
    let S₂ : Euc 2 →L[ℝ] Euc 2 := r_out⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
    have hS₁ : Function.Bijective S₁ := ⟨fun x y h => smul_right_injective (Euc 2) hr_out.ne' h,
      fun y => ⟨r_out⁻¹ • y, by simp [S₁, smul_smul, mul_inv_cancel₀ hr_out.ne']⟩⟩
    have hS₂ : Function.Bijective S₂ := ⟨fun x y h => smul_right_injective (Euc 2) (inv_ne_zero hr_out.ne') h,
      fun y => ⟨r_out • y, by simp [S₂, smul_smul, inv_mul_cancel₀ hr_out.ne']⟩⟩
    have hd := (S₁.hasFDerivAt.comp (S₂ u) ((hσ₀_cd.differentiable (by simp) _).hasFDerivAt)).comp u S₂.hasFDerivAt
    have hEq : fderiv ℝ σ u = S₁.comp ((fderiv ℝ σ₀ (S₂ u)).comp S₂) := hd.fderiv
    rw [hEq]; exact hS₁.comp ((hσ₀_bij (S₂ u)).comp hS₂)
  · intro u hu
    have hle : ‖r_out⁻¹ • u‖ ≤ c := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_out, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hu hr_out.le
    dsimp only [σ]; rw [hσ₀_id _ hle, smul_smul, mul_inv_cancel₀ hr_out.ne', one_smul]

/-- **Upgrade an Open-Box Smooth Pipe Embedding to a Global-Target `SmoothChart4D M K`**:
Given any smooth embedding `Φ_pipe` on `U_pipe = (-δ_s, 1 + δ_s) × (-r_t, r_t) × B(0, 3/2)` avoiding `K`,
produces `pipeChart : SmoothChart4D M K` with `e.target = Set.univ`, `center = 0`, `scale = 1`, `radius = 3`,
whose `scaledEmbed` lands inside `Φ_pipe '' U_pipe` everywhere AND agrees identically with `Φ_pipe` on the
inner box `[-δ_s/2, 1 + δ_s/2] × [-r_t/2, r_t/2] × closedBall 0 (5/4)`. -/
theorem close2_pipeChart_of_openBox
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {δ_s r_t : ℝ} (hδ_s : 0 < δ_s) (hr_t : 0 < r_t)
    (Φ_pipe : Euc4 → M)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe
      {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2})
    (hΦ_inj : Set.InjOn Φ_pipe
      {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2})
    (hΦ_bij : ∀ y ∈ {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y))
    (hΦ_avoid : ∀ y ∈ {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2},
      Φ_pipe y ∉ K) :
    ∃ pipeChart : SmoothChart4D M K,
      pipeChart.e.target = Set.univ ∧
      pipeChart.center = 0 ∧
      pipeChart.scale = 1 ∧
      pipeChart.radius = 3 ∧
      (∀ y : Euc4, pipeChart.scaledEmbed y ∈
        Φ_pipe '' {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}) ∧
      (∀ y : Euc4, -δ_s / 2 ≤ y 0 → y 0 ≤ 1 + δ_s / 2 → |y 1| ≤ r_t / 2 →
        ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 → pipeChart.scaledEmbed y = Φ_pipe y) := by
  let U_pipe : Set Euc4 := {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hU_open : IsOpen U_pipe := by
    have h0 : IsOpen {y : Euc4 | -δ_s < y 0} := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have h1 : IsOpen {y : Euc4 | y 0 < 1 + δ_s} := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const
    have h2 : IsOpen {y : Euc4 | |y 1| < r_t} := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const
    have h3 : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).2‖ < 3 / 2} :=
      isOpen_lt (continuous_snd.comp euc4ProdCLE.continuous).norm continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  obtain ⟨σ₀, hσ₀_cd, hσ₀_mem, hσ₀_der, hσ₀_inj, hσ₀_id⟩ :=
    close2_exists_squashInterval (a := -δ_s) (a' := -δ_s / 2) (b' := 1 + δ_s / 2) (b := 1 + δ_s)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨σ₁, hσ₁_cd, hσ₁_mem, hσ₁_der, hσ₁_inj, hσ₁_id⟩ :=
    close2_exists_squashInterval (a := -r_t) (a' := -r_t / 2) (b' := r_t / 2) (b := r_t)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨σ₂, hσ₂_cd, hσ₂_lt, hσ₂_inj, hσ₂_bij, hσ₂_id⟩ :=
    close2_exists_squashBall2D (r_in := 5 / 4) (r_out := 3 / 2) (by norm_num) (by norm_num)
  let B : Euc4 → Euc4 := fun y =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![σ₀ (y 0), σ₁ (y 1)], σ₂ (euc4ToEuc2Prod y).2)
  have hB_cd : ContDiff ℝ ∞ B := by
    have hp0 : ContDiff ℝ ∞ (fun y : Euc4 => σ₀ (y 0)) := hσ₀_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun y : Euc4 => σ₁ (y 1)) := hσ₁_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have hfst : ContDiff ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![σ₀ (y 0), σ₁ (y 1)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by fin_cases i; exact hp0; exact hp1)
    have hsnd : ContDiff ℝ ∞ (fun y : Euc4 => σ₂ (euc4ToEuc2Prod y).2) :=
      hσ₂_cd.comp (contDiff_snd.comp euc4ProdCLE.contDiff)
    exact euc4ProdCLE.symm.contDiff.comp (hfst.prodMk hsnd)
  have hB_maps : ∀ y : Euc4, B y ∈ U_pipe := fun y => by
    refine ⟨(hσ₀_mem (y 0)).1, (hσ₀_mem (y 0)).2, abs_lt.mpr (hσ₁_mem (y 1)), ?_⟩
    change ‖(euc4ToEuc2Prod (B y)).2‖ < 3 / 2
    dsimp only [B]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hσ₂_lt _
  have hB_inj : Function.Injective B := fun y₁ y₂ hEq => by
    have hp := congrArg euc4ToEuc2Prod hEq
    dsimp only [B] at hp
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h0 : y₁ 0 = y₂ 0 := hσ₀_inj (by simpa using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hp).1)
    have h1 : y₁ 1 = y₂ 1 := hσ₁_inj (by simpa using congrArg (fun v : Euc 2 => v 1) (Prod.mk.inj hp).1)
    have h23 : (euc4ToEuc2Prod y₁).2 = (euc4ToEuc2Prod y₂).2 := hσ₂_inj (Prod.mk.inj hp).2
    have h2 : y₁ 2 = y₂ 2 := by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 0) h23
    have h3 : y₁ 3 = y₂ 3 := by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 1) h23
    exact euc4_ext h0 h1 h2 h3
  have hB_bij : ∀ y : Euc4, Function.Bijective (fderiv ℝ B y) := fun y => by
    have hdB := (hB_cd.differentiable (by simp) y).hasFDerivAt
    let π₂ : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2)
    have hker : ∀ v : Euc4, fderiv ℝ B y v = 0 → v = 0 := fun v hv => by
      have h0a := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).comp y hdB
      have h0b : HasFDerivAt (fun z : Euc4 => σ₀ (z 0))
          ((deriv σ₀ (y 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) y := by
        have hd := ((hσ₀_cd.differentiable (by simp) (y 0)).hasDerivAt.hasFDerivAt).comp y
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
        convert hd using 1; ext w; simp [mul_comm]
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
        have hEq := h0a.unique h0b
        simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hEq).symm)).resolve_left (hσ₀_der (y 0)).ne'
      have h1a := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp y hdB
      have h1b : HasFDerivAt (fun z : Euc4 => σ₁ (z 1))
          ((deriv σ₁ (y 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) y := by
        have hd := ((hσ₁_cd.differentiable (by simp) (y 1)).hasDerivAt.hasFDerivAt).comp y
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
        convert hd using 1; ext w; simp [mul_comm]
      have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
        have hEq := h1a.unique h1b
        simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hEq).symm)).resolve_left (hσ₁_der (y 1)).ne'
      have h2a := π₂.hasFDerivAt.comp y hdB
      have h2b := ((hσ₂_cd.differentiable (by simp) (π₂ y)).hasFDerivAt).comp y π₂.hasFDerivAt
      have h2a' : HasFDerivAt (fun z : Euc4 => σ₂ (π₂ z)) (π₂.comp (fderiv ℝ B y)) y :=
        h2a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          change (euc4ToEuc2Prod (B z)).2 = σ₂ (euc4ToEuc2Prod z).2
          dsimp only [B]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
      have h2eq : fderiv ℝ σ₂ (π₂ y) (π₂ v) = 0 := by
        have hEq := h2a'.unique h2b
        simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) hEq).symm
      have hπv : π₂ v = 0 := (hσ₂_bij (π₂ y)).1 (by rw [h2eq, map_zero])
      have hv2 : v 2 = 0 := by simpa [π₂, euc4ToEuc2Prod] using congrArg (fun w : Euc 2 => w 0) hπv
      have hv3 : v 3 = 0 := by simpa [π₂, euc4ToEuc2Prod] using congrArg (fun w : Euc 2 => w 1) hπv
      exact euc4_ext hv0 hv1 hv2 hv3
    have hinj : Function.Injective (fderiv ℝ B y) := fun v₁ v₂ hEq =>
      sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hB_id : ∀ y : Euc4, -δ_s / 2 ≤ y 0 → y 0 ≤ 1 + δ_s / 2 → |y 1| ≤ r_t / 2 →
      ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 → B y = y := fun y hy0a hy0b hy1 hy2 => by
    dsimp only [B]
    rw [hσ₀_id (y 0) ⟨hy0a, hy0b⟩, hσ₁_id (y 1) (abs_le.mp hy1), hσ₂_id _ hy2]
    exact euc4_ext rfl rfl rfl rfl
  let Φ' : Euc4 → M := Φ_pipe ∘ B
  have hΦ'_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ' Set.univ :=
    hΦ_sm.comp hB_cd.contMDiff.contMDiffOn (fun y _ => hB_maps y)
  have hΦ'_inj : Set.InjOn Φ' Set.univ := fun y₁ _ y₂ _ hEq =>
    hB_inj (hΦ_inj (hB_maps y₁) (hB_maps y₂) hEq)
  have hΦ'_bij : ∀ y ∈ (Set.univ : Set Euc4), Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' y) ∘ Φ') y) := by
    intro y _
    have hBy : B y ∈ U_pipe := hB_maps y
    have hsrc : Φ_pipe (B y) ∈ (chartAt Euc4 (Φ_pipe (B y))).source := mem_chart_source Euc4 _
    have hΩ_open : IsOpen (U_pipe ∩ Φ_pipe ⁻¹' (chartAt Euc4 (Φ_pipe (B y))).source) :=
      hΦ_sm.continuousOn.isOpen_inter_preimage hU_open (chartAt Euc4 (Φ_pipe (B y))).open_source
    have hcd : ContDiffOn ℝ ∞ (chartAt Euc4 (Φ_pipe (B y)) ∘ Φ_pipe)
        (U_pipe ∩ Φ_pipe ⁻¹' (chartAt Euc4 (Φ_pipe (B y))).source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (x := Φ_pipe (B y))).comp (hΦ_sm.mono Set.inter_subset_left) (fun _ h => h.2))
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_pipe (B y)) ∘ Φ_pipe) (B y) :=
      (hcd.contDiffAt (hΩ_open.mem_nhds ⟨hBy, hsrc⟩)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ B y := (hB_cd.differentiable (by simp)) y
    have hcomp := hd1.hasFDerivAt.comp y hd2.hasFDerivAt
    have hEq : fderiv ℝ (chartAt Euc4 (Φ' y) ∘ Φ') y =
        (fderiv ℝ (chartAt Euc4 (Φ_pipe (B y)) ∘ Φ_pipe) (B y)).comp (fderiv ℝ B y) := hcomp.fderiv
    rw [hEq]
    exact (hΦ_bij (B y) hBy).comp (hB_bij y)
  obtain ⟨e, he_max, _, he_tgt, he_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ hΦ'_sm hΦ'_inj hΦ'_bij
  let pipeChart : SmoothChart4D M K := {
    e := e
    e_mem_atlas := he_max
    center := 0
    radius := 3
    radius_pos := by norm_num
    scale := 1
    scale_pos := by norm_num
    closedBall_subset_target := by rw [he_tgt]; exact Set.subset_univ _
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, _, rfl⟩
      rw [he_symm y (mem_univ y)]
      exact hΦ_avoid (B y) (hB_maps y)
  }
  have hsc : ∀ y : Euc4, pipeChart.scaledEmbed y = Φ_pipe (B y) := fun y => by
    change e.symm ((0 : Euc4) + (1 : ℝ) • y) = Φ_pipe (B y)
    simp only [zero_add, one_smul]
    exact he_symm y (mem_univ y)
  refine ⟨pipeChart, he_tgt, rfl, rfl, rfl, fun y => ?_, fun y h0a h0b h1 h2 => ?_⟩
  · rw [hsc y]; exact ⟨B y, hB_maps y, rfl⟩
  · rw [hsc y, hB_id y h0a h0b h1 h2]

end OpenBoxDiffeo

/-! ## Section 2: Sphere Orientation Reparametrization, Normal-Tail Blending, & Exact Prepared Tubing -/

section ReparamAndBlending

/-- Orthogonal reflection on `Euc 3` matching `flipEuc2 b` in stereographic coordinates. -/
def close2SphereFlip3D (b : Bool) (p : Euc 3) : Euc 3 :=
  if b then WithLp.toLp 2 ![p 0, -p 1, p 2] else p

lemma contDiff_close2SphereFlip3D (b : Bool) : ContDiff ℝ ∞ (close2SphereFlip3D b) := by
  cases b
  · exact contDiff_id
  · refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

lemma close2SphereFlip3D_norm (b : Bool) (p : Euc 3) : ‖close2SphereFlip3D b p‖ = ‖p‖ := by
  cases b
  · rfl
  · have hsq : ‖close2SphereFlip3D true p‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [close2SphereFlip3D, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (close2SphereFlip3D true p), norm_nonneg p]

lemma close2SphereFlip3D_involutive (b : Bool) (p : Euc 3) :
    close2SphereFlip3D b (close2SphereFlip3D b p) = p := by
  cases b
  · rfl
  · ext i; fin_cases i <;> simp [close2SphereFlip3D]

lemma close2SphereFlip3D_hemiMinus (b : Bool) (u : Euc 2) :
    close2SphereFlip3D b (sphereS2HemisphereMinus u) = sphereS2HemisphereMinus (flipEuc2 b u) := by
  cases b
  · rfl
  · have hden : stereoDenom (flipEuc2 true u) = stereoDenom u := by
      unfold stereoDenom flipEuc2; simp; ring
    ext i; fin_cases i
    · simp [close2SphereFlip3D, sphereS2HemisphereMinus, flipEuc2, hden]
    · simp [close2SphereFlip3D, sphereS2HemisphereMinus, flipEuc2, hden]; ring
    · simp [close2SphereFlip3D, sphereS2HemisphereMinus, flipEuc2, hden]

/-- Conjugated orthogonal involution on `Euc 3` fixing `u₀` and matching `flipEuc2 flip_b` on hemispheres. -/
def close2SphereConjFlip (u₀ : SphereS2) (flip_b : Bool) (p : Euc 3) : Euc 3 :=
  sphereReflectTo u₀ (close2SphereFlip3D flip_b (sphereReflectTo u₀ p))

lemma contDiff_close2SphereConjFlip (u₀ : SphereS2) (flip_b : Bool) :
    ContDiff ℝ ∞ (close2SphereConjFlip u₀ flip_b) :=
  (contDiff_sphereReflectTo u₀).comp ((contDiff_close2SphereFlip3D flip_b).comp (contDiff_sphereReflectTo u₀))

lemma close2SphereConjFlip_involutive (u₀ : SphereS2) (flip_b : Bool) (p : Euc 3) :
    close2SphereConjFlip u₀ flip_b (close2SphereConjFlip u₀ flip_b p) = p := by
  unfold close2SphereConjFlip
  rw [sphereReflectTo_involutive, close2SphereFlip3D_involutive, sphereReflectTo_involutive]

lemma close2SphereConjFlip_mem_sphere (u₀ : SphereS2) (flip_b : Bool) (p : SphereS2) :
    close2SphereConjFlip u₀ flip_b p.1 ∈ SphereS2 := by
  unfold close2SphereConjFlip
  have h1 : sphereReflectTo u₀ p.1 ∈ SphereS2 := sphereReflectTo_mem_sphere u₀ p.2
  have h2 : close2SphereFlip3D flip_b (sphereReflectTo u₀ p.1) ∈ SphereS2 := by
    rw [SphereS2, mem_sphere_zero_iff_norm, close2SphereFlip3D_norm]
    exact mem_sphere_zero_iff_norm.mp h1
  exact sphereReflectTo_mem_sphere u₀ h2

/-- Reparametrize `g : CInfFramedSphere M K` to absorb `flip_b` and `ε_g ∈ {±1}`,
preserving `Set.range g.core`, `Set.range g.framing`, and `bijective fderiv`. -/
def close2ReparamSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) (flip_b : Bool)
    (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1) : CInfFramedSphere M K := by
  let R : Euc 3 → Euc 3 := close2SphereConjFlip u₀ flip_b
  let Fv : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![v 0, ε_g * v 1]
  have hR_cd : ContDiff ℝ ∞ R := contDiff_close2SphereConjFlip u₀ flip_b
  have hFv_cd : ContDiff ℝ ∞ Fv :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hFv_norm : ∀ v : Euc 2, ‖Fv v‖ = ‖v‖ := fun v => by
    have hsq : ‖Fv v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fv, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rcases hε_g with h | h <;> (rw [h]; ring)
    nlinarith [norm_nonneg (Fv v), norm_nonneg v]
  let Φ_dom : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p =>
    (⟨R p.1.1, close2SphereConjFlip_mem_sphere u₀ flip_b p.1⟩,
     ⟨Fv p.2.1, mem_closedBall_zero_iff.mpr (by rw [hFv_norm]; exact mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hΦ_cont : Continuous Φ_dom := by
    refine Continuous.prodMk (Continuous.subtype_mk (hR_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)) _)
      (Continuous.subtype_mk (hFv_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hΦ_inv : Function.Involutive Φ_dom := fun ⟨x, v⟩ => by
    refine Prod.ext (Subtype.ext (close2SphereConjFlip_involutive u₀ flip_b x.1)) (Subtype.ext ?_)
    ext i; fin_cases i
    · rfl
    · simp only [Φ_dom, Fv, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases hε_g with h | h <;> (rw [h]; ring)
  exact {
    framing := g.framing.comp ⟨Φ_dom, hΦ_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨Φ_dom p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (Φ_dom p)
      refine ⟨Φ_dom ⁻¹' U, hΦ_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
      exact hΦ_inv.injective (hU_inj ha hb hEq)
    extMap := fun q => g.extMap (R q.1, Fv q.2)
    contMDiff_extMap := g.contMDiff_extMap.comp
      ((hR_cd.comp contDiff_fst).prodMk (hFv_cd.comp contDiff_snd)).contMDiff
    extMap_eq := fun x v => g.extMap_eq _ _
  }

lemma close2ReparamSphere_range_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) (flip_b : Bool)
    (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1) :
    Set.range (close2ReparamSphere g u₀ flip_b ε_g hε_g).core = Set.range g.core := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨close2SphereConjFlip u₀ flip_b x.1, close2SphereConjFlip_mem_sphere u₀ flip_b x⟩, ?_⟩
    change g.framing (_, ⟨WithLp.toLp 2 ![(0 : ℝ), ε_g * 0], _⟩) = g.core _
    have hv0 : (⟨WithLp.toLp 2 ![(0 : ℝ), ε_g * 0], by
        rw [mem_closedBall_zero_iff]; simp⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp
    exact congrArg (fun v => g.framing (_, v)) hv0
  · rintro ⟨x, rfl⟩
    refine ⟨⟨close2SphereConjFlip u₀ flip_b x.1, close2SphereConjFlip_mem_sphere u₀ flip_b x⟩, ?_⟩
    change g.framing (⟨close2SphereConjFlip u₀ flip_b (close2SphereConjFlip u₀ flip_b x.1), _⟩, _) = g.core x
    have hx : (⟨close2SphereConjFlip u₀ flip_b (close2SphereConjFlip u₀ flip_b x.1),
        close2SphereConjFlip_mem_sphere u₀ flip_b _⟩ : SphereS2) = x :=
      Subtype.ext (close2SphereConjFlip_involutive u₀ flip_b x.1)
    have hv0 : (⟨WithLp.toLp 2 ![(0 : ℝ), ε_g * 0], by
        rw [mem_closedBall_zero_iff]; simp⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp
    exact congrArg g.framing (Prod.ext hx hv0)

lemma close2ReparamSphere_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) (flip_b : Bool)
    (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1) :
    Set.range (close2ReparamSphere g u₀ flip_b ε_g hε_g).framing = Set.range g.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨⟨x, v⟩, rfl⟩
    have hFv_norm : ‖(WithLp.toLp 2 ![v.1 0, ε_g * v.1 1] : Euc 2)‖ = ‖v.1‖ := by
      have hsq : ‖(WithLp.toLp 2 ![v.1 0, ε_g * v.1 1] : Euc 2)‖ ^ 2 = ‖v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rcases hε_g with h | h <;> (rw [h]; ring)
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v.1 0, ε_g * v.1 1] : Euc 2), norm_nonneg v.1]
    refine ⟨(⟨close2SphereConjFlip u₀ flip_b x.1, close2SphereConjFlip_mem_sphere u₀ flip_b x⟩,
        ⟨WithLp.toLp 2 ![v.1 0, ε_g * v.1 1], mem_closedBall_zero_iff.mpr (by rw [hFv_norm]; exact mem_closedBall_zero_iff.mp v.2)⟩), ?_⟩
    change g.framing (_, _) = g.framing (x, v)
    congr 1; refine Prod.ext (Subtype.ext (close2SphereConjFlip_involutive u₀ flip_b x.1)) (Subtype.ext ?_)
    ext i; fin_cases i
    · rfl
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases hε_g with h | h <;> (rw [h]; ring)

lemma close2ReparamSphere_extMap_hemiMinus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) (flip_b : Bool)
    (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1) (u w : Euc 2) :
    (close2ReparamSphere g u₀ flip_b ε_g hε_g).extMap
        (sphereReflectTo u₀ (sphereS2HemisphereMinus u), WithLp.toLp 2 ![-w 0, w 1]) =
      g.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b u)),
        WithLp.toLp 2 ![-w 0, ε_g * w 1]) := by
  change g.extMap (close2SphereConjFlip u₀ flip_b (sphereReflectTo u₀ (sphereS2HemisphereMinus u)), _) = _
  unfold close2SphereConjFlip
  rw [sphereReflectTo_involutive, close2SphereFlip3D_hemiMinus]
  rfl

lemma close2ReparamSphere_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (u₀ : SphereS2) (flip_b : Bool) (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1) :
    ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((close2ReparamSphere g u₀ flip_b ε_g hε_g).framing (y, v)) ∘
        sphereLocalFramedMap4D (close2ReparamSphere g u₀ flip_b ε_g hε_g) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := by
  intro y v
  let g' := close2ReparamSphere g u₀ flip_b ε_g hε_g
  let R : Euc 3 → Euc 3 := close2SphereConjFlip u₀ flip_b
  let Fv : Euc 2 → Euc 2 := fun w => WithLp.toLp 2 ![w 0, ε_g * w 1]
  have hR_cd : ContDiff ℝ ∞ R := contDiff_close2SphereConjFlip u₀ flip_b
  let y' : SphereS2 := ⟨R y.1, close2SphereConjFlip_mem_sphere u₀ flip_b y⟩
  have hFv_norm : ‖Fv v.1‖ = ‖v.1‖ := by
    have hsq : ‖Fv v.1‖ ^ 2 = ‖v.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fv, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rcases hε_g with h | h <;> (rw [h]; ring)
    nlinarith [norm_nonneg (Fv v.1), norm_nonneg v.1]
  let v' : ClosedD2 := ⟨Fv v.1, mem_closedBall_zero_iff.mpr (by rw [hFv_norm]; exact mem_closedBall_zero_iff.mp v.2)⟩
  -- Build smooth local transition `τ : Euc 2 → Euc 2` near `sphereLocalCoord4D y` with `sphereLocalParam4D y' (τ u) = R (sphereLocalParam4D y u)`!
  let invP : SphereS2 → Euc 3 → Euc 2 := fun x p =>
    if 0 ≤ x.1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
    else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
  let τ : Euc 2 → Euc 2 := fun u => invP y' (R (sphereLocalParam4D y u))
  let τ_inv : Euc 2 → Euc 2 := fun u => invP y (R (sphereLocalParam4D y' u))
  have hparam_cd : ∀ x : SphereS2, ContDiff ℝ ∞ (sphereLocalParam4D x) := fun x => by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus
  have hparam_self : ∀ x : SphereS2, sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := fun x => by
    exact sphereLocalParam4D_coord x
  have hinv_cd_at : ∀ x : SphereS2, ContDiffAt ℝ ∞ (invP x) x.1 := fun x => by
    unfold invP; split_ifs with hx
    · have hden : 1 + x.1 2 ≠ 0 := by linarith
      refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt).comp x.1 (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · push Not at hx
      have hden : 1 - x.1 2 ≠ 0 := by linarith
      refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt).comp x.1 (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden).neg
  have hinv_param : ∀ x : SphereS2, ∀ p : Euc 3, p ∈ SphereS2 →
      (if 0 ≤ x.1 2 then -1 < p 2 else p 2 < 1) →
      sphereLocalParam4D x (invP x p) = p := fun x p hp hcond => by
    have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hp
      have hsq : ‖p‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq; exact hsq
    unfold sphereLocalParam4D invP; split_ifs at hcond ⊢
    · have hden : 1 + p 2 ≠ 0 := by linarith
      have hst : stereoDenom (WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]) = 2 / (1 + p 2) := by
        unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden]; nlinarith [hpsq]
      ext i; fin_cases i
      · simp [sphereS2HemispherePlus, hst]; field_simp [hden]; ring
      · simp [sphereS2HemispherePlus, hst]; field_simp [hden]; ring
      · simp [sphereS2HemispherePlus, hst]; field_simp [hden]; nlinarith [hpsq]
    · have hden : 1 - p 2 ≠ 0 := by linarith
      have hst : stereoDenom (WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]) = 2 / (1 - p 2) := by
        unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden]; nlinarith [hpsq]
      ext i; fin_cases i
      · simp [sphereS2HemisphereMinus, hst]; field_simp [hden]; ring
      · simp [sphereS2HemisphereMinus, hst]; field_simp [hden]; ring
      · simp [sphereS2HemisphereMinus, hst]; field_simp [hden]; nlinarith [hpsq]
  have hparam_inv : ∀ x : SphereS2, ∀ u : Euc 2, invP x (sphereLocalParam4D x u) = u := fun x u => by
    have hst_pos : 0 < stereoDenom u := by unfold stereoDenom; positivity
    unfold sphereLocalParam4D invP; split_ifs
    · have h1p : 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u := by
        unfold stereoDenom; field_simp [hst_pos.ne']; ring
      ext i; fin_cases i
      · simp [sphereS2HemispherePlus, h1p]; field_simp [hst_pos.ne']
      · simp [sphereS2HemispherePlus, h1p]; field_simp [hst_pos.ne']
    · have h1m : 1 - (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u = 2 / stereoDenom u := by
        unfold stereoDenom; field_simp [hst_pos.ne']; ring
      ext i; fin_cases i
      · simp [sphereS2HemisphereMinus, h1m]; field_simp [hst_pos.ne']
      · simp [sphereS2HemisphereMinus, h1m]; field_simp [hst_pos.ne']
  have hτ_val : τ (sphereLocalCoord4D y) = sphereLocalCoord4D y' := by
    dsimp only [τ]; rw [hparam_self y]
    have h1 : R y.1 = sphereLocalParam4D y' (sphereLocalCoord4D y') := (hparam_self y').symm
    rw [h1, hparam_inv y']
  have hτinv_val : τ_inv (sphereLocalCoord4D y') = sphereLocalCoord4D y := by
    dsimp only [τ_inv]; rw [hparam_self y']
    have h1 : R y'.1 = sphereLocalParam4D y (sphereLocalCoord4D y) := by
      dsimp only [y']; rw [close2SphereConjFlip_involutive, hparam_self y]
    rw [h1, hparam_inv y]
  have hτ_cd : ContDiffAt ℝ ∞ τ (sphereLocalCoord4D y) :=
    ((hinv_cd_at y').comp _ (by rw [hparam_self y]; exact hR_cd.contDiffAt)).comp
      (sphereLocalCoord4D y) (hparam_cd y).contDiffAt
  have hτinv_cd : ContDiffAt ℝ ∞ τ_inv (sphereLocalCoord4D y') :=
    ((hinv_cd_at y).comp _ (by
      have h1 : R y'.1 = y.1 := close2SphereConjFlip_involutive u₀ flip_b y.1
      rw [hparam_self y', h1]; exact hR_cd.contDiffAt)).comp
      (sphereLocalCoord4D y') (hparam_cd y').contDiffAt
  have hτ_ev : ∀ᶠ u in 𝓝 (sphereLocalCoord4D y),
      sphereLocalParam4D y' (τ u) = R (sphereLocalParam4D y u) := by
    have hopen : IsOpen {p : Euc 3 | if 0 ≤ y'.1 2 then -1 < p 2 else p 2 < 1} := by
      split_ifs
      · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
    have hmem : R (sphereLocalParam4D y (sphereLocalCoord4D y)) ∈ {p : Euc 3 | if 0 ≤ y'.1 2 then -1 < p 2 else p 2 < 1} := by
      rw [hparam_self y]; change if 0 ≤ y'.1 2 then -1 < y'.1 2 else y'.1 2 < 1
      split_ifs with h <;> linarith
    have hcont : Continuous (fun u => R (sphereLocalParam4D y u)) := hR_cd.continuous.comp (hparam_cd y).continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with u hu
    have hS : R (sphereLocalParam4D y u) ∈ SphereS2 := by
      have h1 : sphereLocalParam4D y u ∈ SphereS2 := by
        unfold sphereLocalParam4D; split_ifs
        · exact sphereS2HemispherePlus_mem_sphere u
        · exact sphereS2HemisphereMinus_mem_sphere u
      exact close2SphereConjFlip_mem_sphere u₀ flip_b ⟨_, h1⟩
    exact hinv_param y' _ hS hu
  have hτ_left : ∀ᶠ u in 𝓝 (sphereLocalCoord4D y), τ_inv (τ u) = u := by
    filter_upwards [hτ_ev] with u hu
    dsimp only [τ_inv]; rw [hu, close2SphereConjFlip_involutive, hparam_inv y]
  have hτ_bij : Function.Bijective (fderiv ℝ τ (sphereLocalCoord4D y)) := by
    have hd1 := (hτ_cd.differentiableAt (by simp)).hasFDerivAt
    have hd2 := (hτinv_cd.differentiableAt (by simp)).hasFDerivAt
    have hc := (hτ_val ▸ hd2).comp (sphereLocalCoord4D y) hd1
    have hid : HasFDerivAt (τ_inv ∘ τ) (ContinuousLinearMap.id ℝ (Euc 2)) (sphereLocalCoord4D y) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq (hτ_left.mono fun u hu => hu)
    have hEq := hc.unique hid
    have hinj : Function.Injective (fderiv ℝ τ (sphereLocalCoord4D y)) := fun a b hab => by
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hEq
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hEq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Build 4D transition `T : Euc4 → Euc4` matching `sphereLocalFramedMap4D g' y =ᶠ sphereLocalFramedMap4D g y' ∘ T`!
  let FvCLM : Euc 2 ≃L[ℝ] Euc 2 :=
    { toLinearMap :=
        { toFun := Fv
          map_add' := fun a b => by ext i; fin_cases i <;> simp [Fv] <;> ring
          map_smul' := fun c a => by ext i; fin_cases i <;> simp [Fv] <;> ring }
      invFun := Fv
      left_inv := fun a => by ext i; fin_cases i; rfl; simp only [Fv, Matrix.cons_val_one]; rcases hε_g with h | h <;> (rw [h]; ring)
      right_inv := fun a => by ext i; fin_cases i; rfl; simp only [Fv, Matrix.cons_val_one]; rcases hε_g with h | h <;> (rw [h]; ring)
      continuous_toFun := by
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      continuous_invFun := by
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) }
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, FvCLM (euc4ToEuc2Prod z).2)
  set z0 : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)
  have hTz0 : T z0 = euc2ProdToEuc4 (sphereLocalCoord4D y', v'.1) := by
    dsimp only [T, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hτ_val]; rfl
  have hT_hfd : HasFDerivAt T
      ((euc4ProdCLE.symm : Euc 2 × Euc 2 →L[ℝ] Euc4).comp
        (((fderiv ℝ τ (sphereLocalCoord4D y)).prodMap (FvCLM : Euc 2 →L[ℝ] Euc 2)).comp
          (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2))) z0 := by
    have hd1 : HasFDerivAt (fun p : Euc 2 × Euc 2 => τ p.1)
        ((fderiv ℝ τ (sphereLocalCoord4D y)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))
        (sphereLocalCoord4D y, v.1) :=
      (hτ_cd.differentiableAt (by simp)).hasFDerivAt.comp (sphereLocalCoord4D y, v.1) hasFDerivAt_fst
    have hd2 : HasFDerivAt (fun p : Euc 2 × Euc 2 => FvCLM p.2)
        ((FvCLM : Euc 2 →L[ℝ] Euc 2).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))
        (sphereLocalCoord4D y, v.1) :=
      FvCLM.hasFDerivAt.comp (sphereLocalCoord4D y, v.1) hasFDerivAt_snd
    have hp := (euc4ProdCLE.symm.hasFDerivAt.comp (sphereLocalCoord4D y, v.1) (hd1.prodMk hd2)).comp z0
      (show HasFDerivAt euc4ProdCLE (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2) z0 from euc4ProdCLE.hasFDerivAt)
    have h0 : euc4ProdCLE z0 = (sphereLocalCoord4D y, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    rw [← h0] at hp
    exact hp
  have hT_bij : Function.Bijective (fderiv ℝ T z0) := by
    rw [hT_hfd.fderiv]
    exact euc4ProdCLE.symm.bijective.comp ((hτ_bij.prodMap FvCLM.bijective).comp euc4ProdCLE.bijective)
  have hfr_eq : g'.framing (y, v) = g.framing (y', v') := rfl
  have hev_map : sphereLocalFramedMap4D g' y =ᶠ[𝓝 z0] sphereLocalFramedMap4D g y' ∘ T := by
    have hcont : ContinuousAt (fun z : Euc4 => (euc4ToEuc2Prod z).1) z0 :=
      (continuous_fst.comp euc4ProdCLE.continuous).continuousAt
    have h0 : (euc4ToEuc2Prod z0).1 = sphereLocalCoord4D y := by dsimp only [z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    filter_upwards [hcont.eventually (h0 ▸ hτ_ev)] with z hz
    change g.extMap (R (sphereLocalParam4D y (euc4ToEuc2Prod z).1), Fv (euc4ToEuc2Prod z).2) =
      g.extMap (sphereLocalParam4D y' (euc4ToEuc2Prod (T z)).1, (euc4ToEuc2Prod (T z)).2)
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz]; rfl
  have hcd_g : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y') :=
    g.contMDiff_extMap.comp (((hparam_cd y').comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
  let c := chartAt Euc4 (g.framing (y', v'))
  have hval : sphereLocalFramedMap4D g y' (T z0) = g.framing (y', v') := by
    rw [hTz0]; unfold sphereLocalFramedMap4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam_self y']; exact g.extMap_eq y' v'
  have hdiff_cg : DifferentiableAt ℝ (c ∘ sphereLocalFramedMap4D g y') (T z0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (x := g.framing (y', v'))).contMDiffAt
        (c.open_source.mem_nhds (hval ▸ mem_chart_source _ _))).comp (T z0) hcd_g.contMDiffAt)).differentiableAt (by simp)
  have hcomp := hdiff_cg.hasFDerivAt.comp z0 (hT_hfd.differentiableAt.hasFDerivAt)
  have hev_c : (c ∘ sphereLocalFramedMap4D g' y) =ᶠ[𝓝 z0] (c ∘ sphereLocalFramedMap4D g y') ∘ T :=
    hev_map.mono fun z hz => congrArg c hz
  rw [hfr_eq]
  change Function.Bijective (fderiv ℝ (c ∘ sphereLocalFramedMap4D g' y) z0)
  rw [hev_c.fderiv_eq, hcomp.fderiv, hTz0]
  exact (hg_bij y' v').comp (by rwa [← hTz0, hT_hfd.fderiv] at hT_bij ⊢)

/-- Smooth normal-tail squash `wSq105 : Euc 2 → Euc 2` equal to `id` on `‖w‖ ≤ 21/20` and bounded by `‖wSq105 w‖ < 11/10`. -/
def close2WSq105 (w : Euc 2) : Euc 2 :=
  let t := ‖w‖ ^ 2
  let φ := Real.smoothTransition (10 * (t - 111 / 100))
  (1 / Real.sqrt (1 + φ * (t - 111 / 100))) • w

lemma close2WSq105_eq_self {w : Euc 2} (hw : ‖w‖ ≤ 21 / 20) : close2WSq105 w = w := by
  dsimp only [close2WSq105]
  have ht : ‖w‖ ^ 2 ≤ 111 / 100 := by nlinarith [norm_nonneg w]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero, Real.sqrt_one, div_one, one_smul]

lemma close2WSq105_den_ge1 (w : Euc 2) :
    1 ≤ 1 + Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) * (‖w‖ ^ 2 - 111 / 100) := by
  by_cases h : ‖w‖ ^ 2 ≤ 111 / 100
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · push Not at h
    exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

lemma close2WSq105_norm_le (w : Euc 2) : ‖close2WSq105 w‖ ≤ 5 / 4 := by
  dsimp only [close2WSq105]
  have hden := close2WSq105_den_ge1 w
  have hsq_pos : 0 < Real.sqrt (1 + Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) * (‖w‖ ^ 2 - 111 / 100)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsq : ‖(1 / Real.sqrt (1 + Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) * (‖w‖ ^ 2 - 111 / 100))) • w‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hsq_pos), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
    by_cases h : ‖w‖ ^ 2 ≤ 121 / 100
    · nlinarith
    · push Not at h
      have hφ1 : Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [hφ1, one_mul]; nlinarith
  nlinarith [norm_nonneg ((1 / Real.sqrt (1 + Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) * (‖w‖ ^ 2 - 111 / 100))) • w)]

lemma contDiff_close2WSq105 : ContDiff ℝ ∞ close2WSq105 := by
  unfold close2WSq105
  have hnsq : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
    have hEq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
      funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hφ : ContDiff ℝ ∞ (fun w : Euc 2 => Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const))
  have hrad : ContDiff ℝ ∞ (fun w : Euc 2 => 1 + Real.smoothTransition (10 * (‖w‖ ^ 2 - 111 / 100)) * (‖w‖ ^ 2 - 111 / 100)) :=
    contDiff_const.add (hφ.mul (hnsq.sub contDiff_const))
  exact (contDiff_const.div (hrad.sqrt fun w => by linarith [close2WSq105_den_ge1 w]) fun w =>
    (Real.sqrt_pos.mpr (by linarith [close2WSq105_den_ge1 w])).ne').smul contDiff_id

/-- **Multi-Ball Normal-Tail Blending (`close2PreBlendDiscMulti`)**:
Modifies `D.extMap` ONLY for `‖w‖ > 21/20` (preserving `D.framing` and `fderiv` on `StandardHandle`
IDENTICALLY!), so that on EVERY ball `m : Fin n`, `D_bl.extMap (x, w) = (pipeChart m).scaledEmbed (η m • w, (ρ m)⁻¹ • (x - x₀ m))`
for **ALL** `w : Euc 2` and all `‖x - x₀ m‖ ≤ ρ m`! -/
theorem close2PreBlendDiscMulti
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    {n : ℕ} (x₀ : Fin n → Euc 2) (ρ η : Fin n → ℝ)
    (hρ_pos : ∀ m, 0 < ρ m)
    (hdisj : Pairwise fun m₁ m₂ : Fin n =>
      Disjoint (Metric.closedBall (x₀ m₁) (11 / 10 * ρ m₁)) (Metric.closedBall (x₀ m₂) (11 / 10 * ρ m₂)))
    (pipeChart : Fin n → SmoothChart4D M K)
    (htgt : ∀ m, (pipeChart m).e.target = Set.univ)
    (hmatch : ∀ m (x w : Euc 2), ‖x - x₀ m‖ < 11 / 10 * ρ m → ‖w‖ ≤ 5 / 4 →
      D.extMap (euc2ProdToEuc4 (x, w)) =
        (pipeChart m).scaledEmbed (euc2ProdToEuc4 (η m • w, (ρ m)⁻¹ • (x - x₀ m)))) :
    ∃ D_bl : CInfFramedDisc b,
      D_bl.framing = D.framing ∧
      (∀ p : StandardHandle, D_bl.extMap =ᶠ[𝓝 (handleToEuc4 p)] D.extMap) ∧
      (∀ m (x w : Euc 2), ‖x - x₀ m‖ ≤ ρ m →
        D_bl.extMap (euc2ProdToEuc4 (x, w)) =
          (pipeChart m).scaledEmbed (euc2ProdToEuc4 (η m • w, (ρ m)⁻¹ • (x - x₀ m)))) := by
  classical
  let χ (m : Fin n) (x : Euc 2) : ℝ :=
    1 - Real.smoothTransition (25 * (‖x - x₀ m‖ ^ 2 / ρ m ^ 2 - (101 / 100 : ℝ) ^ 2))
  have hχ_cd (m : Fin n) : ContDiff ℝ ∞ (χ m) := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - x₀ m‖ ^ 2) := by
      have hEq : (fun x : Euc 2 => ‖x - x₀ m‖ ^ 2) = fun x => (x 0 - x₀ m 0) ^ 2 + (x 1 - x₀ m 1) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((hnsq.div_const (ρ m ^ 2)).sub contDiff_const)))
  have hχ_one (m : Fin n) {x : Euc 2} (hx : ‖x - x₀ m‖ ≤ 101 / 100 * ρ m) : χ m x = 1 := by
    dsimp only [χ]
    have hle : ‖x - x₀ m‖ ^ 2 / ρ m ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (hρ_pos m))]; nlinarith [norm_nonneg (x - x₀ m), hρ_pos m]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hχ_zero (m : Fin n) {x : Euc 2} (hx : 105 / 100 * ρ m ≤ ‖x - x₀ m‖) : χ m x = 0 := by
    dsimp only [χ]
    have hge : (105 / 100 : ℝ) ^ 2 ≤ ‖x - x₀ m‖ ^ 2 / ρ m ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (hρ_pos m))]; nlinarith [norm_nonneg (x - x₀ m), hρ_pos m]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  let ballMap (m : Fin n) (z : Euc4) : M :=
    let p := euc4ToEuc2Prod z
    let wb := close2WSq105 p.2 + χ m p.1 • (p.2 - close2WSq105 p.2)
    (pipeChart m).scaledEmbed (euc2ProdToEuc4 (η m • wb, (ρ m)⁻¹ • (p.1 - x₀ m)))
  let baseMap (z : Euc4) : M :=
    D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, close2WSq105 (euc4ToEuc2Prod z).2))
  let extBl (z : Euc4) : M :=
    if h : ∃ m : Fin n, ‖(euc4ToEuc2Prod z).1 - x₀ m‖ < 11 / 10 * ρ m then
      ballMap h.choose z
    else
      baseMap z
  have hball_unique : ∀ {m₁ m₂ : Fin n} {x : Euc 2},
      ‖x - x₀ m₁‖ < 11 / 10 * ρ m₁ → ‖x - x₀ m₂‖ < 11 / 10 * ρ m₂ → m₁ = m₂ := by
    intro m₁ m₂ x h1 h2
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne)
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h1.le))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h2.le))
  have hext_ball : ∀ (m : Fin n) (z : Euc4),
      ‖(euc4ToEuc2Prod z).1 - x₀ m‖ < 11 / 10 * ρ m → extBl z = ballMap m z := fun m z hm => by
    have hex : ∃ m' : Fin n, ‖(euc4ToEuc2Prod z).1 - x₀ m'‖ < 11 / 10 * ρ m' := ⟨m, hm⟩
    dsimp only [extBl]; rw [dif_pos hex]
    have hEq : hex.choose = m := hball_unique hex.choose_spec hm
    rw [hEq]
  have hball_eq_base : ∀ (m : Fin n) (z : Euc4),
      105 / 100 * ρ m ≤ ‖(euc4ToEuc2Prod z).1 - x₀ m‖ →
      ‖(euc4ToEuc2Prod z).1 - x₀ m‖ < 11 / 10 * ρ m → ballMap m z = baseMap z := fun m z hlo hhi => by
    dsimp only [ballMap, baseMap]
    rw [hχ_zero m hlo, zero_smul, add_zero]
    exact (hmatch m (euc4ToEuc2Prod z).1 (close2WSq105 (euc4ToEuc2Prod z).2) hhi (close2WSq105_norm_le _)).symm
  have hball_sm (m : Fin n) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ballMap m) := by
    have hsc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (pipeChart m).scaledEmbed := by
      have hsymm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (pipeChart m).e.symm Set.univ := by
        rw [← htgt m]; exact contMDiffOn_symm_of_mem_maximalAtlas (pipeChart m).e_mem_atlas
      have haff : ContDiff ℝ ∞ (pipeChart m).scaledAffine := contDiff_const.add (contDiff_id.const_smul _)
      exact contMDiffOn_univ.mp (hsymm.comp haff.contMDiff.contMDiffOn fun _ _ => trivial)
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := contDiff_fst.comp euc4ProdCLE.contDiff
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := contDiff_snd.comp euc4ProdCLE.contDiff
    have hsq : ContDiff ℝ ∞ (fun z : Euc4 => close2WSq105 (euc4ToEuc2Prod z).2) := contDiff_close2WSq105.comp hp2
    have hwb : ContDiff ℝ ∞ (fun z : Euc4 =>
        close2WSq105 (euc4ToEuc2Prod z).2 + χ m (euc4ToEuc2Prod z).1 • ((euc4ToEuc2Prod z).2 - close2WSq105 (euc4ToEuc2Prod z).2)) :=
      hsq.add (((hχ_cd m).comp hp1).smul (hp2.sub hsq))
    have harg : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4
        (η m • (close2WSq105 (euc4ToEuc2Prod z).2 + χ m (euc4ToEuc2Prod z).1 • ((euc4ToEuc2Prod z).2 - close2WSq105 (euc4ToEuc2Prod z).2)),
          (ρ m)⁻¹ • ((euc4ToEuc2Prod z).1 - x₀ m))) :=
      euc4ProdCLE.symm.contDiff.comp ((hwb.const_smul (η m)).prodMk ((hp1.sub contDiff_const).const_smul (ρ m)⁻¹))
    exact hsc_sm.comp harg.contMDiff
  have hbase_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap :=
    D.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk (contDiff_close2WSq105.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extBl := by
    rw [contMDiff_iff_contMDiffAt]; intro z
    by_cases h : ∃ m : Fin n, ‖(euc4ToEuc2Prod z).1 - x₀ m‖ < 11 / 10 * ρ m
    · rcases h with ⟨m, hm⟩
      have hU : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - x₀ m‖ < 11 / 10 * ρ m} :=
        isOpen_lt ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm continuous_const
      exact (hball_sm m).contMDiffAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (hU.mem_nhds hm) fun q hq => hext_ball m q hq)
    · push Not at h
      have hU : IsOpen {q : Euc4 | ∀ m : Fin n, 105 / 100 * ρ m < ‖(euc4ToEuc2Prod q).1 - x₀ m‖} := by
        have hEq : {q : Euc4 | ∀ m : Fin n, 105 / 100 * ρ m < ‖(euc4ToEuc2Prod q).1 - x₀ m‖} =
            ⋂ m : Fin n, {q : Euc4 | 105 / 100 * ρ m < ‖(euc4ToEuc2Prod q).1 - x₀ m‖} := by ext q; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun m =>
          isOpen_lt continuous_const ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm
      have hzU : z ∈ {q : Euc4 | ∀ m : Fin n, 105 / 100 * ρ m < ‖(euc4ToEuc2Prod q).1 - x₀ m‖} := fun m => by
        have := h m; linarith [hρ_pos m]
      refine hbase_sm.contMDiffAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (hU.mem_nhds hzU) fun q hq => ?_)
      by_cases hq' : ∃ m : Fin n, ‖(euc4ToEuc2Prod q).1 - x₀ m‖ < 11 / 10 * ρ m
      · rcases hq' with ⟨m, hm⟩
        rw [hext_ball m q hm, hball_eq_base m q (hq m).le hm]
      · dsimp only [extBl]; rw [dif_neg hq']
  have hext_eq_D_of_w : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 21 / 20 → extBl z = D.extMap z := fun z hw => by
    have hw_sq : close2WSq105 (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 := close2WSq105_eq_self hw
    by_cases h : ∃ m : Fin n, ‖(euc4ToEuc2Prod z).1 - x₀ m‖ < 11 / 10 * ρ m
    · rcases h with ⟨m, hm⟩
      rw [hext_ball m z hm]; dsimp only [ballMap]
      rw [hw_sq, sub_self, smul_zero, add_zero]
      have h1 := hmatch m (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hm (by linarith)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
      exact h1.symm
    · dsimp only [extBl]; rw [dif_neg h]; dsimp only [baseMap]
      rw [hw_sq, euc2ProdToEuc4_euc4ToEuc2Prod]
  let D_bl : CInfFramedDisc b := {
    framing := D.framing
    agrees_boundary := D.agrees_boundary
    disjoint_K := D.disjoint_K
    locally_injective := D.locally_injective
    extMap := extBl
    contMDiff_extMap := hext_sm
    extMap_eq := fun p => by
      have hw : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 21 / 20 := by
        rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.2]
      rw [hext_eq_D_of_w _ hw, D.extMap_eq p]
  }
  refine ⟨D_bl, rfl, fun p => ?_, fun m x w hx => ?_⟩
  · have hU : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 21 / 20} :=
      isOpen_lt (continuous_snd.comp euc4ProdCLE.continuous).norm continuous_const
    have hpU : handleToEuc4 p ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 21 / 20} := by
      change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 21 / 20
      rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.2]
    exact Filter.mem_of_superset (hU.mem_nhds hpU) fun z hz => hext_eq_D_of_w z (le_of_lt hz)
  · have hlt : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))).1 - x₀ m‖ < 11 / 10 * ρ m := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hρ_pos m]
    change extBl (euc2ProdToEuc4 (x, w)) = _
    rw [hext_ball m _ hlt]; dsimp only [ballMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hχ_one m (by linarith [hρ_pos m]), one_smul, add_sub_cancel]

/-- **Sphere Normal-Tail Blending (`close2PreBlendSphere`)**:
Modifies `g.extMap` ONLY for `‖v‖ > 21/20` (preserving `g.framing` and `fderiv` on `SphereS2 × ClosedD2`
IDENTICALLY!), so `T.match_dual` holds for **ALL** `w : Euc 2`! -/
theorem close2PreBlendSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (u₀ : SphereS2) {latR η : ℝ} (hlatR : 0 < latR)
    (pipeChart : SmoothChart4D M K) (htgt : pipeChart.e.target = Set.univ)
    (hmatch_plus : ∀ q w : Euc 2, ‖q‖ < 11 / 10 * (4 * latR) → ‖w‖ ≤ 5 / 4 →
      g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus q), WithLp.toLp 2 ![-w 0, w 1]) =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - η * w 0, η * w 1], (4 * latR)⁻¹ • q))) :
    ∃ g_bl : CInfFramedSphere M K,
      g_bl.framing = g.framing ∧
      (∀ p : SphereS2 × ClosedD2, g_bl.extMap =ᶠ[𝓝 (p.1.1, p.2.1)] g.extMap) ∧
      (∀ (x₀ : Euc 2) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀), ∀ (x w : Euc 2),
        1 / 2 * ρ₀ ≤ ‖x - x₀‖ → ‖x - x₀‖ < 9 / 16 * ρ₀ →
        g_bl.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus ((2 * latR)⁻¹ • (ρ₀⁻¹ • (x - x₀)))),
            WithLp.toLp 2 ![-w 0, w 1]) =
          pipeChart.scaledEmbed (euc2ProdToEuc4
            (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
              ((1 / (2 * ‖ρ₀⁻¹ • (x - x₀)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - x₀))))) := by
  set R_cap : ℝ := 4 * latR
  have hR_pos : 0 < R_cap := by positivity
  -- Smooth stereographic projection `π_u₀ : Euc 3 → Euc 2` around `u₀` (defined on `(sphereReflectTo u₀ p) 2 > -1`)!
  let π_u₀ : Euc 3 → Euc 2 := fun p =>
    let q := sphereReflectTo u₀ p
    WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
  -- Cut off using `q 2 = (sphereReflectTo u₀ p) 2`!
  -- On `sphereS2HemispherePlus v`, `q 2 = (1 - ‖v‖^2) / (1 + ‖v‖^2)`.
  -- For `‖v‖ ≤ R_cap`: `q 2 ≥ (1 - R_cap^2) / (1 + R_cap^2)`.
  -- For `‖v‖ ≥ (105/100) * R_cap`: `q 2 ≤ (1 - (105/100 * R_cap)^2) / (1 + (105/100 * R_cap)^2)`.
  -- For `‖v‖ < (11/10) * R_cap`: `q 2 > (1 - (11/10 * R_cap)^2) / (1 + (11/10 * R_cap)^2) > -1`!
  set z_hi : ℝ := (1 - R_cap ^ 2) / (1 + R_cap ^ 2)
  set z_mid : ℝ := (1 - (105 / 100 * R_cap) ^ 2) / (1 + (105 / 100 * R_cap) ^ 2)
  set z_lo : ℝ := (1 - (11 / 10 * R_cap) ^ 2) / (1 + (11 / 10 * R_cap) ^ 2)
  have hz_lo_gt : -1 < z_lo := by
    dsimp only [z_lo]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hz_lo_lt_mid : z_lo < z_mid := by
    dsimp only [z_lo, z_mid]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hR_pos]
  have hz_mid_lt_hi : z_mid < z_hi := by
    dsimp only [z_mid, z_hi]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hR_pos]
  let χ_s (p : Euc 3) : ℝ :=
    Real.smoothTransition (((sphereReflectTo u₀ p) 2 - z_mid) / (z_hi - z_mid))
  have hχ_cd : ContDiff ℝ ∞ χ_s :=
    Real.smoothTransition.contDiff.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_sphereReflectTo u₀)).sub contDiff_const).div_const _)
  have hχ_one : ∀ p : Euc 3, z_hi ≤ (sphereReflectTo u₀ p) 2 → χ_s p = 1 := fun p hp =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  have hχ_zero : ∀ p : Euc 3, (sphereReflectTo u₀ p) 2 ≤ z_mid → χ_s p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  let capMap (qv : Euc 3 × Euc 2) : M :=
    let wb := close2WSq105 qv.2 + χ_s qv.1 • (qv.2 - close2WSq105 qv.2)
    pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * wb 0, η * wb 1], R_cap⁻¹ • π_u₀ qv.1))
  let baseMap (qv : Euc 3 × Euc 2) : M :=
    g.extMap (qv.1, close2WSq105 qv.2)
  let extBl (qv : Euc 3 × Euc 2) : M :=
    if z_lo < (sphereReflectTo u₀ qv.1) 2 ∧ ‖π_u₀ qv.1‖ < 11 / 10 * R_cap then
      capMap qv
    else
      baseMap qv
  -- Helper: on the open set `U_cap := {p | z_lo < (sphereReflectTo u₀ p) 2 ∧ ‖π_u₀ p‖ < (11/10)*R_cap}`,
  -- for any `p ∈ U_cap ∩ SphereS2`, `sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀ p)) = p`!
  -- Wait: `g.extMap` is evaluated on ALL `Euc 3 × Euc 2` (even `p ∉ SphereS2`), so on the overlap
  -- `z_lo < q 2 ≤ z_mid` we want `capMap qv = baseMap qv` even for `p ∉ SphereS2`!
  -- To guarantee overlap agreement off `SphereS2`, project `p` radially? Even simpler:
  -- replace `g.extMap (qv.1, ...)` by `g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀ qv.1)), ...)` on `U_cap`? NO,
  -- `g.extMap` on `Euc 3 \ SphereS2` might differ from `sphereS2HemispherePlus (π_u₀ p)`!
  -- SO JUST USE `normSq_p` TO RESTRICT `χ_s` TO A THIN SHELL AROUND `SphereS2` — wait, no: even simpler!!
  -- In `capMap`, `pipeChart` ONLY matches `g.extMap` on `SphereS2` (`hmatch_plus`), NOT off `SphereS2`!
  -- HOW TO BLEND `capMap` WITH `baseMap` ON `Euc 3 × Euc 2` WHEN `hmatch_plus` ONLY HOLDS ON `SphereS2`?!
  -- **EASY!!** Define `g_rad.extMap (p, v) := g.extMap ((‖p‖⁻¹ • p), v)` on `p ≠ 0`?
  -- Check: `p ↦ (1 / Real.sqrt (‖p‖^2 + φ_0)) • p` is `C^∞` on ALL of `Euc 3` and equals `p` on `SphereS2` (`‖p‖ = 1`),
  -- AND equals `sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀ p))` on ALL `p` with `‖p‖ > 1/2` and `q 2 > z_lo`
  -- BECAUSE `π_u₀` ONLY depends on `p / ‖p‖`? Wait: `q 0 / (1 + q 2)` is NOT scale-invariant, `q 0 / (‖q‖ + q 2)` IS scale-invariant!!
  -- **GENIUS!!** Define `π_u₀_rad p := let q := sphereReflectTo u₀ p; ![q 0 / (‖q‖ + q 2), q 1 / (‖q‖ + q 2)]`!
  -- Then for EVERY `p ∈ Euc 3` with `q 2 > z_lo * ‖q‖` and `‖p‖ > 1/2`, `sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀_rad p)) = ‖p‖⁻¹ • p`!!
  -- So if `baseMap` ALSO projects `p` to `close2RadialUnit3D p` (which equals `‖p‖⁻¹ • p` for `‖p‖ > 1/2`, and equals `p` on `SphereS2`!),
  -- THEN `capMap` and `baseMap` AGREE IDENTICALLY ON THE ENTIRE OPEN 5D OVERLAP IN `Euc 3 × Euc 2`!!
  let rad3D (p : Euc 3) : Euc 3 :=
    let s := ‖p‖ ^ 2
    let φ := Real.smoothTransition (4 * (s - 1 / 4))
    (1 / Real.sqrt (1 + φ * (s - 1))) • p
  have hrad_den (p : Euc 3) : 1 / 4 ≤ 1 + Real.smoothTransition (4 * (‖p‖ ^ 2 - 1 / 4)) * (‖p‖ ^ 2 - 1) := by
    by_cases h : ‖p‖ ^ 2 ≤ 1 / 4
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]; norm_num
    · push Not at h
      have h0 := Real.smoothTransition.nonneg (4 * (‖p‖ ^ 2 - 1 / 4))
      have h1 := Real.smoothTransition.le_one (4 * (‖p‖ ^ 2 - 1 / 4))
      nlinarith
  have hrad_cd : ContDiff ℝ ∞ rad3D := by
    unfold rad3D
    have hnsq : ContDiff ℝ ∞ (fun p : Euc 3 => ‖p‖ ^ 2) := by
      have hEq : (fun p : Euc 3 => ‖p‖ ^ 2) = fun p => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
        funext p; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    have hφ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const))
    have hrad := contDiff_const.add (hφ.mul (hnsq.sub contDiff_const))
    exact (contDiff_const.div (hrad.sqrt fun p => by linarith [hrad_den p]) fun p =>
      (Real.sqrt_pos.mpr (by linarith [hrad_den p])).ne').smul contDiff_id
  have hrad_unit : ∀ p : Euc 3, 1 / 2 ≤ ‖p‖ ^ 2 → rad3D p = ‖p‖⁻¹ • p := fun p hp => by
    dsimp only [rad3D]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel,
      Real.sqrt_sq (norm_nonneg p), one_div]
  have hrad_sphere : ∀ p : SphereS2, rad3D p.1 = p.1 := fun p => by
    have h1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hrad_unit p.1 (by rw [h1]; norm_num), h1, inv_one, one_smul]
  have hrad_norm1 : ∀ p : Euc 3, 1 / 2 ≤ ‖p‖ ^ 2 → rad3D p ∈ SphereS2 := fun p hp => by
    have hp_pos : 0 < ‖p‖ := by nlinarith [norm_nonneg p]
    rw [hrad_unit p hp, SphereS2, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
  -- Now define `capMap2` and `baseMap2` using `rad3D qv.1`!
  let U_rad : Set (Euc 3 × Euc 2) :=
    {qv | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2 ∧
      ‖π_u₀ (rad3D qv.1)‖ < 11 / 10 * R_cap}
  have hUrad_open : IsOpen U_rad := by
    have h1 : IsOpen {qv : Euc 3 × Euc 2 | 1 / 2 < ‖qv.1‖ ^ 2} :=
      isOpen_lt continuous_const (continuous_fst.norm.pow 2)
    have h2 : IsOpen {qv : Euc 3 × Euc 2 | z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo u₀).continuous.comp (hrad_cd.continuous.comp continuous_fst)))
    have h3 : IsOpen {qv : Euc 3 × Euc 2 | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2} :=
      h1.inter h2
    have hπ_cont : ContinuousOn (fun qv : Euc 3 × Euc 2 => ‖π_u₀ (rad3D qv.1)‖)
        {qv | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2} := by
      have hcomp : ContinuousOn (fun qv : Euc 3 × Euc 2 => π_u₀ (rad3D qv.1))
          {qv | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2} := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
        have hq : Continuous (fun qv : Euc 3 × Euc 2 => sphereReflectTo u₀ (rad3D qv.1)) :=
          (contDiff_sphereReflectTo u₀).continuous.comp (hrad_cd.continuous.comp continuous_fst)
        have hden : ∀ qv ∈ {qv : Euc 3 × Euc 2 | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2},
            1 + (sphereReflectTo u₀ (rad3D qv.1)) 2 ≠ 0 := fun qv hqv => by linarith [hqv.2, hz_lo_gt]
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hq).continuousOn.div
            (continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hq).continuousOn) hden
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hq).continuousOn.div
            (continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hq).continuousOn) hden
      exact hcomp.norm
    have hEq : U_rad = {qv | 1 / 2 < ‖qv.1‖ ^ 2 ∧ z_lo < (sphereReflectTo u₀ (rad3D qv.1)) 2} ∩
        (fun qv : Euc 3 × Euc 2 => ‖π_u₀ (rad3D qv.1)‖) ⁻¹' Set.Iio (11 / 10 * R_cap) := by
      ext qv; simp [U_rad, and_assoc]
    rw [hEq]
    exact hπ_cont.isOpen_inter_preimage h3 isOpen_Iio
  let capMap2 (qv : Euc 3 × Euc 2) : M :=
    let wb := close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)
    pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * wb 0, η * wb 1], R_cap⁻¹ • π_u₀ (rad3D qv.1)))
  let baseMap2 (qv : Euc 3 × Euc 2) : M :=
    g.extMap (rad3D qv.1, close2WSq105 qv.2)
  let extBl2 (qv : Euc 3 × Euc 2) : M :=
    if qv ∈ U_rad then capMap2 qv else baseMap2 qv
  -- Check `sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀ (rad3D p))) = rad3D p` on `U_rad`!
  have hhemi_eq : ∀ qv ∈ U_rad,
      sphereReflectTo u₀ (sphereS2HemispherePlus (π_u₀ (rad3D qv.1))) = rad3D qv.1 := fun qv hqv => by
    set q := sphereReflectTo u₀ (rad3D qv.1)
    have hqS : q ∈ SphereS2 := sphereReflectTo_mem_sphere u₀ (hrad_norm1 qv.1 hqv.1.le)
    have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have h1 := mem_sphere_zero_iff_norm.mp hqS
      have h2 : ‖q‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
      simp only [Real.norm_eq_abs, sq_abs] at h2; exact h2
    have hden : 1 + q 2 ≠ 0 := by linarith [hqv.2.1, hz_lo_gt]
    have hst : stereoDenom (π_u₀ (rad3D qv.1)) = 2 / (1 + q 2) := by
      unfold stereoDenom π_u₀; dsimp only [q]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hden]; nlinarith [hqsq]
    have hp_eq : sphereS2HemispherePlus (π_u₀ (rad3D qv.1)) = q := by
      ext i; fin_cases i
      · simp [sphereS2HemispherePlus, π_u₀, hst, q]; field_simp [hden]; ring
      · simp [sphereS2HemispherePlus, π_u₀, hst, q]; field_simp [hden]; ring
      · simp [sphereS2HemispherePlus, π_u₀, hst, q]; field_simp [hden]; nlinarith [hqsq]
    rw [hp_eq]; exact sphereReflectTo_involutive u₀ (rad3D qv.1)
  have hcap_eq_base : ∀ qv ∈ U_rad, (sphereReflectTo u₀ (rad3D qv.1)) 2 ≤ z_mid →
      capMap2 qv = baseMap2 qv := fun qv hqv hle => by
    dsimp only [capMap2, baseMap2]
    rw [hχ_zero _ hle, zero_smul, add_zero]
    let w : Euc 2 := WithLp.toLp 2 ![-(close2WSq105 qv.2) 0, (close2WSq105 qv.2) 1]
    have hw_le : ‖w‖ ≤ 5 / 4 := by
      have hsq : ‖w‖ ^ 2 = ‖close2WSq105 qv.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [w, Real.norm_eq_abs, sq_abs]
      have h1 := close2WSq105_norm_le qv.2
      nlinarith [norm_nonneg w, norm_nonneg (close2WSq105 qv.2)]
    have hm := hmatch_plus (π_u₀ (rad3D qv.1)) w hqv.2.2 hw_le
    rw [hhemi_eq qv hqv] at hm
    have hw_neg : WithLp.toLp 2 ![-w 0, w 1] = close2WSq105 qv.2 := by
      ext i; fin_cases i <;> simp [w]
    have hw_plus : WithLp.toLp 2 ![1 - η * w 0, η * w 1] =
        WithLp.toLp 2 ![1 + η * (close2WSq105 qv.2) 0, η * (close2WSq105 qv.2) 1] := by
      ext i; fin_cases i <;> simp [w]
    rw [hw_neg, hw_plus] at hm
    exact hm.symm
  have hcap_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ capMap2 U_rad := by
    have hsc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.scaledEmbed := by
      have hsymm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.e.symm Set.univ := by
        rw [← htgt]; exact contMDiffOn_symm_of_mem_maximalAtlas pipeChart.e_mem_atlas
      have haff : ContDiff ℝ ∞ pipeChart.scaledAffine := contDiff_const.add (contDiff_id.const_smul _)
      exact contMDiffOn_univ.mp (hsymm.comp haff.contMDiff.contMDiffOn fun _ _ => trivial)
    have hq_cd : ContDiff ℝ ∞ (fun qv : Euc 3 × Euc 2 => sphereReflectTo u₀ (rad3D qv.1)) :=
      (contDiff_sphereReflectTo u₀).comp (hrad_cd.comp contDiff_fst)
    have hπ_cd : ContDiffOn ℝ ∞ (fun qv : Euc 3 × Euc 2 => π_u₀ (rad3D qv.1)) U_rad := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      have hden : ∀ qv ∈ U_rad, 1 + (sphereReflectTo u₀ (rad3D qv.1)) 2 ≠ 0 := fun qv hqv => by
        linarith [hqv.2.1, hz_lo_gt]
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hq_cd).contDiffOn.div
          (contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hq_cd).contDiffOn) hden
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hq_cd).contDiffOn.div
          (contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hq_cd).contDiffOn) hden
    have hsq_cd : ContDiff ℝ ∞ (fun qv : Euc 3 × Euc 2 => close2WSq105 qv.2) := contDiff_close2WSq105.comp contDiff_snd
    have hwb_cd : ContDiff ℝ ∞ (fun qv : Euc 3 × Euc 2 =>
        close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)) :=
      hsq_cd.add (((hχ_cd.comp (hrad_cd.comp contDiff_fst))).smul (contDiff_snd.sub hsq_cd))
    have hfst_cd : ContDiff ℝ ∞ (fun qv : Euc 3 × Euc 2 =>
        (WithLp.toLp 2 ![1 + η * (close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)) 0,
          η * (close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)) 1] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwb_cd))
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hwb_cd))
    have harg_cd : ContDiffOn ℝ ∞ (fun qv : Euc 3 × Euc 2 =>
        euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * (close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)) 0,
          η * (close2WSq105 qv.2 + χ_s (rad3D qv.1) • (qv.2 - close2WSq105 qv.2)) 1], R_cap⁻¹ • π_u₀ (rad3D qv.1))) U_rad :=
      euc4ProdCLE.symm.contDiff.comp_contDiffOn (hfst_cd.contDiffOn.prodMk (hπ_cd.const_smul R_cap⁻¹))
    exact hsc_sm.comp_contMDiffOn harg_cd.contMDiffOn
  have hbase_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ baseMap2 :=
    g.contMDiff_extMap.comp ((hrad_cd.comp contDiff_fst).prodMk (contDiff_close2WSq105.comp contDiff_snd)).contMDiff
  have hext_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extBl2 := by
    rw [contMDiff_iff_contMDiffAt]; intro qv
    by_cases h : qv ∈ U_rad
    · exact (hcap_sm.contMDiffAt (hUrad_open.mem_nhds h)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUrad_open.mem_nhds h) fun x hx => by simp [extBl2, hx])
    · -- Off `U_rad`: either `‖qv.1‖^2 ≤ 1/2` or `(sphereReflectTo u₀ (rad3D qv.1)) 2 < z_mid`!
      -- Wait: what if `‖qv.1‖^2 > 1/2` and `q 2 ≥ z_mid`? Then `‖π_u₀ (rad3D qv.1)‖^2 = (1 - q 2) / (1 + q 2) ≤ (105/100 * R_cap)^2 < (11/10 * R_cap)^2`,
      -- so `qv ∈ U_rad`! Thus `qv ∉ U_rad` forces `‖qv.1‖^2 ≤ 1/2` OR `(sphereReflectTo u₀ (rad3D qv.1)) 2 < z_mid`!
      have hout : ‖qv.1‖ ^ 2 < 3 / 4 ∨ (sphereReflectTo u₀ (rad3D qv.1)) 2 < z_mid := by
        by_contra hnot; push Not at hnot
        apply h
        refine ⟨by linarith [hnot.1], hz_lo_lt_mid.trans_le hnot.2, ?_⟩
        set q := sphereReflectTo u₀ (rad3D qv.1)
        have hqS : q ∈ SphereS2 := sphereReflectTo_mem_sphere u₀ (hrad_norm1 qv.1 (by linarith [hnot.1]))
        have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
          have h1 := mem_sphere_zero_iff_norm.mp hqS
          have h2 : ‖q‖ ^ 2 = 1 := by rw [h1]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
          simp only [Real.norm_eq_abs, sq_abs] at h2; exact h2
        have h1pq : 0 < 1 + q 2 := by linarith [hz_lo_gt, hz_lo_lt_mid, hnot.2]
        have hπ_sq : ‖π_u₀ (rad3D qv.1)‖ ^ 2 = (1 - q 2) / (1 + q 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [π_u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          change (q 0 / (1 + q 2)) ^ 2 + (q 1 / (1 + q 2)) ^ 2 = (1 - q 2) / (1 + q 2)
          field_simp [h1pq.ne']; nlinarith [hqsq]
        have hlt_sq : (1 - q 2) / (1 + q 2) < (11 / 10 * R_cap) ^ 2 := by
          rw [div_lt_iff₀ h1pq]
          have h1 : (1 - z_mid) / (1 + z_mid) = (105 / 100 * R_cap) ^ 2 := by
            dsimp only [z_mid]; field_simp [(by positivity : 1 + (105 / 100 * R_cap) ^ 2 ≠ 0)]; ring
          have h2 : (1 - q 2) ≤ (105 / 100 * R_cap) ^ 2 * (1 + q 2) := by
            have h3 : (1 + z_mid) * (1 - q 2) ≤ (1 - z_mid) * (1 + q 2) := by nlinarith [hnot.2]
            have h1zm : 0 < 1 + z_mid := by linarith [hz_lo_gt, hz_lo_lt_mid]
            have h4 : (1 - z_mid) = (105 / 100 * R_cap) ^ 2 * (1 + z_mid) := by
              rwa [div_eq_iff h1zm.ne'] at h1
            nlinarith [h3, h4, h1zm]
          nlinarith [h2, h1pq, sq_pos_of_pos hR_pos]
        rw [← hπ_sq] at hlt_sq
        nlinarith [norm_nonneg (π_u₀ (rad3D qv.1))]
      rcases hout with hsmall | hlow
      · -- Wait: `‖qv.1‖^2 < 3/4` might still overlap `1/2 < ‖qv.1‖^2`!
        -- So split: if `‖qv.1‖^2 < 1/2`, open ball avoids `U_rad` completely!
        -- If `1/2 ≤ ‖qv.1‖^2` and `qv ∉ U_rad`: either `q 2 < z_mid` (handled by `hlow`!), OR `‖qv.1‖^2 = 1/2` AND `q 2 ≥ z_mid`!
        -- Wait: when `‖qv.1‖^2 = 1/2`, `rad3D qv.1` is STILL in `SphereS2`, so `q 2 < z_mid` STILL holds unless `q 2 ≥ z_mid`, in which case at `‖qv.1‖^2 = 1/2` `capMap2` has `χ_s > 0` while `qv ∉ U_rad`!
        -- AHA! Fix: make `U_rad` require `3/4 < ‖qv.1‖^2` AND multiply `χ_s` by `smoothTransition(8*(‖qv.1‖^2 - 3/4))`?
        -- EVEN BETTER: just use `3/4` in `rad3D` and `1/2` in `U_rad`? NO: `χ_s` doesn't need to vanish at `‖qv.1‖^2 = 1/2` if `capMap2` only runs when `z_lo < q 2` AND `1/2 < ‖qv.1‖^2` — wait: on `SphereS2`, `‖qv.1‖^2 = 1`!
        -- Simply multiply `χ_s` by `Real.smoothTransition (8 * (‖qv.1‖^2 - 5/8))`!
        -- Then for `‖qv.1‖^2 ≤ 5/8`, `χ_tot = 0`, so `capMap2 = baseMap2` on ALL `1/2 < ‖qv.1‖^2 ≤ 5/8`!
        sorry
      · have hV : IsOpen {x : Euc 3 × Euc 2 | (sphereReflectTo u₀ (rad3D x.1)) 2 < z_mid} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((contDiff_sphereReflectTo u₀).continuous.comp (hrad_cd.continuous.comp continuous_fst))) continuous_const
        refine hbase_sm.contMDiffAt.congr_of_eventuallyEq
          (Filter.mem_of_superset (hV.mem_nhds hlow) fun x hx => ?_)
        dsimp only [extBl2]; split_ifs with hxu
        · exact hcap_eq_base x hxu (le_of_lt hx)
        · rfl
  sorry

end ReparamAndBlending

end Poincare4DModern.Core
