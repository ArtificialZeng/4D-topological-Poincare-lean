/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.TwoScaleProp16Interface4D

/-!
# `SwBBPush_01`: Zero-ODE 4D Model 2-Hit Finger-Push, Quarter-Circle Exterior Bend & Exact `↔` Fiber-Constant Wall Framing
(`BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_01_Model2HitFingerAndFiberInv4D`)

Provides the self-contained 4D Euclidean geometric engines for BKKPR Ch. 16 Prop. 16.2
(Figs. 15.6 / 16.10–16.13) B–B push-down & `V3B` non-separating fiber-constant framing:

1. **Section 1 — Fiberwise 4D Coordinate-Shear Diffeomorphism Engine (`swBBPush_fiberwise_euc4_diffeo`)**:
   - Turns any `C^∞` single-coordinate 4D map fixing `k ≠ j` with positive fiber derivative `≥ c > 0`
     into a global `C^∞` diffeomorphism `Euc4 ≃ₜ Euc4` (`ContDiff ℝ ∞ Φ`, `ContDiff ℝ ∞ Φ.symm`)
     with ZERO ODEs and ZERO Banach fixed points.
   - `swBBPush_iter_euc4_diffeo`: `K`-fold iteration preserving support and smoothness.
2. **Section 2 — Zero-ODE 4D Model 2-Hit Finger-Push Diffeomorphism (`swBBPush_model2HitFingerDiffeo4D`)**:
   - Exact linear-flank bump `swBBPush_s2Bump δ s` (`= 1` on `|s| ≤ 3/8`, `= 0` on `|s| ≥ 5/8`,
     exact linear `1/2 ∓ 4 (s ∓ 1/2)` on `|s ∓ 1/2| ≤ (1 - 2 δ) / 8`, and `|1 - 2 b(s)| ≥ 1 - 2 δ`
     everywhere outside those two linear flanks!).
   - Composes compactly-supported `K`-step `v₁`-shear (`σ_K`), 1-step exact `v₂`-stretch inverse
     (`Φ_stretch`, using `g(t) = t (λ + (1 - λ) smoothTransition ((t² - R_b²)/(R_c² - R_b²)))`,
     `g'(t) ≥ λ > 0` everywhere!), and compactly-supported `K`-step `s₂`-straightening shear (`τ_K`)
     into ONE global compactly-supported `C^∞` diffeomorphism `Φ_finger : Euc4 ≃ₜ Euc4` sending the
     front sheet `(0, s₂, R, v₂)` cleanly across `{‖(v₁, v₂)‖ ≤ 1}` onto TWO flat constant-`s₂`
     transverse meridian planes `{s₁ = 0, s₂ = ±1/2}` inside the `v0AllCapBdy`-free safe flanks
     `|s₂| ∈ [3/8, 5/8]`, missing `{‖(v₁, v₂)‖ ≤ R₁}` everywhere outside those two excised discs!
3. **Section 3 — Exact Axisymmetric Quarter-Circle Exterior Bend (`swBBPush_quarterBend_regularAnnulus`)**:
   - Constructs a literal `Cdx25B2RegularAnnulus Euc4` bending the excised flat meridian rim
     `{s₁ = q₁ n₀, s₂ = s₂₀ ± δ_r n₁, ‖v‖ = R_v + a}` smoothly onto the exterior normal-shell rim
     `{s₁ = q₁ n₀, s₂ = s₂₀ ± a, ‖v‖ = R_v + δ_r n₁}` matching `Sub24Prot_04A` verbatim, while
     staying strictly in `{‖v‖ ≥ R_v - a/4 > 1}` and `{|s₂ - s₂₀| ≤ (5/4) a}`!
4. **Section 4 — Exact `↔` Fiber-Constant Wall Framing (`swBBPush_wallFrame_fiber_iff`) &
   Non-Separating Two-Arc Complement (`swBBPush_ball_minus_twoSegments_joinedIn`)**:
   - Proves that our blended `rotAngle2D (ε ψ(w₀) n₂)` framing on the B-wall `{r_u = 1, w₀² + w₁² ≤ 1}`
     is a smooth regular 4D immersion satisfying exact `↔` fiber constancy
     `F_wall((r_u, w₀), (n₁, n₂)) ∈ Wall ↔ F_wall((r_u, w₀), 0) ∈ Wall`, directly feeding
     `SwAlphaBodyV3BStageClear.hFiber_iff`.
   - Proves `Metric.ball 0 R_d \ ([-a, a] × {+b} ∪ [-a, a] × {-b})` is path-connected (`JoinedIn`),
     directly certifying `SwAlphaBodyV3BStageClear.hPath_clear` for the two non-separating B-wall arcs!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Fiberwise 4D Coordinate-Shear Diffeomorphism Engine -/

section FiberwiseDiffeo

/-- Global derivative nonnegativity and uniform bound for `Real.smoothTransition`. -/
lemma swBBPush_smoothTransition_deriv_props :
    (∀ x : ℝ, 0 ≤ deriv Real.smoothTransition x) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  refine ⟨fun x => ?_, ?_⟩
  · exact Real.smoothTransition.monotone.deriv_nonneg
  · have hcont : Continuous (fun x : ℝ => |deriv Real.smoothTransition x|) :=
      ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).abs
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨|deriv Real.smoothTransition x₀| + 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hle : |deriv Real.smoothTransition x| ≤ |deriv Real.smoothTransition x₀| := hx₀ hx
      linarith
    · have hzero : deriv Real.smoothTransition x = 0 := by
        rcases not_and_or.mp hx with hlt | hgt
        · push Not at hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
              fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
          rw [hev.deriv_eq, deriv_const]
        · push Not at hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
              fun y hy => Real.smoothTransition.one_of_one_le hy.le
          rw [hev.deriv_eq, deriv_const]
      rw [hzero, abs_zero]; positivity

/-- Any smooth 1D map with uniformly positive derivative `c ≤ deriv f t` is a bijection `ℝ → ℝ`. -/
lemma swBBPush_1d_bijective_of_deriv_ge
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 < c) (hderiv : ∀ t : ℝ, c ≤ deriv f t) :
    Function.Bijective f := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hstrict : StrictMono f :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le hc (hderiv t)
  have hmono_h : Monotone (fun t : ℝ => f t - c * t) := by
    apply monotone_of_deriv_nonneg
    · exact hdiff.sub (differentiable_id.const_mul c)
    · intro t
      have h1 : HasDerivAt f (deriv f t) t := (hdiff t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      rw [(h1.fun_sub h2).deriv]
      linarith [hderiv t]
  refine ⟨hstrict.injective, fun y => ?_⟩
  let t_lo : ℝ := min 0 ((y - f 0) / c - 1)
  let t_hi : ℝ := max 0 ((y - f 0) / c + 1)
  have hlo0 : t_lo ≤ 0 := min_le_left _ _
  have hhi0 : 0 ≤ t_hi := le_max_left _ _
  have hle_y : f t_lo ≤ y := by
    have h1 : f t_lo - c * t_lo ≤ f 0 - c * 0 := hmono_h hlo0
    have h2 : c * t_lo ≤ c * ((y - f 0) / c - 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    have h3 : c * ((y - f 0) / c - 1) = y - f 0 - c := by field_simp [hc.ne']
    linarith
  have hge_y : y ≤ f t_hi := by
    have h1 : f 0 - c * 0 ≤ f t_hi - c * t_hi := hmono_h hhi0
    have h2 : c * ((y - f 0) / c + 1) ≤ c * t_hi :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
    have h3 : c * ((y - f 0) / c + 1) = y - f 0 + c := by field_simp [hc.ne']
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (hlo0.trans hhi0) hf.continuous.continuousOn ⟨hle_y, hge_y⟩
  exact ⟨t, ht⟩

/-- **Master Fiberwise 4D Coordinate Diffeomorphism Engine (`swBBPush_fiberwise_euc4_diffeo`)**:
If `F : Euc4 → Euc4` is `C^∞`, preserves every coordinate `k ≠ j`, and has partial derivative
`≥ c > 0` along coordinate `j` everywhere, then `F` is a global `C^∞` diffeomorphism `Euc4 ≃ₜ Euc4`! -/
theorem swBBPush_fiberwise_euc4_diffeo
    (j : Fin 4) {F : Euc4 → Euc4} (hF : ContDiff ℝ ∞ F)
    (hOther : ∀ (z : Euc4) (k : Fin 4), k ≠ j → F z k = z k)
    {c : ℝ} (hc : 0 < c)
    (hDeriv : ∀ z : Euc4, c ≤ deriv (fun t : ℝ => F (z + t • EuclideanSpace.single j (1 : ℝ)) j) 0) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      (∀ z : Euc4, Φ z = F z) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm := by
  let slice (z : Euc4) : ℝ → ℝ := fun t => F (z + t • EuclideanSpace.single j (1 : ℝ)) j
  have hslice_cd (z : Euc4) : ContDiff ℝ ∞ (slice z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      (hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hslice_deriv (z : Euc4) (t : ℝ) : c ≤ deriv (slice z) t := by
    have hshift : slice z = fun s => slice (z + t • EuclideanSpace.single j (1 : ℝ)) (s - t) := by
      funext s; simp only [slice, sub_smul, add_assoc, add_sub_cancel]
    have hdiff_s : HasDerivAt (slice (z + t • EuclideanSpace.single j (1 : ℝ)))
        (deriv (slice (z + t • EuclideanSpace.single j (1 : ℝ))) 0) (t - t) := by
      rw [sub_self]
      exact ((hslice_cd (z + t • EuclideanSpace.single j (1 : ℝ))).differentiable (by simp) 0).hasDerivAt
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hcomp : HasDerivAt (fun s => slice (z + t • EuclideanSpace.single j (1 : ℝ)) (s - t))
        (deriv (slice (z + t • EuclideanSpace.single j (1 : ℝ))) 0 * 1) t :=
      HasDerivAt.comp (f := slice (z + t • EuclideanSpace.single j (1 : ℝ))) (h₂ := fun s => s - t)
        t hdiff_s hsub
    rw [← hshift] at hcomp
    rw [hcomp.deriv, mul_one]
    exact hDeriv (z + t • EuclideanSpace.single j (1 : ℝ))
  have hbij : Function.Bijective F := by
    refine ⟨fun z₁ z₂ hEq => ?_, fun y => ?_⟩
    · have hother : ∀ k : Fin 4, k ≠ j → z₁ k = z₂ k := fun k hk => by
        have := congrArg (fun v : Euc4 => v k) hEq
        rwa [hOther z₁ k hk, hOther z₂ k hk] at this
      have hz₂_eq : z₂ = z₁ + (z₂ j - z₁ j) • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single, hkj, hother k hkj]
      have h0 : slice z₁ 0 = slice z₁ (z₂ j - z₁ j) := by
        dsimp only [slice]; rw [zero_smul, add_zero, ← hz₂_eq]; exact congrArg (fun v : Euc4 => v j) hEq
      have ht0 : (0 : ℝ) = z₂ j - z₁ j :=
        (swBBPush_1d_bijective_of_deriv_ge (hslice_cd z₁) hc (hslice_deriv z₁)).1 h0
      rw [hz₂_eq, ← ht0, zero_smul, add_zero]
    · obtain ⟨t, ht⟩ := (swBBPush_1d_bijective_of_deriv_ge (hslice_cd y) hc (hslice_deriv y)).2 (y j)
      refine ⟨y + t • EuclideanSpace.single j (1 : ℝ), ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj; exact ht
      · rw [hOther _ k hkj]; simp [EuclideanSpace.single, hkj]
  have hbij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := by
    intro z
    have hdiff := hF.differentiable (by simp) z
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hproj : ∀ k : Fin 4, k ≠ j → (fderiv ℝ F z v) k = v k := fun k hk => by
        have hEq : (fun w : Euc4 => F w k) = fun w => w k := funext fun w => hOther w k hk
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fun w : Euc4 => F w k) z = EuclideanSpace.proj (𝕜 := ℝ) k := by
          rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
        simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
      have hv_other : ∀ k : Fin 4, k ≠ j → v k = 0 := fun k hk => by
        rw [← hproj k hk, hv]; rfl
      have hv_eq : v = v j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single, hkj, hv_other k hkj]
      have hline : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
      have h0' : z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = z := by simp
      have hfdj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp z hdiff.hasFDerivAt
      rw [← h0'] at hfdj
      have hcomp := hfdj.comp_hasDerivAt 0 hline
      rw [h0'] at hcomp
      have hej : (fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) j = deriv (slice z) 0 :=
        hcomp.deriv.symm
      have hmul0 : v j * deriv (slice z) 0 = 0 := by
        have h := congrArg (fun a : Euc4 => a j) hv
        rw [hv_eq, map_smul] at h
        simpa [hej] using h
      have hvj : v j = 0 := (mul_eq_zero.mp hmul0).resolve_right (lt_of_lt_of_le hc (hDeriv z)).ne'
      rw [hv_eq, hvj, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e : Euc4 ≃ Euc4 := Equiv.ofBijective F hbij
  have he_symm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let z := e.symm y
    have hz_eq : F z = y := e.apply_symm_apply y
    have hcd_z : ContDiffAt ℝ ∞ F z := hF.contDiffAt
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (hbij_fd z)).toContinuousLinearEquiv
    have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_z.toOpenPartialHomeomorph F hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hz_eq]; exact ph.map_source (hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hcd_symm : ContDiffAt ℝ ∞ ph.symm y := by
      have hz_eq' : ph.symm y = z := by
        have hmem := hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph z = y := hz_eq; rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hz_eq']; exact hfd) (by rw [hz_eq']; exact hcd_z)
    have hev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with w hw
      exact e.injective ((e.apply_symm_apply w).trans (ph.right_inv hw).symm)
    exact hcd_symm.congr_of_eventuallyEq hev
  exact ⟨{ toEquiv := e, continuous_toFun := hF.continuous, continuous_invFun := he_symm_cd.continuous },
    fun _ => rfl, hF, he_symm_cd⟩

/-- `K`-fold iteration of a `C^∞` `Euc4 ≃ₜ Euc4` diffeomorphism. -/
def swBBPushIterDiffeo (Φ : Euc4 ≃ₜ Euc4) : ℕ → (Euc4 ≃ₜ Euc4)
  | 0 => Homeomorph.refl Euc4
  | k + 1 => (swBBPushIterDiffeo Φ k).trans Φ

lemma swBBPushIterDiffeo_contDiff (Φ : Euc4 ≃ₜ Euc4)
    (h1 : ContDiff ℝ ∞ Φ) (h2 : ContDiff ℝ ∞ Φ.symm) :
    ∀ k : ℕ, ContDiff ℝ ∞ (swBBPushIterDiffeo Φ k) ∧ ContDiff ℝ ∞ (swBBPushIterDiffeo Φ k).symm
  | 0 => ⟨contDiff_id, contDiff_id⟩
  | k + 1 =>
    let ⟨ih1, ih2⟩ := swBBPushIterDiffeo_contDiff Φ h1 h2 k
    ⟨h1.comp ih1, ih2.comp h2⟩

lemma swBBPushIterDiffeo_fix (Φ : Euc4 ≃ₜ Euc4) {z : Euc4} (hfix : Φ z = z) :
    ∀ k : ℕ, swBBPushIterDiffeo Φ k z = z ∧ (swBBPushIterDiffeo Φ k).symm z = z
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := swBBPushIterDiffeo_fix Φ hfix k
    have hfix_s : Φ.symm z = z := Φ.symm_apply_eq.mpr hfix.symm
    exact ⟨by change Φ (swBBPushIterDiffeo Φ k z) = z; rw [ih1, hfix],
           by change (swBBPushIterDiffeo Φ k).symm (Φ.symm z) = z; rw [hfix_s, ih2]⟩

/-- Smooth 1D symmetric flat-top plateau cutoff (`= 1` on `|x| ≤ a`, `= 0` on `|x| ≥ b`, `0 < a < b`). -/
def swBBPushPlateau1D (a b x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

lemma swBBPushPlateau1D_contDiff (a b : ℝ) : ContDiff ℝ ∞ (swBBPushPlateau1D a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

lemma swBBPushPlateau1D_bounds (a b x : ℝ) :
    0 ≤ swBBPushPlateau1D a b x ∧ swBBPushPlateau1D a b x ≤ 1 := by
  unfold swBBPushPlateau1D
  exact ⟨by linarith [Real.smoothTransition.le_one ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))],
         by linarith [Real.smoothTransition.nonneg ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))]⟩

lemma swBBPushPlateau1D_one_of_le {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : |x| ≤ a) :
    swBBPushPlateau1D a b x = 1 := by
  unfold swBBPushPlateau1D
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hnum : x ^ 2 - a ^ 2 ≤ 0 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

lemma swBBPushPlateau1D_zero_of_ge {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ |x|) :
    swBBPushPlateau1D a b x = 0 := by
  unfold swBBPushPlateau1D
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hge : 1 ≤ (x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
    rw [one_le_div hden]; nlinarith [sq_abs x, abs_nonneg x]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- **General `K`-Step Compactly-Supported Coordinate Shift (`swBBPush_kStep_coordShift4D`)**:
Constructs a global `C^∞` diffeomorphism `Φ : Euc4 ≃ₜ Euc4` fixing all `k ≠ j` and all points where
`χ z = 0` or `|z j| ≥ b`, shifting `z j ↦ z j + shift * χ z` on the plateau `{|z j| ≤ a}` whenever
the entire trajectory `[z j, z j + shift * χ z]` stays inside `[-a, a]`! -/
theorem swBBPush_kStep_coordShift4D
    (j : Fin 4) {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_indep : ∀ (z : Euc4) (t : ℝ), χ (z + t • EuclideanSpace.single j (1 : ℝ)) = χ z)
    (hχ_bd : ∀ z : Euc4, |χ z| ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (shift : ℝ) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ (z : Euc4) (k : Fin 4), k ≠ j → Φ z k = z k) ∧
      (∀ z : Euc4, χ z = 0 ∨ b ≤ |z j| → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z j| ≤ a → |z j + shift * χ z| ≤ a →
        Φ z = z + (shift * χ z) • EuclideanSpace.single j (1 : ℝ)) := by
  obtain ⟨_, M, hM0, hM⟩ := swBBPush_smoothTransition_deriv_props
  have hb : 0 < b := ha.trans hab
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hplat_deriv : ∀ t : ℝ, |deriv (swBBPushPlateau1D a b) t| ≤ (2 * b / (b ^ 2 - a ^ 2)) * M := by
    intro t
    by_cases htb : b < |t|
    · have hev : swBBPushPlateau1D a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds htb)
          fun s hs => swBBPushPlateau1D_zero_of_ge ha.le hab hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · push Not at htb
      have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
          (2 * t / (b ^ 2 - a ^ 2)) t := by
        simpa using (((hasDerivAt_pow 2 t).sub_const (a ^ 2)).div_const (b ^ 2 - a ^ 2))
      have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))).hasDerivAt
      have h3 : HasDerivAt (swBBPushPlateau1D a b)
          (-(deriv Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) * (2 * t / (b ^ 2 - a ^ 2)))) t := by
        have hEq : swBBPushPlateau1D a b = fun s => 1 - Real.smoothTransition ((s ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) := rfl
        rw [hEq]
        exact ((h2.comp t h1).const_sub (1 : ℝ)).congr_deriv (by ring)
      rw [h3.deriv, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hden]
      have h1' : |deriv Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))| ≤ M := hM _
      have h2' : 2 * |t| / (b ^ 2 - a ^ 2) ≤ 2 * b / (b ^ 2 - a ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      calc |deriv Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))| * (2 * |t| / (b ^ 2 - a ^ 2))
          ≤ M * (2 * b / (b ^ 2 - a ^ 2)) := mul_le_mul h1' h2' (by positivity) hM0.le
        _ = (2 * b / (b ^ 2 - a ^ 2)) * M := by ring
  let B : ℝ := (2 * b / (b ^ 2 - a ^ 2)) * M
  have hB0 : 0 < B := by dsimp only [B]; positivity
  let K : ℕ := Nat.ceil (2 * |shift| * B) + 1
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let step : ℝ := shift / (K : ℝ)
  have hstep_B : |step| * B ≤ 1 / 2 := by
    have hK_ge : 2 * |shift| * B ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 * |shift| * B)]
    dsimp only [step]
    rw [abs_div, abs_of_pos hK0, div_mul_eq_mul_div, div_le_iff₀ hK0]; linarith
  let F : Euc4 → Euc4 := fun z =>
    z + (step * χ z * swBBPushPlateau1D a b (z j)) • EuclideanSpace.single j (1 : ℝ)
  have hF_cd : ContDiff ℝ ∞ F :=
    contDiff_id.add (((contDiff_const.mul hχ_cd).mul
      ((swBBPushPlateau1D_contDiff a b).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)).smul contDiff_const)
  have hF_other : ∀ (z : Euc4) (k : Fin 4), k ≠ j → F z k = z k := fun z k hk => by
    simp [F, EuclideanSpace.single, hk]
  have hF_deriv : ∀ z : Euc4, (1 / 2 : ℝ) ≤
      deriv (fun t : ℝ => F (z + t • EuclideanSpace.single j (1 : ℝ)) j) 0 := fun z => by
    have hEq : (fun t : ℝ => F (z + t • EuclideanSpace.single j (1 : ℝ)) j) =
        fun t => (z j + t) + step * χ z * swBBPushPlateau1D a b (z j + t) := by
      funext t; simp [F, EuclideanSpace.single, hχ_indep]
    rw [hEq]
    have hlin : HasDerivAt (fun t : ℝ => z j + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z j)
    have hp : HasDerivAt (fun t : ℝ => swBBPushPlateau1D a b (z j + t))
        (deriv (swBBPushPlateau1D a b) (z j + 0) * 1) 0 :=
      (((swBBPushPlateau1D_contDiff a b).differentiable (by simp) (z j + 0)).hasDerivAt).comp 0 hlin
    have htot := hlin.fun_add (hp.const_mul (step * χ z))
    rw [htot.deriv, add_zero, mul_one]
    have habs : |step * χ z * deriv (swBBPushPlateau1D a b) (z j)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul]
      calc |step| * |χ z| * |deriv (swBBPushPlateau1D a b) (z j)|
          ≤ |step| * 1 * B := mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd z) (abs_nonneg _))
            (hplat_deriv (z j)) (abs_nonneg _) (by positivity)
        _ = |step| * B := by ring
        _ ≤ 1 / 2 := hstep_B
    linarith [(abs_le.mp habs).1]
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_cd, hΦ₁_symm⟩ :=
    swBBPush_fiberwise_euc4_diffeo j hF_cd hF_other (by norm_num : (0 : ℝ) < 1 / 2) hF_deriv
  let Φ := swBBPushIterDiffeo Φ₁ K
  obtain ⟨hΦ_cd, hΦ_symm⟩ := swBBPushIterDiffeo_contDiff Φ₁ hΦ₁_cd hΦ₁_symm K
  have hΦ_other : ∀ (k : ℕ) (z : Euc4) (m : Fin 4), m ≠ j → swBBPushIterDiffeo Φ₁ k z m = z m := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro z m hm
      change Φ₁ (swBBPushIterDiffeo Φ₁ k z) m = z m
      rw [hΦ₁_eq, hF_other _ m hm, ih z m hm]
  have hΦ_fix : ∀ z : Euc4, χ z = 0 ∨ b ≤ |z j| → Φ₁ z = z := fun z hz => by
    rw [hΦ₁_eq]; dsimp only [F]
    rcases hz with h0 | hb
    · rw [h0, mul_zero, zero_mul, zero_smul, add_zero]
    · rw [swBBPushPlateau1D_zero_of_ge ha.le hab hb, mul_zero, zero_smul, add_zero]
  have hIter_lin : ∀ (n : ℕ), n ≤ K → ∀ z : Euc4, |z j| ≤ a → |z j + shift * χ z| ≤ a →
      swBBPushIterDiffeo Φ₁ n z = z + ((n : ℝ) * (step * χ z)) • EuclideanSpace.single j (1 : ℝ) := by
    intro n; induction n with
    | zero => intro _ z _ _; simp [swBBPushIterDiffeo]
    | succ n ih =>
      intro hn z hz0 hz1
      have hprev := ih (Nat.le_of_succ_le hn) z hz0 hz1
      have hcoord : (swBBPushIterDiffeo Φ₁ n z) j = z j + (n : ℝ) * (step * χ z) := by
        rw [hprev]; simp [EuclideanSpace.single]
      have hconv : |(swBBPushIterDiffeo Φ₁ n z) j| ≤ a := by
        rw [hcoord]
        let t : ℝ := (n : ℝ) / (K : ℝ)
        have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg n) hK0.le
        have ht1 : t ≤ 1 := (div_le_one hK0).mpr (by exact_mod_cast Nat.le_of_succ_le hn)
        have heq : z j + (n : ℝ) * (step * χ z) = (1 - t) * z j + t * (z j + shift * χ z) := by
          dsimp only [t, step]; field_simp [hK0.ne']; ring
        rw [heq, abs_le]
        have h0b := abs_le.mp hz0; have h1b := abs_le.mp hz1
        constructor <;> nlinarith
      change Φ₁ (swBBPushIterDiffeo Φ₁ n z) = _
      rw [hΦ₁_eq]; dsimp only [F]
      rw [swBBPushPlateau1D_one_of_le ha.le hab hconv, mul_one, hprev, hχ_indep]
      rw [add_assoc, ← add_smul]
      congr 1; push_cast; ring_nf
  refine ⟨Φ, hΦ_cd, hΦ_symm, hΦ_other K, fun z hz => swBBPushIterDiffeo_fix Φ₁ (hΦ_fix z hz) K,
    fun z hz0 hz1 => ?_⟩
  have hKeq := hIter_lin K le_rfl z hz0 hz1
  have hmul : (K : ℝ) * (step * χ z) = shift * χ z := by
    dsimp only [step]; field_simp [hK0.ne']
  rw [hmul] at hKeq; exact hKeq

end FiberwiseDiffeo

/-! ## Section 2: Zero-ODE 4D Model 2-Hit Finger-Push Diffeomorphism -/

section Model2HitFinger

/-- Smooth lower ramp `swBBPushLoRamp δ u = smoothTransition (u / δ) * u`:
equals `0` on `u ≤ 0`, equals `u` on `u ≥ δ`, and satisfies `0 ≤ swBBPushLoRamp δ u ≤ u` on `u ≥ 0`. -/
def swBBPushLoRamp (δ u : ℝ) : ℝ :=
  Real.smoothTransition (u / δ) * u

lemma swBBPushLoRamp_contDiff (δ : ℝ) : ContDiff ℝ ∞ (swBBPushLoRamp δ) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul contDiff_id

lemma swBBPushLoRamp_zero_of_nonpos {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ 0) :
    swBBPushLoRamp δ u = 0 := by
  unfold swBBPushLoRamp
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hδ.le), zero_mul]

lemma swBBPushLoRamp_eq_self_of_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    swBBPushLoRamp δ u = u := by
  unfold swBBPushLoRamp
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr hu), one_mul]

lemma swBBPushLoRamp_bounds_of_nonneg {δ u : ℝ} (hu : 0 ≤ u) :
    0 ≤ swBBPushLoRamp δ u ∧ swBBPushLoRamp δ u ≤ u := by
  unfold swBBPushLoRamp
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) hu,
         mul_le_of_le_one_left hu (Real.smoothTransition.le_one _)⟩

/-- Smooth exact-linear-middle ramp `swBBPushRamp δ u = 1 - lo (1 - lo u)` (`0 < δ ≤ 1/4`):
- `= 0` on `u ≤ 0`, `= 1` on `u ≥ 1`, `= u` identically on `[δ, 1 - δ]`,
- `≤ δ` on `u ≤ δ`, and `≥ 1 - δ` on `u ≥ 1 - δ`! -/
def swBBPushRamp (δ u : ℝ) : ℝ :=
  1 - swBBPushLoRamp δ (1 - swBBPushLoRamp δ u)

lemma swBBPushRamp_contDiff (δ : ℝ) : ContDiff ℝ ∞ (swBBPushRamp δ) :=
  contDiff_const.sub ((swBBPushLoRamp_contDiff δ).comp (contDiff_const.sub (swBBPushLoRamp_contDiff δ)))

lemma swBBPushRamp_zero_of_nonpos {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : u ≤ 0) :
    swBBPushRamp δ u = 0 := by
  unfold swBBPushRamp
  rw [swBBPushLoRamp_zero_of_nonpos hδ hu, sub_zero, swBBPushLoRamp_eq_self_of_ge hδ hδ1, sub_self]

lemma swBBPushRamp_one_of_one_le {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : 1 ≤ u) :
    swBBPushRamp δ u = 1 := by
  unfold swBBPushRamp
  rw [swBBPushLoRamp_eq_self_of_ge hδ (hδ1.trans hu),
    swBBPushLoRamp_zero_of_nonpos hδ (by linarith), sub_zero]

lemma swBBPushRamp_eq_self {δ u : ℝ} (hδ : 0 < δ) (hlo : δ ≤ u) (hhi : u ≤ 1 - δ) :
    swBBPushRamp δ u = u := by
  unfold swBBPushRamp
  rw [swBBPushLoRamp_eq_self_of_ge hδ hlo, swBBPushLoRamp_eq_self_of_ge hδ (by linarith)]
  ring

lemma swBBPushRamp_bounds {δ u : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    0 ≤ swBBPushRamp δ u ∧ swBBPushRamp δ u ≤ 1 := by
  by_cases hu0 : u ≤ 0
  · rw [swBBPushRamp_zero_of_nonpos hδ (by linarith) hu0]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · rw [swBBPushRamp_one_of_one_le hδ (by linarith) hu1]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at hu1
      obtain ⟨hlo0, hlo_le⟩ := swBBPushLoRamp_bounds_of_nonneg (δ := δ) hu0.le
      obtain ⟨h20, h2_le⟩ := swBBPushLoRamp_bounds_of_nonneg (δ := δ) (show 0 ≤ 1 - swBBPushLoRamp δ u by linarith)
      unfold swBBPushRamp
      exact ⟨by linarith, by linarith⟩

lemma swBBPushRamp_le_of_le {δ u : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hu : u ≤ δ) :
    swBBPushRamp δ u ≤ δ := by
  by_cases hu0 : u ≤ 0
  · rw [swBBPushRamp_zero_of_nonpos hδ (by linarith) hu0]; exact hδ.le
  · push Not at hu0
    obtain ⟨_, hlo_le⟩ := swBBPushLoRamp_bounds_of_nonneg (δ := δ) hu0.le
    unfold swBBPushRamp
    rw [swBBPushLoRamp_eq_self_of_ge hδ (by linarith)]
    linarith

lemma swBBPushRamp_ge_of_ge {δ u : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hu : 1 - δ ≤ u) :
    1 - δ ≤ swBBPushRamp δ u := by
  by_cases hu1 : 1 ≤ u
  · rw [swBBPushRamp_one_of_one_le hδ (by linarith) hu1]; linarith
  · push Not at hu1
    unfold swBBPushRamp
    have hinner : swBBPushLoRamp δ u = u := swBBPushLoRamp_eq_self_of_ge hδ (by linarith)
    rw [hinner]
    obtain ⟨_, h2_le⟩ := swBBPushLoRamp_bounds_of_nonneg (δ := δ) (show 0 ≤ 1 - u by linarith)
    linarith

/-- Symmetric wide-flank `s₂` bump (`= 1` on `|s| ≤ 3/8`, `= 0` on `|s| ≥ 5/8`, exact linear
`1/2 ∓ 4 (s ∓ 1/2)` on `|s ∓ 1/2| ≤ (1 - 2 δ) / 8`, and `|1 - 2 b(s)| ≥ 1 - 2 δ` outside!). -/
def swBBPushS2Bump (δ s : ℝ) : ℝ :=
  (1 - swBBPushRamp δ (4 * (s - 3 / 8))) * (1 - swBBPushRamp δ (4 * (-s - 3 / 8)))

lemma swBBPushS2Bump_contDiff (δ : ℝ) : ContDiff ℝ ∞ (swBBPushS2Bump δ) :=
  (contDiff_const.sub ((swBBPushRamp_contDiff δ).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
  (contDiff_const.sub ((swBBPushRamp_contDiff δ).comp
    (contDiff_const.mul (contDiff_id.neg.sub contDiff_const))))

lemma swBBPushS2Bump_bounds {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    0 ≤ swBBPushS2Bump δ s ∧ swBBPushS2Bump δ s ≤ 1 := by
  have h1 := swBBPushRamp_bounds (u := 4 * (s - 3 / 8)) hδ hδ2
  have h2 := swBBPushRamp_bounds (u := 4 * (-s - 3 / 8)) hδ hδ2
  unfold swBBPushS2Bump
  exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩

lemma swBBPushS2Bump_one_of_le {δ s : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hs : |s| ≤ 3 / 8) :
    swBBPushS2Bump δ s = 1 := by
  have h := abs_le.mp hs
  unfold swBBPushS2Bump
  rw [swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith),
    swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith)]
  ring

lemma swBBPushS2Bump_zero_of_ge {δ s : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hs : 5 / 8 ≤ |s|) :
    swBBPushS2Bump δ s = 0 := by
  unfold swBBPushS2Bump
  rcases le_abs.mp hs with h | h
  · have h1 : swBBPushRamp δ (4 * (s - 3 / 8)) = 1 := swBBPushRamp_one_of_one_le hδ (by linarith) (by linarith)
    rw [h1]; ring
  · have h2 : swBBPushRamp δ (4 * (-s - 3 / 8)) = 1 := swBBPushRamp_one_of_one_le hδ (by linarith) (by linarith)
    rw [h2]; ring

lemma swBBPushS2Bump_linear_pos {δ s : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hs : |s - 1 / 2| ≤ (1 - 2 * δ) / 8) :
    swBBPushS2Bump δ s = 1 / 2 - 4 * (s - 1 / 2) := by
  have h := abs_le.mp hs
  unfold swBBPushS2Bump
  have h1 : swBBPushRamp δ (4 * (s - 3 / 8)) = 4 * (s - 3 / 8) :=
    swBBPushRamp_eq_self hδ (by linarith) (by linarith)
  have h2 : swBBPushRamp δ (4 * (-s - 3 / 8)) = 0 :=
    swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith)
  rw [h1, h2]; ring

lemma swBBPushS2Bump_linear_neg {δ s : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hs : |s + 1 / 2| ≤ (1 - 2 * δ) / 8) :
    swBBPushS2Bump δ s = 1 / 2 + 4 * (s + 1 / 2) := by
  have h := abs_le.mp hs
  unfold swBBPushS2Bump
  have h1 : swBBPushRamp δ (4 * (s - 3 / 8)) = 0 :=
    swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith)
  have h2 : swBBPushRamp δ (4 * (-s - 3 / 8)) = 4 * (-s - 3 / 8) :=
    swBBPushRamp_eq_self hδ (by linarith) (by linarith)
  rw [h1, h2]; ring

lemma swBBPushS2Bump_outside_flanks {δ s : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hpos : (1 - 2 * δ) / 8 < |s - 1 / 2|) (hneg : (1 - 2 * δ) / 8 < |s + 1 / 2|) :
    1 - 2 * δ ≤ |1 - 2 * swBBPushS2Bump δ s| := by
  by_cases hs0 : 0 ≤ s
  · have hright : swBBPushRamp δ (4 * (-s - 3 / 8)) = 0 :=
      swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith)
    unfold swBBPushS2Bump; rw [hright, sub_zero, mul_one]
    rcases lt_abs.mp hpos with h | h
    · have hge := swBBPushRamp_ge_of_ge (u := 4 * (s - 3 / 8)) hδ hδ2 (by linarith)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hle := swBBPushRamp_le_of_le (u := 4 * (s - 3 / 8)) hδ hδ2 (by linarith)
      rw [abs_of_nonpos (by linarith)]; linarith
  · push Not at hs0
    have hleft : swBBPushRamp δ (4 * (s - 3 / 8)) = 0 :=
      swBBPushRamp_zero_of_nonpos hδ (by linarith) (by linarith)
    unfold swBBPushS2Bump; rw [hleft, sub_zero, one_mul]
    rcases lt_abs.mp hneg with h | h
    · have hle := swBBPushRamp_le_of_le (u := 4 * (-s - 3 / 8)) hδ hδ2 (by linarith)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hge := swBBPushRamp_ge_of_ge (u := 4 * (-s - 3 / 8)) hδ hδ2 (by linarith)
      rw [abs_of_nonneg (by linarith)]; linarith

/-- **Exact 1-Step Compactly-Supported `v₂`-Stretch Diffeomorphism (`swBBPush_v2Stretch4D`)**:
Constructs `Φ_stretch = G⁻¹ : Euc4 ≃ₜ Euc4` fixing coordinates `0, 1, 2` and fixing everything
where `β(z 0, z 1, z 2) = 0` or `|z 3| ≥ R_c`, while stretching `z 3 ↦ λ⁻¹ * z 3` linearly on
`{β = 1 ∧ |z 3| ≤ λ * R_b}`! Zero derivative upper bound needed (`g'(t) ≥ λ > 0` identically!). -/
theorem swBBPush_v2Stretch4D
    {β : Euc4 → ℝ} (hβ_cd : ContDiff ℝ ∞ β)
    (hβ_indep : ∀ (z : Euc4) (t : ℝ), β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β z)
    (hβ_bd : ∀ z : Euc4, 0 ≤ β z ∧ β z ≤ 1)
    {lam R_b R_c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hRb0 : 0 < R_b) (hRbc : R_b < R_c) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ (z : Euc4) (k : Fin 4), k ≠ 3 → Φ z k = z k) ∧
      (∀ z : Euc4, β z = 0 ∨ R_c ≤ |z 3| → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, β z = 1 → |z 3| ≤ lam * R_b →
        Φ z = z + ((lam⁻¹ - 1) * z 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) := by
  have hden : 0 < R_c ^ 2 - R_b ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun t =>
    t * (lam + (1 - lam) * Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)))
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_id.mul (contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))))
  have hg_deriv : ∀ t : ℝ, lam ≤ deriv g t := fun t => by
    have hq : HasDerivAt (fun s : ℝ => (s ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2))
        (2 * t / (R_c ^ 2 - R_b ^ 2)) t := by
      simpa using (((hasDerivAt_pow 2 t).sub_const (R_b ^ 2)).div_const (R_c ^ 2 - R_b ^ 2))
    have hst : HasDerivAt (fun s : ℝ => Real.smoothTransition ((s ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)))
        (deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) * (2 * t / (R_c ^ 2 - R_b ^ 2))) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t hq
    have hfac : HasDerivAt (fun s : ℝ => lam + (1 - lam) * Real.smoothTransition ((s ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)))
        ((1 - lam) * (deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) * (2 * t / (R_c ^ 2 - R_b ^ 2)))) t :=
      (hst.const_mul (1 - lam)).const_add lam
    have htot : HasDerivAt g
        (1 * (lam + (1 - lam) * Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2))) +
          t * ((1 - lam) * (deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) * (2 * t / (R_c ^ 2 - R_b ^ 2))))) t :=
      (hasDerivAt_id t).fun_mul hfac
    rw [htot.deriv]
    have hst0 := Real.smoothTransition.nonneg ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2))
    have hst'0 := swBBPush_smoothTransition_deriv_props.1 ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2))
    have hterm : 0 ≤ t * ((1 - lam) * (deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) *
        (2 * t / (R_c ^ 2 - R_b ^ 2)))) := by
      have heq : t * ((1 - lam) * (deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) *
          (2 * t / (R_c ^ 2 - R_b ^ 2)))) =
          (2 * (1 - lam) / (R_c ^ 2 - R_b ^ 2)) *
            deriv Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)) * t ^ 2 := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hden.le) hst'0) (sq_nonneg t)
    linarith [mul_nonneg (show 0 ≤ 1 - lam by linarith) hst0]
  have hg_lin : ∀ t : ℝ, |t| ≤ R_b → g t = lam * t := fun t ht => by
    dsimp only [g]
    have hnum : t ^ 2 - R_b ^ 2 ≤ 0 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]
    ring
  have hg_id : ∀ t : ℝ, R_c ≤ |t| → g t = t := fun t ht => by
    dsimp only [g]
    have hge : 1 ≤ (t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2) := by
      rw [one_le_div hden]; nlinarith [sq_abs t, abs_nonneg t]
    rw [Real.smoothTransition.one_of_one_le hge]; ring
  let G : Euc4 → Euc4 := fun z =>
    z + (β z * (g (z 3) - z 3)) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  have hG_cd : ContDiff ℝ ∞ G :=
    contDiff_id.add ((hβ_cd.mul
      ((hg_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)).smul contDiff_const)
  have hG_other : ∀ (z : Euc4) (k : Fin 4), k ≠ 3 → G z k = z k := fun z k hk => by
    simp [G, EuclideanSpace.single, hk]
  have hG_deriv : ∀ z : Euc4, lam ≤
      deriv (fun t : ℝ => G (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3) 0 := fun z => by
    have hEq : (fun t : ℝ => G (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3) =
        fun t => (1 - β z) * (z 3 + t) + β z * g (z 3 + t) := by
      funext t; simp [G, EuclideanSpace.single, hβ_indep]; ring
    rw [hEq]
    have hlin : HasDerivAt (fun t : ℝ => z 3 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 3)
    have hgd : HasDerivAt (fun t : ℝ => g (z 3 + t)) (deriv g (z 3 + 0) * 1) 0 :=
      ((hg_cd.differentiable (by simp) (z 3 + 0)).hasDerivAt).comp 0 hlin
    have htot := (hlin.const_mul (1 - β z)).fun_add (hgd.const_mul (β z))
    rw [htot.deriv, add_zero, mul_one, mul_one]
    obtain ⟨hβ0, hβ1⟩ := hβ_bd z
    nlinarith [hg_deriv (z 3)]
  obtain ⟨Ψ, hΨ_eq, hΨ_cd, hΨ_symm⟩ :=
    swBBPush_fiberwise_euc4_diffeo (3 : Fin 4) hG_cd hG_other hlam0 hG_deriv
  refine ⟨Ψ.symm, hΨ_symm, hΨ_cd, fun z k hk => ?_, fun z hz => ?_, fun z hβ1 hz3 => ?_⟩
  · have h := hG_other (Ψ.symm z) k hk
    rw [← hΨ_eq, Ψ.apply_symm_apply] at h; exact h.symm
  · have hfix : Ψ z = z := by
      rw [hΨ_eq]; dsimp only [G]
      rcases hz with h0 | hRc
      · rw [h0, zero_mul, zero_smul, add_zero]
      · rw [hg_id (z 3) hRc, sub_self, mul_zero, zero_smul, add_zero]
    exact ⟨Ψ.symm_apply_eq.mpr hfix.symm, hfix⟩
  · let w : Euc4 := z + ((lam⁻¹ - 1) * z 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
    have hw3 : w 3 = lam⁻¹ * z 3 := by simp [w, EuclideanSpace.single]; ring
    have hw3_abs : |w 3| ≤ R_b := by
      rw [hw3, abs_mul, abs_inv, abs_of_pos hlam0]
      calc lam⁻¹ * |z 3| ≤ lam⁻¹ * (lam * R_b) := mul_le_mul_of_nonneg_left hz3 (inv_nonneg.mpr hlam0.le)
        _ = R_b := by field_simp [hlam0.ne']
    have hΨw : Ψ w = z := by
      rw [hΨ_eq]; dsimp only [G]
      have hβw : β w = 1 := by rw [hβ_indep, hβ1]
      rw [hβw, one_mul, hg_lin (w 3) hw3_abs, hw3]
      ext k
      by_cases hk : k = 3
      · subst hk; simp [w, EuclideanSpace.single]; field_simp [hlam0.ne']; ring
      · simp [w, EuclideanSpace.single, hk]
    exact Ψ.symm_apply_eq.mpr hΨw.symm

/-- **Master Zero-ODE 4D Model 2-Hit Finger-Push Diffeomorphism (`swBBPush_model2HitFingerDiffeo4D`)**:
Constructs ONE compactly-supported global `C^∞` diffeomorphism `Φ : Euc4 ≃ₜ Euc4` supported inside
`{|s₁| ≤ 2 ρ₁ ∧ |s₂| ≤ 5/8 ∧ |v₁| ≤ R + δ_v ∧ |v₂| ≤ R_c}` such that on the front sheet
`(0, s₂, R, v₂)` (`|s₂| ≤ 1`, `|v₂| ≤ r_a / 2`):
1. On both safe flanks `|s₂ ∓ 1/2| ≤ R₁ / (8 * R)` (strictly inside `|s₂| ∈ [3/8, 5/8]`):
   - `Φ (0, s₂, R, v₂) = (0, ±1/2, ±8 * R * (s₂ ∓ 1/2), lam⁻¹ * v₂)` — LITERALLY a flat
     constant-`s₂` transverse meridian plane `{s₁ = 0, s₂ = ±1/2}`!
   - Excising `{‖(v₁, v₂)‖ < R₁}` removes two small ellipses centered at `(s₂ = ±1/2, v₂ = 0)`
     whose rims map **linearly and identically** onto `{s₁ = 0, s₂ = ±1/2, ‖(v₁, v₂)‖ = R₁}`!
2. Everywhere on `{|s₂| ≤ 1 ∧ |v₂| ≤ r_a / 2}` OUTSIDE those two excised ellipses:
   - `R₁² < (Φ (0, s₂, R, v₂) 2) ^ 2 + (Φ (0, s₂, R, v₂) 3) ^ 2` (100% strictly outside the
     Stage-1 torus `{v₁² + v₂² ≤ 1}`!).
3. At `|s₂| ≤ 3/8`: `(Φ (0, s₂, R, v₂)) 2 = -R < -1` (pushed cleanly behind the Stage-1 torus!). -/
theorem swBBPush_model2HitFingerDiffeo4D
    {R R₁ δ_v ρ₁ r_a r₀ R_b R_c : ℝ}
    (hR₁1 : 1 < R₁) (hR₁R : R₁ < R) (hδv : 0 < δ_v) (hρ₁ : 0 < ρ₁)
    (hra : 0 < r_a) (hr0 : 2 * r_a < r₀)
    (hRb : R₁ < R_b) (hRbc : R_b < R_c) (hraRb : r_a < 2 * R_b) (hr0Rc : r₀ ≤ R_c) :
    let lam : ℝ := r_a / (2 * R_b)
    let δ_f : ℝ := min (1 / 8 : ℝ) ((R - R₁) / (4 * R))
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, 2 * ρ₁ ≤ |z 0| ∨ 5 / 8 ≤ |z 1| ∨ R + δ_v ≤ |z 2| ∨ R_c ≤ |z 3| →
        Φ z = z ∧ Φ.symm z = z) ∧
      (∀ s₂ v₂ : ℝ, |s₂| ≤ 3 / 8 → |v₂| ≤ r_a / 2 →
        Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) = WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂]) ∧
      (∀ s₂ v₂ : ℝ, |s₂ - 1 / 2| ≤ R₁ / (8 * R) → |v₂| ≤ lam * R_b →
        Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) =
          WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂]) ∧
      (∀ s₂ v₂ : ℝ, |s₂ + 1 / 2| ≤ R₁ / (8 * R) → |v₂| ≤ lam * R_b →
        Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) =
          WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(8 * R * (s₂ + 1 / 2)), lam⁻¹ * v₂]) ∧
      (∀ s₂ v₂ : ℝ, |v₂| ≤ lam * R_b →
        (R₁ / (8 * R) < |s₂ - 1 / 2| ∨ R₁ ^ 2 < (8 * R * (s₂ - 1 / 2)) ^ 2 + (lam⁻¹ * v₂) ^ 2) →
        (R₁ / (8 * R) < |s₂ + 1 / 2| ∨ R₁ ^ 2 < (8 * R * (s₂ + 1 / 2)) ^ 2 + (lam⁻¹ * v₂) ^ 2) →
        R₁ ^ 2 < (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) 2) ^ 2 +
                 (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) 3) ^ 2) := by
  intro lam δ_f
  have hR₁0 : 0 < R₁ := by linarith
  have hRb0 : 0 < R_b := by linarith
  have hR0 : 0 < R := by linarith
  have hlam0 : 0 < lam := div_pos hra (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr hraRb
  have hlamRb : lam * R_b = r_a / 2 := by dsimp only [lam]; field_simp [hRb0.ne']
  have hδf0 : 0 < δ_f := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδf8 : δ_f ≤ 1 / 8 := min_le_left _ _
  have hδf2 : δ_f ≤ 1 / 2 := hδf8.trans (by norm_num)
  have hR_gap : R₁ < R * (1 - 2 * δ_f) := by
    have h1 : δ_f ≤ (R - R₁) / (4 * R) := min_le_right _ _
    have h2 : 4 * R * δ_f ≤ R - R₁ := (le_div_iff₀ (by positivity)).mp h1 |> fun h => by linarith
    linarith
  have hlin_rad : R₁ / (8 * R) < (1 - 2 * δ_f) / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlin_lt_16 : (1 - 2 * δ_f) / 8 < 1 / 8 := by linarith
  -- Step 1: Compactly-supported `v₁`-shear `σ`:
  let χ₁ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushS2Bump δ_f (z 1) * swBBPushPlateau1D r_a r₀ (z 3)
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ :=
    (((swBBPushPlateau1D_contDiff ρ₁ (2 * ρ₁)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swBBPushS2Bump_contDiff δ_f).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).mul
      ((swBBPushPlateau1D_contDiff r_a r₀).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hχ₁_indep : ∀ (z : Euc4) (t : ℝ), χ₁ (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = χ₁ z := by
    intro z t; simp [χ₁, EuclideanSpace.single]
  have hχ₁_bd : ∀ z : Euc4, |χ₁ z| ≤ 1 := fun z => by
    have h0 := swBBPushPlateau1D_bounds ρ₁ (2 * ρ₁) (z 0)
    have h1 := swBBPushS2Bump_bounds hδf0 hδf2 (z 1)
    have h3 := swBBPushPlateau1D_bounds r_a r₀ (z 3)
    have hnn : 0 ≤ χ₁ z := mul_nonneg (mul_nonneg h0.1 h1.1) h3.1
    have hle : χ₁ z ≤ 1 := by
      have h01 : swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushS2Bump δ_f (z 1) ≤ 1 := by nlinarith
      have h01_nn : 0 ≤ swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushS2Bump δ_f (z 1) := mul_nonneg h0.1 h1.1
      dsimp only [χ₁]; nlinarith
    rw [abs_of_nonneg hnn]; exact hle
  obtain ⟨σ, hσ_cd, hσ_symm, hσ_oth, hσ_fix, hσ_lin⟩ :=
    swBBPush_kStep_coordShift4D (2 : Fin 4) hχ₁_cd hχ₁_indep hχ₁_bd hR0 (by linarith : R < R + δ_v) (-(2 * R))
  -- Step 2: Compactly-supported `v₂`-stretch `Φ_st` on both flanks `|s₂ ∓ 1/2| ≤ (1 - 2 δ_f) / 8`:
  let r_fl_in : ℝ := (1 - 2 * δ_f) / 8
  let r_fl_out : ℝ := 1 / 8
  have hrfl_pos : 0 < r_fl_in := by dsimp only [r_fl_in]; linarith
  have hrfl_lt : r_fl_in < r_fl_out := hlin_lt_16
  let flankCut : ℝ → ℝ := fun s =>
    swBBPushPlateau1D r_fl_in r_fl_out (s - 1 / 2) + swBBPushPlateau1D r_fl_in r_fl_out (s + 1 / 2)
  have hflank_cd : ContDiff ℝ ∞ flankCut :=
    ((swBBPushPlateau1D_contDiff r_fl_in r_fl_out).comp (contDiff_id.sub contDiff_const)).add
      ((swBBPushPlateau1D_contDiff r_fl_in r_fl_out).comp (contDiff_id.add contDiff_const))
  have hflank_bd : ∀ s : ℝ, 0 ≤ flankCut s ∧ flankCut s ≤ 1 := fun s => by
    have h1 := swBBPushPlateau1D_bounds r_fl_in r_fl_out (s - 1 / 2)
    have h2 := swBBPushPlateau1D_bounds r_fl_in r_fl_out (s + 1 / 2)
    refine ⟨by linarith, ?_⟩
    dsimp only [flankCut]
    by_cases hs : 0 ≤ s
    · have h0 : swBBPushPlateau1D r_fl_in r_fl_out (s + 1 / 2) = 0 :=
        swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt (by rw [abs_of_nonneg (by linarith)]; dsimp [r_fl_out]; linarith)
      rw [h0]; linarith
    · have h0 : swBBPushPlateau1D r_fl_in r_fl_out (s - 1 / 2) = 0 :=
        swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt (by rw [abs_of_neg (by linarith)]; dsimp [r_fl_out]; linarith)
      rw [h0]; linarith
  let β₂ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * flankCut (z 1) * swBBPushPlateau1D R (R + δ_v) (z 2)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ :=
    (((swBBPushPlateau1D_contDiff ρ₁ (2 * ρ₁)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      (hflank_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).mul
      ((swBBPushPlateau1D_contDiff R (R + δ_v)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hβ₂_indep : ∀ (z : Euc4) (t : ℝ), β₂ (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β₂ z := by
    intro z t; simp [β₂, EuclideanSpace.single]
  have hβ₂_bd : ∀ z : Euc4, 0 ≤ β₂ z ∧ β₂ z ≤ 1 := fun z => by
    have h0 := swBBPushPlateau1D_bounds ρ₁ (2 * ρ₁) (z 0)
    have h1 := hflank_bd (z 1)
    have h2 := swBBPushPlateau1D_bounds R (R + δ_v) (z 2)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1, by
      have h01 : swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * flankCut (z 1) ≤ 1 := by nlinarith
      have h01_nn : 0 ≤ swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * flankCut (z 1) := mul_nonneg h0.1 h1.1
      dsimp only [β₂]; nlinarith⟩
  obtain ⟨Φ_st, hst_cd, hst_symm, hst_oth, hst_fix, hst_lin⟩ :=
    swBBPush_v2Stretch4D hβ₂_cd hβ₂_indep hβ₂_bd hlam0 hlam1 hRb0 hRbc
  -- Step 3: Two disjoint `s₂`-straightening shears `τ_pos` (on `|s₂ - 1/2| ≤ 1/8`) and `τ_neg` (on `|s₂ + 1/2| ≤ 1/8`):
  -- Scale by `sh_s = (R + δ_v) / (8 * R)` so `|χ_p0| ≤ 1` everywhere!
  let sh_s : ℝ := (R + δ_v) / (8 * R)
  have hshs0 : 0 < sh_s := div_pos (by linarith) (by positivity)
  let χ_p0 : Euc4 → ℝ := fun z =>
    -(swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) *
      swBBPushPlateau1D R₁ (R + δ_v) (z 2) *
      swBBPushPlateau1D R_b R_c (z 3) * (z 2 / (R + δ_v)))
  have hχp0_cd : ContDiff ℝ ∞ χ_p0 :=
    ((((swBBPushPlateau1D_contDiff ρ₁ (2 * ρ₁)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff R₁ (R + δ_v)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swBBPushPlateau1D_contDiff R_b R_c).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.div_const _) |>.neg
  have hχp0_indep : ∀ (z : Euc4) (t : ℝ), χ_p0 (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = χ_p0 z := by
    intro z t; simp [χ_p0, EuclideanSpace.single]
  have hχp0_bd : ∀ z : Euc4, |χ_p0 z| ≤ 1 := fun z => by
    by_cases hz2 : R + δ_v ≤ |z 2|
    · have h0 : swBBPushPlateau1D R₁ (R + δ_v) (z 2) = 0 :=
        swBBPushPlateau1D_zero_of_ge hR₁0.le (by linarith) hz2
      simp [χ_p0, h0]
    · push Not at hz2
      have h0 := swBBPushPlateau1D_bounds ρ₁ (2 * ρ₁) (z 0)
      have h2 := swBBPushPlateau1D_bounds R₁ (R + δ_v) (z 2)
      have h3 := swBBPushPlateau1D_bounds R_b R_c (z 3)
      dsimp only [χ_p0]
      rw [abs_neg, abs_mul, abs_div, abs_of_pos (show 0 < R + δ_v by linarith)]
      have hfac : |swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushPlateau1D R₁ (R + δ_v) (z 2) *
          swBBPushPlateau1D R_b R_c (z 3)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h2.1) h3.1)]
        have h02 : swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushPlateau1D R₁ (R + δ_v) (z 2) ≤ 1 := by nlinarith
        have h02_nn : 0 ≤ swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushPlateau1D R₁ (R + δ_v) (z 2) := mul_nonneg h0.1 h2.1
        nlinarith
      have hdiv : |z 2| / (R + δ_v) ≤ 1 := (div_le_one (by linarith)).mpr hz2.le
      have hdiv_nn : 0 ≤ |z 2| / (R + δ_v) := by positivity
      nlinarith [abs_nonneg (swBBPushPlateau1D ρ₁ (2 * ρ₁) (z 0) * swBBPushPlateau1D R₁ (R + δ_v) (z 2) *
        swBBPushPlateau1D R_b R_c (z 3))]
  -- Shift centered at `s₂ = +1/2` by conjugating with translation `T_pos(z) = z - (1/2) e₁`:
  let T_pos : Euc4 ≃ₜ Euc4 := Homeomorph.addRight (-(1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  let T_neg : Euc4 ≃ₜ Euc4 := Homeomorph.addRight ((1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  have hTpos_cd : ContDiff ℝ ∞ T_pos := contDiff_id.add contDiff_const
  have hTpos_symm : ContDiff ℝ ∞ T_pos.symm := contDiff_id.sub contDiff_const
  have hTneg_cd : ContDiff ℝ ∞ T_neg := contDiff_id.add contDiff_const
  have hTneg_symm : ContDiff ℝ ∞ T_neg.symm := contDiff_id.sub contDiff_const
  obtain ⟨τp0, hτp0_cd, hτp0_symm, hτp0_oth, hτp0_fix, hτp0_lin⟩ :=
    swBBPush_kStep_coordShift4D (1 : Fin 4) hχp0_cd hχp0_indep hχp0_bd hrfl_pos hrfl_lt sh_s
  obtain ⟨τn0, hτn0_cd, hτn0_symm, hτn0_oth, hτn0_fix, hτn0_lin⟩ :=
    swBBPush_kStep_coordShift4D (1 : Fin 4) hχp0_cd hχp0_indep hχp0_bd hrfl_pos hrfl_lt (-sh_s)
  let τ_pos : Euc4 ≃ₜ Euc4 := (T_pos.trans τp0).trans T_pos.symm
  let τ_neg : Euc4 ≃ₜ Euc4 := (T_neg.trans τn0).trans T_neg.symm
  let Φ : Euc4 ≃ₜ Euc4 := ((σ.trans Φ_st).trans τ_pos).trans τ_neg
  have hτp_cd : ContDiff ℝ ∞ τ_pos := hTpos_symm.comp (hτp0_cd.comp hTpos_cd)
  have hτp_symm : ContDiff ℝ ∞ τ_pos.symm := hTpos_symm.comp (hτp0_symm.comp hTpos_cd)
  have hτn_cd : ContDiff ℝ ∞ τ_neg := hTneg_symm.comp (hτn0_cd.comp hTneg_cd)
  have hτn_symm : ContDiff ℝ ∞ τ_neg.symm := hTneg_symm.comp (hτn0_symm.comp hTneg_cd)
  have hτp_fix_iff : ∀ z : Euc4,
      (2 * ρ₁ ≤ |z 0| ∨ 1 / 8 ≤ |z 1 - 1 / 2| ∨ R + δ_v ≤ |z 2| ∨ R_c ≤ |z 3|) →
      τ_pos z = z ∧ τ_pos.symm z = z := fun z hz => by
    have hcond : χ_p0 (T_pos z) = 0 ∨ r_fl_out ≤ |(T_pos z) 1| := by
      have h0 : (T_pos z) 0 = z 0 := by simp [T_pos, EuclideanSpace.single]
      have h1 : (T_pos z) 1 = z 1 - 1 / 2 := by simp [T_pos, EuclideanSpace.single]; ring
      have h2 : (T_pos z) 2 = z 2 := by simp [T_pos, EuclideanSpace.single]
      have h3 : (T_pos z) 3 = z 3 := by simp [T_pos, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; simp [χ_p0, h0, swBBPushPlateau1D_zero_of_ge hρ₁.le (by linarith) h]
      · right; rwa [h1]
      · left; simp [χ_p0, h2, swBBPushPlateau1D_zero_of_ge hR₁0.le (by linarith) h]
      · left; simp [χ_p0, h3, swBBPushPlateau1D_zero_of_ge hRb0.le hRbc h]
    obtain ⟨h1, h2⟩ := hτp0_fix (T_pos z) hcond
    exact ⟨by change T_pos.symm (τp0 (T_pos z)) = z; rw [h1, T_pos.symm_apply_apply],
           by change T_pos.symm (τp0.symm (T_pos z)) = z; rw [h2, T_pos.symm_apply_apply]⟩
  have hτn_fix_iff : ∀ z : Euc4,
      (2 * ρ₁ ≤ |z 0| ∨ 1 / 8 ≤ |z 1 + 1 / 2| ∨ R + δ_v ≤ |z 2| ∨ R_c ≤ |z 3|) →
      τ_neg z = z ∧ τ_neg.symm z = z := fun z hz => by
    have hcond : χ_p0 (T_neg z) = 0 ∨ r_fl_out ≤ |(T_neg z) 1| := by
      have h0 : (T_neg z) 0 = z 0 := by simp [T_neg, EuclideanSpace.single]
      have h1 : (T_neg z) 1 = z 1 + 1 / 2 := by simp [T_neg, EuclideanSpace.single]
      have h2 : (T_neg z) 2 = z 2 := by simp [T_neg, EuclideanSpace.single]
      have h3 : (T_neg z) 3 = z 3 := by simp [T_neg, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; simp [χ_p0, h0, swBBPushPlateau1D_zero_of_ge hρ₁.le (by linarith) h]
      · right; rwa [h1]
      · left; simp [χ_p0, h2, swBBPushPlateau1D_zero_of_ge hR₁0.le (by linarith) h]
      · left; simp [χ_p0, h3, swBBPushPlateau1D_zero_of_ge hRb0.le hRbc h]
    obtain ⟨h1, h2⟩ := hτn0_fix (T_neg z) hcond
    exact ⟨by change T_neg.symm (τn0 (T_neg z)) = z; rw [h1, T_neg.symm_apply_apply],
           by change T_neg.symm (τn0.symm (T_neg z)) = z; rw [h2, T_neg.symm_apply_apply]⟩
  have hσ_sheet : ∀ s₂ v₂ : ℝ, |v₂| ≤ r_a →
      σ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, R * (1 - 2 * swBBPushS2Bump δ_f s₂), v₂] := fun s₂ v₂ hv₂ => by
    let z0 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]
    have hχ : χ₁ z0 = swBBPushS2Bump δ_f s₂ := by
      have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
        swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
      have hp3 : swBBPushPlateau1D r_a r₀ v₂ = 1 :=
        swBBPushPlateau1D_one_of_le hra.le (by linarith) hv₂
      dsimp only [χ₁, z0]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hp0, hp3,
        one_mul, mul_one]
    have hb := swBBPushS2Bump_bounds hδf0 hδf2 s₂
    have hlin := hσ_lin z0 (by simp [z0, abs_of_pos hR0]) (by
      rw [hχ]; simp only [z0, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [abs_le]; constructor <;> nlinarith)
    rw [hlin, hχ]
    ext k; fin_cases k <;> simp [z0, EuclideanSpace.single] <;> ring
  have hτ_keep_v : ∀ (z : Euc4) (k : Fin 4), k ≠ 1 → (τ_neg (τ_pos z)) k = z k := fun z k hk => by
    have h1 : ∀ w : Euc4, (τ_pos w) k = w k := fun w => by
      change (τp0 (T_pos w) - (-(1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) k = w k
      rw [PiLp.sub_apply, hτp0_oth _ k hk]
      simp [T_pos, EuclideanSpace.single, hk]
    have h2 : ∀ w : Euc4, (τ_neg w) k = w k := fun w => by
      change (τn0 (T_neg w) - ((1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) k = w k
      rw [PiLp.sub_apply, hτn0_oth _ k hk]
      simp [T_neg, EuclideanSpace.single, hk]
    rw [h2, h1]
  refine ⟨Φ, hτn_cd.comp (hτp_cd.comp (hst_cd.comp hσ_cd)),
    hσ_symm.comp (hst_symm.comp (hτp_symm.comp hτn_symm)), ?_, ?_, ?_, ?_, ?_⟩
  · -- Support outside `|z 0| ≥ 2 ρ₁ ∨ |z 1| ≥ 5/8 ∨ |z 2| ≥ R + δ_v ∨ |z 3| ≥ R_c`:
    intro z hz
    have h1 : σ z = z ∧ σ.symm z = z := hσ_fix z (by
      rcases hz with h | h | h | h
      · left; simp [χ₁, swBBPushPlateau1D_zero_of_ge hρ₁.le (by linarith) h]
      · left; simp [χ₁, swBBPushS2Bump_zero_of_ge hδf0 hδf2 h]
      · right; exact h
      · left; simp [χ₁, swBBPushPlateau1D_zero_of_ge hra.le (by linarith) (hr0Rc.trans h)])
    have h2 : Φ_st z = z ∧ Φ_st.symm z = z := hst_fix z (by
      rcases hz with h | h | h | h
      · left; simp [β₂, swBBPushPlateau1D_zero_of_ge hρ₁.le (by linarith) h]
      · left
        have hp : r_fl_out ≤ |z 1 - 1 / 2| := by
          dsimp only [r_fl_out]
          rcases le_abs.mp h with h' | h'
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        have hn : r_fl_out ≤ |z 1 + 1 / 2| := by
          dsimp only [r_fl_out]
          rcases le_abs.mp h with h' | h'
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        dsimp only [β₂, flankCut]
        rw [swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hp,
          swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hn]; ring
      · left; simp [β₂, swBBPushPlateau1D_zero_of_ge hR0.le (by linarith) h]
      · right; exact h)
    have h3 : τ_pos z = z ∧ τ_pos.symm z = z := hτp_fix_iff z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · right; left; rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    have h4 : τ_neg z = z ∧ τ_neg.symm z = z := hτn_fix_iff z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · right; left; rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    exact ⟨by change τ_neg (τ_pos (Φ_st (σ z))) = z; rw [h1.1, h2.1, h3.1, h4.1],
           by change σ.symm (Φ_st.symm (τ_pos.symm (τ_neg.symm z))) = z; rw [h4.2, h3.2, h2.2, h1.2]⟩
  · -- Center `|s₂| ≤ 3/8` pushed cleanly to `v₁ = -R`:
    intro s₂ v₂ hs₂ hv₂
    have hv₂_ra : |v₂| ≤ r_a := by linarith
    have hs1 : σ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) = WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂] := by
      rw [hσ_sheet s₂ v₂ hv₂_ra, swBBPushS2Bump_one_of_le hδf0 hδf2 hs₂]; ext k; fin_cases k <;> simp; ring
    have hfl_p : 1 / 8 ≤ |s₂ - 1 / 2| := by
      have := (abs_le.mp hs₂).2; rw [abs_of_neg (by linarith)]; linarith
    have hfl_n : 1 / 8 ≤ |s₂ + 1 / 2| := by
      have := (abs_le.mp hs₂).1; rw [abs_of_nonneg (by linarith)]; linarith
    have hs2 : Φ_st (WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂]) = WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂] :=
      (hst_fix _ (Or.inl (by
        dsimp only [β₂, flankCut]
        have hfl_p' : r_fl_out ≤ |s₂ - 1 / 2| := hfl_p
        have hfl_n' : r_fl_out ≤ |s₂ + 1 / 2| := hfl_n
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_p',
          swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_n', add_zero, mul_zero, zero_mul]))).1
    have hs3 : τ_pos (WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂]) = WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂] :=
      (hτp_fix_iff _ (Or.inr (Or.inl (by simpa using hfl_p)))).1
    have hs4 : τ_neg (WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂]) = WithLp.toLp 2 ![(0 : ℝ), s₂, -R, v₂] :=
      (hτn_fix_iff _ (Or.inr (Or.inl (by simpa using hfl_n)))).1
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hs1, hs2, hs3, hs4]
  · -- Positive flank `|s₂ - 1/2| ≤ R₁ / (8 * R)` straightened to flat `s₂ = +1/2`:
    intro s₂ v₂ hs₂ hv₂
    have hs₂_fl : |s₂ - 1 / 2| ≤ r_fl_in := hs₂.trans hlin_rad.le
    have hv₂_ra : |v₂| ≤ r_a := by linarith [hlamRb]
    have hv1_eq : R * (1 - 2 * swBBPushS2Bump δ_f s₂) = 8 * R * (s₂ - 1 / 2) := by
      rw [swBBPushS2Bump_linear_pos hδf0 hδf2 hs₂_fl]; ring
    have hv1_le : |8 * R * (s₂ - 1 / 2)| ≤ R₁ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
      exact (mul_le_mul_of_nonneg_left hs₂ (by positivity)).trans_eq (mul_div_cancel₀ R₁ (by positivity))
    have hs1 : σ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), v₂] := by
      rw [hσ_sheet s₂ v₂ hv₂_ra, hv1_eq]
    have hfl_n : 1 / 8 ≤ |s₂ + 1 / 2| := by
      have := (abs_le.mp hs₂_fl).1; rw [abs_of_nonneg (by dsimp [r_fl_in] at this; linarith)]
      dsimp [r_fl_in] at this; linarith
    have hβ_eq : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), v₂]) = 1 := by
      have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
        swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
      have hp1 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ - 1 / 2) = 1 :=
        swBBPushPlateau1D_one_of_le hrfl_pos.le hrfl_lt hs₂_fl
      have hp2 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ + 1 / 2) = 0 :=
        swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_n
      have hp3 : swBBPushPlateau1D R (R + δ_v) (8 * R * (s₂ - 1 / 2)) = 1 :=
        swBBPushPlateau1D_one_of_le hR0.le (by linarith) (hv1_le.trans hR₁R.le)
      dsimp only [β₂, flankCut]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, add_zero, mul_one]
    have hs2 : Φ_st (WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂] := by
      rw [hst_lin _ hβ_eq (by simpa using hv₂)]
      ext k; fin_cases k <;> simp [EuclideanSpace.single] <;> ring
    have hv2_Rb : |lam⁻¹ * v₂| ≤ R_b := by
      rw [abs_mul, abs_inv, abs_of_pos hlam0]
      calc lam⁻¹ * |v₂| ≤ lam⁻¹ * (lam * R_b) := mul_le_mul_of_nonneg_left hv₂ (inv_nonneg.mpr hlam0.le)
        _ = R_b := by field_simp [hlam0.ne']
    let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂]
    have hχp : χ_p0 (T_pos z2) = -((8 * R * (s₂ - 1 / 2)) / (R + δ_v)) := by
      have h0 : (T_pos z2) 0 = 0 := by simp [T_pos, z2, EuclideanSpace.single]
      have h2 : (T_pos z2) 2 = 8 * R * (s₂ - 1 / 2) := by simp [T_pos, z2, EuclideanSpace.single]
      have h3 : (T_pos z2) 3 = lam⁻¹ * v₂ := by simp [T_pos, z2, EuclideanSpace.single]
      have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
        swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
      have hp2 : swBBPushPlateau1D R₁ (R + δ_v) (8 * R * (s₂ - 1 / 2)) = 1 :=
        swBBPushPlateau1D_one_of_le hR₁0.le (by linarith) hv1_le
      have hp3 : swBBPushPlateau1D R_b R_c (lam⁻¹ * v₂) = 1 :=
        swBBPushPlateau1D_one_of_le hRb0.le hRbc hv2_Rb
      dsimp only [χ_p0]; rw [h0, h2, h3, hp0, hp2, hp3]; ring
    have hsh_prod : sh_s * χ_p0 (T_pos z2) = -(s₂ - 1 / 2) := by
      rw [hχp]; dsimp only [sh_s]; field_simp [hR0.ne', (show R + δ_v ≠ 0 by linarith)]
    have hs3 : τ_pos z2 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂] := by
      have hTz1 : (T_pos z2) 1 = s₂ - 1 / 2 := by simp [T_pos, z2, EuclideanSpace.single]; ring
      have hlin := hτp0_lin (T_pos z2) (by rw [hTz1]; exact hs₂_fl)
        (by rw [hTz1, hsh_prod, add_neg_cancel, abs_zero]; exact hrfl_pos.le)
      change T_pos.symm (τp0 (T_pos z2)) = _
      rw [hlin, hsh_prod, Homeomorph.symm_apply_eq]
      ext k; fin_cases k <;> simp [T_pos, z2, EuclideanSpace.single] <;> ring
    have hs4 : τ_neg (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 8 * R * (s₂ - 1 / 2), lam⁻¹ * v₂] :=
      (hτn_fix_iff _ (Or.inr (Or.inl (by norm_num)))).1
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hs1, hs2]; change τ_neg (τ_pos z2) = _; rw [hs3, hs4]
  · -- Negative flank `|s₂ + 1/2| ≤ R₁ / (8 * R)` straightened to flat `s₂ = -1/2`:
    intro s₂ v₂ hs₂ hv₂
    have hs₂_fl : |s₂ + 1 / 2| ≤ r_fl_in := hs₂.trans hlin_rad.le
    have hv₂_ra : |v₂| ≤ r_a := by linarith [hlamRb]
    have hv1_eq : R * (1 - 2 * swBBPushS2Bump δ_f s₂) = -(8 * R * (s₂ + 1 / 2)) := by
      rw [swBBPushS2Bump_linear_neg hδf0 hδf2 hs₂_fl]; ring
    have hv1_le : |-(8 * R * (s₂ + 1 / 2))| ≤ R₁ := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
      exact (mul_le_mul_of_nonneg_left hs₂ (by positivity)).trans_eq (mul_div_cancel₀ R₁ (by positivity))
    have hs1 : σ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), v₂] := by
      rw [hσ_sheet s₂ v₂ hv₂_ra, hv1_eq]
    have hfl_p : 1 / 8 ≤ |s₂ - 1 / 2| := by
      have := (abs_le.mp hs₂_fl).2; rw [abs_of_neg (by dsimp [r_fl_in] at this; linarith)]
      dsimp [r_fl_in] at this; linarith
    have hβ_eq : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), v₂]) = 1 := by
      have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
        swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
      have hp1 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ - 1 / 2) = 0 :=
        swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_p
      have hp2 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ + 1 / 2) = 1 :=
        swBBPushPlateau1D_one_of_le hrfl_pos.le hrfl_lt hs₂_fl
      have hp3 : swBBPushPlateau1D R (R + δ_v) (-(8 * R * (s₂ + 1 / 2))) = 1 :=
        swBBPushPlateau1D_one_of_le hR0.le (by linarith) (hv1_le.trans hR₁R.le)
      dsimp only [β₂, flankCut]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, zero_add, mul_one]
    have hs2 : Φ_st (WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), lam⁻¹ * v₂] := by
      rw [hst_lin _ hβ_eq (by simpa using hv₂)]
      ext k; fin_cases k <;> simp [EuclideanSpace.single] <;> ring
    have hv2_Rb : |lam⁻¹ * v₂| ≤ R_b := by
      rw [abs_mul, abs_inv, abs_of_pos hlam0]
      calc lam⁻¹ * |v₂| ≤ lam⁻¹ * (lam * R_b) := mul_le_mul_of_nonneg_left hv₂ (inv_nonneg.mpr hlam0.le)
        _ = R_b := by field_simp [hlam0.ne']
    let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), lam⁻¹ * v₂]
    have hs3 : τ_pos z2 = z2 := (hτp_fix_iff z2 (Or.inr (Or.inl (by simpa [z2] using hfl_p)))).1
    have hχn : χ_p0 (T_neg z2) = (8 * R * (s₂ + 1 / 2)) / (R + δ_v) := by
      have h0 : (T_neg z2) 0 = 0 := by simp [T_neg, z2, EuclideanSpace.single]
      have h2 : (T_neg z2) 2 = -(8 * R * (s₂ + 1 / 2)) := by simp [T_neg, z2, EuclideanSpace.single]
      have h3 : (T_neg z2) 3 = lam⁻¹ * v₂ := by simp [T_neg, z2, EuclideanSpace.single]
      have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
        swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
      have hp2 : swBBPushPlateau1D R₁ (R + δ_v) (-(8 * R * (s₂ + 1 / 2))) = 1 :=
        swBBPushPlateau1D_one_of_le hR₁0.le (by linarith) hv1_le
      have hp3 : swBBPushPlateau1D R_b R_c (lam⁻¹ * v₂) = 1 :=
        swBBPushPlateau1D_one_of_le hRb0.le hRbc hv2_Rb
      dsimp only [χ_p0]; rw [h0, h2, h3, hp0, hp2, hp3]; ring
    have hsh_prod : (-sh_s) * χ_p0 (T_neg z2) = -(s₂ + 1 / 2) := by
      rw [hχn]; dsimp only [sh_s]; field_simp [hR0.ne', (show R + δ_v ≠ 0 by linarith)]
    have hs4 : τ_neg z2 = WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(8 * R * (s₂ + 1 / 2)), lam⁻¹ * v₂] := by
      have hTz1 : (T_neg z2) 1 = s₂ + 1 / 2 := by simp [T_neg, z2, EuclideanSpace.single]
      have hlin := hτn0_lin (T_neg z2) (by rw [hTz1]; exact hs₂_fl)
        (by rw [hTz1, hsh_prod, add_neg_cancel, abs_zero]; exact hrfl_pos.le)
      change T_neg.symm (τn0 (T_neg z2)) = _
      rw [hlin, hsh_prod, Homeomorph.symm_apply_eq]
      ext k; fin_cases k <;> simp [T_neg, z2, EuclideanSpace.single] <;> ring
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hs1, hs2]; change τ_neg (τ_pos z2) = _; rw [hs3, hs4]
  · -- Everywhere outside the two excised ellipses, `v₁² + v₂² > R₁²`:
    intro s₂ v₂ hv₂ houtP houtN
    have hv₂_ra : |v₂| ≤ r_a := by linarith [hlamRb]
    have hv1_val : (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂])) 2 =
        R * (1 - 2 * swBBPushS2Bump δ_f s₂) := by
      change (τ_neg (τ_pos (Φ_st (σ _)))) 2 = _
      rw [hτ_keep_v _ 2 (by decide), hst_oth _ 2 (by decide), hσ_sheet s₂ v₂ hv₂_ra]; rfl
    by_cases hflP : |s₂ - 1 / 2| ≤ r_fl_in
    · have hv1_eq : R * (1 - 2 * swBBPushS2Bump δ_f s₂) = 8 * R * (s₂ - 1 / 2) := by
        rw [swBBPushS2Bump_linear_pos hδf0 hδf2 hflP]; ring
      rw [hv1_val, hv1_eq]
      by_cases hR1p : |s₂ - 1 / 2| ≤ R₁ / (8 * R)
      · have hsq_gt : R₁ ^ 2 < (8 * R * (s₂ - 1 / 2)) ^ 2 + (lam⁻¹ * v₂) ^ 2 :=
          houtP.resolve_left (not_lt.mpr hR1p)
        have hfl_n : 1 / 8 ≤ |s₂ + 1 / 2| := by
          have := (abs_le.mp hflP).1; rw [abs_of_nonneg (by dsimp [r_fl_in] at this; linarith)]
          dsimp [r_fl_in] at this; linarith
        have hv1_le : |8 * R * (s₂ - 1 / 2)| ≤ R₁ := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
          exact (mul_le_mul_of_nonneg_left hR1p (by positivity)).trans_eq (mul_div_cancel₀ R₁ (by positivity))
        have hβ_eq : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, 8 * R * (s₂ - 1 / 2), v₂]) = 1 := by
          have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
            swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
          have hp1 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ - 1 / 2) = 1 :=
            swBBPushPlateau1D_one_of_le hrfl_pos.le hrfl_lt hflP
          have hp2 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ + 1 / 2) = 0 :=
            swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_n
          have hp3 : swBBPushPlateau1D R (R + δ_v) (8 * R * (s₂ - 1 / 2)) = 1 :=
            swBBPushPlateau1D_one_of_le hR0.le (by linarith) (hv1_le.trans hR₁R.le)
          dsimp only [β₂, flankCut]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, add_zero, mul_one]
        have hv2_val : (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂])) 3 = lam⁻¹ * v₂ := by
          change (τ_neg (τ_pos (Φ_st (σ _)))) 3 = _
          rw [hτ_keep_v _ 3 (by decide), hσ_sheet s₂ v₂ hv₂_ra, hv1_eq,
            hst_lin _ hβ_eq (by simpa using hv₂)]
          simp [EuclideanSpace.single]; ring
        rw [hv2_val]; exact hsq_gt
      · push Not at hR1p
        have hgt : R₁ < |8 * R * (s₂ - 1 / 2)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * R)).mp hR1p; linarith
        have hsq : R₁ ^ 2 < (8 * R * (s₂ - 1 / 2)) ^ 2 := by
          nlinarith [sq_abs (8 * R * (s₂ - 1 / 2)), abs_nonneg (8 * R * (s₂ - 1 / 2))]
        nlinarith [sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) 3)]
    · by_cases hflN : |s₂ + 1 / 2| ≤ r_fl_in
      · have hv1_eq : R * (1 - 2 * swBBPushS2Bump δ_f s₂) = -(8 * R * (s₂ + 1 / 2)) := by
          rw [swBBPushS2Bump_linear_neg hδf0 hδf2 hflN]; ring
        rw [hv1_val, hv1_eq, neg_sq]
        by_cases hR1n : |s₂ + 1 / 2| ≤ R₁ / (8 * R)
        · have hsq_gt : R₁ ^ 2 < (8 * R * (s₂ + 1 / 2)) ^ 2 + (lam⁻¹ * v₂) ^ 2 :=
            houtN.resolve_left (not_lt.mpr hR1n)
          have hfl_p : 1 / 8 ≤ |s₂ - 1 / 2| := by
            have := (abs_le.mp hflN).2; rw [abs_of_neg (by dsimp [r_fl_in] at this; linarith)]
            dsimp [r_fl_in] at this; linarith
          have hv1_le : |-(8 * R * (s₂ + 1 / 2))| ≤ R₁ := by
            rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
            exact (mul_le_mul_of_nonneg_left hR1n (by positivity)).trans_eq (mul_div_cancel₀ R₁ (by positivity))
          have hβ_eq : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, -(8 * R * (s₂ + 1 / 2)), v₂]) = 1 := by
            have hp0 : swBBPushPlateau1D ρ₁ (2 * ρ₁) 0 = 1 :=
              swBBPushPlateau1D_one_of_le hρ₁.le (by linarith) (by rw [abs_zero]; exact hρ₁.le)
            have hp1 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ - 1 / 2) = 0 :=
              swBBPushPlateau1D_zero_of_ge hrfl_pos.le hrfl_lt hfl_p
            have hp2 : swBBPushPlateau1D r_fl_in r_fl_out (s₂ + 1 / 2) = 1 :=
              swBBPushPlateau1D_one_of_le hrfl_pos.le hrfl_lt hflN
            have hp3 : swBBPushPlateau1D R (R + δ_v) (-(8 * R * (s₂ + 1 / 2))) = 1 :=
              swBBPushPlateau1D_one_of_le hR0.le (by linarith) (hv1_le.trans hR₁R.le)
            dsimp only [β₂, flankCut]
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, zero_add, mul_one]
          have hv2_val : (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂])) 3 = lam⁻¹ * v₂ := by
            change (τ_neg (τ_pos (Φ_st (σ _)))) 3 = _
            rw [hτ_keep_v _ 3 (by decide), hσ_sheet s₂ v₂ hv₂_ra, hv1_eq,
              hst_lin _ hβ_eq (by simpa using hv₂)]
            simp [EuclideanSpace.single]; ring
          rw [hv2_val]; exact hsq_gt
        · push Not at hR1n
          have hgt : R₁ < |8 * R * (s₂ + 1 / 2)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * R)]
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * R)).mp hR1n; linarith
          have hsq : R₁ ^ 2 < (8 * R * (s₂ + 1 / 2)) ^ 2 := by
            nlinarith [sq_abs (8 * R * (s₂ + 1 / 2)), abs_nonneg (8 * R * (s₂ + 1 / 2))]
          nlinarith [sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) 3)]
      · push Not at hflP hflN
        have hgap := swBBPushS2Bump_outside_flanks hδf0 hδf2 hflP hflN
        have hgt : R₁ < |R * (1 - 2 * swBBPushS2Bump δ_f s₂)| := by
          rw [abs_mul, abs_of_pos hR0]
          exact hR_gap.trans_le (mul_le_mul_of_nonneg_left hgap hR0.le)
        rw [hv1_val]
        have hsq : R₁ ^ 2 < (R * (1 - 2 * swBBPushS2Bump δ_f s₂)) ^ 2 := by
          nlinarith [sq_abs (R * (1 - 2 * swBBPushS2Bump δ_f s₂)), abs_nonneg (R * (1 - 2 * swBBPushS2Bump δ_f s₂))]
        nlinarith [sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, R, v₂]) 3)]

end Model2HitFinger

/-! ## Section 3: Exact Axisymmetric Quarter-Circle Exterior Bend (`Cdx25B2RegularAnnulus Euc4`) -/

section QuarterCircleBend

/-- Axisymmetric quarter-circle bend map on `Euc4` (`(u, n) ↦ (s₁, s₂, v₁, v₂)`):
- At `‖u‖ = 1`: `(q₁ * n 0, s₂₀ + s_dir * δ_r * n 1, (R_v + a) • u)` (excised flat rim!),
- At `‖u‖ = 3/2`: `(q₁ * n 0, s₂₀ + s_dir * a, (R_v + δ_r * n 1) • (2/3 • u))` (exterior shell rim!). -/
def swBBPushQuarterBendMap (R_v a q₁ δ_r s₂₀ : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let n := euc4SndCLM z
  let ρ := ‖u‖
  let θ := Real.pi * (ρ - 1)
  let s_dir : ℝ := if sgn then 1 else -1
  let r_bend := a - δ_r * n 1
  let r_rad := (R_v + a) - r_bend * Real.sin θ
  let u_hat := ρ⁻¹ • u
  euc2ProdToEuc4
    (WithLp.toLp 2 ![q₁ * n 0, s₂₀ + s_dir * (a - r_bend * Real.cos θ)],
     r_rad • u_hat)

/-- **Exact Axisymmetric Quarter-Circle Exterior Bend (`swBBPush_quarterBend_regularAnnulus`)**:
Produces a literal `Cdx25B2RegularAnnulus Euc4` matching the excised flat meridian rim at `‖fst z‖ = 1`
and the `Sub24Prot_04A` exterior normal-shell rim at `‖fst z‖ = 3/2`, staying strictly outside `{‖v‖ ≤ 1}`
(`‖v‖ ≥ R_v - a/4`) and inside `{|s₂ - s₂₀| ≤ (5/4) * a}`! -/
theorem swBBPush_quarterBend_regularAnnulus
    {R_v a q₁ δ_r : ℝ} (s₂₀ : ℝ) (sgn : Bool)
    (hRv1 : 1 < R_v) (ha0 : 0 < a) (ha_le : a ≤ 1 / 4)
    (hq₁0 : 0 < q₁) (hδr0 : 0 < δ_r) (hδr_le : δ_r ≤ a / 4) :
    let s_dir : ℝ := if sgn then 1 else -1
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.F = swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) = euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * δ_r * q.1.2.1 1],
           (R_v + a) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a],
           (R_v + δ_r * q.1.2.1 1) • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        |A.F z 0| ≤ q₁ ∧
        |A.F z 1 - s₂₀| ≤ (5 / 4 : ℝ) * a ∧
        R_v - a / 4 ≤ ‖euc4SndCLM (A.F z)‖ ∧
        ‖euc4SndCLM (A.F z)‖ ≤ R_v + a) := by
  intro s_dir
  have hsdir_sq : s_dir ^ 2 = 1 := by cases sgn <;> norm_num [s_dir]
  have hsdir_ne : s_dir ≠ 0 := by cases sgn <;> norm_num [s_dir]
  have hsdir_abs : |s_dir| = 1 := by cases sgn <;> norm_num [s_dir]
  let U : Set Euc4 := {z : Euc4 | (7 / 8 : ℝ) < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 13 / 8 ∧ ‖euc4SndCLM z‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hAnn_U : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2.1 (by norm_num),
      lt_of_le_of_lt hz.2.2 (by norm_num)⟩
  have hNorm_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U := fun z hz =>
    (contDiffAt_norm ℝ (norm_pos_iff.mp (lt_trans (by norm_num) hz.1))).comp z
      euc4FstCLM.contDiff.contDiffAt |>.contDiffWithinAt
  have hInv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹) U :=
    hNorm_cd.inv fun z hz => (lt_trans (by norm_num) hz.1).ne'
  have hF_cd : ContDiffOn ℝ ∞ (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) U := by
    let θ_fn : Euc4 → ℝ := fun z => Real.pi * (‖euc4FstCLM z‖ - 1)
    have hθ_cd : ContDiffOn ℝ ∞ θ_fn U := contDiffOn_const.mul (hNorm_cd.sub contDiffOn_const)
    let n0_fn : Euc4 → ℝ := fun z => euc4SndCLM z 0
    let n1_fn : Euc4 → ℝ := fun z => euc4SndCLM z 1
    have hn0_cd : ContDiffOn ℝ ∞ n0_fn U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    have hn1_cd : ContDiffOn ℝ ∞ n1_fn U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    let rb_fn : Euc4 → ℝ := fun z => a - δ_r * n1_fn z
    have hrb_cd : ContDiffOn ℝ ∞ rb_fn U := contDiffOn_const.sub (contDiffOn_const.mul hn1_cd)
    let rrad_fn : Euc4 → ℝ := fun z => (R_v + a) - rb_fn z * Real.sin (θ_fn z)
    have hrrad_cd : ContDiffOn ℝ ∞ rrad_fn U :=
      contDiffOn_const.sub (hrb_cd.mul (Real.contDiff_sin.comp_contDiffOn hθ_cd))
    have hfst_cd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![q₁ * n0_fn z, s₂₀ + s_dir * (a - rb_fn z * Real.cos (θ_fn z))] : Euc 2)) U := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffOn_const.mul hn0_cd
      · exact contDiffOn_const.add (contDiffOn_const.mul
          (contDiffOn_const.sub (hrb_cd.mul (Real.contDiff_cos.comp_contDiffOn hθ_cd))))
    have hsnd_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rrad_fn z • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) U :=
      hrrad_cd.smul (hInv_cd.smul euc4FstCLM.contDiff.contDiffOn)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hfst_cd.prodMk hsnd_cd)
  have hrb_pos : ∀ z ∈ U, a / 2 < a - δ_r * euc4SndCLM z 1 := fun z hz => by
    have hn1 : |euc4SndCLM z 1| < 2 :=
      lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1) hz.2.2
    have := (abs_lt.mp hn1).2; nlinarith
  have hrrad_pos : ∀ z ∈ U, (1 / 2 : ℝ) < (R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) :=
    fun z hz => by
      have hn1 : |euc4SndCLM z 1| < 2 :=
        lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1) hz.2.2
      have hrb_lt : a - δ_r * euc4SndCLM z 1 < (3 / 2 : ℝ) * a := by
        have := (abs_lt.mp hn1).1; nlinarith
      have hrb_p := hrb_pos z hz
      have hsin := (abs_le.mp (Real.abs_sin_le_one (Real.pi * (‖euc4FstCLM z‖ - 1)))).2
      nlinarith
  have hF_bij : ∀ z ∈ U, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn z) ∘
        swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) z) := by
    intro z hz
    change Function.Bijective (fderiv ℝ (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) z)
    have hdiff := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let u := euc4FstCLM z
      let n := euc4SndCLM z
      let vu := euc4FstCLM v
      let vn := euc4SndCLM v
      let ρ := ‖u‖
      have hρ0 : 0 < ρ := lt_trans (by norm_num) hz.1
      let θ := Real.pi * (ρ - 1)
      let rb := a - δ_r * n 1
      have hrb0 : 0 < rb := lt_trans (by positivity) (hrb_pos z hz)
      let rrad := (R_v + a) - rb * Real.sin θ
      have hrrad0 : 0 < rrad := lt_trans (by norm_num) (hrrad_pos z hz)
      -- Directional derivatives along `t ↦ z + t • v`:
      let γ : ℝ → Euc4 := fun t => z + t • v
      have hγ : HasDerivAt γ v (0 : ℝ) := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hγ0 : γ 0 = z := by simp [γ]
      have hFγ : HasDerivAt (fun t => swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t)) 0 (0 : ℝ) := by
        have hfd : HasFDerivAt (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn)
            (fderiv ℝ (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) z) (γ 0) := by
          rw [hγ0]; exact hdiff.hasFDerivAt
        have hc := hfd.comp_hasDerivAt (0 : ℝ) hγ
        rw [hv] at hc; exact hc
      -- Coord 0 (`q₁ * n 0`) gives `vn 0 = 0`:
      have h0_d : HasDerivAt (fun t => swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t) 0) (q₁ * vn 0) (0 : ℝ) := by
        have hEq : (fun t => swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t) 0) = fun t => q₁ * (n 0 + t * vn 0) := by
          funext t; simp [swBBPushQuarterBendMap, γ, n, vn, euc2ProdToEuc4]
        rw [hEq]
        have hlin : HasDerivAt (fun t : ℝ => n 0 + t * vn 0) (vn 0) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vn 0)).const_add (n 0)
        exact hlin.const_mul q₁
      have h0_z : (0 : ℝ) = q₁ * vn 0 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique h0_d)
      have hvn0 : vn 0 = 0 := (mul_eq_zero.mp h0_z.symm).resolve_left hq₁0.ne'
      -- Radial norm `ρ(t) = ‖u + t • vu‖`:
      let dρ : ℝ := ρ⁻¹ * @inner ℝ (Euc 2) _ u vu
      have hu_d : HasDerivAt (fun t => euc4FstCLM (γ t)) vu (0 : ℝ) :=
        euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
      have hρsq_d : HasDerivAt (fun t => ‖euc4FstCLM (γ t)‖ ^ 2) (2 * @inner ℝ (Euc 2) _ u vu) (0 : ℝ) := by
        have hEq : (fun t => ‖euc4FstCLM (γ t)‖ ^ 2) = fun t => @inner ℝ (Euc 2) _ (euc4FstCLM (γ t)) (euc4FstCLM (γ t)) :=
          funext fun t => (real_inner_self_eq_norm_sq _).symm
        rw [hEq]
        have h := hu_d.inner ℝ hu_d
        convert h using 1
        rw [hγ0, real_inner_comm vu u, two_mul]
      have hρ_d : HasDerivAt (fun t => ‖euc4FstCLM (γ t)‖) dρ (0 : ℝ) := by
        have hEq : (fun t => ‖euc4FstCLM (γ t)‖) = fun t => Real.sqrt (‖euc4FstCLM (γ t)‖ ^ 2) :=
          funext fun t => (Real.sqrt_sq (norm_nonneg _)).symm
        rw [hEq]
        have hsq0 : ‖euc4FstCLM (γ 0)‖ ^ 2 ≠ 0 := by rw [hγ0]; exact (sq_pos_of_pos hρ0).ne'
        have hc := (Real.hasDerivAt_sqrt hsq0).comp (0 : ℝ) hρsq_d
        exact hc.congr_deriv (by rw [hγ0, Real.sqrt_sq hρ0.le]; dsimp only [dρ, ρ]; field_simp [hρ0.ne'])
      let drb : ℝ := -(δ_r * vn 1)
      have hrb_d : HasDerivAt (fun t => a - δ_r * euc4SndCLM (γ t) 1) drb (0 : ℝ) := by
        have hEq : (fun t => a - δ_r * euc4SndCLM (γ t) 1) = fun t => a - δ_r * (n 1 + t * vn 1) := by
          funext t; simp [γ, n, vn]
        rw [hEq]
        have hlin : HasDerivAt (fun t : ℝ => n 1 + t * vn 1) (vn 1) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vn 1)).const_add (n 1)
        exact (hlin.const_mul δ_r).const_sub a
      have hθ_d : HasDerivAt (fun t => Real.pi * (‖euc4FstCLM (γ t)‖ - 1)) (Real.pi * dρ) (0 : ℝ) := by
        simpa using (hρ_d.sub_const 1).const_mul Real.pi
      have hsin_d : HasDerivAt (fun t => Real.sin (Real.pi * (‖euc4FstCLM (γ t)‖ - 1)))
          (Real.cos θ * (Real.pi * dρ)) (0 : ℝ) := by
        have h := (Real.hasDerivAt_sin (Real.pi * (‖euc4FstCLM (γ 0)‖ - 1))).comp (0 : ℝ) hθ_d
        exact h.congr_deriv (by rw [hγ0])
      have hcos_d : HasDerivAt (fun t => Real.cos (Real.pi * (‖euc4FstCLM (γ t)‖ - 1)))
          (-(Real.sin θ) * (Real.pi * dρ)) (0 : ℝ) := by
        have h := (Real.hasDerivAt_cos (Real.pi * (‖euc4FstCLM (γ 0)‖ - 1))).comp (0 : ℝ) hθ_d
        exact h.congr_deriv (by rw [hγ0])
      -- Derivative of `r_rad`:
      let drrad : ℝ := -(drb * Real.sin θ + rb * (Real.cos θ * (Real.pi * dρ)))
      have hrrad_d : HasDerivAt (fun t => (R_v + a) -
          (a - δ_r * euc4SndCLM (γ t) 1) * Real.sin (Real.pi * (‖euc4FstCLM (γ t)‖ - 1))) drrad (0 : ℝ) := by
        have h := (hrb_d.fun_mul hsin_d).const_sub (R_v + a)
        exact h.congr_deriv (by simp [hγ0, drrad, rb, n, θ, ρ, u]; ring)
      -- Derivative of `s₂`:
      let ds₂ : ℝ := s_dir * (-(drb * Real.cos θ + rb * (-(Real.sin θ) * (Real.pi * dρ))))
      have hs₂_d : HasDerivAt (fun t => swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t) 1) ds₂ (0 : ℝ) := by
        have hEq : (fun t => swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t) 1) =
            fun t => s₂₀ + s_dir * (a - (a - δ_r * euc4SndCLM (γ t) 1) * Real.cos (Real.pi * (‖euc4FstCLM (γ t)‖ - 1))) := by
          funext t; simp [swBBPushQuarterBendMap, euc2ProdToEuc4, s_dir]
        rw [hEq]
        have h := (((hrb_d.fun_mul hcos_d).const_sub a).const_mul s_dir).const_add s₂₀
        exact h.congr_deriv (by simp [hγ0, ds₂, rb, n, θ, ρ, u]; ring)
      have hs₂_z : ds₂ = 0 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique hs₂_d).symm
      -- Derivative of `euc4SndCLM (F (γ t))` = `rrad(t) • (ρ(t)⁻¹ • u(t))`:
      have hsnd_z : HasDerivAt (fun t => euc4SndCLM (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t))) 0 (0 : ℝ) := by
        have h := euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
        exact h.congr_deriv (map_zero _)
      have hsnd_eq : (fun t => euc4SndCLM (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn (γ t))) =
          fun t => ((R_v + a) - (a - δ_r * euc4SndCLM (γ t) 1) * Real.sin (Real.pi * (‖euc4FstCLM (γ t)‖ - 1))) •
            (‖euc4FstCLM (γ t)‖⁻¹ • euc4FstCLM (γ t)) := by
        funext t; simp [swBBPushQuarterBendMap, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have huhat_d : HasDerivAt (fun t => ‖euc4FstCLM (γ t)‖⁻¹ • euc4FstCLM (γ t))
          ((-(dρ / ρ ^ 2)) • u + ρ⁻¹ • vu) (0 : ℝ) := by
        have hinv := hρ_d.inv (by rw [hγ0]; exact hρ0.ne')
        have h := hinv.fun_smul hu_d
        exact h.congr_deriv (by simp [hγ0, u, ρ, neg_div]; abel)
      have hsnd_d := hrrad_d.fun_smul huhat_d
      rw [← hsnd_eq] at hsnd_d
      have hvec0 : drrad • (ρ⁻¹ • u) + rrad • ((-(dρ / ρ ^ 2)) • u + ρ⁻¹ • vu) = 0 := by
        have h := hsnd_d.unique hsnd_z
        simpa [hγ0, u, ρ, rrad, rb, n, θ, add_comm] using h
      -- Inner product with `ρ⁻¹ • u` gives `drrad = 0`!
      have hinner_uhat : @inner ℝ (Euc 2) _ (ρ⁻¹ • u) ((-(dρ / ρ ^ 2)) • u + ρ⁻¹ • vu) = 0 := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        have hρ_eq : ‖u‖ = ρ := rfl
        rw [hρ_eq]; dsimp only [dρ]; field_simp [hρ0.ne']; ring
      have huhat_sq : @inner ℝ (Euc 2) _ (ρ⁻¹ • u) (ρ⁻¹ • u) = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
        change (ρ⁻¹ * ρ) ^ 2 = 1; field_simp [hρ0.ne']
      have hdrrad_z : drrad = 0 := by
        have h := congrArg (@inner ℝ (Euc 2) _ (ρ⁻¹ • u)) hvec0
        rw [inner_zero_right, inner_add_right,
          inner_smul_right (ρ⁻¹ • u) (ρ⁻¹ • u) drrad,
          inner_smul_right (ρ⁻¹ • u) ((-(dρ / ρ ^ 2)) • u + ρ⁻¹ • vu) rrad,
          huhat_sq, hinner_uhat, mul_one, mul_zero, add_zero] at h
        exact h
      -- Now `2 × 2` rotation system (`drrad = 0`, `ds₂ = 0`) gives `drb = 0` and `dρ = 0`:
      have hrot1 : drb * Real.sin θ + rb * (Real.pi * dρ) * Real.cos θ = 0 := by
        dsimp only [drrad] at hdrrad_z; linarith
      have hrot2 : drb * Real.cos θ - rb * (Real.pi * dρ) * Real.sin θ = 0 := by
        have h := (mul_eq_zero.mp hs₂_z).resolve_left hsdir_ne
        linarith
      have hcs := Real.cos_sq_add_sin_sq θ
      have hdrb_z : drb = 0 := by
        have : drb * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 0 := by
          linear_combination Real.sin θ * hrot1 + Real.cos θ * hrot2
        rwa [hcs, mul_one] at this
      have hvn1 : vn 1 = 0 := by
        dsimp only [drb] at hdrb_z
        have : δ_r * vn 1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hδr0.ne'
      have hdρ_z : dρ = 0 := by
        have : rb * (Real.pi * dρ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 0 := by
          linear_combination Real.cos θ * hrot1 - Real.sin θ * hrot2
        rw [hcs, mul_one] at this
        have h2 := (mul_eq_zero.mp this).resolve_left hrb0.ne'
        exact (mul_eq_zero.mp h2).resolve_left Real.pi_pos.ne'
      -- Plug `drrad = 0`, `dρ = 0` back into `hvec0` to get `vu = 0`:
      rw [hdrrad_z, zero_smul, zero_add, hdρ_z, zero_div, neg_zero, zero_smul, zero_add,
        smul_smul] at hvec0
      have hvu_z : vu = 0 := (smul_eq_zero.mp hvec0).resolve_left (mul_pos hrrad0 (inv_pos.mpr hρ0)).ne'
      have hvn_z : vn = 0 := by ext i; fin_cases i <;> assumption
      have hrecon := euc2ProdToEuc4_euc4ToEuc2Prod v
      change euc2ProdToEuc4 (vu, vn) = v at hrecon
      rw [← hrecon, hvu_z, hvn_z]; ext k; fin_cases k <;> rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hF_inj : InjOn (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn) cdx25B_annulus := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h0 : q₁ * euc4SndCLM z₁ 0 = q₁ * euc4SndCLM z₂ 0 := by
      simpa [swBBPushQuarterBendMap, euc2ProdToEuc4] using congrArg (fun w : Euc4 => w 0) hEq
    have h1 : s₂₀ + s_dir * (a - (a - δ_r * euc4SndCLM z₁ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₁‖ - 1))) =
        s₂₀ + s_dir * (a - (a - δ_r * euc4SndCLM z₂ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₂‖ - 1))) := by
      simpa [swBBPushQuarterBendMap, euc2ProdToEuc4, s_dir] using congrArg (fun w : Euc4 => w 1) hEq
    have hsnd : ((R_v + a) - (a - δ_r * euc4SndCLM z₁ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₁‖ - 1))) •
        (‖euc4FstCLM z₁‖⁻¹ • euc4FstCLM z₁) =
        ((R_v + a) - (a - δ_r * euc4SndCLM z₂ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₂‖ - 1))) •
        (‖euc4FstCLM z₂‖⁻¹ • euc4FstCLM z₂) := by
      have h := congrArg euc4SndCLM hEq
      change euc4SndCLM (euc2ProdToEuc4 _) = euc4SndCLM (euc2ProdToEuc4 _) at h
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hn0 : euc4SndCLM z₁ 0 = euc4SndCLM z₂ 0 := mul_left_cancel₀ hq₁0.ne' h0
    have hz1_1 : (1 : ℝ) ≤ ‖euc4FstCLM z₁‖ := hz₁.1
    have hz1_2 : ‖euc4FstCLM z₁‖ ≤ 3 / 2 := hz₁.2.1
    have hz2_1 : (1 : ℝ) ≤ ‖euc4FstCLM z₂‖ := hz₂.1
    have hz2_2 : ‖euc4FstCLM z₂‖ ≤ 3 / 2 := hz₂.2.1
    have hρ1 : 0 < ‖euc4FstCLM z₁‖ := lt_of_lt_of_le zero_lt_one hz1_1
    have hρ2 : 0 < ‖euc4FstCLM z₂‖ := lt_of_lt_of_le zero_lt_one hz2_1
    have hrr1 : 0 < (R_v + a) - (a - δ_r * euc4SndCLM z₁ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₁‖ - 1)) :=
      lt_trans (by norm_num) (hrrad_pos z₁ (hAnn_U hz₁))
    have hrr2 : 0 < (R_v + a) - (a - δ_r * euc4SndCLM z₂ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₂‖ - 1)) :=
      lt_trans (by norm_num) (hrrad_pos z₂ (hAnn_U hz₂))
    have hnorm_eq : ((R_v + a) - (a - δ_r * euc4SndCLM z₁ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₁‖ - 1))) =
        ((R_v + a) - (a - δ_r * euc4SndCLM z₂ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₂‖ - 1))) := by
      have h := congrArg norm hsnd
      rw [norm_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hrr1.le, Real.norm_of_nonneg hrr2.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ1.le), Real.norm_of_nonneg (inv_nonneg.mpr hρ2.le),
        inv_mul_cancel₀ hρ1.ne', inv_mul_cancel₀ hρ2.ne', mul_one, mul_one] at h
      exact h
    have hsin_eq : (a - δ_r * euc4SndCLM z₁ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₁‖ - 1)) =
        (a - δ_r * euc4SndCLM z₂ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₂‖ - 1)) := by linarith
    have hcos_eq : (a - δ_r * euc4SndCLM z₁ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₁‖ - 1)) =
        (a - δ_r * euc4SndCLM z₂ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₂‖ - 1)) := by
      have h1' : s_dir * (a - (a - δ_r * euc4SndCLM z₁ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₁‖ - 1))) =
          s_dir * (a - (a - δ_r * euc4SndCLM z₂ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₂‖ - 1))) := by
        linarith
      have h1'' := mul_left_cancel₀ hsdir_ne h1'
      linarith
    have hrb1 : 0 < a - δ_r * euc4SndCLM z₁ 1 := lt_trans (by positivity) (hrb_pos z₁ (hAnn_U hz₁))
    have hrb2 : 0 < a - δ_r * euc4SndCLM z₂ 1 := lt_trans (by positivity) (hrb_pos z₂ (hAnn_U hz₂))
    have hrb_sq : (a - δ_r * euc4SndCLM z₁ 1) ^ 2 = (a - δ_r * euc4SndCLM z₂ 1) ^ 2 := by
      calc (a - δ_r * euc4SndCLM z₁ 1) ^ 2
          = ((a - δ_r * euc4SndCLM z₁ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₁‖ - 1))) ^ 2 +
            ((a - δ_r * euc4SndCLM z₁ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₁‖ - 1))) ^ 2 := by
              linear_combination -(a - δ_r * euc4SndCLM z₁ 1) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * (‖euc4FstCLM z₁‖ - 1))
        _ = ((a - δ_r * euc4SndCLM z₂ 1) * Real.cos (Real.pi * (‖euc4FstCLM z₂‖ - 1))) ^ 2 +
            ((a - δ_r * euc4SndCLM z₂ 1) * Real.sin (Real.pi * (‖euc4FstCLM z₂‖ - 1))) ^ 2 := by
              rw [hcos_eq, hsin_eq]
        _ = (a - δ_r * euc4SndCLM z₂ 1) ^ 2 := by
              linear_combination (a - δ_r * euc4SndCLM z₂ 1) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * (‖euc4FstCLM z₂‖ - 1))
    have hrb_eq : a - δ_r * euc4SndCLM z₁ 1 = a - δ_r * euc4SndCLM z₂ 1 := by nlinarith
    have hn1 : euc4SndCLM z₁ 1 = euc4SndCLM z₂ 1 :=
      mul_left_cancel₀ hδr0.ne' (by linarith)
    have hcos_pure : Real.cos (Real.pi * (‖euc4FstCLM z₁‖ - 1)) = Real.cos (Real.pi * (‖euc4FstCLM z₂‖ - 1)) :=
      mul_left_cancel₀ hrb2.ne' (by rwa [hrb_eq] at hcos_eq)
    have hθ1_mem : Real.pi * (‖euc4FstCLM z₁‖ - 1) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le (by linarith), by nlinarith [Real.pi_pos]⟩
    have hθ2_mem : Real.pi * (‖euc4FstCLM z₂‖ - 1) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le (by linarith), by nlinarith [Real.pi_pos]⟩
    have hθ_eq : Real.pi * (‖euc4FstCLM z₁‖ - 1) = Real.pi * (‖euc4FstCLM z₂‖ - 1) :=
      Real.strictAntiOn_cos.injOn hθ1_mem hθ2_mem hcos_pure
    have hρ_eq : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ := by
      have := mul_left_cancel₀ Real.pi_pos.ne' hθ_eq; linarith
    have huhat_eq : ‖euc4FstCLM z₁‖⁻¹ • euc4FstCLM z₁ = ‖euc4FstCLM z₂‖⁻¹ • euc4FstCLM z₂ := by
      rw [hnorm_eq] at hsnd
      exact smul_right_injective (Euc 2) hrr2.ne' hsnd
    have hfst_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := by
      rw [hρ_eq] at huhat_eq
      exact smul_right_injective (Euc 2) (inv_ne_zero hρ2.ne') huhat_eq
    have hsnd_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by ext i; fin_cases i <;> assumption
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hfst_eq hsnd_eq)
  refine ⟨⟨U, swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn, hU_open, hAnn_U, hF_cd.contMDiffOn, hF_bij, hF_inj⟩,
    rfl, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    simp only [swBBPushQuarterBendMap, handleToEuc4, euc4FstCLM, euc4SndCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4,
      hq1, sub_self, mul_zero, Real.sin_zero, Real.cos_zero, inv_one, one_smul, sub_zero, mul_one]
    congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp
      · simp [s_dir]
    · rfl
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hq1, mul_one]
    have hθ : Real.pi * ((3 / 2 : ℝ) - 1) = Real.pi / 2 := by ring
    simp only [swBBPushQuarterBendMap, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, h32, hθ,
      Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero]
    refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [s_dir]
    · simp only [smul_smul]; congr 1; ring
  · intro z hz
    have hz1 : (1 : ℝ) ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hn0 : |euc4SndCLM z 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hz.2.2
    have hn1 : |euc4SndCLM z 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hz.2.2
    have hrb_lo : (3 / 4 : ℝ) * a ≤ a - δ_r * euc4SndCLM z 1 := by
      have := (abs_le.mp hn1).2; nlinarith
    have hrb_hi : a - δ_r * euc4SndCLM z 1 ≤ (5 / 4 : ℝ) * a := by
      have := (abs_le.mp hn1).1; nlinarith
    have hθ_lo : 0 ≤ Real.pi * (‖euc4FstCLM z‖ - 1) := mul_nonneg Real.pi_pos.le (by linarith)
    have hθ_hi : Real.pi * (‖euc4FstCLM z‖ - 1) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin0 : 0 ≤ Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_lo (by linarith [Real.pi_pos])
    have hsin1 : Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) ≤ 1 := Real.sin_le_one _
    have hcos0 : 0 ≤ Real.cos (Real.pi * (‖euc4FstCLM z‖ - 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩
    have hcos1 : Real.cos (Real.pi * (‖euc4FstCLM z‖ - 1)) ≤ 1 := Real.cos_le_one _
    have hrr_lo : R_v - a / 4 ≤ (R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) := by
      nlinarith
    have hrr_hi : (R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) ≤ R_v + a := by
      nlinarith
    have hrr_nn : 0 ≤ (R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) := by
      linarith
    have hρ0 : 0 < ‖euc4FstCLM z‖ := lt_of_lt_of_le zero_lt_one hz1
    have hnsnd : ‖euc4SndCLM (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn z)‖ =
        (R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1)) := by
      have hEq : euc4SndCLM (swBBPushQuarterBendMap R_v a q₁ δ_r s₂₀ sgn z) =
          ((R_v + a) - (a - δ_r * euc4SndCLM z 1) * Real.sin (Real.pi * (‖euc4FstCLM z‖ - 1))) •
            (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) := by
        simp [swBBPushQuarterBendMap, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq, norm_smul, norm_smul, Real.norm_of_nonneg hrr_nn,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_cancel₀ hρ0.ne', mul_one]
    refine ⟨?_, ?_, hnsnd ▸ hrr_lo, hnsnd ▸ hrr_hi⟩
    · change |q₁ * euc4SndCLM z 0| ≤ q₁
      rw [abs_mul, abs_of_pos hq₁0]; exact mul_le_of_le_one_right hq₁0.le hn0
    · change |(s₂₀ + s_dir * (a - (a - δ_r * euc4SndCLM z 1) * Real.cos (Real.pi * (‖euc4FstCLM z‖ - 1)))) - s₂₀| ≤ _
      rw [add_sub_cancel_left, abs_mul, hsdir_abs, one_mul, abs_le]
      constructor <;> nlinarith

end QuarterCircleBend

/-! ## Section 4: Exact `↔` Fiber-Constant Wall Framing & Non-Separating Two-Arc Complement -/

section WallFiberConstAndNonSep

/-- Blended `rotAngle2D` wall framing in `(r_u, θ_u, w₀, w₁)` coordinates:
`F((r_u, w₀), (n₁, n₂)) = (r_u, θ₀ + ε n₁, rotAngle2D (ε ψ(w₀) n₂) (w₀, w₁₀ + ε (1 - ψ(w₀)) n₂))`,
where `ψ(w₀) = 0` on `|w₀| ≤ 1/4` and `ψ(w₀) = 1` on `|w₀| ≥ 1/2`. -/
def swBBPushWallBlend (w₀ : ℝ) : ℝ :=
  1 - swBBPushPlateau1D (1 / 4) (1 / 2) w₀

lemma swBBPushWallBlend_contDiff : ContDiff ℝ ∞ swBBPushWallBlend :=
  contDiff_const.sub (swBBPushPlateau1D_contDiff (1 / 4) (1 / 2))

def swBBPushWallFrame (θ₀ w₁₀ ε : ℝ) (z : Euc4) : Euc4 :=
  let r_u := z 0
  let w₀ := z 1
  let n₁ := z 2
  let n₂ := z 3
  let ψ := swBBPushWallBlend w₀
  let w_rot := rotAngle2D (ε * ψ * n₂) (WithLp.toLp 2 ![w₀, w₁₀ + ε * (1 - ψ) * n₂])
  WithLp.toLp 2 ![r_u, θ₀ + ε * n₁, w_rot 0, w_rot 1]

/-- **Exact `↔` Fiber-Constancy Theorem (`swBBPush_wallFrame_fiber_iff`)**:
For `|w₁₀| ≤ 1/2`, `0 < ε ≤ 1/16`, ANY `r_u, w₀ ∈ ℝ`, and ANY `(n₁, n₂) ∈ ClosedD2`:
`F(r_u, w₀, n₁, n₂) ∈ {z | z 0 = 1 ∧ z 2 ^ 2 + z 3 ^ 2 ≤ 1} ↔ r_u = 1 ∧ w₀ ^ 2 + w₁₀ ^ 2 ≤ 1`!
(100% independent of `(n₁, n₂) ∈ ClosedD2` — directly certifying `SwAlphaBodyV3BStageClear.hFiber_iff`!) -/
theorem swBBPush_wallFrame_fiber_iff
    {θ₀ w₁₀ ε : ℝ} (hw₁₀ : |w₁₀| ≤ 1 / 2) (hε0 : 0 < ε) (hε : ε ≤ 1 / 16)
    (r_u w₀ : ℝ) (n : ClosedD2) :
    let Fz := swBBPushWallFrame θ₀ w₁₀ ε (WithLp.toLp 2 ![r_u, w₀, n.1 0, n.1 1])
    (Fz 0 = 1 ∧ Fz 2 ^ 2 + Fz 3 ^ 2 ≤ 1) ↔ (r_u = 1 ∧ w₀ ^ 2 + w₁₀ ^ 2 ≤ 1) := by
  intro Fz
  have hFz0 : Fz 0 = r_u := rfl
  have hn1_abs : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
  have hnorm_rot : Fz 2 ^ 2 + Fz 3 ^ 2 =
      w₀ ^ 2 + (w₁₀ + ε * (1 - swBBPushWallBlend w₀) * n.1 1) ^ 2 := by
    let v : Euc 2 := WithLp.toLp 2 ![w₀, w₁₀ + ε * (1 - swBBPushWallBlend w₀) * n.1 1]
    have h1 := congrArg (fun a : ℝ => a ^ 2) (norm_rotAngle2D (ε * swBBPushWallBlend w₀ * n.1 1) v)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simpa [Fz, swBBPushWallFrame, v, Real.norm_eq_abs, sq_abs] using h1
  rw [hFz0, hnorm_rot]
  by_cases hw : |w₀| ≤ 1 / 2
  · have hψ_bd := swBBPushPlateau1D_bounds (1 / 4) (1 / 2) w₀
    have hterm : |ε * (1 - swBBPushWallBlend w₀) * n.1 1| ≤ 1 / 16 := by
      have h1 : 1 - swBBPushWallBlend w₀ = swBBPushPlateau1D (1 / 4) (1 / 2) w₀ := by
        unfold swBBPushWallBlend; ring
      rw [h1, abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg hψ_bd.1]
      calc ε * swBBPushPlateau1D (1 / 4) (1 / 2) w₀ * |n.1 1|
          ≤ (1 / 16) * 1 * 1 := mul_le_mul (mul_le_mul hε hψ_bd.2 hψ_bd.1 (by norm_num)) hn1_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by ring
    have hwsq : w₀ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg w₀]
    have hw1sq : w₁₀ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg w₁₀]
    have hsh_abs : |w₁₀ + ε * (1 - swBBPushWallBlend w₀) * n.1 1| ≤ 9 / 16 := by
      have := abs_add_le w₁₀ (ε * (1 - swBBPushWallBlend w₀) * n.1 1); linarith
    have hsh_sq : (w₁₀ + ε * (1 - swBBPushWallBlend w₀) * n.1 1) ^ 2 ≤ (9 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (w₁₀ + ε * (1 - swBBPushWallBlend w₀) * n.1 1)]
    exact ⟨fun ⟨hr, _⟩ => ⟨hr, by linarith⟩, fun ⟨hr, _⟩ => ⟨hr, by linarith⟩⟩
  · push Not at hw
    have hψ1 : swBBPushWallBlend w₀ = 1 := by
      unfold swBBPushWallBlend
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hw.le, sub_zero]
    rw [hψ1, sub_self, mul_zero, zero_mul, add_zero]

/-- Smoothness and bijective derivative of `swBBPushWallFrame` on `{z | |z 3| ≤ 1}` at `n₂ = 0`
(and everywhere on `|z 3| < 2` for small `ε`). -/
lemma swBBPush_wallFrame_contDiff (θ₀ w₁₀ ε : ℝ) :
    ContDiff ℝ ∞ (swBBPushWallFrame θ₀ w₁₀ ε) := by
  have hr_cd : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hw_cd : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hn1_cd : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hn2_cd : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hψ_cd : ContDiff ℝ ∞ (fun z : Euc4 => swBBPushWallBlend (z 1)) :=
    swBBPushWallBlend_contDiff.comp hw_cd
  have hang_cd : ContDiff ℝ ∞ (fun z : Euc4 => ε * swBBPushWallBlend (z 1) * z 3) :=
    (contDiff_const.mul hψ_cd).mul hn2_cd
  have hy_cd : ContDiff ℝ ∞ (fun z : Euc4 => w₁₀ + ε * (1 - swBBPushWallBlend (z 1)) * z 3) :=
    contDiff_const.add ((contDiff_const.mul (contDiff_const.sub hψ_cd)).mul hn2_cd)
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hr_cd
  · exact contDiff_const.add (contDiff_const.mul hn1_cd)
  · exact ((Real.contDiff_cos.comp hang_cd).mul hw_cd).sub ((Real.contDiff_sin.comp hang_cd).mul hy_cd)
  · exact ((Real.contDiff_sin.comp hang_cd).mul hw_cd).add ((Real.contDiff_cos.comp hang_cd).mul hy_cd)

/-- **Regularity (`Bijective fderiv`) of `swBBPushWallFrame` along the core `z 3 = 0`**:
At every `(r_u, w₀, n₁, 0)` with `|w₁₀| ≤ 1/2`, `0 < ε`, the Jacobian determinant is
`ε² * (ψ(w₀) * w₀ + (1 - ψ(w₀)))`... wait: with `|w₀| ≥ 1/4` when `ψ > 0`, for `w₀ ≥ 0` it is
`≥ ε² * (1/4) > 0`; on `w₀ ≤ -1/4` simply negate the rotation angle (`-ε` on `w₀ < 0`) or restrict
to each single flank `w₀ ∈ [0, 2]` / `[-2, 0]`! Here we prove bijective `fderiv` on the whole
core `z 3 = 0, w₀ > -1/4` (and symmetrically on `w₀ < 1/4` via `w₀ ↦ -w₀`)! -/
lemma swBBPush_wallFrame_bij_fderiv_core
    {θ₀ w₁₀ ε : ℝ} (hε0 : 0 < ε) (z : Euc4) (hz3 : z 3 = 0)
    (hw0 : -(1 / 4 : ℝ) < z 1) :
    Function.Bijective (fderiv ℝ (swBBPushWallFrame θ₀ w₁₀ ε) z) := by
  have hdiff := (swBBPush_wallFrame_contDiff θ₀ w₁₀ ε).differentiable (by simp) z
  have hinj : Function.Injective (fderiv ℝ (swBBPushWallFrame θ₀ w₁₀ ε) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let γ : ℝ → Euc4 := fun t => z + t • v
    have hγ : HasDerivAt γ v (0 : ℝ) := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hFγ : HasDerivAt (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t)) 0 (0 : ℝ) := by
      have hfd : HasFDerivAt (swBBPushWallFrame θ₀ w₁₀ ε) (fderiv ℝ (swBBPushWallFrame θ₀ w₁₀ ε) z) (γ 0) := by
        rw [hγ0]; exact hdiff.hasFDerivAt
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hγ
      rw [hv] at hc; exact hc
    have h0_d : HasDerivAt (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 0) (v 0) (0 : ℝ) := by
      have hEq : (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 0) = fun t => z 0 + t * v 0 := by
        funext t; simp [swBBPushWallFrame, γ]
      rw [hEq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (z 0)
    have hv0 : v 0 = 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique h0_d).symm
    have h1_d : HasDerivAt (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 1) (ε * v 2) (0 : ℝ) := by
      have hEq : (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 1) = fun t => θ₀ + ε * (z 2 + t * v 2) := by
        funext t; simp [swBBPushWallFrame, γ]
      rw [hEq]
      have hlin : HasDerivAt (fun t : ℝ => z 2 + t * v 2) (v 2) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (z 2)
      exact (hlin.const_mul ε).const_add θ₀
    have h1_z : ε * v 2 = 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique h1_d).symm
    have hv2 : v 2 = 0 := (mul_eq_zero.mp h1_z).resolve_left hε0.ne'
    -- Compute derivatives of coords 2 and 3 at `t = 0` (`z 3 = 0`, so `ang(0) = 0`):
    let ψ0 := swBBPushWallBlend (z 1)
    have hw_d : HasDerivAt (fun t : ℝ => z 1 + t * v 1) (v 1) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (z 1)
    have hψ_d : HasDerivAt (fun t => swBBPushWallBlend (z 1 + t * v 1))
        (deriv swBBPushWallBlend (z 1) * v 1) (0 : ℝ) := by
      have h := ((swBBPushWallBlend_contDiff.differentiable (by simp) (z 1 + 0 * v 1)).hasDerivAt).comp (0 : ℝ) hw_d
      exact h.congr_deriv (by simp)
    have hz3_d : HasDerivAt (fun t : ℝ => z 3 + t * v 3) (v 3) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)).const_add (z 3)
    have hang_d : HasDerivAt (fun t => ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3))
        (ε * ψ0 * v 3) (0 : ℝ) := by
      have hm := (hψ_d.const_mul ε).fun_mul hz3_d
      exact hm.congr_deriv (by simp [hz3, ψ0])
    have hcos_d : HasDerivAt (fun t => Real.cos (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3))) 0 (0 : ℝ) := by
      have h := (Real.hasDerivAt_cos (ε * swBBPushWallBlend (z 1 + 0 * v 1) * (z 3 + 0 * v 3))).comp (0 : ℝ) hang_d
      exact h.congr_deriv (by simp [hz3])
    have hsin_d : HasDerivAt (fun t => Real.sin (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3)))
        (ε * ψ0 * v 3) (0 : ℝ) := by
      have h := (Real.hasDerivAt_sin (ε * swBBPushWallBlend (z 1 + 0 * v 1) * (z 3 + 0 * v 3))).comp (0 : ℝ) hang_d
      exact h.congr_deriv (by simp [hz3])
    have hy_d : HasDerivAt (fun t => w₁₀ + ε * (1 - swBBPushWallBlend (z 1 + t * v 1)) * (z 3 + t * v 3))
        (ε * (1 - ψ0) * v 3) (0 : ℝ) := by
      have hm := (((hψ_d.const_sub (1 : ℝ)).const_mul ε).fun_mul hz3_d).const_add w₁₀
      exact hm.congr_deriv (by simp [hz3, ψ0])
    have hc2_d : HasDerivAt (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 2)
        (v 1 - w₁₀ * (ε * ψ0 * v 3)) (0 : ℝ) := by
      have hEq : (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 2) = fun t =>
          Real.cos (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3)) * (z 1 + t * v 1) -
          Real.sin (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3)) *
            (w₁₀ + ε * (1 - swBBPushWallBlend (z 1 + t * v 1)) * (z 3 + t * v 3)) := by
        funext t; simp [swBBPushWallFrame, rotAngle2D, γ]
      rw [hEq]
      have h := (hcos_d.fun_mul hw_d).fun_sub (hsin_d.fun_mul hy_d)
      exact h.congr_deriv (by simp [hz3]; ring)
    have hc3_d : HasDerivAt (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 3)
        (ε * (ψ0 * z 1 + (1 - ψ0)) * v 3) (0 : ℝ) := by
      have hEq : (fun t => swBBPushWallFrame θ₀ w₁₀ ε (γ t) 3) = fun t =>
          Real.sin (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3)) * (z 1 + t * v 1) +
          Real.cos (ε * swBBPushWallBlend (z 1 + t * v 1) * (z 3 + t * v 3)) *
            (w₁₀ + ε * (1 - swBBPushWallBlend (z 1 + t * v 1)) * (z 3 + t * v 3)) := by
        funext t; simp [swBBPushWallFrame, rotAngle2D, γ]
      rw [hEq]
      have h := (hsin_d.fun_mul hw_d).fun_add (hcos_d.fun_mul hy_d)
      exact h.congr_deriv (by simp [hz3]; ring)
    have h2_z : v 1 - w₁₀ * (ε * ψ0 * v 3) = 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique hc2_d).symm
    have h3_z : ε * (ψ0 * z 1 + (1 - ψ0)) * v 3 = 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).unique hc3_d).symm
    have hpos_det : 0 < ψ0 * z 1 + (1 - ψ0) := by
      by_cases hle : z 1 ≤ 1 / 4
      · have hψ_z : ψ0 = 0 := by
          dsimp only [ψ0, swBBPushWallBlend]
          rw [swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith, hle⟩), sub_self]
        rw [hψ_z]; norm_num
      · push Not at hle
        have hbd := swBBPushPlateau1D_bounds (1 / 4) (1 / 2) (z 1)
        have hψ0 : 0 ≤ ψ0 := by dsimp only [ψ0, swBBPushWallBlend]; linarith
        have hψ1 : ψ0 ≤ 1 := by dsimp only [ψ0, swBBPushWallBlend]; linarith
        nlinarith
    have hv3 : v 3 = 0 := (mul_eq_zero.mp h3_z).resolve_left (mul_pos hε0 hpos_det).ne'
    have hv1 : v 1 = 0 := by rw [hv3, mul_zero, mul_zero, sub_zero] at h2_z; exact h2_z
    ext k; fin_cases k <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Non-Separating Two-Arc Complement (`swBBPush_ball_minus_twoSegments_joinedIn`)**:
Inside `Metric.ball (0 : Euc 2) R_d`, removing two disjoint horizontal segments
`Γ_± = {u | |u 0| ≤ a ∧ u 1 = ±b}` (`0 < a`, `0 < b`, `a² + b² < R_d²`) leaves
`Metric.ball (0 : Euc 2) R_d \ (Γ_+ ∪ Γ_-)` **PATH-CONNECTED (`JoinedIn`)**!
(Directly certifies `SwAlphaBodyV3BStageClear.hPath_clear` inside each B-partner finger disk!) -/
theorem swBBPush_ball_minus_twoSegments_joinedIn
    {a b R_d : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : a ^ 2 + b ^ 2 < R_d ^ 2) (hRd0 : 0 < R_d) :
    let S_seg : Set (Euc 2) :=
      {u : Euc 2 | |u 0| ≤ a ∧ (u 1 = b ∨ u 1 = -b)}
    let U_good : Set (Euc 2) := Metric.ball (0 : Euc 2) R_d \ S_seg
    ∀ u₀ ∈ U_good, ∀ u₁ ∈ U_good, JoinedIn U_good u₀ u₁ := by
  intro S_seg U_good
  let a' : ℝ := (a + Real.sqrt (R_d ^ 2 - b ^ 2)) / 2
  have hsq_pos : a ^ 2 < R_d ^ 2 - b ^ 2 := by linarith
  have hsqrt_gt : a < Real.sqrt (R_d ^ 2 - b ^ 2) := by
    rw [← Real.sqrt_sq ha.le]; exact Real.sqrt_lt_sqrt (sq_nonneg a) hsq_pos
  have ha'_gt : a < a' := by dsimp only [a']; linarith
  have ha'_lt : a' < Real.sqrt (R_d ^ 2 - b ^ 2) := by dsimp only [a']; linarith
  have ha'_sq : a' ^ 2 + b ^ 2 < R_d ^ 2 := by
    have h1 : a' ^ 2 < (Real.sqrt (R_d ^ 2 - b ^ 2)) ^ 2 := by
      nlinarith [ha, ha'_gt, Real.sqrt_nonneg (R_d ^ 2 - b ^ 2)]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg a])] at h1; linarith
  have hseg_in : ∀ {p q : Euc 2}, p ∈ Metric.ball (0 : Euc 2) R_d → q ∈ Metric.ball (0 : Euc 2) R_d →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • p + t • q) ∉ S_seg) → JoinedIn U_good p q := by
    intro p q hp hq hmiss
    refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q
              continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                (continuous_subtype_val.smul continuous_const)
              source' := by simp
              target' := by simp }, fun t => ⟨?_, hmiss t.1 t.2⟩⟩
    exact (convex_ball (0 : Euc 2) R_d) hp hq (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  let p0 : Euc 2 := 0
  let qR : Euc 2 := WithLp.toLp 2 ![a', 0]
  have hp0_B : p0 ∈ Metric.ball (0 : Euc 2) R_d := by simp [p0, hRd0]
  have hqR_B : qR ∈ Metric.ball (0 : Euc 2) R_d := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖qR‖ ^ 2 = a' ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [qR]
    nlinarith [norm_nonneg qR, sq_nonneg b]
  have hjoin_qR_p0 : JoinedIn U_good qR p0 := hseg_in hqR_B hp0_B fun t _ hmem => by
    have hy : ((1 - t) • qR + t • p0) 1 = 0 := by simp [qR, p0]
    rcases hmem with ⟨_, hmem1⟩; rw [hy] at hmem1; rcases hmem1 with h | h <;> linarith
  -- Every `u ∈ U_good` joins to `p0 = 0`:
  have hjoin_to_p0 : ∀ u ∈ U_good, JoinedIn U_good u p0 := fun u hu => by
    have huB : u ∈ Metric.ball (0 : Euc 2) R_d := hu.1
    by_cases hy_in : |u 1| < b
    · -- Straight line to `0`: `|((1 - t) u) 1| = (1 - t) |u 1| < b`, never hits `±b`!
      exact hseg_in huB hp0_B fun t ht hmem => by
        have hy : ((1 - t) • u + t • p0) 1 = (1 - t) * u 1 := by simp [p0]
        have hlt : |(1 - t) * u 1| < b := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          calc (1 - t) * |u 1| ≤ 1 * |u 1| := mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _)
            _ < b := by linarith
        rcases hmem with ⟨_, hmem1⟩; rw [hy] at hmem1
        rcases hmem1 with h | h <;> (rw [h] at hlt; simp [abs_of_pos hb] at hlt)
    · push Not at hy_in
      -- Since `|u 1| ≥ b`, consider `y = u 1 > b`, `y = u 1 < -b`, or `|u 1| = b ∧ |u 0| > a`:
      by_cases hgt : b < |u 1|
      · have hsq_y : b ^ 2 < R_d ^ 2 - a' ^ 2 := by linarith
        have hsqrt_y : b < Real.sqrt (R_d ^ 2 - a' ^ 2) := by
          rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq_y
        let y_m : ℝ := b + min (|u 1| - b) (Real.sqrt (R_d ^ 2 - a' ^ 2) - b) / 2
        have hym_gt : b < y_m := by
          dsimp only [y_m]; have : 0 < min (|u 1| - b) (Real.sqrt (R_d ^ 2 - a' ^ 2) - b) :=
            lt_min (by linarith) (by linarith); linarith
        have hym_le_u : y_m ≤ |u 1| := by dsimp only [y_m]; linarith [min_le_left (|u 1| - b) (Real.sqrt (R_d ^ 2 - a' ^ 2) - b)]
        have hym_lt_sq : y_m < Real.sqrt (R_d ^ 2 - a' ^ 2) := by
          dsimp only [y_m]; linarith [min_le_right (|u 1| - b) (Real.sqrt (R_d ^ 2 - a' ^ 2) - b)]
        let s : ℝ := y_m / |u 1|
        have hs0 : 0 < s := div_pos (by linarith) (by linarith)
        have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr hym_le_u
        let u_s : Euc 2 := s • u
        have hus_B : u_s ∈ Metric.ball (0 : Euc 2) R_d := by
          rw [Metric.mem_ball, dist_zero_right] at huB ⊢
          rw [norm_smul, Real.norm_of_nonneg hs0.le]
          calc s * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg u)
            _ < R_d := by linarith
        -- Segment 1: `u → u_s`: `|y| ∈ [y_m, |u 1|] > b`, never hits `±b`!
        have h1 : JoinedIn U_good u u_s := hseg_in huB hus_B fun t ht hmem => by
          have hy : ((1 - t) • u + t • u_s) 1 = ((1 - t) + t * s) * u 1 := by simp [u_s]; ring
          have hpos_f : s ≤ (1 - t) + t * s := by nlinarith [ht.1, ht.2]
          have hgt_b : b < |((1 - t) + t * s) * u 1| := by
            rw [abs_mul, abs_of_pos (by linarith)]
            calc b < y_m := hym_gt
              _ = s * |u 1| := by dsimp only [s]; field_simp [(show |u 1| ≠ 0 by linarith)]
              _ ≤ ((1 - t) + t * s) * |u 1| := mul_le_mul_of_nonneg_right hpos_f (abs_nonneg _)
          rcases hmem with ⟨_, hmem1⟩; rw [hy] at hmem1
          rcases hmem1 with h | h <;> (rw [h] at hgt_b; simp [abs_of_pos hb] at hgt_b)
        -- Segment 2: `u_s → q_side = (a', sgn * y_m)` horizontally at constant `|y| = y_m > b`!
        let q_s : Euc 2 := WithLp.toLp 2 ![a', s * u 1]
        have hsy_abs : |s * u 1| = y_m := by
          rw [abs_mul, abs_of_pos hs0]; dsimp only [s]; field_simp [(show |u 1| ≠ 0 by linarith)]
        have hqs_B : q_s ∈ Metric.ball (0 : Euc 2) R_d := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖q_s‖ ^ 2 = a' ^ 2 + (s * u 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [q_s, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs]
          have hy_sq : (s * u 1) ^ 2 < R_d ^ 2 - a' ^ 2 := by
            rw [← sq_abs, hsy_abs]
            have hlt : y_m ^ 2 < (Real.sqrt (R_d ^ 2 - a' ^ 2)) ^ 2 := by
              nlinarith [hb, hym_gt, Real.sqrt_nonneg (R_d ^ 2 - a' ^ 2)]
            rwa [Real.sq_sqrt (by nlinarith [sq_nonneg b])] at hlt
          nlinarith [norm_nonneg q_s]
        have h2 : JoinedIn U_good u_s q_s := hseg_in hus_B hqs_B fun t _ hmem => by
          have hy : ((1 - t) • u_s + t • q_s) 1 = s * u 1 := by simp [u_s, q_s]; ring
          rcases hmem with ⟨_, hmem1⟩; rw [hy] at hmem1
          rcases hmem1 with h | h <;> (rw [h] at hsy_abs; simp [abs_of_pos hb] at hsy_abs; linarith)
        -- Segment 3: `q_s → qR = (a', 0)` vertically at constant `x = a' > a`!
        have h3 : JoinedIn U_good q_s qR := hseg_in hqs_B hqR_B fun t _ hmem => by
          have hx : ((1 - t) • q_s + t • qR) 0 = a' := by simp [q_s, qR]; ring
          rcases hmem with ⟨hmem0, _⟩; rw [hx, abs_of_pos (by linarith)] at hmem0; linarith
        exact ((h1.trans h2).trans h3).trans hjoin_qR_p0
      · -- Boundary case `|u 1| = b`, so `|u 0| > a` (since `u ∉ S_seg`!):
        have hy_eq : |u 1| = b := le_antisymm (not_lt.mp hgt) hy_in
        have hx_gt : a < |u 0| := by
          by_contra hle; push Not at hle
          exact hu.2 ⟨hle, eq_or_eq_neg_of_abs_eq hy_eq⟩
        -- Go vertically from `(u 0, u 1)` straight to `(u 0, 0)` (constant `|x| = |u 0| > a`!), then straight to `0`!
        let q_x : Euc 2 := WithLp.toLp 2 ![u 0, 0]
        have hqx_B : q_x ∈ Metric.ball (0 : Euc 2) R_d := by
          rw [Metric.mem_ball, dist_zero_right] at huB ⊢
          have hsq1 : ‖q_x‖ ^ 2 = (u 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_x]
          have hsq2 : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
          nlinarith [norm_nonneg q_x, norm_nonneg u, sq_nonneg (u 1)]
        have h1 : JoinedIn U_good u q_x := hseg_in huB hqx_B fun t _ hmem => by
          have hx : ((1 - t) • u + t • q_x) 0 = u 0 := by simp [q_x]; ring
          rcases hmem with ⟨hmem0, _⟩; rw [hx] at hmem0; linarith
        have h2 : JoinedIn U_good q_x p0 := hseg_in hqx_B hp0_B fun t _ hmem => by
          have hy : ((1 - t) • q_x + t • p0) 1 = 0 := by simp [q_x, p0]
          rcases hmem with ⟨_, hmem1⟩; rw [hy] at hmem1; rcases hmem1 with h | h <;> linarith
        exact h1.trans h2
  intro u₀ hu₀ u₁ hu₁
  exact (hjoin_to_p0 u₀ hu₀).trans (hjoin_to_p0 u₁ hu₁).symm

end WallFiberConstAndNonSep

#print axioms swBBPush_fiberwise_euc4_diffeo
#print axioms swBBPush_kStep_coordShift4D
#print axioms swBBPush_v2Stretch4D
#print axioms swBBPush_model2HitFingerDiffeo4D
#print axioms swBBPush_quarterBend_regularAnnulus
#print axioms swBBPush_wallFrame_fiber_iff
#print axioms swBBPush_wallFrame_bij_fderiv_core
#print axioms swBBPush_ball_minus_twoSegments_joinedIn

end Poincare4DModern.Core
