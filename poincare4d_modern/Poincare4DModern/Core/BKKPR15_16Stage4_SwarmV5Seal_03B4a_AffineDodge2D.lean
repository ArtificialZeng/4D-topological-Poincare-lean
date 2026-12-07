import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_03B_SegmentDodging2D

/-!
# Swarm V5 Seal — Module 03B4a: Compactly Supported 2D Affine Segment-Dodging & Radial-Shrink Diffeomorphisms

Provides completely spec-independent 2D smooth diffeomorphism tools for Clause-6 M3.4 closure:
1. `swarmV5Seal_pos_det_of_compact_support_diffeo2D`: every `C^∞` diffeomorphism `χ : Euc 2 ≃ₜ Euc 2`
   agreeing with `id` outside a bounded ball is everywhere orientation-preserving (`0 < det Dχ`).
2. `swarmV5Seal_exists_radialExpand2D`: for `0 < ε < ρ < R`, builds `σ : Euc 2 ≃ₜ Euc 2` (`C^∞`,
   `σ.symm` `C^∞`), equal to `id` on `{R ≤ ‖u - c‖}`, equal to exact affine dilation
   `u ↦ c + (ρ / ε) • (u - c)` on `{‖u - c‖ ≤ ε}`, and mapping `{ε ≤ ‖u - c‖}` into `{ρ ≤ ‖y - c‖}`.
3. `swarmV5Seal_exists_transBump2D`: slicing `exists_slideBump4D_diffeo` at `v = 0` yields `η > 0`
   such that for all `‖w‖ ≤ η`, `ψ : Euc 2 ≃ₜ Euc 2` (`C^∞`, `ψ.symm` `C^∞`) satisfies exact pure
   translation `ψ u = u + w` on `{‖u - c‖ ≤ R / 2}` and `ψ u = u` on `{R ≤ ‖u - c‖}`.
4. `swarmV5Seal_exists_affineDodge_diffeo`: given finitely many pairwise-disjoint balls
   `ball (X j) (R j)`, inner radii `0 < ρ j < R j`, and finitely many affine lines `segs`, produces
   an orientation-preserving `C^∞` diffeomorphism `χ : Euc 2 ≃ₜ Euc 2`, new centers `q j`, and tiny
   radii `0 < ε j < ρ j` fixing `(⋃ j, ball (X j) (R j))ᶜ`, preserving each `ball (X j) (R j)`,
   being exact affine `u ↦ X j + (ρ j / ε j) • (u - q j)` on `closedBall (q j) (ε j)`, mapping
   `ball (X j) (R j) \ closedBall (q j) (ε j)` outside `closedBall (X j) (ρ j)`, and keeping EVERY
   `closedBall (q j) (ε j)` strictly disjoint from EVERY affine line `segs s`!
5. `swarmV5Seal_reparam_disc_2D`: precomposes a `CInfFramedDisc b` by a `C^∞` orientation-preserving
   2D diffeomorphism `χ` fixing `{1 / 2 ≤ ‖u‖}`, preserving `framing` range, boundary, regularity,
   outer equality, and oriented `manifoldTransverseSign4D` verbatim!

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section AffineDodge2D

/-- Every `C^∞` diffeomorphism `χ : Euc 2 ≃ₜ Euc 2` equal to `id` outside a bounded ball has
strictly positive Jacobian determinant everywhere on `Euc 2` (by connectedness of `Euc 2`). -/
theorem swarmV5Seal_pos_det_of_compact_support_diffeo2D
    (χ : Euc 2 ≃ₜ Euc 2) (hcd : ContDiff ℝ ∞ χ) (hinv : ContDiff ℝ ∞ χ.symm)
    {R : ℝ} (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → χ u = u) (z : Euc 2) :
    0 < LinearMap.det (fderiv ℝ χ z).toLinearMap := by
  let g : Euc 2 → ℝ := fun u => LinearMap.det (fderiv ℝ χ u).toLinearMap
  have hg_cont : Continuous g := by
    have hfd_cont : Continuous (fderiv ℝ (χ : Euc 2 → Euc 2)) :=
      hcd.continuous_fderiv (by simp)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hdet_eq : ∀ u : Euc 2, g u =
        (fderiv ℝ χ u (b 0)) 0 * (fderiv ℝ χ u (b 1)) 1 -
        (fderiv ℝ χ u (b 1)) 0 * (fderiv ℝ χ u (b 0)) 1 := fun u => by
      dsimp only [g]
      rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, b]
    have heval : ∀ (i j : Fin 2), Continuous (fun u : Euc 2 => (fderiv ℝ χ u (b i)) j) := fun i j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (b i)).continuous.comp hfd_cont)
    rw [show g = fun u => (fderiv ℝ χ u (b 0)) 0 * (fderiv ℝ χ u (b 1)) 1 -
        (fderiv ℝ χ u (b 1)) 0 * (fderiv ℝ χ u (b 0)) 1 from funext hdet_eq]
    exact ((heval 0 0).mul (heval 1 1)).sub ((heval 1 0).mul (heval 0 1))
  have hg_ne : ∀ u : Euc 2, g u ≠ 0 := fun u => by
    have hd1 := hcd.differentiable (by simp) u
    have hd2 := hinv.differentiable (by simp) (χ u)
    have hcomp : (fderiv ℝ χ.symm (χ u)).comp (fderiv ℝ χ u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h := (hd2.hasFDerivAt.comp u hd1.hasFDerivAt).fderiv
      have hid : (χ.symm : Euc 2 → Euc 2) ∘ χ = id := funext χ.symm_apply_apply
      rw [hid, fderiv_id] at h; exact h.symm
    have hinj : Function.Injective (fderiv ℝ χ u) := fun a b hab => by
      have := congrArg (fderiv ℝ χ.symm (χ u)) hab
      simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using this
    exact det_ne_zero_of_bijective_euc2 ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let u₀ : Euc 2 := WithLp.toLp 2 ![max R 0 + 2, 0]
  have hu₀_norm : R + 1 < ‖u₀‖ := by
    have hge : 0 ≤ max R 0 + 2 := by linarith [le_max_right R 0]
    have hsq : ‖u₀‖ ^ 2 = (max R 0 + 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u₀, sq_abs]
    have hnm : ‖u₀‖ = max R 0 + 2 := by nlinarith [norm_nonneg u₀]
    linarith [le_max_left R 0]
  have hg_u0 : g u₀ = 1 := by
    have hopen : IsOpen {u : Euc 2 | R < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hev : (χ : Euc 2 → Euc 2) =ᶠ[𝓝 u₀] id := by
      filter_upwards [hopen.mem_nhds (show R < ‖u₀‖ by linarith)] with u hu
      exact hfix u (le_of_lt hu)
    dsimp only [g]; rw [hev.fderiv_eq, fderiv_id]; simp
  by_contra hle; push Not at hle
  have hlt : g z < 0 := lt_of_le_of_ne hle (hg_ne z)
  let γ : ℝ → ℝ := fun t => g ((1 - t) • z + t • u₀)
  have hγ_cont : Continuous γ :=
    hg_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (γ 0) (γ 1) := by
    refine ⟨?_, ?_⟩
    · have : γ 0 = g z := by simp [γ]
      linarith
    · have : γ 1 = 1 := by simp [γ, hg_u0]
      linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hγ_cont.continuousOn h0_mem
  exact hg_ne _ ht

/-- **Exact Smooth Radial Expansion `σ : Euc 2 ≃ₜ Euc 2` inside `ball c R`**:
For `0 < ε < ρ < R`, `σ` is exact affine dilation `u ↦ c + (ρ / ε) • (u - c)` on `closedBall c ε`,
equals `id` on `{R ≤ ‖u - c‖}`, preserves `ball c R`, and satisfies `ε ≤ ‖u - c‖ → ρ ≤ ‖σ u - c‖`
and `ε < ‖u - c‖ → ρ < ‖σ u - c‖`. Constructed as the inverse of the monotone contraction
`v ↦ μ(‖v‖²) • v` (zero integrals; injectivity of `DF(v)` via `⟪w, DF(v) w⟫ = c₁‖w‖² + c₂⟪v,w⟫²`). -/
theorem swarmV5Seal_exists_radialExpand2D
    {c : Euc 2} {ε ρ R : ℝ} (hε : 0 < ε) (hερ : ε < ρ) (hρR : ρ < R) :
    ∃ σ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ u : Euc 2, ‖u - c‖ ≤ ε → σ u = c + (ρ / ε) • (u - c)) ∧
      (∀ u : Euc 2, R ≤ ‖u - c‖ → σ u = u ∧ σ.symm u = u) ∧
      (∀ u : Euc 2, u ∈ Metric.ball c R → σ u ∈ Metric.ball c R ∧ σ.symm u ∈ Metric.ball c R) ∧
      (∀ u : Euc 2, ε ≤ ‖u - c‖ → ρ ≤ ‖σ u - c‖) ∧
      (∀ u : Euc 2, ε < ‖u - c‖ → ρ < ‖σ u - c‖) := by
  have hρ : 0 < ρ := hε.trans hερ
  have hR : 0 < R := hρ.trans hρR
  let α : ℝ := ε / ρ
  have hα_pos : 0 < α := div_pos hε hρ
  have hα_lt1 : α < 1 := (div_lt_one hρ).mpr hερ
  have hden_pos : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
  let μ : ℝ → ℝ := fun s => α + (1 - α) * Real.smoothTransition ((s - ρ ^ 2) / (R ^ 2 - ρ ^ 2))
  have hμ_cd : ContDiff ℝ ∞ μ :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hμ_ge : ∀ s, α ≤ μ s := fun s => by
    dsimp only [μ]
    have := Real.smoothTransition.nonneg ((s - ρ ^ 2) / (R ^ 2 - ρ ^ 2))
    nlinarith
  have hμ_le : ∀ s, μ s ≤ 1 := fun s => by
    dsimp only [μ]
    have := Real.smoothTransition.le_one ((s - ρ ^ 2) / (R ^ 2 - ρ ^ 2))
    nlinarith
  have hμ_pos : ∀ s, 0 < μ s := fun s => hα_pos.trans_le (hμ_ge s)
  have hμ_mono : Monotone μ := fun s₁ s₂ hs => by
    dsimp only [μ]
    have hst := monotone_smoothTransition
      (div_le_div_of_nonneg_right (sub_le_sub_right hs (ρ ^ 2)) hden_pos.le)
    nlinarith
  have hμ_in : ∀ s, s ≤ ρ ^ 2 → μ s = α := fun s hs => by
    dsimp only [μ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le)]
    ring
  have hμ_out : ∀ s, R ^ 2 ≤ s → μ s = 1 := fun s hs => by
    dsimp only [μ]
    have hge1 : (1 : ℝ) ≤ (s - ρ ^ 2) / (R ^ 2 - ρ ^ 2) := by
      rw [one_le_div hden_pos]; linarith
    rw [Real.smoothTransition.one_of_one_le hge1]; ring
  have hμ_deriv_nn : ∀ s, 0 ≤ deriv μ s := fun s => hμ_mono.deriv_nonneg
  let F : Euc 2 → Euc 2 := fun v => μ (‖v‖ ^ 2) • v
  have hF_cd : ContDiff ℝ ∞ F :=
    (hμ_cd.comp (contDiff_id.norm_sq ℝ)).smul contDiff_id
  have hF_norm : ∀ v : Euc 2, ‖F v‖ = ‖v‖ * μ (‖v‖ ^ 2) := fun v => by
    dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg (hμ_pos _).le, mul_comm]
  have hF_in : ∀ v : Euc 2, ‖v‖ ≤ ρ → F v = α • v := fun v hv => by
    dsimp only [F]; rw [hμ_in (‖v‖ ^ 2) (by nlinarith [norm_nonneg v])]
  have hF_out : ∀ v : Euc 2, R ≤ ‖v‖ → F v = v := fun v hv => by
    dsimp only [F]; rw [hμ_out (‖v‖ ^ 2) (by nlinarith [norm_nonneg v]), one_smul]
  let g : ℝ → ℝ := fun t => t * μ (t ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.mul (hμ_cd.continuous.comp (continuous_pow 2))
  have hg_smono : StrictMonoOn g (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt => by
    dsimp only [g]
    have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [Set.mem_Ici.mp ht₁]
    have h1 : t₁ * μ (t₁ ^ 2) < t₂ * μ (t₁ ^ 2) := mul_lt_mul_of_pos_right hlt (hμ_pos _)
    have h2 : t₂ * μ (t₁ ^ 2) ≤ t₂ * μ (t₂ ^ 2) :=
      mul_le_mul_of_nonneg_left (hμ_mono hsq) (Set.mem_Ici.mp ht₂)
    exact h1.trans_le h2
  have hF_inj : Function.Injective F := fun v₁ v₂ h => by
    have hn : g ‖v₁‖ = g ‖v₂‖ := by
      dsimp only [g]; rw [← hF_norm v₁, ← hF_norm v₂, h]
    have hneq : ‖v₁‖ = ‖v₂‖ := hg_smono.injOn (norm_nonneg v₁) (norm_nonneg v₂) hn
    dsimp only [F] at h; rw [hneq] at h
    exact smul_right_injective (Euc 2) (hμ_pos _).ne' h
  have hF_surj : Function.Surjective F := fun w => by
    by_cases hw : w = 0
    · subst hw; exact ⟨0, by simp [F]⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let M₀ : ℝ := max ‖w‖ R
      have hM0_nn : 0 ≤ M₀ := le_trans hwn.le (le_max_left _ _)
      have hM0_g : g M₀ = M₀ := by
        dsimp only [g]
        rw [hμ_out (M₀ ^ 2) (by nlinarith [le_max_right ‖w‖ R]), mul_one]
      have hmem : ‖w‖ ∈ Set.Icc (g 0) (g M₀) := by
        rw [show g 0 = 0 by simp [g], hM0_g]; exact ⟨hwn.le, le_max_left _ _⟩
      obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc hM0_nn hg_cont.continuousOn hmem
      have ht_nn : 0 ≤ t := ht_Icc.1
      let v : Euc 2 := (t / ‖w‖) • w
      have hv_norm : ‖v‖ = t := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_nn hwn.le),
          div_mul_cancel₀ _ hwn.ne']
      refine ⟨v, ?_⟩
      dsimp only [F, v]
      rw [show ‖(t / ‖w‖) • w‖ = t from hv_norm, smul_smul]
      have hcoef : μ (t ^ 2) * (t / ‖w‖) = 1 := by
        field_simp [hwn.ne']; linarith [show t * μ (t ^ 2) = ‖w‖ from hgt]
      rw [hcoef, one_smul]
  have hF_bij_fd : ∀ v : Euc 2, Function.Bijective (fderiv ℝ F v) := fun v => by
    have hnsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
      have h : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2)
          ((fderivInnerCLM ℝ (v, v)).comp
            ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2)))) v := by
        simpa only [id_eq, real_inner_self_eq_norm_sq] using
          (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)
      exact h.congr_fderiv (by ext w; simp [fderivInnerCLM_apply, real_inner_comm, two_smul])
    have hμ_d : HasDerivAt μ (deriv μ (‖v‖ ^ 2)) (‖v‖ ^ 2) :=
      (hμ_cd.differentiable (by simp) _).hasDerivAt
    have hscal_fd : HasFDerivAt (fun x : Euc 2 => μ (‖x‖ ^ 2))
        (deriv μ (‖v‖ ^ 2) • ((2 : ℝ) • innerSL ℝ v)) v := by
      have hc := hμ_d.hasFDerivAt.comp v hnsq_fd
      exact hc.congr_fderiv (by ext w; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)
    have hF_fd : HasFDerivAt F
        (μ (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
          (deriv μ (‖v‖ ^ 2) • ((2 : ℝ) • innerSL ℝ v)).smulRight v) v :=
      hscal_fd.smul (hasFDerivAt_id (𝕜 := ℝ) v)
    rw [hF_fd.fderiv]
    have hinj : Function.Injective (μ (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
        (deriv μ (‖v‖ ^ 2) • ((2 : ℝ) • innerSL ℝ v)).smulRight v) := by
      intro w₁ w₂ hEq
      have h0 : (μ (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
          (deriv μ (‖v‖ ^ 2) • ((2 : ℝ) • innerSL ℝ v)).smulRight v) (w₁ - w₂) = 0 := by
        rw [map_sub, hEq, sub_self]
      set d := w₁ - w₂
      have hinner : inner ℝ d (μ (‖v‖ ^ 2) • d + (deriv μ (‖v‖ ^ 2) * (2 * inner ℝ v d)) • v) = 0 := by
        have hd0 : μ (‖v‖ ^ 2) • d + (deriv μ (‖v‖ ^ 2) * (2 * inner ℝ v d)) • v = 0 := by
          have hi : (innerSL ℝ v) d = inner ℝ v d := rfl
          simpa [add_apply, ContinuousLinearMap.smulRight_apply, hi, mul_assoc] using h0
        rw [hd0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      have hcomm : inner ℝ v d = inner ℝ d v := real_inner_comm d v
      rw [hcomm] at hinner
      have hterm1 : 0 ≤ deriv μ (‖v‖ ^ 2) * (2 * inner ℝ d v) * inner ℝ d v := by
        have : deriv μ (‖v‖ ^ 2) * (2 * inner ℝ d v) * inner ℝ d v =
            2 * deriv μ (‖v‖ ^ 2) * (inner ℝ d v) ^ 2 := by ring
        rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) (hμ_deriv_nn _)) (sq_nonneg _)
      have hnorm0 : ‖d‖ ^ 2 = 0 := by
        nlinarith [hμ_pos (‖v‖ ^ 2), sq_nonneg ‖d‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have he_symm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    let v : Euc 2 := e.symm w
    have hFv : F v = w := e.apply_symm_apply w
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ F v)
        (LinearMap.ker_eq_bot.mpr (hF_bij_fd v).1)
        (LinearMap.range_eq_top.mpr (hF_bij_fd v).2)
    have hstrict : HasStrictFDerivAt F (L : Euc 2 →L[ℝ] Euc 2) v :=
      (hF_cd.contDiffAt (x := v)).hasStrictFDerivAt (by simp)
    have hloc_cd : ContDiffAt ℝ ∞
        ((hF_cd.contDiffAt (x := v)).localInverse hstrict.hasFDerivAt (by simp)) w := by
      rw [← hFv]; exact (hF_cd.contDiffAt (x := v)).to_localInverse hstrict.hasFDerivAt (by simp)
    have hev : e.symm =ᶠ[𝓝 w]
        (hF_cd.contDiffAt (x := v)).localInverse hstrict.hasFDerivAt (by simp) := by
      have hri := ((hF_cd.contDiffAt (x := v)).hasStrictFDerivAt' hstrict.hasFDerivAt (by simp)).eventually_right_inverse
      filter_upwards [hFv ▸ hri] with y hy
      exact hF_inj ((e.apply_symm_apply y).trans hy.symm)
    exact hloc_cd.congr_of_eventuallyEq hev
  let σ : Euc 2 ≃ₜ Euc 2 := {
    toFun := fun u => c + e.symm (u - c)
    invFun := fun y => c + F (y - c)
    left_inv := fun u => by
      change c + F (c + e.symm (u - c) - c) = u
      rw [add_sub_cancel_left]; exact by rw [show F (e.symm (u - c)) = u - c from e.apply_symm_apply (u - c), add_sub_cancel]
    right_inv := fun y => by
      change c + e.symm (c + F (y - c) - c) = y
      rw [add_sub_cancel_left, show e.symm (F (y - c)) = y - c from e.symm_apply_apply (y - c), add_sub_cancel]
    continuous_toFun := continuous_const.add (he_symm_cd.continuous.comp (continuous_id.sub continuous_const))
    continuous_invFun := continuous_const.add (hF_cd.continuous.comp (continuous_id.sub continuous_const)) }
  have hσ_out : ∀ u : Euc 2, R ≤ ‖u - c‖ → σ u = u ∧ σ.symm u = u := fun u hu => by
    have hFu : F (u - c) = u - c := hF_out (u - c) hu
    have hinv_u : e.symm (u - c) = u - c := hF_inj ((e.apply_symm_apply _).trans hFu.symm)
    exact ⟨by change c + e.symm (u - c) = u; rw [hinv_u, add_sub_cancel],
           by change c + F (u - c) = u; rw [hFu, add_sub_cancel]⟩
  refine ⟨σ,
    contDiff_const.add (he_symm_cd.comp (contDiff_id.sub contDiff_const)),
    contDiff_const.add (hF_cd.comp (contDiff_id.sub contDiff_const)),
    fun u hu => ?_, hσ_out, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have hnm : ‖(ρ / ε) • (u - c)‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hε.le)]
      calc (ρ / ε) * ‖u - c‖ ≤ (ρ / ε) * ε := mul_le_mul_of_nonneg_left hu (div_nonneg hρ.le hε.le)
        _ = ρ := div_mul_cancel₀ ρ hε.ne'
    have hFval : F ((ρ / ε) • (u - c)) = u - c := by
      rw [hF_in _ hnm, smul_smul]; dsimp only [α]
      rw [show (ε / ρ) * (ρ / ε) = 1 by field_simp [hε.ne', hρ.ne'], one_smul]
    change c + e.symm (u - c) = c + (ρ / ε) • (u - c)
    congr 1; exact hF_inj ((e.apply_symm_apply _).trans hFval.symm)
  · constructor <;> by_contra hnot <;> rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    · have h1 := (hσ_out (σ u) hnot).2; rw [σ.symm_apply_apply] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← h1] at hnot; linarith
    · have h1 := (hσ_out (σ.symm u) hnot).1; rw [σ.apply_symm_apply] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← h1] at hnot; linarith
  · by_contra hlt; push Not at hlt
    have h1 : F (σ u - c) = u - c := by
      change F (c + e.symm (u - c) - c) = u - c; rw [add_sub_cancel_left]; exact e.apply_symm_apply _
    have h2 := hF_in (σ u - c) hlt.le
    rw [h1] at h2
    have hnm : ‖u - c‖ = α * ‖σ u - c‖ := by
      rw [h2, norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hlt' : α * ‖σ u - c‖ < α * ρ := mul_lt_mul_of_pos_left hlt hα_pos
    have hαρ : α * ρ = ε := div_mul_cancel₀ ε hρ.ne'
    linarith
  · by_contra hle; push Not at hle
    have h1 : F (σ u - c) = u - c := by
      change F (c + e.symm (u - c) - c) = u - c; rw [add_sub_cancel_left]; exact e.apply_symm_apply _
    have h2 := hF_in (σ u - c) hle
    rw [h1] at h2
    have hnm : ‖u - c‖ = α * ‖σ u - c‖ := by
      rw [h2, norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hle' : α * ‖σ u - c‖ ≤ α * ρ := mul_le_mul_of_nonneg_left hle hα_pos.le
    have hαρ : α * ρ = ε := div_mul_cancel₀ ε hρ.ne'
    linarith

/-- **1-Step Pure-Translation-on-Half-Ball 2D Bump Diffeomorphism**:
Slicing `exists_slideBump4D_diffeo` at `v = 0` yields `η > 0` such that for any `‖w‖ ≤ η`,
`ψ : Euc 2 ≃ₜ Euc 2` is exact pure translation `u ↦ u + w` on `closedBall c (R / 2)` and equals
`id` outside `ball c R` (indeed on `{3/4 * R ≤ ‖u - c‖}`). -/
theorem swarmV5Seal_exists_transBump2D (c : Euc 2) {R : ℝ} (hR : 0 < R) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : Euc 2, ‖w‖ ≤ η →
      ∃ ψ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
        (∀ u : Euc 2, ‖u - c‖ ≤ R / 2 → ψ u = u + w) ∧
        (∀ u : Euc 2, R ≤ ‖u - c‖ → ψ u = u ∧ ψ.symm u = u) ∧
        (∀ u : Euc 2, u ∈ Metric.ball c R → ψ u ∈ Metric.ball c R ∧ ψ.symm u ∈ Metric.ball c R) := by
  obtain ⟨η, hη_pos, hspec⟩ := exists_slideBump4D_diffeo c hR
  refine ⟨η, hη_pos, fun w hw => ?_⟩
  obtain ⟨Φ, _, hΦ_cd, hΦinv_cd, hΦ_snd, hΦ_sl, hΦ_out⟩ := hspec zero_lt_one w hw
  let i0 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
  have hi0_cd : ContDiff ℝ ∞ i0 := euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  let fwd : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ (i0 u))
  let bwd : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.symm (i0 u))
  have hΦ_i0 : ∀ u, Φ (i0 u) = i0 (fwd u) := fun u => by
    have hs : (euc4ToEuc2Prod (Φ (i0 u))).2 = 0 := by
      change euc4SndCLM (Φ (i0 u)) = 0
      rw [(hΦ_snd (i0 u)).1]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    calc Φ (i0 u) = euc2ProdToEuc4 (euc4ToEuc2Prod (Φ (i0 u))) := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (fwd u, 0) := by congr 1; exact Prod.ext rfl hs
  have hΦinv_i0 : ∀ u, Φ.symm (i0 u) = i0 (bwd u) := fun u => by
    have hs : (euc4ToEuc2Prod (Φ.symm (i0 u))).2 = 0 := by
      change euc4SndCLM (Φ.symm (i0 u)) = 0
      rw [(hΦ_snd (i0 u)).2]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    calc Φ.symm (i0 u) = euc2ProdToEuc4 (euc4ToEuc2Prod (Φ.symm (i0 u))) := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (bwd u, 0) := by congr 1; exact Prod.ext rfl hs
  have hfwd_cd : ContDiff ℝ ∞ fwd := euc4FstCLM.contDiff.comp (hΦ_cd.comp hi0_cd)
  have hbwd_cd : ContDiff ℝ ∞ bwd := euc4FstCLM.contDiff.comp (hΦinv_cd.comp hi0_cd)
  let ψ : Euc 2 ≃ₜ Euc 2 := {
    toFun := fwd
    invFun := bwd
    left_inv := fun u => by
      dsimp only [bwd]; rw [← hΦ_i0 u, Φ.symm_apply_apply]
      exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    right_inv := fun u => by
      dsimp only [fwd]; rw [← hΦinv_i0 u, Φ.apply_symm_apply]
      exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    continuous_toFun := hfwd_cd.continuous
    continuous_invFun := hbwd_cd.continuous }
  have hout : ∀ u : Euc 2, R ≤ ‖u - c‖ → ψ u = u ∧ ψ.symm u = u := fun u hu => by
    have ho := hΦ_out u 0 (Or.inl (by linarith))
    exact ⟨by change euc4FstCLM (Φ (euc2ProdToEuc4 (u, 0))) = u
              rw [ho.1]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _),
           by change euc4FstCLM (Φ.symm (euc2ProdToEuc4 (u, 0))) = u
              rw [ho.2]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)⟩
  refine ⟨ψ, hfwd_cd, hbwd_cd, fun u hu => ?_, hout, fun u hu => ?_⟩
  · change euc4FstCLM (Φ (euc2ProdToEuc4 (u, 0))) = u + w
    rw [hΦ_sl u 0 (by norm_num)]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (bumpShift2D c w R u, 0)) = bumpShift2D c w R u :=
      congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    rw [h1]; unfold bumpShift2D
    rw [radialBump2D_one_of_le hR hu, one_smul]
  · constructor <;> by_contra hnot <;> rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    · have h1 := (hout (ψ u) hnot).2; rw [ψ.symm_apply_apply] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← h1] at hnot; linarith
    · have h1 := (hout (ψ.symm u) hnot).1; rw [ψ.apply_symm_apply] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← h1] at hnot; linarith

private lemma swarmV5Seal_isClosed_affineLine (a b : Euc 2) :
    IsClosed {y : Euc 2 | ∃ t : ℝ, y = (1 - t) • a + t • b} := by
  by_cases hab : a = b
  · subst hab
    have hEq : {y : Euc 2 | ∃ t : ℝ, y = (1 - t) • a + t • a} = {a} := by
      ext y; constructor
      · rintro ⟨t, rfl⟩; rw [← add_smul]; simp
      · rintro rfl; exact ⟨0, by simp⟩
    rw [hEq]; exact isClosed_singleton
  · let d : Euc 2 := b - a
    have hEq : {y : Euc 2 | ∃ t : ℝ, y = (1 - t) • a + t • b} =
        {y : Euc 2 | d 0 * (y 1 - a 1) - d 1 * (y 0 - a 0) = 0} := by
      ext y; constructor
      · rintro ⟨t, rfl⟩
        show d 0 * (((1 - t) • a + t • b) 1 - a 1) - d 1 * (((1 - t) • a + t • b) 0 - a 0) = 0
        have hd0 : d 0 = b 0 - a 0 := rfl
        have hd1 : d 1 = b 1 - a 1 := rfl
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd0, hd1]; ring
      · intro h
        by_cases h0 : d 0 ≠ 0
        · refine ⟨(y 0 - a 0) / d 0, ?_⟩
          ext i; fin_cases i
          · change y 0 = (1 - (y 0 - a 0) / d 0) * a 0 + ((y 0 - a 0) / d 0) * b 0
            have hd0 : d 0 = b 0 - a 0 := rfl
            field_simp [h0]; rw [hd0]; ring
          · change y 1 = (1 - (y 0 - a 0) / d 0) * a 1 + ((y 0 - a 0) / d 0) * b 1
            have hd0 : d 0 = b 0 - a 0 := rfl
            have hd1 : d 1 = b 1 - a 1 := rfl
            have h' : (b 0 - a 0) * (y 1 - a 1) = (b 1 - a 1) * (y 0 - a 0) := by
              rw [← hd0, ← hd1]; linarith [show d 0 * (y 1 - a 1) - d 1 * (y 0 - a 0) = 0 from h]
            field_simp [h0]; rw [hd0]; linear_combination h'
        · push Not at h0
          have h1 : d 1 ≠ 0 := by
            intro h1; apply hab; ext i; fin_cases i
            · exact (sub_eq_zero.mp h0).symm
            · exact (sub_eq_zero.mp h1).symm
          refine ⟨(y 1 - a 1) / d 1, ?_⟩
          ext i; fin_cases i
          · change y 0 = (1 - (y 1 - a 1) / d 1) * a 0 + ((y 1 - a 1) / d 1) * b 0
            have hba0 : b 0 = a 0 := sub_eq_zero.mp h0
            have hy0 : y 0 = a 0 := by
              have : -d 1 * (y 0 - a 0) = 0 := by
                have hh : d 0 * (y 1 - a 1) - d 1 * (y 0 - a 0) = 0 := h
                rw [h0, zero_mul, zero_sub] at hh; linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h1))
            rw [hba0, hy0]; ring
          · change y 1 = (1 - (y 1 - a 1) / d 1) * a 1 + ((y 1 - a 1) / d 1) * b 1
            have hd1 : d 1 = b 1 - a 1 := rfl
            field_simp [h1]; rw [hd1]; ring
    rw [hEq]
    exact isClosed_eq
      ((continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const)).sub
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub continuous_const)))
      continuous_const

/-- **Global Multi-Ball Orientation-Preserving 2D Affine Segment-Dodging Diffeomorphism**:
Simultaneously moves and shrinks each of finitely many inner piping discs `closedBall (X j) (ρ j)`
inside pairwise-disjoint balls `ball (X j) (R j)` onto tiny discs `closedBall (q j) (ε j)` so that:
- `χ` is an exact affine dilation+translation `u ↦ X j + (ρ j / ε j) • (u - q j)` on `closedBall (q j) (ε j)`;
- every affine line `segs s` is strictly disjoint from every `closedBall (q j) (ε j)`;
- `χ` fixes `(⋃ j, ball (X j) (R j))ᶜ` pointwise, preserves each `ball (X j) (R j)`, and has
  `0 < det(fderiv ℝ χ z)` everywhere on `Euc 2`! -/
theorem swarmV5Seal_exists_affineDodge_diffeo
    {m N : ℕ} (X : Fin m → Euc 2) (ρ R : Fin m → ℝ)
    (hρ_pos : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j < R j)
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (Metric.ball (X j₁) (R j₁)) (Metric.ball (X j₂) (R j₂)))
    (segs : Fin N → Euc 2 × Euc 2) :
    ∃ (χ : Euc 2 ≃ₜ Euc 2) (q : Fin m → Euc 2) (ε : Fin m → ℝ),
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ χ.symm ∧
      (∀ z : Euc 2, 0 < LinearMap.det (fderiv ℝ χ z).toLinearMap) ∧
      (∀ j, 0 < ε j ∧ ε j < ρ j) ∧
      (∀ j, Metric.closedBall (q j) (ε j) ⊆ Metric.ball (X j) (R j)) ∧
      (∀ u : Euc 2, (∀ j, R j ≤ ‖u - X j‖) → χ u = u ∧ χ.symm u = u) ∧
      (∀ j (u : Euc 2), u ∈ Metric.ball (X j) (R j) →
        χ u ∈ Metric.ball (X j) (R j) ∧ χ.symm u ∈ Metric.ball (X j) (R j)) ∧
      (∀ j (u : Euc 2), ‖u - q j‖ ≤ ε j → χ u = X j + (ρ j / ε j) • (u - q j)) ∧
      (∀ j (u : Euc 2), u ∈ Metric.ball (X j) (R j) → ε j ≤ ‖u - q j‖ → ρ j ≤ ‖χ u - X j‖) ∧
      (∀ j (u : Euc 2), u ∈ Metric.ball (X j) (R j) → ε j < ‖u - q j‖ → ρ j < ‖χ u - X j‖) ∧
      (∀ j (s : Fin N) (t : ℝ),
        (1 - t) • (segs s).1 + t • (segs s).2 ∉ Metric.closedBall (q j) (ε j)) := by
  classical
  let L_all : Set (Euc 2) := ⋃ s : Fin N, {y : Euc 2 | ∃ t : ℝ, y = (1 - t) • (segs s).1 + t • (segs s).2}
  have hL_cl : IsClosed L_all :=
    isClosed_iUnion_of_finite fun s => swarmV5Seal_isClosed_affineLine (segs s).1 (segs s).2
  have hOne : ∀ j : Fin m,
      ∃ (χj : Euc 2 ≃ₜ Euc 2) (qj : Euc 2) (εj : ℝ),
        ContDiff ℝ ∞ χj ∧ ContDiff ℝ ∞ χj.symm ∧
        0 < εj ∧ εj < ρ j ∧
        Metric.closedBall qj εj ⊆ Metric.ball (X j) (R j) ∧
        (∀ u, R j ≤ ‖u - X j‖ → χj u = u ∧ χj.symm u = u) ∧
        (∀ u, u ∈ Metric.ball (X j) (R j) → χj u ∈ Metric.ball (X j) (R j) ∧ χj.symm u ∈ Metric.ball (X j) (R j)) ∧
        (∀ u, ‖u - qj‖ ≤ εj → χj u = X j + (ρ j / εj) • (u - qj)) ∧
        (∀ u, εj ≤ ‖u - qj‖ → ρ j ≤ ‖χj u - X j‖) ∧
        (∀ u, εj < ‖u - qj‖ → ρ j < ‖χj u - X j‖) ∧
        Disjoint (Metric.closedBall qj εj) L_all := by
    intro j
    have hRj : 0 < R j := (hρ_pos j).trans (hρR j)
    obtain ⟨η, hη_pos, htrans⟩ := swarmV5Seal_exists_transBump2D (X j) hRj
    let r_pick : ℝ := min η (R j / 4)
    have hrp_pos : 0 < r_pick := lt_min hη_pos (by positivity)
    obtain ⟨qj, hqj_ball, hqj_av⟩ := swarmV5FinalM3_exists_point_avoid_finite_segments hrp_pos segs
    have hqj_notL : qj ∉ L_all := by
      rintro hy; obtain ⟨s, t, ht⟩ := Set.mem_iUnion.mp hy
      exact hqj_av s t ht
    have hw_le : ‖X j - qj‖ ≤ η := by
      have h1 : ‖qj - X j‖ < r_pick := by simpa [Metric.mem_ball, dist_eq_norm] using hqj_ball
      rw [norm_sub_rev]; exact h1.le.trans (min_le_left _ _)
    have hqX_lt : ‖qj - X j‖ < R j / 4 := by
      have h1 : ‖qj - X j‖ < r_pick := by simpa [Metric.mem_ball, dist_eq_norm] using hqj_ball
      exact h1.trans_le (min_le_right _ _)
    obtain ⟨ψ, hψ_cd, hψinv_cd, hψ_tr, hψ_out, hψ_ball⟩ := htrans (X j - qj) hw_le
    have hψ_at_q : ψ qj = X j := by
      rw [hψ_tr qj (by linarith), add_sub_cancel]
    have hdL_pos : 0 < if L_all.Nonempty then Metric.infDist qj L_all else 1 := by
      split_ifs with hne
      · exact (hL_cl.notMem_iff_infDist_pos hne).mp hqj_notL
      · exact zero_lt_one
    -- Ensure `ψ.symm (closedBall (X j) εj) ⊆ ball qj r_safe` via continuity of `ψ.symm` at `X j`!
    let r_safe : ℝ := min (R j / 4) ((if L_all.Nonempty then Metric.infDist qj L_all else 1) / 2)
    have hrs_pos : 0 < r_safe := lt_min (by positivity) (half_pos hdL_pos)
    -- Wait: on `closedBall qj (R j / 4)`, `ψ u = u + (X j - qj)`, so `ψ '' closedBall qj εj = closedBall (X j) εj`
    -- for ANY `0 < εj ≤ R j / 4`! And since `ψ` is bijective, `‖u - qj‖ ≥ εj ↔ ‖ψ u - X j‖ ≥ εj`!
    let εj : ℝ := min (ρ j / 2) r_safe
    have hεj_pos : 0 < εj := lt_min (half_pos (hρ_pos j)) hrs_pos
    have hεj_lt_ρ : εj < ρ j := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hρ_pos j))
    have hεj_le_R4 : εj ≤ R j / 4 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨σ, hσ_cd, hσinv_cd, hσ_in, hσ_out, hσ_ball, hσ_ge, hσ_gt⟩ :=
      swarmV5Seal_exists_radialExpand2D (c := X j) hεj_pos hεj_lt_ρ (hρR j)
    let χj : Euc 2 ≃ₜ Euc 2 := ψ.trans σ
    have hψ_on_ε : ∀ u, ‖u - qj‖ ≤ εj → ψ u = X j + (u - qj) := fun u hu => by
      have huX : ‖u - X j‖ ≤ R j / 2 := by
        have htri : ‖u - X j‖ ≤ ‖u - qj‖ + ‖qj - X j‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (u - qj) (qj - X j)
        linarith
      rw [hψ_tr u huX]; abel
    have hψ_ge_iff : ∀ u, εj ≤ ‖u - qj‖ → εj ≤ ‖ψ u - X j‖ := fun u hu => by
      by_contra hlt; push Not at hlt
      let u' : Euc 2 := qj + (ψ u - X j)
      have hu'_le : ‖u' - qj‖ ≤ εj := by simpa [u'] using hlt.le
      have hψu' : ψ u' = ψ u := by rw [hψ_on_ε u' hu'_le]; simp [u']
      have heq : u' = u := ψ.injective hψu'
      rw [← heq] at hu; simp [u'] at hu; linarith
    have hψ_gt_iff : ∀ u, εj < ‖u - qj‖ → εj < ‖ψ u - X j‖ := fun u hu => by
      by_contra hle; push Not at hle
      let u' : Euc 2 := qj + (ψ u - X j)
      have hu'_le : ‖u' - qj‖ ≤ εj := by simpa [u'] using hle
      have hψu' : ψ u' = ψ u := by rw [hψ_on_ε u' hu'_le]; simp [u']
      have heq : u' = u := ψ.injective hψu'
      rw [← heq] at hu; simp [u'] at hu; linarith
    refine ⟨χj, qj, εj, hσ_cd.comp hψ_cd, hψinv_cd.comp hσinv_cd, hεj_pos, hεj_lt_ρ,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu => hσ_ge (ψ u) (hψ_ge_iff u hu),
      fun u hu => hσ_gt (ψ u) (hψ_gt_iff u hu), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have huq : ‖u - qj‖ ≤ εj := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have htri : ‖u - X j‖ ≤ ‖u - qj‖ + ‖qj - X j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - qj) (qj - X j)
      linarith
    · exact ⟨by change σ (ψ u) = u; rw [(hψ_out u hu).1, (hσ_out u hu).1],
             by change ψ.symm (σ.symm u) = u; rw [(hσ_out u hu).2, (hψ_out u hu).2]⟩
    · exact ⟨(hσ_ball (ψ u) (hψ_ball u hu).1).1, (hψ_ball (σ.symm u) (hσ_ball u hu).2).2⟩
    · change σ (ψ u) = _
      rw [hψ_on_ε u hu, hσ_in _ (by simpa using hu), add_sub_cancel_left]
    · rw [Set.disjoint_left]; intro z hz hzL
      have hne : L_all.Nonempty := ⟨z, hzL⟩
      have hdz : dist qj z ≤ εj := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      have hε_lt : εj < Metric.infDist qj L_all := by
        have h1 : εj ≤ (if L_all.Nonempty then Metric.infDist qj L_all else 1) / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        simp only [hne, ↓reduceIte] at h1 hdL_pos
        linarith
      linarith [Metric.infDist_le_dist_of_mem hzL (x := qj)]
  choose χf q ε hχf_cd hχfi_cd hε_pos hε_lt hcb_sub hχf_out hχf_ball hχf_aff hχf_ge hχf_gt hcb_disj using hOne
  -- Compose the pairwise-disjoint single-ball diffeomorphisms `χf j`.
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ Φ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ u, (∀ j : Fin m, j.1 < k → R j ≤ ‖u - X j‖) → Φ u = u ∧ Φ.symm u = u) ∧
        (∀ j : Fin m, j.1 < k → ∀ u ∈ Metric.ball (X j) (R j),
          Φ u = χf j u ∧ Φ.symm u = (χf j).symm u) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ, hΦ_cd, hΦi_cd, hΦ_out, hΦ_on⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin m := ⟨k, hk⟩
      have hdisj_k : ∀ (j : Fin m), j.1 < k → ∀ u ∈ Metric.ball (X j) (R j), R jk ≤ ‖u - X jk‖ := by
        intro j hj u hu; by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (hdisj (show j ≠ jk from fun h => by
          have : j.1 = k := congrArg Fin.val h; omega))
          hu (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      have hdisj_k' : ∀ u ∈ Metric.ball (X jk) (R jk), ∀ (j : Fin m), j.1 < k → R j ≤ ‖u - X j‖ := by
        intro u hu j hj; by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (hdisj (show jk ≠ j from fun h => by
          have : k = j.1 := congrArg Fin.val h; omega))
          hu (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      refine ⟨Φ.trans (χf jk), (hχf_cd jk).comp hΦ_cd, hΦi_cd.comp (hχfi_cd jk),
        fun u hu => ?_, fun j hj u hu => ?_⟩
      · have h1 := hΦ_out u (fun j hj => hu j (Nat.lt_succ_of_lt hj))
        have h2 := hχf_out jk u (hu jk (Nat.lt_succ_self k))
        exact ⟨by change χf jk (Φ u) = u; rw [h1.1, h2.1],
               by change Φ.symm ((χf jk).symm u) = u; rw [h2.2, h1.2]⟩
      · by_cases hjk : j.1 = k
        · have heq : j = jk := Fin.ext hjk
          rw [heq] at hu ⊢
          have h1 := hΦ_out u (hdisj_k' u hu)
          have h2 := hΦ_out ((χf jk).symm u) (hdisj_k' _ (hχf_ball jk u hu).2)
          exact ⟨by change χf jk (Φ u) = _; rw [h1.1],
                 by change Φ.symm ((χf jk).symm u) = _; exact h2.2⟩
        · have hlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          have h1 := hΦ_on j hlt u hu
          have h2 := hχf_out jk (χf j u) (hdisj_k j hlt _ (hχf_ball j u hu).1)
          have h3 := hχf_out jk u (hdisj_k j hlt u hu)
          exact ⟨by change χf jk (Φ u) = _; rw [h1.1, h2.1],
                 by change Φ.symm ((χf jk).symm u) = _; rw [h3.2, h1.2]⟩
  obtain ⟨χ, hχ_cd, hχi_cd, hχ_out, hχ_on⟩ := hind m le_rfl
  let R_big : ℝ := Finset.univ.fold max 1 fun j : Fin m => ‖X j‖ + R j + 1
  have hχ_fix_big : ∀ u : Euc 2, R_big ≤ ‖u‖ → χ u = u := fun u hu =>
    (hχ_out u fun j _ => by
      have hle : ‖X j‖ + R j + 1 ≤ R_big := by
        have hmem : ∀ (s : Finset (Fin m)), j ∈ s →
            ‖X j‖ + R j + 1 ≤ s.fold max 1 (fun i => ‖X i‖ + R i + 1) := fun s => by
          induction s using Finset.induction_on with
          | empty => intro h; exact (Finset.notMem_empty _ h).elim
          | insert a s ha ih =>
            intro h; rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp h with rfl | hs
            · exact le_max_left _ _
            · exact (ih hs).trans (le_max_right _ _)
        exact hmem Finset.univ (Finset.mem_univ j)
      have htri : ‖u‖ ≤ ‖u - X j‖ + ‖X j‖ := by
        simpa [sub_add_cancel] using norm_add_le (u - X j) (X j)
      linarith).1
  refine ⟨χ, q, ε, hχ_cd, hχi_cd,
    swarmV5Seal_pos_det_of_compact_support_diffeo2D χ hχ_cd hχi_cd hχ_fix_big,
    fun j => ⟨hε_pos j, hε_lt j⟩, hcb_sub,
    fun u hu => hχ_out u fun j _ => hu j,
    fun j u hu => by
      rw [(hχ_on j j.2 u hu).1, (hχ_on j j.2 u hu).2]; exact hχf_ball j u hu,
    fun j u hu => by
      have hub : u ∈ Metric.ball (X j) (R j) := hcb_sub j (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      rw [(hχ_on j j.2 u hub).1]; exact hχf_aff j u hu,
    fun j u hu hge => by rw [(hχ_on j j.2 u hu).1]; exact hχf_ge j u hge,
    fun j u hu hgt => by rw [(hχ_on j j.2 u hu).1]; exact hχf_gt j u hgt,
    fun j s t hmem => Set.disjoint_left.mp (hcb_disj j) hmem (Set.mem_iUnion.mpr ⟨s, t, rfl⟩)⟩

/-- Precompose a `CInfFramedDisc b` by a compactly supported orientation-preserving `C^∞` 2D
diffeomorphism `χ : Euc 2 ≃ₜ Euc 2` fixing `{1 / 2 ≤ ‖u‖}` verbatim. Preserves boundary,
`framing` range, `core` range, `{1 / 2 ≤ ‖p.1‖}` framing, `bij_fderiv`, and oriented
`manifoldTransverseSign4D` identically! -/
def swarmV5SealReparamDisc2D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (χ : Euc 2 ≃ₜ Euc 2)
    (hcd : ContDiff ℝ ∞ χ) (_hinv : ContDiff ℝ ∞ χ.symm)
    (hfix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → χ u = u ∧ χ.symm u = u) :
    CInfFramedDisc b :=
  let hInD2 : ∀ x : ClosedD2, χ x.1 ∈ ClosedD2 := fun x => by
    by_cases hx : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
    · rw [(hfix x.1 hx).1]; exact x.2
    · by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      have h1 := (hfix (χ x.1) (by linarith)).2
      rw [χ.symm_apply_apply] at h1; rw [← h1] at hnot
      linarith [norm_le_one_of_closedD2 x]
  let hMap : StandardHandle → StandardHandle := fun p => (⟨χ p.1.1, hInD2 p.1⟩, p.2)
  let hMap_cont : Continuous hMap :=
    ((hcd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk fun p => hInD2 p.1).prodMk continuous_snd
  let hMap_inj : Function.Injective hMap := fun p q h => by
    have h1 : p.1 = q.1 := Subtype.ext (χ.injective (congrArg (fun r : StandardHandle => r.1.1) h))
    have h2 : (hMap p).2 = (hMap q).2 := congrArg Prod.snd h
    exact Prod.ext h1 h2
  let Φ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (χ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  { framing := D.framing.comp ⟨hMap, hMap_cont⟩
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
    agrees_boundary := fun q => by
      have hq1 : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := by
        have := mem_sphere_zero_iff_norm.mp q.2; linarith
      have hm : hMap q.1 = q.1 := Prod.ext (Subtype.ext (hfix q.1.1 hq1).1) rfl
      change D.framing (hMap q.1) = _; rw [hm]; exact D.agrees_boundary q
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := D.locally_injective (hMap p)
      exact ⟨hMap ⁻¹' U, hMap_cont.continuousAt.preimage_mem_nhds hU,
        fun a ha b hb hEq => hMap_inj (hInj ha hb hEq)⟩
    extMap := D.extMap ∘ Φ4
    contMDiff_extMap := D.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hcd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contMDiff
    extMap_eq := fun p => by
      change D.extMap (euc2ProdToEuc4 (χ (euc4ToEuc2Prod (handleToEuc4 p)).1,
        (euc4ToEuc2Prod (handleToEuc4 p)).2)) = D.framing (⟨χ p.1.1, hInD2 p.1⟩, p.2)
      rw [← D.extMap_eq]; congr 1
      change euc2ProdToEuc4 (χ (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = euc2ProdToEuc4 (χ p.1.1, p.2.1)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] }

lemma swarmV5SealReparamDisc2D_map
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (χ : Euc 2 ≃ₜ Euc 2)
    (hcd : ContDiff ℝ ∞ χ) (hinv : ContDiff ℝ ∞ χ.symm)
    (hfix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → χ u = u ∧ χ.symm u = u) :
    discCoreMap4D (swarmV5SealReparamDisc2D D χ hcd hinv hfix) = discCoreMap4D D ∘ χ := by
  funext u
  change D.extMap (euc2ProdToEuc4 (χ (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
    (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) = D.extMap (euc2ProdToEuc4 (χ u, 0))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma swarmV5SealReparamDisc2D_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (χ : Euc 2 ≃ₜ Euc 2) (hcd : ContDiff ℝ ∞ χ) (hinv : ContDiff ℝ ∞ χ.symm)
    (hfix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → χ u = u ∧ χ.symm u = u)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmV5SealReparamDisc2D D χ hcd hinv hfix).extMap (handleToEuc4 p)) ∘
        (swarmV5SealReparamDisc2D D χ hcd hinv hfix).extMap) (handleToEuc4 p)) := by
  let Φ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (χ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let Φ4i : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (χ.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΦ_cd : ContDiff ℝ ∞ Φ4 :=
    euc2ProdToEuc4CLM.contDiff.comp ((hcd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΦi_cd : ContDiff ℝ ∞ Φ4i :=
    euc2ProdToEuc4CLM.contDiff.comp ((hinv.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΦ_linv : ∀ z, Φ4i (Φ4 z) = z := fun z => by
    dsimp only [Φ4, Φ4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, χ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΦ_bij : Function.Bijective (fderiv ℝ Φ4 (handleToEuc4 p)) := by
    have hc : (fderiv ℝ Φ4i (Φ4 (handleToEuc4 p))).comp (fderiv ℝ Φ4 (handleToEuc4 p)) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hd1 := (hΦ_cd.differentiable (by simp) (handleToEuc4 p)).hasFDerivAt
      have hd2 := (hΦi_cd.differentiable (by simp) (Φ4 (handleToEuc4 p))).hasFDerivAt
      have h := (hd2.comp (handleToEuc4 p) hd1).fderiv
      have hid : Φ4i ∘ Φ4 = id := funext hΦ_linv
      rw [hid, fderiv_id] at h; exact h.symm
    have hinj : Function.Injective (fderiv ℝ Φ4 (handleToEuc4 p)) := fun a b hab => by
      have := congrArg (fderiv ℝ Φ4i (Φ4 (handleToEuc4 p))) hab
      simpa only [← ContinuousLinearMap.comp_apply, hc, ContinuousLinearMap.id_apply] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hInD2 : χ p.1.1 ∈ ClosedD2 := by
    by_cases hx : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [(hfix p.1.1 hx).1]; exact p.1.2
    · by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
      have h1 := (hfix (χ p.1.1) (by linarith)).2
      rw [χ.symm_apply_apply] at h1; rw [← h1] at hnot; linarith [norm_le_one_of_closedD2 p.1]
  let p' : StandardHandle := (⟨χ p.1.1, hInD2⟩, p.2)
  have hΦp : Φ4 (handleToEuc4 p) = handleToEuc4 p' := by
    change euc2ProdToEuc4 (χ (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = euc2ProdToEuc4 (χ p.1.1, p.2.1)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p')) ∘ D.extMap) (handleToEuc4 p') :=
    ((contMDiffAt_iff.mp (D.contMDiff_extMap.contMDiffAt (x := handleToEuc4 p'))).2.contDiffAt
      (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hcomp_fd : fderiv ℝ ((chartAt Euc4 (D.extMap (Φ4 (handleToEuc4 p))) ∘ D.extMap) ∘ Φ4) (handleToEuc4 p) =
      (fderiv ℝ (chartAt Euc4 (D.extMap (Φ4 (handleToEuc4 p))) ∘ D.extMap) (Φ4 (handleToEuc4 p))).comp
        (fderiv ℝ Φ4 (handleToEuc4 p)) :=
    fderiv_comp (handleToEuc4 p) (by rw [hΦp]; exact hD_diff) (hΦ_cd.differentiable (by simp) _)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap (Φ4 (handleToEuc4 p))) ∘ D.extMap) ∘ Φ4) (handleToEuc4 p))
  rw [hcomp_fd]
  exact (show Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap (Φ4 (handleToEuc4 p))) ∘ D.extMap) (Φ4 (handleToEuc4 p))) from by
    rw [hΦp]; exact hbij p').comp hΦ_bij

end AffineDodge2D

#print axioms swarmV5Seal_exists_affineDodge_diffeo
#print axioms swarmV5SealReparamDisc2D_bij

end Poincare4DModern.Core
