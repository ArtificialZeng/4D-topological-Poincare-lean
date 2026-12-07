import Poincare4DModern.Outer.BKKPR20_Step1_Close6_Lv2_NudgedField
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

/-!
# Close6 Lv3a — descending spheres of the obstacles

For a critical point `z` of index `k ∈ {2, 3}` with an exact linear-model field chart, every
forward trajectory converging to `z` passes through the descending sphere of a fixed radius
`ρ` in the stable coordinate plane.  The descending sphere is parametrized by `Euc 2`
(`close6LvSph`), so that later the set of points of a transversal whose trajectories converge
to an obstacle is covered by countably many `C^∞` images of open subsets of `Euc 2`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

section Close6LvSphere

/-- Spherical parametrization of the radius-`ρ` sphere of the stable plane of index `k`
(`k = 3`: the first three coordinates; otherwise the first two). -/
def close6LvSph (k : ℕ) (ρ : ℝ) (u : Euc 2) : Euc 5 :=
  if k = 3 then
    mkEuc5 (ρ * Real.cos (u 0) * Real.cos (u 1)) (ρ * Real.cos (u 0) * Real.sin (u 1))
      (ρ * Real.sin (u 0)) 0 0
  else mkEuc5 (ρ * Real.cos (u 0)) (ρ * Real.sin (u 0)) 0 0 0

private lemma close6Lv_contDiff_mkEuc5 {f₀ f₁ f₂ f₃ f₄ : Euc 2 → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₃ : ContDiff ℝ ∞ f₃) (h₄ : ContDiff ℝ ∞ f₄) :
    ContDiff ℝ ∞ (fun u => mkEuc5 (f₀ u) (f₁ u) (f₂ u) (f₃ u) (f₄ u)) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun u => ![f₀ u, f₁ u, f₂ u, f₃ u, f₄ u]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  exact toEuc.contDiff.comp hpi

lemma close6Lv_contDiff_sph (k : ℕ) (ρ : ℝ) : ContDiff ℝ ∞ (close6LvSph k ρ) := by
  have c0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have c1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold close6LvSph
  split_ifs
  · exact close6Lv_contDiff_mkEuc5
      ((contDiff_const.mul (Real.contDiff_cos.comp c0)).mul (Real.contDiff_cos.comp c1))
      ((contDiff_const.mul (Real.contDiff_cos.comp c0)).mul (Real.contDiff_sin.comp c1))
      (contDiff_const.mul (Real.contDiff_sin.comp c0)) contDiff_const contDiff_const
  · exact close6Lv_contDiff_mkEuc5
      (contDiff_const.mul (Real.contDiff_cos.comp c0))
      (contDiff_const.mul (Real.contDiff_sin.comp c0)) contDiff_const contDiff_const contDiff_const

/-- Polar coordinates in the plane. -/
private lemma close6Lv_polar (a b : ℝ) :
    ∃ θ : ℝ, a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ ∧ b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ := by
  let z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [← hn, Complex.norm_mul_cos_arg]
  · rw [← hn, Complex.norm_mul_sin_arg]

/-- Every point of the radius-`ρ` sphere of the stable plane is on the parametrized sphere. -/
theorem close6Lv_sph_surj {k : ℕ} (hk : k = 2 ∨ k = 3) {ρ : ℝ} (hρ : 0 ≤ ρ) {y : Euc 5}
    (hstab : ∀ i : Fin 5, k ≤ i.1 → y i = 0) (hnorm : ‖y‖ = ρ) :
    ∃ u : Euc 2, close6LvSph k ρ u = y := by
  have hn2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 = ρ ^ 2 := by
    rw [← norm_sq_euc5, hnorm]
  have hy3 : y 3 = 0 := hstab 3 (by rcases hk with h | h <;> simp [h])
  have hy4 : y 4 = 0 := hstab 4 (by rcases hk with h | h <;> simp [h])
  rcases hk with hk | hk
  · have hy2 : y 2 = 0 := hstab 2 (by simp [hk])
    obtain ⟨θ, h0, h1⟩ := close6Lv_polar (y 0) (y 1)
    have hs : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = ρ := by
      rw [show y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 by rw [← hn2, hy2, hy3, hy4]; ring, Real.sqrt_sq hρ]
    refine ⟨WithLp.toLp 2 ![θ, 0], ?_⟩
    unfold close6LvSph
    subst hk
    simp only [show ((2 : ℕ) = 3) ↔ False by decide, ↓reduceIte]
    apply euc5_ext <;> simp [hy2, hy3, hy4]
    · rw [h0, hs]
    · rw [h1, hs]
  · obtain ⟨θ₁, h0, h1⟩ := close6Lv_polar (y 0) (y 1)
    set s := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hsdef
    obtain ⟨θ₀, h0', h2'⟩ := close6Lv_polar s (y 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hρ' : Real.sqrt (s ^ 2 + y 2 ^ 2) = ρ := by
      rw [hss, show y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ρ ^ 2 by rw [← hn2, hy3, hy4]; ring,
        Real.sqrt_sq hρ]
    refine ⟨WithLp.toLp 2 ![θ₀, θ₁], ?_⟩
    unfold close6LvSph
    simp only [hk, ↓reduceIte]
    apply euc5_ext <;> simp [hy3, hy4]
    · rw [h0, ← hρ', ← h0']
    · rw [h1, ← hρ', ← h0']
    · rw [h2', hρ']

end Close6LvSphere

section Close6LvStableFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

private lemma close6Lv_hasDerivAt_scaled (u₀ : Euc 5) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2 * s) • u₀) ((-2 * Real.exp (-2 * t)) • u₀) t := by
  have hl : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
    simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have he : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t :=
    (Real.hasDerivAt_exp (-2 * t)).comp t hl
  have := he.smul_const u₀
  convert this using 1
  rw [mul_comm]

/-- On the stable plane, the linear model is `u ↦ -2u`. -/
lemma close6Lv_morseGrad2_stable {k : ℕ} {u : Euc 5} (hstab : ∀ i : Fin 5, k ≤ i.1 → u i = 0) :
    morseGrad2 k u = (-2 : ℝ) • u := by
  ext i
  by_cases hi : i.1 < k
  · simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul]
  · have := hstab i (not_lt.mp hi)
    simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul, this]

/-- **Stable-plane flow agreement.** Inside an exact linear-model chart of `z`, the complete flow
of any field agreeing with the model there moves a stable-plane point `u₀` radially; in particular
it reaches the radius-`ρ` sphere (in forward or backward time). -/
theorem close6Lv_flow_reaches_stable_sphere
    {Y : SmoothVectorField 5 M} {W : Set M} (hW : IsOpen W)
    (Φ : ℝ → M → M) (hΦ0 : ∀ p, Φ 0 p = p)
    (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ)
    {k : ℕ} (hk : k = 2 ∨ k = 3)
    {φz : OpenPartialHomeomorph M (Euc 5)}
    (hφz : φz ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M)
    {rz : ℝ} (hcbz : Metric.closedBall (0 : Euc 5) rz ⊆ φz.target)
    (hWz : φz.symm '' Metric.closedBall (0 : Euc 5) rz ⊆ W)
    (hYm : ∀ y ∈ Metric.closedBall (0 : Euc 5) rz, chartVec φz Y.toFun y = morseGrad2 k y)
    {u₀ : Euc 5} (hu₀ : 0 < ‖u₀‖) (hu₀r : ‖u₀‖ < rz)
    (hstab : ∀ i : Fin 5, k ≤ i.1 → u₀ i = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < rz) :
    ∃ (t : ℝ) (u : Euc 2), Φ t (φz.symm u₀) = φz.symm (close6LvSph k ρ u) := by
  -- the explicit radial curve and its time to reach radius `ρ`
  let γ : ℝ → M := fun s => φz.symm (Real.exp (-2 * s) • u₀)
  let T : ℝ := Real.log (‖u₀‖ / ρ) / 2
  have hET : Real.exp (-2 * T) = ρ / ‖u₀‖ := by
    have : -2 * T = Real.log (ρ / ‖u₀‖) := by
      simp only [T]
      rw [Real.log_div hρ.ne' hu₀.ne', Real.log_div hu₀.ne' hρ.ne']; ring
    rw [this, Real.exp_log (div_pos hρ hu₀)]
  -- the radius along the curve stays between `ρ` and `‖u₀‖`
  have hnorm : ∀ s, ‖Real.exp (-2 * s) • u₀‖ = Real.exp (-2 * s) * ‖u₀‖ := fun s => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let lo : ℝ := min 0 T
  let hi : ℝ := max 0 T
  have hrad : ∀ s ∈ Set.Icc lo hi, Real.exp (-2 * s) * ‖u₀‖ ≤ max ρ ‖u₀‖ := by
    intro s hs
    rcases le_total 0 T with hT | hT
    · have hs0 : 0 ≤ s := by have := hs.1; simp [lo, min_eq_left hT] at this; exact this
      have : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-2 * s) * ‖u₀‖ ≤ 1 * ‖u₀‖ := by gcongr
        _ ≤ max ρ ‖u₀‖ := by rw [one_mul]; exact le_max_right _ _
    · have hsT : T ≤ s := by have := hs.1; simp [lo, min_eq_right hT] at this; exact this
      have : Real.exp (-2 * s) ≤ Real.exp (-2 * T) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-2 * s) * ‖u₀‖ ≤ Real.exp (-2 * T) * ‖u₀‖ := by gcongr
        _ = ρ := by rw [hET]; field_simp
        _ ≤ max ρ ‖u₀‖ := le_max_left _ _
  have hmax : max ρ ‖u₀‖ < rz := max_lt hρr hu₀r
  -- an open interval on which the curve stays in the open ball of radius `rz`
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ s ∈ Set.Ioo (lo - ε) (hi + ε),
      Real.exp (-2 * s) * ‖u₀‖ < rz := by
    have hcont : Continuous (fun s : ℝ => Real.exp (-2 * s) * ‖u₀‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hK : IsCompact (Set.Icc lo hi) := isCompact_Icc
    have hopen : IsOpen {s : ℝ | Real.exp (-2 * s) * ‖u₀‖ < rz} :=
      isOpen_lt hcont continuous_const
    have hsub : Set.Icc lo hi ⊆ {s : ℝ | Real.exp (-2 * s) * ‖u₀‖ < rz} :=
      fun s hs => lt_of_le_of_lt (hrad s hs) hmax
    obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open hopen hsub
    refine ⟨δ, hδ, fun s hs => ?_⟩
    apply hδsub
    rw [Metric.mem_thickening_iff]
    by_cases hsl : s < lo
    · exact ⟨lo, ⟨le_rfl, min_le_max⟩, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hs.1]⟩
    · by_cases hsh : hi < s
      · exact ⟨hi, ⟨min_le_max, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2]⟩
      · exact ⟨s, ⟨not_lt.mp hsl, not_lt.mp hsh⟩, by rw [dist_self]; exact hδ⟩
  let I : Set ℝ := Set.Ioo (lo - ε) (hi + ε)
  have hIo : IsOpen I := isOpen_Ioo
  have hin : ∀ s ∈ I, Real.exp (-2 * s) • u₀ ∈ Metric.closedBall (0 : Euc 5) rz := fun s hs => by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact (hεr s hs).le
  have hstab_s : ∀ s : ℝ, ∀ i : Fin 5, k ≤ i.1 → (Real.exp (-2 * s) • u₀) i = 0 := fun s i hi => by
    simp [PiLp.smul_apply, hstab i hi]
  -- the curve is an integral curve of `Y`
  have hγ : Y.IsIntegralCurve γ I := by
    refine ⟨fun s hs => ?_, fun s hs e he hγs => ?_⟩
    · have hyt := hcbz (hin s hs)
      have h1 : ContinuousAt φz.symm (Real.exp (-2 * s) • u₀) :=
        φz.continuousOn_symm.continuousAt (φz.open_target.mem_nhds hyt)
      have h2 : ContinuousAt (fun τ : ℝ => Real.exp (-2 * τ) • u₀) s :=
        (close6Lv_hasDerivAt_scaled u₀ s).continuousAt
      exact (ContinuousAt.comp (f := fun τ : ℝ => Real.exp (-2 * τ) • u₀) h1 h2).continuousWithinAt
    · have hyt := hcbz (hin s hs)
      have hsrc : γ s ∈ φz.source := φz.map_target hyt
      have hd₁ : HasDerivAt (fun τ => φz (γ τ)) (chartVec φz Y.toFun (φz (γ s))) s := by
        have hright : φz (γ s) = Real.exp (-2 * s) • u₀ := φz.right_inv hyt
        rw [hright, hYm _ (hin s hs), close6Lv_morseGrad2_stable (hstab_s s)]
        have hev : (fun τ => φz (γ τ)) =ᶠ[𝓝 s] fun τ => Real.exp (-2 * τ) • u₀ := by
          filter_upwards [hIo.mem_nhds hs] with τ hτ
          exact φz.right_inv (hcbz (hin τ hτ))
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        convert close6Lv_hasDerivAt_scaled u₀ s using 1
        rw [smul_smul]
      have hcontγ : ContinuousAt γ s := by
        have h1 : ContinuousAt φz.symm (Real.exp (-2 * s) • u₀) :=
          φz.continuousOn_symm.continuousAt (φz.open_target.mem_nhds hyt)
        have h2 : ContinuousAt (fun τ : ℝ => Real.exp (-2 * τ) • u₀) s :=
          (close6Lv_hasDerivAt_scaled u₀ s).continuousAt
        exact ContinuousAt.comp (f := fun τ : ℝ => Real.exp (-2 * τ) • u₀) h1 h2
      exact Y.hasDerivAt_chart_of_chart hφz he hcontγ hsrc hγs hd₁
  have hγW : ∀ s ∈ Set.uIcc 0 T, γ s ∈ W := fun s hs => by
    apply hWz
    refine ⟨Real.exp (-2 * s) • u₀, ?_, rfl⟩
    apply hin
    rw [Set.uIcc] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hTI : Set.uIcc 0 T ⊆ I := fun s hs => by
    rw [Set.uIcc] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hagree := w2_flow_agrees_on_segment_5d hW (fun p _ => rfl) Φ hΦ0 hΦcurve hIo hγ hTI hγW
  have hγ0 : γ 0 = φz.symm u₀ := by simp [γ]
  -- the endpoint is on the radius-`ρ` stable sphere
  have hend : ‖Real.exp (-2 * T) • u₀‖ = ρ := by rw [hnorm, hET]; field_simp
  obtain ⟨u, hu⟩ := close6Lv_sph_surj hk hρ.le (hstab_s T) hend
  refine ⟨T, u, ?_⟩
  rw [← hγ0, hagree T Set.right_mem_uIcc, hu]

end Close6LvStableFlow

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_sph_surj
#print axioms Poincare4DModern.Outer.close6Lv_flow_reaches_stable_sphere
