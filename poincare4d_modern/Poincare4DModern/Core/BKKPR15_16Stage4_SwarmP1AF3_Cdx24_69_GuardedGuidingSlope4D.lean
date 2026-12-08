import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

/-- A single guard-clear vertical arc suffices for a guard-clear guiding
slope avoiding every finite bad set. Compactness gives an open interval
of guard-clear slopes; the finite collision exclusion is then exact. -/
theorem cdx24_exists_guarded_guiding_slope
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {G : Set (Euc 2)} (hG : IsClosed G)
    (hVert : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ G) :
    ∃ c : ℝ,
      |p_q 0 + c| < 1 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D) ∧
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ Z_W) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ G) := by
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  have hgap_top : 0 < 1 - p_q 0 ^ 2 - p_q 1 := by linarith [hpq.2.2]
  have hgap_s : 0 < 1 - |p_q 0| := by linarith [hpq.1]
  -- Pick `c_max > 0` small enough so every `|c| < c_max` keeps `|s_c(τ)| < 1` and `y_c(τ) < 1 - s_c(τ)^2`!
  let c_max : ℝ := min ((1 - |p_q 0|) / 2) ((1 - p_q 0 ^ 2 - p_q 1) / 8)
  have hcmax_pos : 0 < c_max := lt_min (by positivity) (by positivity)
  have hcmax_s : c_max ≤ (1 - |p_q 0|) / 2 := min_le_left _ _
  have hcmax_y : c_max ≤ (1 - p_q 0 ^ 2 - p_q 1) / 8 := min_le_right _ _
  have hcmax_lt1 : c_max < 1 := by
    have : 1 - |p_q 0| ≤ 1 := by linarith [abs_nonneg (p_q 0)]
    linarith only [hcmax_s, this]
  -- For any `c₁ ≠ c₂` and any `τ₁, τ₂ ∈ [0, 1)`, `β_{c₁}(τ₁) ≠ β_{c₂}(τ₂)`!
  have hdisj_c : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ τ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ τ₂ ∈ Set.Ico (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), τ₁]) ≠
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
    intro c₁ c₂ hne τ₁ hτ₁ τ₂ hτ₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [parabGuidingArcDiffeo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero] at h0 h1
    rw [h0] at h1
    have hτ_eq : τ₁ = τ₂ := by
      have : (τ₁ - τ₂) * (p_q 1 - (p_q 0 ^ 2 - 1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hL_pos.ne')
    subst hτ_eq
    have : (c₁ - c₂) * (1 - τ₁) = 0 := by linarith
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith only [hτ₁.2])))
  -- Hence the set of bad `c ∈ Ioo (-c_max) c_max` hitting `Z_W` is finite!
  let badC : Set ℝ := {c ∈ Set.Ioo (-c_max) c_max |
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ Z_W}
  have hbad_fin : badC.Finite := by
    let f_hit : badC → Z_W := fun ⟨c, hc⟩ =>
      ⟨parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), hc.2.choose]), hc.2.choose_spec.2⟩
    have hf_inj : Function.Injective f_hit := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      apply Subtype.ext
      by_contra hne
      have hval : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), hc₁.2.choose]) =
          parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), hc₂.2.choose]) :=
        congrArg Subtype.val hEq
      have hτ1_lt : hc₁.2.choose < 1 := lt_of_le_of_ne hc₁.2.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₁.2.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      have hτ2_lt : hc₂.2.choose < 1 := lt_of_le_of_ne hc₂.2.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₂.2.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      exact hdisj_c hne hc₁.2.choose ⟨hc₁.2.choose_spec.1.1, hτ1_lt⟩ hc₂.2.choose ⟨hc₂.2.choose_spec.1.1, hτ2_lt⟩ hval
    have : Finite Z_W := hZ_fin.to_subtype
    have : Finite badC := Finite.of_injective f_hit hf_inj
    exact Set.toFinite badC
  let F : ℝ × ℝ → Euc 2 := fun a =>
    parabGuidingArcDiffeo (p_q 0) (p_q 1) a.1 (WithLp.toLp 2 ![(0 : ℝ), a.2])
  have hF : Continuous F := by
    unfold F parabGuidingArcDiffeo
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero] <;> fun_prop
  let L : Set (ℝ × ℝ) := (fun t : ℝ => ((0 : ℝ),t)) '' Set.Icc 0 1
  have hL : IsCompact L := isCompact_Icc.image (continuous_const.prodMk continuous_id)
  have hSub : L ⊆ F ⁻¹' Gᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact hVert t ht
  obtain ⟨a,ha,hTh⟩ := hL.exists_thickening_subset_open (hG.isOpen_compl.preimage hF) hSub
  let d := min a c_max
  have hd : 0 < d := lt_min ha hcmax_pos
  obtain ⟨c, hcI', hc_not⟩ := ((Set.Ioo_infinite (by linarith only [hd] : -d < d)).sdiff hbad_fin).nonempty
  have hcI : c ∈ Set.Ioo (-c_max) c_max := by
    exact abs_lt.mp ((abs_lt.mpr hcI').trans_le (min_le_right _ _))
  have hCguard : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (c,t) ∉ G := by
    intro t ht
    apply hTh
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(0,t),⟨t,ht,rfl⟩,?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
    exact (abs_lt.mpr hcI').trans_le (min_le_left _ _)

  have hc_abs : |c| < c_max := abs_lt.mpr hcI
  have hs_lt1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |p_q 0 + c * (1 - τ)| < 1 := fun τ hτ => by
    have h1 : |c * (1 - τ)| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith only [abs_nonneg c, hτ.1]
    calc |p_q 0 + c * (1 - τ)| ≤ |p_q 0| + |c * (1 - τ)| := abs_add_le _ _
      _ ≤ |p_q 0| + |c| := by linarith only [h1]
      _ < |p_q 0| + c_max := by linarith only [hc_abs]
      _ < 1 := by linarith only [hcmax_s, hgap_s]
  have hy_lt_top : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (p_q 0 + c * (1 - τ)) ^ 2 - 1 + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) < 1 - (p_q 0 + c * (1 - τ)) ^ 2 := fun τ hτ => by
    set s := p_q 0 + c * (1 - τ)
    have hdiff_s : |s - p_q 0| < c_max := by
      have hsub : s - p_q 0 = c * (1 - τ) := by dsimp [s]; ring
      rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith only [hc_abs, abs_nonneg c, hτ.1]
    have hsq_diff : |s ^ 2 - p_q 0 ^ 2| < 2 * c_max := by
      have hfac : s ^ 2 - p_q 0 ^ 2 = (s + p_q 0) * (s - p_q 0) := by ring
      have hsum : |s + p_q 0| < 2 :=
        lt_of_le_of_lt (abs_add_le s (p_q 0)) (by linarith only [hs_lt1 τ hτ, hpq.1])
      rw [hfac, abs_mul]
      calc |s + p_q 0| * |s - p_q 0| ≤ 2 * |s - p_q 0| := mul_le_mul_of_nonneg_right hsum.le (abs_nonneg _)
        _ < 2 * c_max := by linarith only [hdiff_s]
    have hsq_le : s ^ 2 < p_q 0 ^ 2 + 2 * c_max := by linarith only [(abs_lt.mp hsq_diff).2]
    have hbase : 2 * p_q 0 ^ 2 - 1 + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) ≤ p_q 0 ^ 2 + p_q 1 := by
      nlinarith only [hL_pos, hτ.2]
    linarith only [hsq_le, hbase, hcmax_y, hgap_top]
  refine ⟨c, by simpa using hs_lt1 0 ⟨le_rfl, zero_le_one⟩, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ hmem => hc_not ⟨hcI, τ, hτ, hmem⟩, hCguard⟩
  · simp only [parabLens2D, Set.mem_ofPred_eq, parabGuidingArcDiffeo,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine ⟨(hs_lt1 τ hτ).le, ?_, (hy_lt_top τ hτ).le⟩
    nlinarith only [hτ.1, hL_pos]
  · simp only [parabLensInt2D, Set.mem_ofPred_eq, parabGuidingArcDiffeo,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine ⟨hs_lt1 τ ⟨hτ.1.le, hτ.2⟩, ?_, hy_lt_top τ ⟨hτ.1.le, hτ.2⟩⟩
    nlinarith only [hτ.1, hL_pos]


/-- The exact path-local Fig. 15.9 prerequisites. -/
def Cdx24Fig159Arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (p_q : Euc 2) (K_avoid U_nbhd : Set M) : Prop :=
    ∃ c : ℝ,
      |p_q 0 + c| < 1 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D) ∧
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, let p := parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])
        W.wCore p ∈ U_nbhd ∧ W.wCore p ∉ K_avoid) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ parabLens2D,
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) = W.wCore p →
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) = p) ∧
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ≠ Φ_col (parabSheetF q))

#print axioms cdx24_exists_guarded_guiding_slope
end Poincare4DModern.Core
