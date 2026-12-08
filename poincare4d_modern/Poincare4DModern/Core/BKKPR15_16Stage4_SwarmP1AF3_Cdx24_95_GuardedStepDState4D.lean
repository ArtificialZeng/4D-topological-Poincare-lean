import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_94_StepDGuardedTransition4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
lemma cdx24_sd_s24c_tr_symm {f g : Euc 2 → M} {p q : Euc 2}
    (h : IsManifoldTransverseAt 4 f g p q) : IsManifoldTransverseAt 4 g f q p := by
  intro hEq; have h1 := h hEq.symm; dsimp only at h1 ⊢; rw [hEq, sup_comm]; exact h1

lemma cdx24_sd_s24c_parabSheetF_arc_mem_th {ρ δ s : ℝ} (hρ1 : ρ < 1 / 4) (hδ0 : 0 < δ)
    (hδ_lt : δ < ρ / 4) (hs : |s| ≤ 1 + δ) :
    parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) ∈ Metric.thickening ρ parabLensBdry4D := by
  let s₀ : ℝ := max (-1) (min 1 s)
  have hs₀ : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hds : |s - s₀| ≤ δ := by
    have h1 := (abs_le.mp hs).1; have h2 := (abs_le.mp hs).2
    rw [abs_le]; dsimp only [s₀]
    by_cases hlo : s ≤ -1
    · rw [min_eq_right (by linarith), max_eq_left hlo]; constructor <;> linarith
    · by_cases hhi : 1 ≤ s
      · rw [min_eq_left hhi, max_eq_right (by norm_num)]; constructor <;> linarith
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
  have hsum : |s + s₀| ≤ 2 + δ := by
    have := abs_add_le s s₀; linarith
  have hd2 : |s ^ 2 - s₀ ^ 2| ≤ 3 * δ := by
    rw [show s ^ 2 - s₀ ^ 2 = (s - s₀) * (s + s₀) by ring, abs_mul]
    nlinarith [abs_nonneg (s - s₀), abs_nonneg (s + s₀)]
  refine Metric.mem_thickening_iff.mpr
    ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0], ⟨rfl, rfl, hs₀, Or.inl rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) -
      WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0]‖ ^ 2 ≤ 10 * δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have h1 : (s - s₀) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀)]
    have h2 : (s ^ 2 - s₀ ^ 2) ^ 2 ≤ (3 * δ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - s₀ ^ 2)]
    nlinarith
  nlinarith [norm_nonneg (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) -
    WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0])]

lemma cdx24_sd_s24c_parabSheetG_arc_mem_th {ρ δ s : ℝ} (hρ1 : ρ < 1 / 4) (hδ0 : 0 < δ)
    (hδ_lt : δ < ρ / 4) (hs : |s| ≤ 1 + δ) :
    parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) ∈ Metric.thickening ρ parabLensBdry4D := by
  let s₀ : ℝ := max (-1) (min 1 s)
  have hs₀ : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hds : |s - s₀| ≤ δ := by
    have h1 := (abs_le.mp hs).1; have h2 := (abs_le.mp hs).2
    rw [abs_le]; dsimp only [s₀]
    by_cases hlo : s ≤ -1
    · rw [min_eq_right (by linarith), max_eq_left hlo]; constructor <;> linarith
    · by_cases hhi : 1 ≤ s
      · rw [min_eq_left hhi, max_eq_right (by norm_num)]; constructor <;> linarith
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
  have hsum : |s + s₀| ≤ 2 + δ := by
    have := abs_add_le s s₀; linarith
  have hd2 : |s ^ 2 - s₀ ^ 2| ≤ 3 * δ := by
    rw [show s ^ 2 - s₀ ^ 2 = (s - s₀) * (s + s₀) by ring, abs_mul]
    nlinarith [abs_nonneg (s - s₀), abs_nonneg (s + s₀)]
  refine Metric.mem_thickening_iff.mpr
    ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0], ⟨rfl, rfl, hs₀, Or.inr rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) -
      WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]‖ ^ 2 ≤ 10 * δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [parabSheetG, Real.norm_eq_abs, sq_abs]
    have h1 : (s - s₀) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀)]
    have h2 : (s₀ ^ 2 - s ^ 2) ^ 2 ≤ (3 * δ) ^ 2 := by
      have : (s₀ ^ 2 - s ^ 2) ^ 2 = (s ^ 2 - s₀ ^ 2) ^ 2 := by ring
      rw [this, ← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - s₀ ^ 2)]
    nlinarith
  nlinarith [norm_nonneg (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) -
    WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0])]

structure Cdx24GuardedStepDState
    {η : ControlRadius} {η_cap η_pre2 η_slab η_r1W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par G : Set M) (e : B.Idx → ℕ) (n : ℕ) : Type where
  pack : ∀ i (hi : e i < n),
    Σ (ρ : ℝ) (Φ : Euc4 → M),
      FramedWhitneyDiscOnCollar4D r η_r1W (s24cStage1Obs Qv hLift S1 K_par) ρ Φ
  hρ0 : ∀ i hi, 0 < (pack i hi).1
  hρ1 : ∀ i hi, (pack i hi).1 < 1 / 4
  hΦ_sm : ∀ i hi, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (pack i hi).2.1
    (Metric.thickening (pack i hi).1 parabLensBdry4D)
  hΦ_inj : ∀ i hi, Set.InjOn (pack i hi).2.1 (Metric.thickening (pack i hi).1 parabLensBdry4D)
  hΦ_bij : ∀ i hi, ∀ z ∈ Metric.thickening (pack i hi).1 parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((pack i hi).2.1 z) ∘ (pack i hi).2.1) z)
  hCol_sub : ∀ i hi, (pack i hi).2.1 '' Metric.thickening (pack i hi).1 parabLensBdry4D ⊆
    B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D
  hW_shell : ∀ i hi, ∀ y ∈ (pack i hi).2.2.Ψ_W '' Metric.thickening (pack i hi).2.2.r_W parabLens4D,
    dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
      (2 / 5 : ℝ) * η_r1W (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
  hF_eq : ∀ i hi, ∀ s t : ℝ, |s| ≤ 1 + (pack i hi).2.2.r_top / 8 → |t| ≤ (pack i hi).2.2.r_top / 8 →
    (pack i hi).2.1 (parabSheetF (WithLp.toLp 2 ![s, t])) = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_eq : ∀ i hi, ∀ t s : ℝ, |s| ≤ 1 + (pack i hi).2.2.r_top / 8 → |t| ≤ (pack i hi).2.2.r_top / 8 →
    (pack i hi).2.1 (parabSheetG (WithLp.toLp 2 ![t, s])) = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))
  hOff_Farc : ∀ i hi (j : B.Idx), ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (pack i hi).2.2.wCore p ≠ B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hOff_Garc : ∀ i hi (j : B.Idx), ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (pack i hi).2.2.wCore p ≠ B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))
  hFin_M0 : ∀ i hi (α : Sub24BaseCapIdx Qv),
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧
      (pack i hi).2.2.wCore pv.1 = (sub24_baseCap0 outCaps α).disc.core pv.2}.Finite
  hTr_M0 : ∀ i hi (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      IsManifoldTransverseAt 4 (pack i hi).2.2.wCore (discCoreMap4D (sub24_baseCap0 outCaps α).disc) p v.1
  hNoDP_W_M0 : ∀ i hi (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (pack i hi).2.2.wCore p' ≠ (pack i hi).2.2.wCore p
  hNoDP_M0_M0 : ∀ i hi (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ v' : ClosedD2, (sub24_baseCap0 outCaps α).disc.core v' = (pack i hi).2.2.wCore p → v' = v
  hNoCross_M0_M0 : ∀ i hi (α β : Sub24BaseCapIdx Qv), α ≠ β → ∀ (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (pack i hi).2.2.wCore p ∉ Set.range (sub24_baseCap0 outCaps β).disc.core
  hNoPar_M0 : ∀ i hi (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (pack i hi).2.2.wCore p ∉ Set.range (C0.C_par c).disc.core
  hFin_par : ∀ i hi (c : Sub24ParCapIdx S1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (pack i hi).2.2.wCore pu.1 = (C0.C_par c).disc.core pu.2}.Finite
  hTr_par : ∀ i hi (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (C0.C_par c).disc.core u →
      IsManifoldTransverseAt 4 (pack i hi).2.2.wCore (discCoreMap4D (C0.C_par c).disc) p u.1
  hNoDP_W_par : ∀ i hi (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (C0.C_par c).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (pack i hi).2.2.wCore p' ≠ (pack i hi).2.2.wCore p
  hNoDP_par_par : ∀ i hi (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (C0.C_par c).disc.core u →
      ∀ u' : ClosedD2, (C0.C_par c).disc.core u' = (pack i hi).2.2.wCore p → u' = u
  hFin_cross : ∀ i hi j hj, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (pack i hi).2.2.wCore pq.1 = (pack j hj).2.2.wCore pq.2}.Finite
  hCross_int : ∀ i hi j hj, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (pack i hi).2.2.wCore p = (pack j hj).2.2.wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hTr_cross : ∀ i hi j hj, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (pack i hi).2.2.wCore (pack j hj).2.2.wCore p q
  hNoDP_cross : ∀ i hi j hj, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (pack i hi).2.2.wCore p = (pack j hj).2.2.wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (pack i hi).2.2.wCore p' ≠ (pack i hi).2.2.wCore p
  hNoM0_cross : ∀ i hi j hj, i ≠ j → ∀ (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (pack i hi).2.2.wCore p ∉ (pack j hj).2.2.wCore '' parabLens2D
  hNoPar_cross : ∀ i hi j hj, i ≠ j → ∀ (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (pack i hi).2.2.wCore p = (C0.C_par c).disc.core u →
      (pack i hi).2.2.wCore p ∉ (pack j hj).2.2.wCore '' parabLens2D
  hCross_uniq : ∀ i hi, ∀ p ∈ parabLens2D, ∀ j₁ hj₁ q₁ j₂ hj₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (pack i hi).2.2.wCore p = (pack j₁ hj₁).2.2.wCore q₁ →
    (pack i hi).2.2.wCore p = (pack j₂ hj₂).2.2.wCore q₂ →
      j₁ = j₂ ∧ q₁ = q₂
  hFin_whit : ∀ i hi (l : Qv.Q.S.κ),
    {p ∈ parabLens2D | (pack i hi).2.2.wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite
  hRoute : ∀ i hi k p (v : ClosedD2), p ∈ parabLensInt2D →
    (pack i hi).2.2.wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v →
    ∃ c : ℝ, |p 0+c| < 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      (pack i hi).2.2.wCore (parabGuidingArcDiffeo (p 0) (p 1) c
        (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ G

end
#print axioms cdx24_sd_s24c_tr_symm
#print axioms cdx24_sd_s24c_parabSheetF_arc_mem_th
#print axioms cdx24_sd_s24c_parabSheetG_arc_mem_th
end Poincare4DModern.Core
