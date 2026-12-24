import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B1_Round1StepCPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D2_SingleStepFinWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step D — Module 04B2: Countable `FinWhitney` Sweep Over `(2/5) * R_W`
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_04B2_Round1StepDFinWhitney4D`)

Runs a countable `Nat.rec` sweep over `B.Idx` calling compiled
`03D2D2.v6attack_single_step_finWhitney_4d` at `(c = 2/5, L = 1/12)` (`2*c + c*L = 5/6 ≤ 1`,
leaving `1/20 * R_W` headroom inside `(9/20) * R_W` for the `M_A0`/`C_par` outer-annulus ambient
pull-in in `S24C_04B3`!) against the closed obstacle `K_full := s24cStage1Obs Qv hLift S1 K_par`
(which contains `v0Stage4Obs Qv`, `extra05E_crescentUnion Qv`, `K_par`, all `S1.T l`, all closed
`.localFill` balls, all `outerCollar l` ranges, and all `v5cStage1ExtObstacle S1 k`!).

Exports:
1. **`S24CStepDFinWhitneyFamilyGen` / `S24CStepDFinWhitneyFamily`**: free-radius Step-D bundle of
   globally smooth `FramedWhitneyDiscOnCollar4D` discs `W i` avoiding `s24cStage1Obs Qv hLift S1 K_par`,
   lying in `< (2/5) * R_W`, pairwise transverse with finite cross-intersections and no triple points,
   transverse with finitely many interior hits against every `M_0 α` and `C0.C_par c` (avoiding all
   self-DPs, cross-hits, and `φ_F`/`φ_G` arcs), and hitting every Stage-0 `whitney l` core in a
   **finite** set `Z_W i`!
2. **`s24c_stepD_finWhitney_sweep`**: unconditional builder from `S24CStepCClearedFills`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StepDOutputAndHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius Step-D `FinWhitney` output bundle for Frontier #3 `Sub2.4`. -/
structure S24CStepDFinWhitneyFamilyGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type where
  ρ' : B.Idx → ℝ
  Φ' : B.Idx → Euc4 → M
  W : ∀ i : B.Idx,
    FramedWhitneyDiscOnCollar4D r η_r1W (s24cStage1Obs Qv hLift S1 K_par) (ρ' i) (Φ' i)
  hρ'0 : ∀ i, 0 < ρ' i
  hρ'1 : ∀ i, ρ' i < 1 / 4
  hΦ'_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ' i)
    (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_inj : ∀ i, Set.InjOn (Φ' i) (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ' i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' i z) ∘ Φ' i) z)
  hCol_sub : ∀ i, Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D ⊆
    B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D
  hW_shell : ∀ i, ∀ y ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D,
    dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
      (2 / 5 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
  hF_eq : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_eq : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))
  hOff_Farc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hOff_Garc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))
  hFin_M0 : ∀ i (α : Sub24BaseCapIdx Qv),
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧
      (W i).wCore pv.1 = (sub24_baseCap0 outCaps α).disc.core pv.2}.Finite
  hTr_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (sub24_baseCap0 outCaps α).disc) p v.1
  hNoDP_W_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_M0_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ v' : ClosedD2, (sub24_baseCap0 outCaps α).disc.core v' = (W i).wCore p → v' = v
  hNoCross_M0_M0 : ∀ i (α β : Sub24BaseCapIdx Qv), α ≠ β → ∀ (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (sub24_baseCap0 outCaps β).disc.core
  hNoPar_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (C0.C_par c).disc.core
  hFin_par : ∀ i (c : Sub24ParCapIdx S1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (W i).wCore pu.1 = (C0.C_par c).disc.core pu.2}.Finite
  hTr_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (C0.C_par c).disc) p u.1
  hNoDP_W_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_par_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ u' : ClosedD2, (C0.C_par c).disc.core u' = (W i).wCore p → u' = u
  hFin_cross : ∀ i j : B.Idx, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (W i).wCore pq.1 = (W j).wCore pq.2}.Finite
  hCross_int : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hTr_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (W i).wCore (W j).wCore p q
  hNoDP_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoM0_cross : ∀ i j : B.Idx, i ≠ j → ∀ (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hNoPar_cross : ∀ i j : B.Idx, i ≠ j → ∀ (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (C0.C_par c).disc.core u →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hCross_uniq : ∀ i : B.Idx, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (W i).wCore p = (W j₁).wCore q₁ → (W i).wCore p = (W j₂).wCore q₂ →
      j₁ = j₂ ∧ q₁ = q₂
  hFin_whit : ∀ i (l : Qv.Q.S.κ),
    {p ∈ parabLens2D | (W i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite

/-- Canonical-radius specialization of `S24CStepDFinWhitneyFamilyGen`. -/
abbrev S24CStepDFinWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type :=
  S24CStepDFinWhitneyFamilyGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B K_par

private lemma s24c_tr_symm {f g : Euc 2 → M} {p q : Euc 2}
    (h : IsManifoldTransverseAt 4 f g p q) : IsManifoldTransverseAt 4 g f q p := by
  intro hEq; have h1 := h hEq.symm; dsimp only at h1 ⊢; rw [hEq, sup_comm]; exact h1

private lemma s24c_parabSheetF_arc_mem_th {ρ δ s : ℝ} (hρ1 : ρ < 1 / 4) (hδ0 : 0 < δ)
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

private lemma s24c_parabSheetG_arc_mem_th {ρ δ s : ℝ} (hρ1 : ρ < 1 / 4) (hδ0 : 0 < δ)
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

/-- Partial state for the `Nat.rec` sweep over `e : B.Idx → ℕ`. -/
private structure S24CStepDState
    {η : ControlRadius} {η_cap η_pre2 η_slab η_r1W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) (e : B.Idx → ℕ) (n : ℕ) : Type where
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

set_option maxHeartbeats 1600000 in
/-- **Unconditional Round-1 Step-D `FinWhitney` Sweep (`s24c_stepD_finWhitney_sweep`)**:
Converts ANY `S24CStepCClearedFills` into a global `S24CStepDFinWhitneyFamily` inside `< (2/5) * R_W`! -/
theorem s24c_stepD_finWhitney_sweep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    Nonempty (S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) := by
  haveI : Countable B.Idx := B.hIdx_countable
  haveI : Encodable B.Idx := Encodable.ofCountable B.Idx
  let e : B.Idx → ℕ := Encodable.encode
  have he_inj : Function.Injective e := Encodable.encode_injective
  let η_W := extra05_r1SlabClearRadius η_fill
  have hη_lip := s24c_r1SlabClear_lipschitz η_fill
  let K_full := s24cStage1Obs Qv hLift S1 K_par
  have hKfull_cl : IsClosed K_full := s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl
  let p₀ : B.Idx → M := fun i => (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
  have hShell_cpt_of : ∀ i : B.Idx,
      IsCompact {y : M | dist (r (p₀ i)) (r y) ≤ (2 / 5 : ℝ) * η_W (r (p₀ i))} := fun i => by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hr_prop : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
    have hEq : {y : M | dist (r (p₀ i)) (r y) ≤ (2 / 5 : ℝ) * η_W (r (p₀ i))} =
        r ⁻¹' Metric.closedBall (r (p₀ i)) ((2 / 5 : ℝ) * η_W (r (p₀ i))) := by
      ext y; simp [Metric.mem_closedBall, dist_comm]
    rw [hEq]
    refine hr_prop.isCompact_preimage ?_
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r (p₀ i)) ((2 / 5 : ℝ) * η_W (r (p₀ i))) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r (p₀ i) : HalfLine) : ℝ) ((2 / 5 : ℝ) * η_W (r (p₀ i))) := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨⟨s, hs0⟩, hs1, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hsub ▸ (isCompact_closedBall _ _).inter_left isClosed_Ici)
  have hM0_bdy_K : ∀ α (v : Euc 2), ‖v‖ = 1 →
      discCoreMap4D (sub24_baseCap0 outCaps α).disc v ∈ K_full := fun α v hv1 => by
    let vc : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩
    rw [discCoreMap4D_eq_core _ vc]
    let pa : attachingRegion := ⟨(vc, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
    have hbd := (sub24_baseCap0 outCaps α).disc.agrees_boundary pa
    rcases α with ⟨k, b⟩
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))))))
    cases b
    · exact Or.inl ⟨pa, hbd.symm⟩
    · exact Or.inr ⟨pa, hbd.symm⟩
  have hPar_bdy_K : ∀ c (u : Euc 2), ‖u‖ = 1 →
      discCoreMap4D (C0.C_par c).disc u ∈ K_full := fun c u hu1 => by
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    rw [discCoreMap4D_eq_core _ uc]
    let pa : attachingRegion := ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hbd := (C0.C_par c).disc.agrees_boundary pa
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, ?_⟩))
    have hm : (sub24_parCapBdry S1 C0.hG_eq c).map pa ∈ (S1.T c.1.1).stage.toThickened.thickening := by
      unfold sub24_parCapBdry; cases c.2
      · exact (S1.T c.1.1).stage.toThickened.basisA_subset _ ⟨pa, rfl⟩
      · exact (S1.T c.1.1).stage.toThickened.basisB_subset _ ⟨pa, rfl⟩
    exact hbd ▸ hm
  have hM0_finDP : ∀ α, (sub24_baseCap0 outCaps α).disc.doublePoints.Finite := fun α => by
    obtain ⟨pm, _⟩ := C0.hM0_pair_slab α α
    exact pm.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
  have hM0_finCross : ∀ α β, α ≠ β →
      {uv : ClosedD2 × ClosedD2 | (sub24_baseCap0 outCaps α).disc.core uv.1 =
        (sub24_baseCap0 outCaps β).disc.core uv.2}.Finite := fun α β hne => by
    obtain ⟨pm, _⟩ := C0.hM0_pair_slab α β
    exact pm.finite.subset fun ⟨u, v⟩ hEq => ⟨fun h => hne (congrArg Prod.fst h), hEq⟩
  have hFarc_lf : LocallyFinite fun j : B.Idx =>
      (fun s : ℝ => B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))) ''
        Set.Icc (-(1 + B.δ_strip j)) (1 + B.δ_strip j) :=
    B.hShell920_lf.subset fun j => by
      rintro _ ⟨s, hs, rfl⟩
      have hth := s24c_parabSheetF_arc_mem_th ((B.hρc_lt_hi j).trans (B.hρhi_lt j))
        (B.hδs0 j) (B.hδs_lt j) (abs_le.mpr hs)
      exact (B.hCol_shell j _ ⟨_, Metric.thickening_mono (B.hρc_lt_hi j).le _ hth, rfl⟩).trans
        (by nlinarith [η_W.pos (r (p₀ j))])
  have hGarc_lf : LocallyFinite fun j : B.Idx =>
      (fun s : ℝ => B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))) ''
        Set.Icc (-(1 + B.δ_strip j)) (1 + B.δ_strip j) :=
    B.hShell920_lf.subset fun j => by
      rintro _ ⟨s, hs, rfl⟩
      have hth := s24c_parabSheetG_arc_mem_th ((B.hρc_lt_hi j).trans (B.hρhi_lt j))
        (B.hδs0 j) (B.hδs_lt j) (abs_le.mpr hs)
      exact (B.hCol_shell j _ ⟨_, Metric.thickening_mono (B.hρc_lt_hi j).le _ hth, rfl⟩).trans
        (by nlinarith [η_W.pos (r (p₀ j))])
  have hStep : ∀ (n : ℕ) (st : S24CStepDState B K_par e n),
      ∃ st' : S24CStepDState B K_par e (n + 1),
        ∀ i (hi : e i < n), st'.pack i (Nat.lt_succ_of_lt hi) = st.pack i hi := by
    intro n st
    by_cases hex : ∃ i₀ : B.Idx, e i₀ = n
    · obtain ⟨i₀, hi₀⟩ := hex
      let Shell : Set M := {y : M | dist (r (p₀ i₀)) (r y) ≤ (2 / 5 : ℝ) * η_W (r (p₀ i₀))}
      have hShell_cpt : IsCompact Shell := hShell_cpt_of i₀
      let B_fin : Finset (Sub24BaseCapIdx Qv) :=
        insert (B.baseIdx i₀) (C0.hM0_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      let T_fin : Finset (Sub24ParCapIdx S1) :=
        insert (B.parIdx i₀) (C0.hCpar_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      let Q_fin : Finset Qv.Q.S.κ :=
        (Qv.Q.S.whitney_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      have hWset_fin : ({j : B.Idx | e j < n}).Finite :=
        (Set.finite_lt_nat n).preimage he_inj.injOn
      let W_fin : Finset B.Idx := hWset_fin.toFinset
      let C_fin : Finset B.Idx :=
        ((hFarc_lf.finite_nonempty_inter_compact hShell_cpt).toFinset ∪
         (hGarc_lf.finite_nonempty_inter_compact hShell_cpt).toFinset).filter (· ≠ i₀)
      let eB := B_fin.equivFin.symm; let B_idx (k : Fin B_fin.card) := (eB k).1
      let eT := T_fin.equivFin.symm; let T_idx (t : Fin T_fin.card) := (eT t).1
      let eQ := Q_fin.equivFin.symm; let Q_idx (q : Fin Q_fin.card) := (eQ q).1
      let eW := W_fin.equivFin.symm; let W_idx (a : Fin W_fin.card) := (eW a).1
      let eC0 := C_fin.equivFin.symm; let C_idx (c : Fin C_fin.card) := (eC0 c).1
      have hB_inj : Function.Injective B_idx := fun a b h => eB.injective (Subtype.ext h)
      have hT_inj : Function.Injective T_idx := fun a b h => eT.injective (Subtype.ext h)
      have hW_lt : ∀ a : Fin W_fin.card, e (W_idx a) < n := fun a => hWset_fin.mem_toFinset.mp (eW a).2
      have hC_ne : ∀ c : Fin C_fin.card, C_idx c ≠ i₀ := fun c => (Finset.mem_filter.mp (eC0 c).2).2
      let k_self : Fin B_fin.card := eB.symm ⟨B.baseIdx i₀, Finset.mem_insert_self _ _⟩
      have hk_self : B_idx k_self = B.baseIdx i₀ := by simp [B_idx, k_self]
      let t_self : Fin T_fin.card := eT.symm ⟨B.parIdx i₀, Finset.mem_insert_self _ _⟩
      have ht_self : T_idx t_self = B.parIdx i₀ := by simp [T_idx, t_self]
      let B_surf (k : Fin B_fin.card) : Euc 2 → M := discCoreMap4D (sub24_baseCap0 outCaps (B_idx k)).disc
      let T_surf (t : Fin T_fin.card) : Euc 2 → M := discCoreMap4D (C0.C_par (T_idx t)).disc
      let Q_surf (q : Fin Q_fin.card) : Euc 2 → M := discCoreMap4D (Qv.Q.S.whitney (Q_idx q))
      let ρ_W (a : Fin W_fin.card) := (st.pack (W_idx a) (hW_lt a)).1
      let Φ_W (a : Fin W_fin.card) := (st.pack (W_idx a) (hW_lt a)).2.1
      let W_prev (a : Fin W_fin.card) := (st.pack (W_idx a) (hW_lt a)).2.2
      have hW_ne_i0 : ∀ a, W_idx a ≠ i₀ := fun a h => (hW_lt a).ne (h ▸ hi₀)
      have hW_off_bdry : ∀ a, Disjoint ((W_prev a).wCore '' parabLens2D) (B.Φ_col i₀ '' parabLensBdry4D) := by
        intro a; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hbd : p ∈ parabLensBdry2D
        · rw [s24c_wCore_eq_bdry (W_prev a) hbd] at hEq
          have hm1 : Φ_W a (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
              B.Φ_col (W_idx a) '' Metric.thickening (B.ρ_hi (W_idx a)) parabLensBdry4D :=
            (st.hCol_sub (W_idx a) (hW_lt a)
              ⟨_, Metric.self_subset_thickening (st.hρ0 _ _) _ ⟨rfl, rfl, hbd.1, hbd.2⟩, rfl⟩) |>
              Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi _).le _)
          exact Set.disjoint_left.mp (B.hCol_bdry_pw (hW_ne_i0 a)) hm1
            ⟨z, Metric.self_subset_thickening ((B.hρc0 i₀).trans (B.hρc_lt_hi i₀)) _ hz, hEq⟩
        · have hp_int : p ∈ parabLensInt2D :=
            ⟨lt_of_le_of_ne hp.1 fun ha => hbd ⟨hp.1, Or.inl (by
                have : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) ha; simpa [sq_abs] using this
                linarith [hp.2.1, hp.2.2])⟩,
             lt_of_le_of_ne hp.2.1 fun h => hbd ⟨hp.1, Or.inl h.symm⟩,
             lt_of_le_of_ne hp.2.2 fun h => hbd ⟨hp.1, Or.inr h⟩⟩
          rcases hz.2.2.2 with hlo | hhi
          · have hze : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
              ext k; fin_cases k <;> simp [parabSheetF, hz.1, hz.2.1, hlo]
            exact st.hOff_Farc (W_idx a) (hW_lt a) i₀ p hp_int (z 1)
              (by linarith [hz.2.2.1, B.hδs0 i₀]) (hze ▸ hEq.symm)
          · have hze : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
              ext k; fin_cases k <;> simp [parabSheetG, hz.1, hz.2.1, hhi]
            exact st.hOff_Garc (W_idx a) (hW_lt a) i₀ p hp_int (z 1)
              (by linarith [hz.2.2.1, B.hδs0 i₀]) (hze ▸ hEq.symm)
      let eCext := (Fintype.equivFin (Fin C_fin.card ⊕ Fin C_fin.card)).symm
      let K_ext (ci : Fin (Fintype.card (Fin C_fin.card ⊕ Fin C_fin.card))) : Set (Euc 1) :=
        match eCext ci with
        | Sum.inl c => {s : Euc 1 | |s 0| ≤ 1 + B.δ_strip (C_idx c)}
        | Sum.inr c => {s : Euc 1 | |s 0| ≤ 1 + B.δ_strip (C_idx c)}
      let curve_ext (ci : Fin (Fintype.card (Fin C_fin.card ⊕ Fin C_fin.card))) : Euc 1 → M :=
        match eCext ci with
        | Sum.inl c => fun s =>
            discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx (C_idx c))).disc
              (B.φ_F (C_idx c) (WithLp.toLp 2 ![s 0, 0]))
        | Sum.inr c => fun s =>
            discCoreMap4D (C0.C_par (B.parIdx (C_idx c))).disc
              (B.φ_G (C_idx c) (WithLp.toLp 2 ![0, s 0]))
      have hKext_cpt : ∀ ci, IsCompact (K_ext ci) := fun ci => by
        dsimp only [K_ext]; cases eCext ci with
        | inl c | inr c =>
          exact (isCompact_closedBall (0 : Euc 1) (1 + B.δ_strip (C_idx c))).of_isClosed_subset
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs continuous_const)
            fun s hs => by
              rw [mem_closedBall_zero_iff]
              have : ‖s‖ = |s 0| := by
                rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
              rw [this]; exact hs
      have hcext_sm : ∀ ci, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_ext ci) := fun ci => by
        dsimp only [curve_ext]; cases eCext ci with
        | inl c =>
          have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![s 0, (0 : ℝ)] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| contDiff_pi.mpr fun k => by
              fin_cases k; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff; exact contDiff_const
          exact (swarmW03_contMDiff_discCoreMap4D _).comp ((B.hφF_cd (C_idx c)).comp h1).contMDiff
        | inr c =>
          have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![(0 : ℝ), s 0] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| contDiff_pi.mpr fun k => by
              fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
          exact (swarmW03_contMDiff_discCoreMap4D _).comp ((B.hφG_cd (C_idx c)).comp h1).contMDiff
      have hcext_off_bdry : ∀ ci, Disjoint (curve_ext ci '' K_ext ci) (B.Φ_col i₀ '' parabLensBdry4D) := fun ci => by
        rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, hEq⟩
        dsimp only [curve_ext, K_ext] at hs hEq ⊢
        cases hc : eCext ci with
        | inl c =>
          rw [hc] at hs hEq
          have hΦ := B.hΦ_sheetF (C_idx c) (s 0) 0 hs (by simp [(B.hδs0 _).le])
          have hth := s24c_parabSheetF_arc_mem_th ((B.hρc_lt_hi _).trans (B.hρhi_lt _))
            (B.hδs0 _) (B.hδs_lt _) hs
          exact Set.disjoint_left.mp (B.hCol_bdry_pw (hC_ne c))
            ⟨_, Metric.thickening_mono (B.hρc_lt_hi _).le _ hth, hΦ⟩
            ⟨z, Metric.self_subset_thickening ((B.hρc0 i₀).trans (B.hρc_lt_hi i₀)) _ hz, hEq⟩
        | inr c =>
          rw [hc] at hs hEq
          have hΦ := B.hΦ_sheetG (C_idx c) 0 (s 0) hs (by simp [(B.hδs0 _).le])
          have hth := s24c_parabSheetG_arc_mem_th ((B.hρc_lt_hi _).trans (B.hρhi_lt _))
            (B.hδs0 _) (B.hδs_lt _) hs
          exact Set.disjoint_left.mp (B.hCol_bdry_pw (hC_ne c))
            ⟨_, Metric.thickening_mono (B.hρc_lt_hi _).le _ hth, hΦ⟩
            ⟨z, Metric.self_subset_thickening ((B.hρc0 i₀).trans (B.hρc_lt_hi i₀)) _ hz, hEq⟩
      -- Build the 10-way finite bad point set `P_bad`!
      let P_bad : Set M :=
        (⋃ k : Fin B_fin.card, (fun uv : ClosedD2 × ClosedD2 => (sub24_baseCap0 outCaps (B_idx k)).disc.core uv.1) ''
          (sub24_baseCap0 outCaps (B_idx k)).disc.doublePoints) ∪
        (⋃ k₁ : Fin B_fin.card, ⋃ k₂ : Fin B_fin.card,
          if k₁ ≠ k₂ then (fun uv : ClosedD2 × ClosedD2 => (sub24_baseCap0 outCaps (B_idx k₁)).disc.core uv.1) ''
            {uv | (sub24_baseCap0 outCaps (B_idx k₁)).disc.core uv.1 = (sub24_baseCap0 outCaps (B_idx k₂)).disc.core uv.2}
          else ∅) ∪
        (⋃ t : Fin T_fin.card, (fun uv : ClosedD2 × ClosedD2 => (C0.C_par (T_idx t)).disc.core uv.1) ''
          (C0.C_par (T_idx t)).disc.doublePoints) ∪
        (⋃ t₁ : Fin T_fin.card, ⋃ t₂ : Fin T_fin.card,
          if t₁ ≠ t₂ then (fun uv : ClosedD2 × ClosedD2 => (C0.C_par (T_idx t₁)).disc.core uv.1) ''
            {uv | (C0.C_par (T_idx t₁)).disc.core uv.1 = (C0.C_par (T_idx t₂)).disc.core uv.2}
          else ∅) ∪
        (⋃ k : Fin B_fin.card, ⋃ t : Fin T_fin.card,
          (fun uv : ClosedD2 × ClosedD2 => (sub24_baseCap0 outCaps (B_idx k)).disc.core uv.2) ''
            {uv | (C0.C_par (T_idx t)).disc.core uv.1 = (sub24_baseCap0 outCaps (B_idx k)).disc.core uv.2}) ∪
        (⋃ a : Fin W_fin.card, (fun pq : Euc 2 × Euc 2 => (W_prev a).wCore pq.1) ''
          {pq | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
            (W_prev a).wCore pq.1 = (W_prev a).wCore pq.2}) ∪
        (⋃ a₁ : Fin W_fin.card, ⋃ a₂ : Fin W_fin.card,
          if a₁ ≠ a₂ then (fun pq : Euc 2 × Euc 2 => (W_prev a₁).wCore pq.1) ''
            {pq | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ (W_prev a₁).wCore pq.1 = (W_prev a₂).wCore pq.2}
          else ∅) ∪
        (⋃ a : Fin W_fin.card, ⋃ k : Fin B_fin.card, (fun pv : Euc 2 × ClosedD2 => (W_prev a).wCore pv.1) ''
          {pv | pv.1 ∈ parabLensInt2D ∧ (W_prev a).wCore pv.1 = (sub24_baseCap0 outCaps (B_idx k)).disc.core pv.2}) ∪
        (⋃ a : Fin W_fin.card, ⋃ t : Fin T_fin.card, (fun pu : Euc 2 × ClosedD2 => (W_prev a).wCore pu.1) ''
          {pu | pu.1 ∈ parabLensInt2D ∧ (W_prev a).wCore pu.1 = (C0.C_par (T_idx t)).disc.core pu.2}) ∪
        (⋃ a : Fin W_fin.card, ⋃ q : Fin Q_fin.card, (W_prev a).wCore ''
          {p ∈ parabLens2D | (W_prev a).wCore p ∈ Set.range (Qv.Q.S.whitney (Q_idx q)).core})
      have hW_inj : Function.Injective W_idx := fun a b h => eW.injective (Subtype.ext h)
      have hPbad_fin : P_bad.Finite :=
        (((((((((Set.finite_iUnion fun k => (hM0_finDP (B_idx k)).image _).union
          (Set.finite_iUnion fun k₁ => Set.finite_iUnion fun k₂ => by
            split_ifs with h
            · exact (hM0_finCross _ _ fun heq => h (hB_inj heq)).image _
            · exact Set.finite_empty)).union
          (Set.finite_iUnion fun t => (C0.hCpar_finDP (T_idx t)).image _)).union
          (Set.finite_iUnion fun t₁ => Set.finite_iUnion fun t₂ => by
            split_ifs with h
            · exact (C0.hCpar_cross_good _ _ fun heq => h (hT_inj heq)).2.image _
            · exact Set.finite_empty)).union
          (Set.finite_iUnion fun k => Set.finite_iUnion fun t =>
            (C0.hPair_par_base (T_idx t) (B_idx k)).finite.image _)).union
          (Set.finite_iUnion fun a => (W_prev a).core_finite_dp.image _)).union
          (Set.finite_iUnion fun a₁ => Set.finite_iUnion fun a₂ => by
            split_ifs with h
            · exact (st.hFin_cross _ (hW_lt a₁) _ (hW_lt a₂) fun heq => h (hW_inj heq)).image _
            · exact Set.finite_empty)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun k =>
            (st.hFin_M0 _ (hW_lt a) (B_idx k)).image _)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun t =>
            (st.hFin_par _ (hW_lt a) (T_idx t)).image _)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun q =>
            (st.hFin_whit _ (hW_lt a) (Q_idx q)).image _)
      have hcth_sub : Metric.cthickening (B.ρ_c i₀) parabLensBdry4D ⊆
          Metric.thickening (B.ρ_hi i₀) parabLensBdry4D :=
        Metric.cthickening_subset_thickening (δ₁ := ⟨B.ρ_c i₀, (B.hρc0 i₀).le⟩) (B.hρc_lt_hi i₀) _
      obtain ⟨ρ_new, Φ_new, W_new, hρn0, hρn1, hΦn_inj, hΦn_sm, hΦn_bij, hColn_sub, hShelln,
          hFn_eq, hGn_eq, _, hPbadn, hCextn, hFarcn, hGarcn,
          hFinBn, hTrBn, hFinTn, hTrTn, hFinWn, hTrWn, hFinQn⟩ :=
        v6attack_single_step_finWhitney_4d P.continuous_r
          (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 12)
          (by norm_num : 2 * (2 / 5 : ℝ) + (2 / 5) * (1 / 12) ≤ 1) hη_lip
          hKfull_cl isClosed_empty isClosed_empty
          (B.hρc0 i₀) (B.hρc_lt_hi i₀) (B.hρhi_lt i₀)
          (B.hΦ_sm i₀) (B.hΦ_inj i₀) (B.hΦ_bij i₀)
          (B.hφF_cd i₀) (B.hφG_cd i₀) (B.hφG_inv i₀) (B.hδs0 i₀) (B.hδs_lt i₀)
          (B.hφF_ball i₀) (B.hφG_ball i₀)
          (SC.hf_cont i₀) (SC.hf_bdry i₀) (SC.hf_disj i₀) (SC.hf_shell i₀)
          (fun _ _ h => h.elim)
          k_self (fun k => swarmW03_contMDiff_discCoreMap4D _) (fun k v hv => hM0_bdy_K (B_idx k) v hv)
          (by simp)
          (fun s t hs ht => by dsimp only [B_surf]; rw [hk_self]; exact B.hΦ_sheetF i₀ s t hs ht)
          (fun k v hv s t hs ht hEq => by
            rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq
            obtain ⟨hk, hv'⟩ := B.hF_strip_clean i₀ (B_idx k) ⟨v, hv⟩ s t hs ht hEq
            exact ⟨hB_inj (hk.trans hk_self.symm), hv'⟩)
          (fun k v hv s hs => by
            dsimp only [B_surf]; rw [discCoreMap4D_eq_core _ ⟨v, hv⟩]
            exact B.hG_arc_off_B i₀ (B_idx k) ⟨v, hv⟩ s hs)
          t_self (fun t => swarmW03_contMDiff_discCoreMap4D _) (fun t u hu => hPar_bdy_K (T_idx t) u hu)
          (C0.C_par (B.parIdx i₀)).disc (by rw [ht_self])
          (fun t' s hs ht' => by dsimp only [T_surf]; rw [ht_self]; exact B.hΦ_sheetG i₀ t' s hs ht')
          (fun t u hu t' s hs ht' hEq => by
            rw [discCoreMap4D_eq_core _ ⟨u, hu⟩] at hEq
            obtain ⟨ht, hu'⟩ := B.hG_strip_clean_global i₀ (T_idx t) ⟨u, hu⟩ t' s hs ht' hEq
            exact ⟨hT_inj (ht.trans ht_self.symm), hu'⟩)
          (fun t u hu s hs => by
            dsimp only [T_surf]; rw [discCoreMap4D_eq_core _ ⟨u, hu⟩]
            exact B.hF_arc_off_T i₀ (T_idx t) ⟨u, hu⟩ s hs)
          W_prev hW_off_bdry hKext_cpt hcext_sm hcext_off_bdry
          (fun q => swarmW03_contMDiff_discCoreMap4D _)
          (fun q => Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ hcol => by
            rw [discCoreMap4D_eq_core _ ⟨w, hw⟩] at hEq
            exact Set.disjoint_left.mp (B.hCol_disj_whitney i₀ (Q_idx q))
              (Set.image_mono hcth_sub hcol) ⟨⟨w, hw⟩, hEq⟩)
          (fun _ => disjoint_empty _)
          (fun q k => Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ ⟨v, hv, hEqB⟩ => by
            rw [discCoreMap4D_eq_core _ ⟨w, hw⟩] at hEq
            rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEqB
            exact Set.disjoint_left.mp (s24c_baseCap0_disj_whitney outCaps (B_idx k) (Q_idx q))
              ((sub24_baseCap0 outCaps (B_idx k)).disc.range_core_subset ⟨⟨v, hv⟩, hEqB⟩) ⟨⟨w, hw⟩, hEq⟩)
          hPbad_fin
          (fun k v₁ hv₁ v₂ hv₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion.mpr ⟨k, (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩),
              ⟨fun h => hne (congrArg Subtype.val h), by
                rw [← discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩, ← discCoreMap4D_eq_core _ ⟨v₂, hv₂⟩]; exact hEq⟩,
              (discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩).symm⟩))))))))))
          (fun k₁ k₂ hne v₁ hv₁ v₂ hv₂ hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, by
              rw [ite_eq_left hne]
              exact ⟨(⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩), by
                show (sub24_baseCap0 outCaps (B_idx k₁)).disc.core _ = (sub24_baseCap0 outCaps (B_idx k₂)).disc.core _
                rw [← discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩, ← discCoreMap4D_eq_core _ ⟨v₂, hv₂⟩]; exact hEq,
                (discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩).symm⟩⟩⟩))))))))))
          (fun t u₁ hu₁ u₂ hu₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨t, (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩),
              ⟨fun h => hne (congrArg Subtype.val h), by
                rw [← discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩, ← discCoreMap4D_eq_core _ ⟨u₂, hu₂⟩]; exact hEq⟩,
              (discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩).symm⟩)))))))))
          (fun t₁ t₂ hne u₁ hu₁ u₂ hu₂ hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨t₁, Set.mem_iUnion.mpr ⟨t₂, by
              rw [ite_eq_left hne]
              exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), by
                show (C0.C_par (T_idx t₁)).disc.core _ = (C0.C_par (T_idx t₂)).disc.core _
                rw [← discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩, ← discCoreMap4D_eq_core _ ⟨u₂, hu₂⟩]; exact hEq,
                (discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩).symm⟩⟩⟩))))))))
          (fun k t v hv u hu hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨t, (⟨u, hu⟩, ⟨v, hv⟩), by
              show (C0.C_par (T_idx t)).disc.core _ = (sub24_baseCap0 outCaps (B_idx k)).disc.core _
              rw [← discCoreMap4D_eq_core _ ⟨u, hu⟩, ← discCoreMap4D_eq_core _ ⟨v, hv⟩]; exact hEq.symm,
              (discCoreMap4D_eq_core _ ⟨v, hv⟩).symm⟩⟩)))))))
          (fun a q₁ hq₁ q₂ hq₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, (q₁, q₂), ⟨hq₁, hq₂, hne, hEq⟩, rfl⟩))))))
          (fun a₁ a₂ hne q₁ hq₁ q₂ hq₂ hEq => Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨a₂, by
              rw [ite_eq_left hne]; exact ⟨(q₁, q₂), ⟨hq₁, hq₂, hEq⟩, rfl⟩⟩⟩)))))
          (fun a k q hq v hv hEq => Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨k, (q, ⟨v, hv⟩),
              ⟨hq, by rw [← discCoreMap4D_eq_core _ ⟨v, hv⟩]; exact hEq⟩, rfl⟩⟩))))
          (fun a t q hq u hu hEq => Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨t, (q, ⟨u, hu⟩),
              ⟨hq, by rw [← discCoreMap4D_eq_core _ ⟨u, hu⟩]; exact hEq⟩, rfl⟩⟩)))
          (fun a q p hp w hw hEq => Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨q, p,
              ⟨hp, ⟨⟨w, hw⟩, (discCoreMap4D_eq_core _ ⟨w, hw⟩).symm.trans hEq.symm⟩⟩, rfl⟩⟩))
          (fun y hy => by
            rcases hy with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
            · obtain ⟨k, ⟨v₁, v₂⟩, ⟨hne, hEq⟩, rfl⟩ := Set.mem_iUnion.mp h1
              exact Or.inl ⟨k, v₁.1, v₁.2, v₂.1, v₂.2, fun h => hne (Subtype.ext h),
                discCoreMap4D_eq_core _ v₁, (discCoreMap4D_eq_core _ v₂).trans hEq.symm⟩
            · obtain ⟨k₁, h1'⟩ := Set.mem_iUnion.mp h2
              obtain ⟨k₂, h2'⟩ := Set.mem_iUnion.mp h1'
              split_ifs at h2' with hne
              · obtain ⟨⟨v₁, v₂⟩, hEq, rfl⟩ := h2'
                exact Or.inr (Or.inl ⟨k₁, k₂, hne, v₁.1, v₁.2, v₂.1, v₂.2,
                  discCoreMap4D_eq_core _ v₁, (discCoreMap4D_eq_core _ v₂).trans hEq.symm⟩)
              · exact h2'.elim
            · obtain ⟨t, ⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩ := Set.mem_iUnion.mp h3
              exact Or.inr (Or.inr (Or.inl ⟨t, u₁.1, u₁.2, u₂.1, u₂.2, fun h => hne (Subtype.ext h),
                discCoreMap4D_eq_core _ u₁, (discCoreMap4D_eq_core _ u₂).trans hEq.symm⟩))
            · obtain ⟨t₁, h1'⟩ := Set.mem_iUnion.mp h4
              obtain ⟨t₂, h2'⟩ := Set.mem_iUnion.mp h1'
              split_ifs at h2' with hne
              · obtain ⟨⟨u₁, u₂⟩, hEq, rfl⟩ := h2'
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, hne, u₁.1, u₁.2, u₂.1, u₂.2,
                  discCoreMap4D_eq_core _ u₁, (discCoreMap4D_eq_core _ u₂).trans hEq.symm⟩)))
              · exact h2'.elim
            · obtain ⟨k, h1'⟩ := Set.mem_iUnion.mp h5
              obtain ⟨t, ⟨u, v⟩, hEq, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, t, v.1, v.2, u.1, u.2,
                discCoreMap4D_eq_core _ v, (discCoreMap4D_eq_core _ u).trans hEq⟩))))
            · obtain ⟨a, ⟨q₁, _⟩, ⟨hq₁, _, _, _⟩, rfl⟩ := Set.mem_iUnion.mp h6
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q₁, hq₁, rfl⟩))))
            · obtain ⟨a₁, h1'⟩ := Set.mem_iUnion.mp h7
              obtain ⟨a₂, h2'⟩ := Set.mem_iUnion.mp h1'
              split_ifs at h2' with hne
              · obtain ⟨⟨q₁, _⟩, ⟨hq₁, _, _⟩, rfl⟩ := h2'
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, q₁, hq₁, rfl⟩))))
              · exact h2'.elim
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h8
              obtain ⟨k, ⟨q, _⟩, ⟨hq, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, parabLensInt2D_subset_parabLens2D hq, rfl⟩))))
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h9
              obtain ⟨t, ⟨q, _⟩, ⟨hq, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, parabLensInt2D_subset_parabLens2D hq, rfl⟩))))
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h10
              obtain ⟨q, p, ⟨hp, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, p, hp, rfl⟩)))))
      have hWn_shell : ∀ p ∈ parabLens2D, W_new.wCore p ∈ Shell := fun p hp =>
        (hShelln _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening W_new.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩).le
      have hB_of : ∀ α p (v : ClosedD2), p ∈ parabLens2D →
          W_new.wCore p = (sub24_baseCap0 outCaps α).disc.core v → ∃ kb, B_idx kb = α := fun α p v hp hEq =>
        ⟨eB.symm ⟨α, Finset.mem_insert_of_mem <|
          (C0.hM0_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
            ⟨W_new.wCore p, (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, hEq.symm⟩, hWn_shell p hp⟩⟩,
          by simp [B_idx]⟩
      have hT_of : ∀ c p (u : ClosedD2), p ∈ parabLens2D →
          W_new.wCore p = (C0.C_par c).disc.core u → ∃ tb, T_idx tb = c := fun c p u hp hEq =>
        ⟨eT.symm ⟨c, Finset.mem_insert_of_mem <|
          (C0.hCpar_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
            ⟨W_new.wCore p, (C0.C_par c).disc.range_core_subset ⟨u, hEq.symm⟩, hWn_shell p hp⟩⟩,
          by simp [T_idx]⟩
      let aOf (j : B.Idx) (hj : e j < n) : Fin W_fin.card := eW.symm ⟨j, hWset_fin.mem_toFinset.mpr hj⟩
      have hW_aOf : ∀ j (hj : e j < n), (W_prev (aOf j hj)).wCore = (st.pack j hj).2.2.wCore := fun j hj => by
        have hEq : W_idx (aOf j hj) = j := by simp [W_idx, aOf]
        dsimp only [W_prev]; generalize hW_lt (aOf j hj) = h1; revert h1; rw [hEq]; intro _; rfl
      have hOff_F_i0 : ∀ j, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
          W_new.wCore p ≠ B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0])) := fun j p hp s hs hEq => by
        by_cases hji : j = i₀
        · subst hji; exact hFarcn p hp s hs hEq
        · let c : Fin C_fin.card := eC0.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ <|
            (hFarc_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, ⟨s, abs_le.mp hs, hEq.symm⟩,
                hWn_shell p (parabLensInt2D_subset_parabLens2D hp)⟩, hji⟩⟩
          have hc : C_idx c = j := by simp [C_idx, c]
          let ci := eCext.symm (Sum.inl c)
          refine hCextn ci p hp (WithLp.toLp 2 ![s])
            (by dsimp only [K_ext, ci]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]; exact hs) ?_
          dsimp only [curve_ext, ci]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]
          exact hEq.trans (B.hΦ_sheetF j s 0 hs (by simp [(B.hδs0 j).le]))
      have hOff_G_i0 : ∀ j, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
          W_new.wCore p ≠ B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s])) := fun j p hp s hs hEq => by
        by_cases hji : j = i₀
        · subst hji; exact hGarcn p hp s hs hEq
        · let c : Fin C_fin.card := eC0.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ <|
            (hGarc_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, ⟨s, abs_le.mp hs, hEq.symm⟩,
                hWn_shell p (parabLensInt2D_subset_parabLens2D hp)⟩, hji⟩⟩
          have hc : C_idx c = j := by simp [C_idx, c]
          let ci := eCext.symm (Sum.inr c)
          refine hCextn ci p hp (WithLp.toLp 2 ![s])
            (by dsimp only [K_ext, ci]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]; exact hs) ?_
          dsimp only [curve_ext, ci]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]
          exact hEq.trans (B.hΦ_sheetG j 0 s hs (by simp [(B.hδs0 j).le]))
      let pk (j : B.Idx) (hj : e j < n + 1) :
          Σ (ρ : ℝ) (Φ : Euc4 → M),
            FramedWhitneyDiscOnCollar4D r η_W K_full ρ Φ :=
        if h : e j < n then st.pack j h else ⟨ρ_new, Φ_new, W_new⟩
      have hpk_lt : ∀ j hj (h : e j < n), pk j hj = st.pack j h := fun j hj h => by
        dsimp only [pk]; rw [dite_eq_left h]
      have hpk_eq : ∀ j hj (h : ¬ e j < n), j = i₀ ∧ pk j hj = ⟨ρ_new, Φ_new, W_new⟩ := fun j hj h =>
        ⟨he_inj (by omega), by dsimp only [pk]; rw [dite_eq_right h]⟩
      refine ⟨{
        pack := pk
        hρ0 := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hρ0 j h
                              rw [(hpk_eq j hj h).2]; exact hρn0
        hρ1 := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hρ1 j h
                              rw [(hpk_eq j hj h).2]; exact hρn1
        hΦ_sm := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_sm j h
                                rw [(hpk_eq j hj h).2]; exact hΦn_sm
        hΦ_inj := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_inj j h
                                 rw [(hpk_eq j hj h).2]; exact hΦn_inj
        hΦ_bij := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_bij j h
                                 rw [(hpk_eq j hj h).2]; exact hΦn_bij
        hCol_sub := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hCol_sub j h
          · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hColn_sub
        hW_shell := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hW_shell j h
          · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hShelln
        hF_eq := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hF_eq j h
          · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hFn_eq
        hG_eq := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hG_eq j h
          · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hGn_eq
        hOff_Farc := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hOff_Farc j h
          · rw [(hpk_eq j hj h).2]; exact hOff_F_i0
        hOff_Garc := fun j hj => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hOff_Garc j h
          · rw [(hpk_eq j hj h).2]; exact hOff_G_i0
        hFin_M0 := fun j hj α => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hFin_M0 j h α
          · rw [(hpk_eq j hj h).2]
            by_cases hα : α ∈ B_fin
            · let kb := eB.symm ⟨α, hα⟩; have hkb : B_idx kb = α := by simp [B_idx, kb]
              refine ((hFinBn kb).preimage (f := Prod.map id Subtype.val)
                (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
              rintro ⟨p, v⟩ ⟨hp, hEq⟩
              exact ⟨hp, v.2, by dsimp only [Prod.map, id]; rw [hkb, discCoreMap4D_eq_core]; exact hEq⟩
            · refine Set.finite_empty.subset ?_; rintro ⟨p, v⟩ ⟨hp, hEq⟩
              obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
              exact hα (hkb ▸ (eB kb).2)
        hTr_M0 := fun j hj α p v hp hEq => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq ⊢; exact st.hTr_M0 j h α p v hp hEq
          · rw [(hpk_eq j hj h).2] at hEq ⊢
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            have := (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).1
            rwa [hkb] at this
        hNoDP_W_M0 := fun j hj α p v hp hEq => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq ⊢; exact st.hNoDP_W_M0 j h α p v hp hEq
          · rw [(hpk_eq j hj h).2] at hEq ⊢
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            exact (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).2
        hNoDP_M0_M0 := fun j hj α p v hp hEq v' hv' => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq hv'; exact st.hNoDP_M0_M0 j h α p v hp hEq v' hv'
          · rw [(hpk_eq j hj h).2] at hEq hv'
            by_contra hne
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Set.mem_iUnion.mpr ⟨kb, (v, v'), ⟨Ne.symm hne, by rw [hkb]; exact hEq.symm.trans hv'.symm⟩,
                by rw [hkb]; exact hEq.symm⟩))))))))))
        hNoCross_M0_M0 := fun j hj α β hαβ p v hp hEq ⟨w, hw⟩ => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq hw; exact st.hNoCross_M0_M0 j h α β hαβ p v hp hEq ⟨w, hw⟩
          · rw [(hpk_eq j hj h).2] at hEq hw
            obtain ⟨k₁, hk₁⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            obtain ⟨k₂, hk₂⟩ := hB_of β p w (parabLensInt2D_subset_parabLens2D hp) hw.symm
            have hk : k₁ ≠ k₂ := fun he => hαβ (hk₁.symm.trans ((congrArg B_idx he).trans hk₂))
            exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, by
                rw [ite_eq_left hk]
                exact ⟨(v, w), by rw [hk₁, hk₂]; exact hEq.symm.trans hw.symm, by rw [hk₁]; exact hEq.symm⟩⟩⟩))))))))))
        hNoPar_M0 := fun j hj α c p v hp hEq ⟨u, hu⟩ => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq hu; exact st.hNoPar_M0 j h α c p v hp hEq ⟨u, hu⟩
          · rw [(hpk_eq j hj h).2] at hEq hu
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hu.symm
            exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨kb, Set.mem_iUnion.mpr ⟨tb, (u, v),
                by rw [htb, hkb]; exact hu.trans hEq, by rw [hkb]; exact hEq.symm⟩⟩)))))))
        hFin_par := fun j hj c => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hFin_par j h c
          · rw [(hpk_eq j hj h).2]
            by_cases hc : c ∈ T_fin
            · let tb := eT.symm ⟨c, hc⟩; have htb : T_idx tb = c := by simp [T_idx, tb]
              refine ((hFinTn tb).preimage (f := Prod.map id Subtype.val)
                (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
              rintro ⟨p, u⟩ ⟨hp, hEq⟩
              exact ⟨hp, u.2, by dsimp only [Prod.map, id]; rw [htb, discCoreMap4D_eq_core]; exact hEq⟩
            · refine Set.finite_empty.subset ?_; rintro ⟨p, u⟩ ⟨hp, hEq⟩
              obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
              exact hc (htb ▸ (eT tb).2)
        hTr_par := fun j hj c p u hp hEq => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq ⊢; exact st.hTr_par j h c p u hp hEq
          · rw [(hpk_eq j hj h).2] at hEq ⊢
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
            have := (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).1
            rwa [htb] at this
        hNoDP_W_par := fun j hj c p u hp hEq => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq ⊢; exact st.hNoDP_W_par j h c p u hp hEq
          · rw [(hpk_eq j hj h).2] at hEq ⊢
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
            exact (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).2
        hNoDP_par_par := fun j hj c p u hp hEq u' hu' => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h] at hEq hu'; exact st.hNoDP_par_par j h c p u hp hEq u' hu'
          · rw [(hpk_eq j hj h).2] at hEq hu'
            by_contra hne
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨tb, (u, u'), ⟨Ne.symm hne, by rw [htb]; exact hEq.symm.trans hu'.symm⟩,
                by rw [htb]; exact hEq.symm⟩)))))))))
        hFin_cross := fun i hi j hj hij => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1, hpk_lt j hj h2]; exact st.hFin_cross i h1 j h2 hij
          · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2]
            refine ((hFinWn (aOf i h1)).image Prod.swap).subset ?_
            rintro ⟨p, q⟩ ⟨hp, hq, hEq⟩
            exact ⟨(q, p), ⟨hq, hp, by rw [hW_aOf i h1]; exact hEq.symm⟩, rfl⟩
          · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2]
            refine (hFinWn (aOf j h2)).subset ?_
            rintro ⟨p, q⟩ ⟨hp, hq, hEq⟩; exact ⟨hp, hq, by rw [hW_aOf j h2]; exact hEq⟩
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hCross_int := fun i hi j hj hij p hp q hq hEq => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1, hpk_lt j hj h2] at hEq; exact st.hCross_int i h1 j h2 hij p hp q hq hEq
          · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2] at hEq
            have := hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)
            exact ⟨this.2.1, this.1⟩
          · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2] at hEq
            have := hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)
            exact ⟨this.1, this.2.1⟩
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hTr_cross := fun i hi j hj hij p hp q hq => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1, hpk_lt j hj h2]; exact st.hTr_cross i h1 j h2 hij p hp q hq
          · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2]; intro hEq
            have := (hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)).2.2.1
            rw [hW_aOf i h1] at this; exact s24c_tr_symm this hEq
          · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2]; intro hEq
            have := (hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)).2.2.1
            rw [hW_aOf j h2] at this; exact this hEq
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hNoDP_cross := fun i hi j hj hij p hp q hq hEq p' hp' hpp' => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1] at hEq ⊢; rw [hpk_lt j hj h2] at hEq
            exact st.hNoDP_cross i h1 j h2 hij p hp q hq hEq p' hp' hpp'
          · rw [hpk_lt i hi h1] at hEq ⊢; rw [(hpk_eq j hj h2).2] at hEq
            intro hdp
            have hq_int := (hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)).1
            exact hPbadn q hq_int (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i h1, (p, p'), ⟨hp, hp', Ne.symm hpp', by
                rw [hW_aOf i h1]; exact hdp.symm⟩, by rw [hW_aOf i h1]; exact hEq⟩))))))
          · rw [(hpk_eq i hi h1).2] at hEq ⊢; rw [hpk_lt j hj h2] at hEq
            exact (hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)).2.2.2 p' hp' hpp'
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hNoM0_cross := fun i hi j hj hij α p v hp hEq ⟨q, hq, hqEq⟩ => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
            exact st.hNoM0_cross i h1 j h2 hij α p v hp hEq ⟨q, hq, hqEq⟩
          · rw [hpk_lt i hi h1] at hEq hqEq; rw [(hpk_eq j hj h2).2] at hqEq
            have hq_int := (hTrWn (aOf i h1) q hq p (parabLensInt2D_subset_parabLens2D hp)
              (by rw [hW_aOf i h1]; exact hqEq)).1
            obtain ⟨kb, hkb⟩ := hB_of α q v hq (hqEq.trans hEq)
            exact hPbadn q hq_int (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨kb, (p, v),
                ⟨hp, by rw [hW_aOf i h1, hkb]; exact hEq⟩, by rw [hW_aOf i h1]; exact hqEq.symm⟩⟩))))
          · rw [(hpk_eq i hi h1).2] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
            have hp_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
              (by rw [hW_aOf j h2]; exact hqEq.symm)).1
            have hq_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
              (by rw [hW_aOf j h2]; exact hqEq.symm)).2.1
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hPbadn p hp_int (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j h2, Set.mem_iUnion.mpr ⟨kb, (q, v),
                ⟨hq_int, by rw [hW_aOf j h2, hkb]; exact hqEq.trans hEq⟩,
                by rw [hW_aOf j h2]; exact hqEq⟩⟩))))
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hNoPar_cross := fun i hi j hj hij c p u hp hEq ⟨q, hq, hqEq⟩ => by
          by_cases h1 : e i < n <;> by_cases h2 : e j < n
          · rw [hpk_lt i hi h1] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
            exact st.hNoPar_cross i h1 j h2 hij c p u hp hEq ⟨q, hq, hqEq⟩
          · rw [hpk_lt i hi h1] at hEq hqEq; rw [(hpk_eq j hj h2).2] at hqEq
            have hq_int := (hTrWn (aOf i h1) q hq p (parabLensInt2D_subset_parabLens2D hp)
              (by rw [hW_aOf i h1]; exact hqEq)).1
            obtain ⟨tb, htb⟩ := hT_of c q u hq (hqEq.trans hEq)
            exact hPbadn q hq_int (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨tb, (p, u),
                ⟨hp, by rw [hW_aOf i h1, htb]; exact hEq⟩, by rw [hW_aOf i h1]; exact hqEq.symm⟩⟩)))
          · rw [(hpk_eq i hi h1).2] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
            have hq_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
              (by rw [hW_aOf j h2]; exact hqEq.symm)).2.1
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hPbadn p hp (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j h2, Set.mem_iUnion.mpr ⟨tb, (q, u),
                ⟨hq_int, by rw [hW_aOf j h2, htb]; exact hqEq.trans hEq⟩,
                by rw [hW_aOf j h2]; exact hqEq⟩⟩)))
          · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
        hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ q₂ h1i h2i hq₁ hq₂ hEq₁ hEq₂ => by
          by_cases h1 : e i < n
          · rw [hpk_lt i hi h1] at hEq₁ hEq₂
            by_cases hj1 : e j₁ < n <;> by_cases hj2 : e j₂ < n
            · rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
              exact st.hCross_uniq i h1 p hp j₁ hj1 q₁ j₂ hj2 q₂ h1i h2i hq₁ hq₂ hEq₁ hEq₂
            · rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [(hpk_eq j₂ hj₂ hj2).2] at hEq₂
              have hq2i := (hTrWn (aOf i h1) q₂ hq₂ p hp (by rw [hW_aOf i h1]; exact hEq₂.symm)).1
              have ha : aOf i h1 ≠ aOf j₁ hj1 := fun h => h1i.symm (by
                have := congrArg W_idx h; simpa [W_idx, aOf] using this)
              exact False.elim (hPbadn q₂ hq2i (Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨aOf j₁ hj1, by
                  rw [ite_eq_left ha]
                  exact ⟨(p, q₁), ⟨hp, hq₁, by rw [hW_aOf i h1, hW_aOf j₁ hj1]; exact hEq₁⟩,
                    by rw [hW_aOf i h1]; exact hEq₂⟩⟩⟩))))))
            · rw [(hpk_eq j₁ hj₁ hj1).2] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
              have hq1i := (hTrWn (aOf i h1) q₁ hq₁ p hp (by rw [hW_aOf i h1]; exact hEq₁.symm)).1
              have ha : aOf i h1 ≠ aOf j₂ hj2 := fun h => h2i.symm (by
                have := congrArg W_idx h; simpa [W_idx, aOf] using this)
              exact False.elim (hPbadn q₁ hq1i (Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨aOf j₂ hj2, by
                  rw [ite_eq_left ha]
                  exact ⟨(p, q₂), ⟨hp, hq₂, by rw [hW_aOf i h1, hW_aOf j₂ hj2]; exact hEq₂⟩,
                    by rw [hW_aOf i h1]; exact hEq₁⟩⟩⟩))))))
            · obtain ⟨rfl, he1⟩ := hpk_eq j₁ hj₁ hj1
              obtain ⟨hj2e, he2⟩ := hpk_eq j₂ hj₂ hj2
              rw [he1] at hEq₁; rw [he2] at hEq₂
              refine ⟨hj2e.symm, ?_⟩
              by_contra hqne
              exact (hTrWn (aOf i h1) q₁ hq₁ p hp (by rw [hW_aOf i h1]; exact hEq₁.symm)).2.2.2
                q₂ hq₂ (Ne.symm hqne) (hEq₂.symm.trans hEq₁)
          · obtain ⟨rfl, hei⟩ := hpk_eq i hi h1
            have hj1 : e j₁ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) fun h => h1i (he_inj (h.trans hi₀.symm))
            have hj2 : e j₂ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) fun h => h2i (he_inj (h.trans hi₀.symm))
            rw [hei] at hEq₁ hEq₂; rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
            have hpi := (hTrWn (aOf j₁ hj1) p hp q₁ hq₁ (by rw [hW_aOf j₁ hj1]; exact hEq₁)).1
            by_cases hjj : j₁ = j₂
            · subst hjj; refine ⟨rfl, ?_⟩
              by_contra hqne
              exact hPbadn p hpi (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf j₁ hj1, (q₁, q₂),
                  ⟨hq₁, hq₂, hqne, by rw [hW_aOf j₁ hj1]; exact hEq₁.symm.trans hEq₂⟩,
                  by rw [hW_aOf j₁ hj1]; exact hEq₁.symm⟩))))))
            · have ha : aOf j₁ hj1 ≠ aOf j₂ hj2 := fun h => hjj (by
                have := congrArg W_idx h; simpa [W_idx, aOf] using this)
              exact False.elim (hPbadn p hpi (Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf j₁ hj1, Set.mem_iUnion.mpr ⟨aOf j₂ hj2, by
                  rw [ite_eq_left ha]
                  exact ⟨(q₁, q₂), ⟨hq₁, hq₂, by rw [hW_aOf j₁ hj1, hW_aOf j₂ hj2]; exact hEq₁.symm.trans hEq₂⟩,
                    by rw [hW_aOf j₁ hj1]; exact hEq₁.symm⟩⟩⟩))))))
        hFin_whit := fun j hj l => by
          by_cases h : e j < n
          · rw [hpk_lt j hj h]; exact st.hFin_whit j h l
          · rw [(hpk_eq j hj h).2]
            by_cases hl : l ∈ Q_fin
            · let qb := eQ.symm ⟨l, hl⟩; have hqb : Q_idx qb = l := by simp [Q_idx, qb]
              refine (hFinQn qb).subset fun p ⟨hp, w, hw⟩ => ⟨hp, w.1, w.2, ?_⟩
              rw [hqb, discCoreMap4D_eq_core]; exact hw
            · refine Set.finite_empty.subset fun p ⟨hp, w, hw⟩ => hl ?_
              exact (Qv.Q.S.whitney_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
                ⟨W_new.wCore p, (Qv.Q.S.whitney l).range_core_subset ⟨w, hw⟩, hWn_shell p hp⟩
      }, fun j hj => hpk_lt j (Nat.lt_succ_of_lt hj) hj⟩
    · have hlt : ∀ j, e j < n + 1 → e j < n := fun j hj =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h => hex ⟨j, h⟩
      exact ⟨{
        pack := fun j hj => st.pack j (hlt j hj)
        hρ0 := fun j hj => st.hρ0 j _
        hρ1 := fun j hj => st.hρ1 j _
        hΦ_sm := fun j hj => st.hΦ_sm j _
        hΦ_inj := fun j hj => st.hΦ_inj j _
        hΦ_bij := fun j hj => st.hΦ_bij j _
        hCol_sub := fun j hj => st.hCol_sub j _
        hW_shell := fun j hj => st.hW_shell j _
        hF_eq := fun j hj => st.hF_eq j _
        hG_eq := fun j hj => st.hG_eq j _
        hOff_Farc := fun j hj => st.hOff_Farc j _
        hOff_Garc := fun j hj => st.hOff_Garc j _
        hFin_M0 := fun j hj => st.hFin_M0 j _
        hTr_M0 := fun j hj => st.hTr_M0 j _
        hNoDP_W_M0 := fun j hj => st.hNoDP_W_M0 j _
        hNoDP_M0_M0 := fun j hj => st.hNoDP_M0_M0 j _
        hNoCross_M0_M0 := fun j hj => st.hNoCross_M0_M0 j _
        hNoPar_M0 := fun j hj => st.hNoPar_M0 j _
        hFin_par := fun j hj => st.hFin_par j _
        hTr_par := fun j hj => st.hTr_par j _
        hNoDP_W_par := fun j hj => st.hNoDP_W_par j _
        hNoDP_par_par := fun j hj => st.hNoDP_par_par j _
        hFin_cross := fun i hi j hj => st.hFin_cross i _ j _
        hCross_int := fun i hi j hj => st.hCross_int i _ j _
        hTr_cross := fun i hi j hj => st.hTr_cross i _ j _
        hNoDP_cross := fun i hi j hj => st.hNoDP_cross i _ j _
        hNoM0_cross := fun i hi j hj => st.hNoM0_cross i _ j _
        hNoPar_cross := fun i hi j hj => st.hNoPar_cross i _ j _
        hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ => st.hCross_uniq i _ p hp j₁ _ q₁ j₂ _
        hFin_whit := fun j hj => st.hFin_whit j _
      }, fun _ _ => rfl⟩
  let st0 : S24CStepDState B K_par e 0 := {
    pack := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ1 := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_sm := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_inj := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_bij := fun _ h => (Nat.not_lt_zero _ h).elim
    hCol_sub := fun _ h => (Nat.not_lt_zero _ h).elim
    hW_shell := fun _ h => (Nat.not_lt_zero _ h).elim
    hF_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hG_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Farc := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Garc := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_M0_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoCross_M0_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoPar_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_par_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_int := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoM0_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoPar_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_uniq := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_whit := fun _ h => (Nat.not_lt_zero _ h).elim
  }
  let stepFn : ∀ n : ℕ, S24CStepDState B K_par e n :=
    Nat.rec st0 fun n st => Classical.choose (hStep n st)
  have hStep_eq : ∀ n i (hi : e i < n),
      (stepFn (n + 1)).pack i (Nat.lt_succ_of_lt hi) = (stepFn n).pack i hi :=
    fun n => Classical.choose_spec (hStep n (stepFn n))
  have hStab : ∀ (i : B.Idx) (m : ℕ) (hm : e i < m),
      (stepFn m).pack i hm = (stepFn (e i + 1)).pack i (Nat.lt_succ_self _) := by
    intro i m
    induction m with
    | zero => intro h; exact (Nat.not_lt_zero _ h).elim
    | succ m ih =>
      intro hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact (hStep_eq m i hlt).trans (ih hlt)
      · subst heq; rfl
  have hW_stab : ∀ (i : B.Idx) (m : ℕ) (hm : e i < m),
      ((stepFn m).pack i hm).2.2.wCore = ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.2.wCore :=
    fun i m hm => by rw [hStab i m hm]
  exact ⟨{
    ρ' := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).1
    Φ' := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.1
    W := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.2
    hρ'0 := fun i => (stepFn (e i + 1)).hρ0 i _
    hρ'1 := fun i => (stepFn (e i + 1)).hρ1 i _
    hΦ'_sm := fun i => (stepFn (e i + 1)).hΦ_sm i _
    hΦ'_inj := fun i => (stepFn (e i + 1)).hΦ_inj i _
    hΦ'_bij := fun i => (stepFn (e i + 1)).hΦ_bij i _
    hCol_sub := fun i => (stepFn (e i + 1)).hCol_sub i _
    hW_shell := fun i => (stepFn (e i + 1)).hW_shell i _
    hF_eq := fun i => (stepFn (e i + 1)).hF_eq i _
    hG_eq := fun i => (stepFn (e i + 1)).hG_eq i _
    hOff_Farc := fun i => (stepFn (e i + 1)).hOff_Farc i _
    hOff_Garc := fun i => (stepFn (e i + 1)).hOff_Garc i _
    hFin_M0 := fun i => (stepFn (e i + 1)).hFin_M0 i _
    hTr_M0 := fun i => (stepFn (e i + 1)).hTr_M0 i _
    hNoDP_W_M0 := fun i => (stepFn (e i + 1)).hNoDP_W_M0 i _
    hNoDP_M0_M0 := fun i => (stepFn (e i + 1)).hNoDP_M0_M0 i _
    hNoCross_M0_M0 := fun i => (stepFn (e i + 1)).hNoCross_M0_M0 i _
    hNoPar_M0 := fun i => (stepFn (e i + 1)).hNoPar_M0 i _
    hFin_par := fun i => (stepFn (e i + 1)).hFin_par i _
    hTr_par := fun i => (stepFn (e i + 1)).hTr_par i _
    hNoDP_W_par := fun i => (stepFn (e i + 1)).hNoDP_W_par i _
    hNoDP_par_par := fun i => (stepFn (e i + 1)).hNoDP_par_par i _
    hFin_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hFin_cross i hi j hj hij
    hCross_int := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hCross_int i hi j hj hij
    hTr_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hTr_cross i hi j hj hij
    hNoDP_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoDP_cross i hi j hj hij
    hNoM0_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoM0_cross i hi j hj hij
    hNoPar_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoPar_cross i hi j hj hij
    hCross_uniq := fun i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 hE1 hE2 => by
      let m := max (e i) (max (e j₁) (e j₂)) + 1
      have hi : e i < m := by omega
      have hj1 : e j₁ < m := by omega
      have hj2 : e j₂ < m := by omega
      exact (stepFn m).hCross_uniq i hi p hp j₁ hj1 q₁ j₂ hj2 q₂ h1 h2 hq1 hq2
        (by rw [hW_stab i m hi, hW_stab j₁ m hj1]; exact hE1)
        (by rw [hW_stab i m hi, hW_stab j₂ m hj2]; exact hE2)
    hFin_whit := fun i => (stepFn (e i + 1)).hFin_whit i _
  }⟩

end StepDOutputAndHelpers

#print axioms s24c_stepD_finWhitney_sweep

end Poincare4DModern.Core
