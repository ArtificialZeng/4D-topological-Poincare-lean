import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D1B_C0CloseShellResmooth4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePointsRelativeGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step D — Module 03D2B1: General Vertical-Corridor `L_safe` Triple-Point Barrier & Collar-Contained Rebase
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B1_SlopeBarrierAndRebase4D`)

Exports the complete general-corridor triple-point / rebase primitives for Step D (`03D2B2` / `03D2C`),
handling BOTH height-cut separation (`#55`) AND `#79`'s general `c = 0` vertical-corridor `w₀`-detour:
1. **`v6attack_corridor_of_vertical_clear`**:
   Given ANY continuous `f_core` on `parabLens2D` satisfying the literal 1-line `c = 0` corridor
   condition `∀ p ∈ parabLens2D, f_core p ∈ K_MB → ∀ τ ∈ Icc 0 1, f_core (γ₀ p τ) ∉ K_bB`,
   builds compact downward-closed `A_lo` + compact upward-closed `A_hi` (`A_lo ∪ A_hi = parabLens2D`)
   and a `C⁰` radius `δ_cor > 0` such that EVERY `w₀` within `< δ_cor` of `f_core` keeps
   `w₀ '' A_lo` off `K_bB` AND `w₀ '' A_hi` off `K_MB`!
2. **`v6attack_eliminate_triple_points_corridor_4d`**:
   Runs `eliminate_whitney_triple_points_preserving_germs_4d` with `L := L_safe ∪ L_keep`,
   eliminating ALL triple points while preserving exact germs on `L_keep` AND preserving BOTH
   `S'.wCore '' A_lo ∩ K_bB = ∅` and `S'.wCore '' A_hi ∩ K_MB = ∅` verbatim via 1D IVT!
3. **`v6attack_slope_zero_of_corridor`**:
   5-line derivation of `hDisc_open_slope_off_capBdy` (`c = 0`) from `(A_lo, A_hi)` corridor!
4. **`v6attack_rebase_and_shrink_collar_4d`**:
   Rebases a cleaned `CleanWhitneyState` via `CleanWhitneyState.exists_rebased_framed_whitney` and
   shrinks `ρ'' ≤ ρ'` so the new collar `S'.Ψ_W '' thickening ρ'' parabLensBdry4D` stays inside
   `Φ_col '' thickening ρ_c parabLensBdry4D` (preserving `hCol_bdry_pw`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section SlopeBarrierAndRebase

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma v6_euc2_core_embed_cont :
    Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  have hpi : Continuous (fun p : Euc 2 => fun k : Fin 4 => (![(0 : ℝ), p 0, p 1, 0] : Fin 4 → ℝ) k) := by
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

private lemma v6_parabLens4D_of_2D {p : Euc 2} (hp : p ∈ parabLens2D) :
    (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLens4D :=
  ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩

private lemma v6_parabLensBdry4D_of_2D {p : Euc 2} (hp : p ∈ parabLensBdry2D) :
    (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D :=
  ⟨rfl, rfl, hp.1, hp.2⟩

omit [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma v6_finite_pos_dist_of_closed {Y : Set M} (hY_fin : Y.Finite)
    {A : Set M} (hA_cl : IsClosed A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ Y, y ∉ A → ∀ z ∈ A, 2 * ρ < dist y z := by
  classical
  have hpt : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∉ A → ∀ z ∈ A, 2 * r < dist y z) := by
    intro y
    by_cases hyA : y ∈ A
    · exact ⟨1, zero_lt_one, fun h => absurd hyA h⟩
    · obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hA_cl.isOpen_compl y hyA
      refine ⟨δ / 3, by positivity, fun _ z hz => ?_⟩
      by_contra hle; push Not at hle
      have hmem : z ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, dist_comm]; linarith
      exact hδsub hmem hz
  choose rad hrad0 hrad using hpt
  let S_r : Finset ℝ := insert 1 (hY_fin.toFinset.image rad)
  let ρ := S_r.min' (Finset.insert_nonempty _ _)
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨y, _, rfl⟩; exact hrad0 y
  refine ⟨ρ, hρ0, fun y hy hyA z hz => ?_⟩
  have hmem : rad y ∈ S_r :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hY_fin.mem_toFinset.mpr hy, rfl⟩)
  have hle : ρ ≤ rad y := Finset.min'_le S_r _ hmem
  linarith [hrad y hyA z hz]

omit [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma v6_finite_pair_sep {Y : Set M} (hY_fin : Y.Finite) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 3 * ρ < dist y₁ y₂ := by
  classical
  let fs : Finset M := hY_fin.toFinset
  let pairs : Finset (M × M) := (fs ×ˢ fs).filter fun p => p.1 ≠ p.2
  let S_r : Finset ℝ := insert 1 (pairs.image fun p => dist p.1 p.2 / 4)
  let ρ := S_r.min' (Finset.insert_nonempty _ _)
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
      have hne := (Finset.mem_filter.mp hp).2
      exact div_pos (dist_pos.mpr hne) (by norm_num)
  refine ⟨ρ, hρ0, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
  have hp : (y₁, y₂) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hY_fin.mem_toFinset.mpr hy₁, hY_fin.mem_toFinset.mpr hy₂⟩, hne⟩
  have hle : ρ ≤ dist y₁ y₂ / 4 :=
    Finset.min'_le S_r _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(y₁, y₂), hp, rfl⟩))
  have hd_pos : 0 < dist y₁ y₂ := dist_pos.mpr hne
  linarith

private lemma v6_parabGuiding0_apply (p : Euc 2) (τ : ℝ) :
    parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]) =
      WithLp.toLp 2 ![p 0, (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1))] := by
  ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]

private lemma v6_parabGuiding0_mem_lens {p : Euc 2} (hp : p ∈ parabLens2D)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D := by
  rw [v6_parabGuiding0_apply]
  have hL : 0 ≤ p 1 - (p 0 ^ 2 - 1) := by linarith [hp.2.1]
  refine ⟨by simpa using hp.1, ?_, ?_⟩
  · change p 0 ^ 2 - 1 ≤ (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1)); nlinarith [hτ.1]
  · change (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1)) ≤ 1 - p 0 ^ 2; nlinarith [hτ.2, hp.2.2]

private lemma v6_parabGuiding0_continuous :
    Continuous (fun q : Euc 2 × ℝ =>
      parabGuidingArcDiffeo (q.1 0) (q.1 1) 0 (WithLp.toLp 2 ![(0 : ℝ), q.2])) := by
  have hEq : (fun q : Euc 2 × ℝ =>
      parabGuidingArcDiffeo (q.1 0) (q.1 1) 0 (WithLp.toLp 2 ![(0 : ℝ), q.2])) =
      fun q : Euc 2 × ℝ => WithLp.toLp 2 ![q.1 0, (q.1 0 ^ 2 - 1) + q.2 * (q.1 1 - (q.1 0 ^ 2 - 1))] := by
    funext q; exact v6_parabGuiding0_apply q.1 q.2
  rw [hEq]
  have h0 : Continuous (fun q : Euc 2 × ℝ => q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
  have h1 : Continuous (fun q : Euc 2 × ℝ => q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
    fin_cases k
    · exact h0
    · exact ((h0.pow 2).sub continuous_const).add (continuous_snd.mul (h1.sub ((h0.pow 2).sub continuous_const))))

/-- **General `C⁰`-Stable Downward/Upward Corridor Extraction (`v6attack_corridor_of_vertical_clear`)**:
From the literal 1-line `c = 0` vertical corridor condition on a continuous `f_core` on `parabLens2D`
(satisfied by BOTH `#55` height-cut AND `#79` `w₀`-detour at `basisB j`!), extracts:
- compact downward-closed `A_lo ⊆ parabLens2D`,
- compact upward-closed `A_hi ⊆ parabLens2D` with `A_lo ∪ A_hi = parabLens2D`, and
- `δ_cor > 0` such that EVERY `wCore` within `< δ_cor` of `f_core` on `parabLens2D` keeps
  `wCore '' A_lo` disjoint from `K_bB` AND `wCore '' A_hi` disjoint from `K_MB`! -/
theorem v6attack_corridor_of_vertical_clear
    {f_core : Euc 2 → M} (hf_cont : ContinuousOn f_core parabLens2D)
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hVert : ∀ p ∈ parabLens2D, f_core p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) :
    ∃ (A_lo A_hi : Set (Euc 2)) (δ_cor : ℝ),
      IsCompact A_lo ∧ A_lo ⊆ parabLens2D ∧
      (∀ p ∈ A_lo, ∀ q ∈ parabLens2D, q 0 = p 0 → q 1 ≤ p 1 → q ∈ A_lo) ∧
      IsCompact A_hi ∧ A_hi ⊆ parabLens2D ∧
      (∀ p ∈ A_hi, ∀ q ∈ parabLens2D, q 0 = p 0 → p 1 ≤ q 1 → q ∈ A_hi) ∧
      A_lo ∪ A_hi = parabLens2D ∧
      0 < δ_cor ∧
      (∀ wCore : Euc 2 → M, (∀ p ∈ parabLens2D, dist (wCore p) (f_core p) < δ_cor) →
        (∀ p ∈ A_lo, wCore p ∉ K_bB) ∧ (∀ p ∈ A_hi, wCore p ∉ K_MB)) := by
  let γ0 : Euc 2 × ℝ → Euc 2 := fun q =>
    parabGuidingArcDiffeo (q.1 0) (q.1 1) 0 (WithLp.toLp 2 ![(0 : ℝ), q.2])
  let C_MB : Set (Euc 2) := parabLens2D ∩ f_core ⁻¹' K_MB
  have hCMB_cpt : IsCompact C_MB :=
    isCompact_parabLens2D.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKMB_cl)
      Set.inter_subset_left
  let C_bad : Set (Euc 2) :=
    Prod.fst '' ((parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) ∩ (f_core ∘ γ0) ⁻¹' K_bB)
  have hCbad_cpt : IsCompact C_bad := by
    have hcomp_cont : ContinuousOn (f_core ∘ γ0) (parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) :=
      hf_cont.comp v6_parabGuiding0_continuous.continuousOn fun q hq =>
        v6_parabGuiding0_mem_lens hq.1 hq.2
    have hprod_cpt : IsCompact (parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_parabLens2D.prod isCompact_Icc
    have hsub_cpt : IsCompact ((parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) ∩ (f_core ∘ γ0) ⁻¹' K_bB) :=
      hprod_cpt.of_isClosed_subset
        (hcomp_cont.preimage_isClosed_of_isClosed hprod_cpt.isClosed hKbB_cl)
        Set.inter_subset_left
    exact hsub_cpt.image continuous_fst
  have hCMB_sub_compl : C_MB ⊆ C_badᶜ := by
    intro p hp hbad
    rcases hbad with ⟨⟨p', τ⟩, ⟨⟨hp', hτ⟩, hb⟩, rfl⟩
    exact hVert p' hp.1 hp.2 τ hτ hb
  obtain ⟨r_lo, hrlo0, hrlo_sub⟩ :=
    hCMB_cpt.exists_thickening_subset_open hCbad_cpt.isClosed.isOpen_compl hCMB_sub_compl
  let B_lo : Set (Euc 2) := parabLens2D ∩ Metric.cthickening (r_lo / 2) C_MB
  have hBlo_cpt : IsCompact B_lo :=
    isCompact_parabLens2D.inter_right Metric.isClosed_cthickening
  have hBlo_sub_th : B_lo ⊆ Metric.thickening r_lo C_MB :=
    Set.inter_subset_right.trans
      (Metric.cthickening_subset_thickening' (by positivity) (by linarith) C_MB)
  let A_lo : Set (Euc 2) := γ0 '' (B_lo ×ˢ Set.Icc (0 : ℝ) 1)
  have hAlo_cpt : IsCompact A_lo :=
    (hBlo_cpt.prod isCompact_Icc).image v6_parabGuiding0_continuous
  have hAlo_sub : A_lo ⊆ parabLens2D := by
    rintro _ ⟨⟨p, τ⟩, ⟨hpB, hτ⟩, rfl⟩
    exact v6_parabGuiding0_mem_lens hpB.1 hτ
  have hAlo_down : ∀ p ∈ A_lo, ∀ q ∈ parabLens2D, q 0 = p 0 → q 1 ≤ p 1 → q ∈ A_lo := by
    rintro _ ⟨⟨p, τ⟩, ⟨hpB, hτ⟩, rfl⟩ q hq hq0 hq1
    have hp0 : (γ0 (p, τ)) 0 = p 0 := by simp [γ0, v6_parabGuiding0_apply]
    have hp1 : (γ0 (p, τ)) 1 = (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1)) := by
      simp [γ0, v6_parabGuiding0_apply]
    rw [hp0] at hq0; rw [hp1] at hq1
    have hL_nn : 0 ≤ p 1 - (p 0 ^ 2 - 1) := by linarith [hpB.1.2.1]
    by_cases hL0 : p 1 - (p 0 ^ 2 - 1) = 0
    · refine ⟨(p, 0), ⟨hpB, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      ext i; fin_cases i
      · simp [γ0, v6_parabGuiding0_apply, hq0]
      · change (γ0 (p, 0)) 1 = q 1
        dsimp only [γ0]
        rw [v6_parabGuiding0_apply]
        change p 0 ^ 2 - 1 + 0 * (p 1 - (p 0 ^ 2 - 1)) = q 1
        rw [hL0, mul_zero, add_zero] at hq1
        have h2 : p 0 ^ 2 - 1 ≤ q 1 := by rw [← hq0]; exact hq.2.1
        linarith
    · have hL_pos : 0 < p 1 - (p 0 ^ 2 - 1) := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      let τ' : ℝ := (q 1 - (p 0 ^ 2 - 1)) / (p 1 - (p 0 ^ 2 - 1))
      have hq1_ge : p 0 ^ 2 - 1 ≤ q 1 := by rw [← hq0]; exact hq.2.1
      have hτ'_mem : τ' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by linarith) hL_pos.le, (div_le_one hL_pos).mpr ?_⟩
        nlinarith [hτ.2]
      refine ⟨(p, τ'), ⟨hpB, hτ'_mem⟩, ?_⟩
      ext i; fin_cases i
      · simp [γ0, v6_parabGuiding0_apply, hq0]
      · change (γ0 (p, τ')) 1 = q 1
        dsimp only [γ0]
        rw [v6_parabGuiding0_apply]
        change p 0 ^ 2 - 1 + τ' * (p 1 - (p 0 ^ 2 - 1)) = q 1
        dsimp only [τ']
        rw [div_mul_cancel₀ _ hL_pos.ne']; ring
  have hAlo_disj_bB : Disjoint (f_core '' A_lo) K_bB := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨p, τ⟩, ⟨hpB, hτ⟩, rfl⟩, rfl⟩ hbB
    exact hrlo_sub (hBlo_sub_th hpB) ⟨(p, τ), ⟨⟨hpB.1, hτ⟩, hbB⟩, rfl⟩
  -- Open downward saturation `A_lo_open` of `parabLens2D ∩ thickening (r_lo / 2) C_MB`!
  let U_MB : Set (Euc 2) := Metric.thickening (r_lo / 2) C_MB
  let A_lo_open : Set (Euc 2) :=
    {p : Euc 2 | ∃ p' ∈ parabLens2D, p' ∈ U_MB ∧ p' 0 = p 0 ∧ p 1 ≤ p' 1}
  have hAloOpen_sub_Alo : parabLens2D ∩ A_lo_open ⊆ A_lo := by
    rintro p ⟨hp, p', hp'L, hp'U, hp'0, hp'1⟩
    have hp'_Alo : p' ∈ A_lo := by
      refine ⟨(p', 1), ⟨⟨hp'L, Metric.thickening_subset_cthickening _ _ hp'U⟩, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
      ext i; fin_cases i <;> simp [γ0, v6_parabGuiding0_apply]
    exact hAlo_down p' hp'_Alo p hp hp'0.symm hp'1
  -- Show `A_hi := parabLens2D \ A_lo_open` is closed (hence compact), upward-closed, and off `K_MB`!
  let A_hi : Set (Euc 2) := parabLens2D \ A_lo_open
  have hAhi_cl : IsClosed A_hi := by
    rw [← isOpen_compl_iff]
    rw [Metric.isOpen_iff]
    intro p hp
    by_cases hpL : p ∈ parabLens2D
    · have hpO : p ∈ A_lo_open := by
        by_contra hnot; exact hp ⟨hpL, hnot⟩
      rcases hpO with ⟨p', hp'L, hp'U, hp'0, hp'1⟩
      obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_thickening p' hp'U
      by_cases heq1 : p 1 = p' 1
      · have hpp' : p = p' := by ext i; fin_cases i <;> [exact hp'0.symm; exact heq1]
        subst hpp'
        refine ⟨δ, hδ0, fun u hu hmem => hmem.2 ⟨u, hmem.1, hδsub hu, rfl, le_rfl⟩⟩
      · have hlt1 : p 1 < p' 1 := lt_of_le_of_ne hp'1 heq1
        let lift : ℝ → Euc 2 := fun s => WithLp.toLp 2 ![s, min (1 - s ^ 2) (p' 1)]
        have hlift_cont : Continuous lift :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
            fin_cases k
            · exact continuous_id
            · exact (continuous_const.sub (continuous_pow 2)).min continuous_const)
        have hlift_p0 : lift (p 0) = p' := by
          ext i; fin_cases i
          · simp [lift, hp'0]
          · change min (1 - p 0 ^ 2) (p' 1) = p' 1
            rw [← hp'0, min_eq_right hp'L.2.2]
        obtain ⟨η₁, hη₁0, hη₁⟩ := Metric.continuousAt_iff.mp hlift_cont.continuousAt δ hδ0
        let η : ℝ := min η₁ ((p' 1 - p 1) / 2)
        have hη0 : 0 < η := lt_min hη₁0 (by linarith)
        refine ⟨η, hη0, fun u hu hmem => ?_⟩
        have hdu : ‖u - p‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have hu0 : |u 0 - p 0| < η₁ :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - p) (0 : Fin 2))
            (lt_of_lt_of_le hdu (min_le_left _ _))
        have hu1 : |u 1 - p 1| < (p' 1 - p 1) / 2 :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - p) (1 : Fin 2))
            (lt_of_lt_of_le hdu (min_le_right _ _))
        have hu1_lt : u 1 < p' 1 := by linarith [(abs_lt.mp hu1).2]
        let u' : Euc 2 := lift (u 0)
        have hu'_U : u' ∈ U_MB := hδsub (by
          rw [Metric.mem_ball, ← hlift_p0]
          exact hη₁ (by simpa [Real.dist_eq] using hu0))
        have hu'_ge : u 1 ≤ u' 1 := by
          change u 1 ≤ min (1 - u 0 ^ 2) (p' 1)
          exact le_min hmem.1.2.2 hu1_lt.le
        have hu'_L : u' ∈ parabLens2D := by
          refine ⟨by simpa [u', lift] using hmem.1.1, ?_, ?_⟩
          · exact hmem.1.2.1.trans hu'_ge
          · change min (1 - u 0 ^ 2) (p' 1) ≤ 1 - u 0 ^ 2; exact min_le_left _ _
        exact hmem.2 ⟨u', hu'_L, hu'_U, rfl, hu'_ge⟩
    · obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp isCompact_parabLens2D.isClosed.isOpen_compl p hpL
      exact ⟨δ, hδ0, fun u hu hmem => hδsub hu hmem.1⟩
  have hAhi_cpt : IsCompact A_hi := isCompact_parabLens2D.of_isClosed_subset hAhi_cl Set.sdiff_subset
  have hAhi_up : ∀ p ∈ A_hi, ∀ q ∈ parabLens2D, q 0 = p 0 → p 1 ≤ q 1 → q ∈ A_hi := by
    intro p hp q hq hq0 hpq1
    refine ⟨hq, fun ⟨p', hp'L, hp'U, hp'0, hp'1⟩ => hp.2 ⟨p', hp'L, hp'U, hp'0.trans hq0, hpq1.trans hp'1⟩⟩
  have hUnion : A_lo ∪ A_hi = parabLens2D := by
    ext p; constructor
    · rintro (h | h); exact hAlo_sub h; exact h.1
    · intro hp
      by_cases ho : p ∈ A_lo_open
      · exact Or.inl (hAloOpen_sub_Alo ⟨hp, ho⟩)
      · exact Or.inr ⟨hp, ho⟩
  have hAhi_disj_MB : Disjoint (f_core '' A_hi) K_MB := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hMB
    exact hp.2 ⟨p, hp.1, Metric.self_subset_thickening (by positivity) _ ⟨hp.1, hMB⟩, rfl, le_rfl⟩
  obtain ⟨δ₁, hδ₁0, hδ₁sub⟩ :=
    (hAlo_cpt.image_of_continuousOn (hf_cont.mono hAlo_sub)).exists_thickening_subset_open
      hKbB_cl.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hAlo_disj_bB)
  obtain ⟨δ₂, hδ₂0, hδ₂sub⟩ :=
    (hAhi_cpt.image_of_continuousOn (hf_cont.mono Set.sdiff_subset)).exists_thickening_subset_open
      hKMB_cl.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hAhi_disj_MB)
  refine ⟨A_lo, A_hi, min δ₁ δ₂, hAlo_cpt, hAlo_sub, hAlo_down, hAhi_cpt, Set.sdiff_subset,
    hAhi_up, hUnion, lt_min hδ₁0 hδ₂0, fun wCore hclose => ⟨?_, ?_⟩⟩
  · intro p hp
    exact hδ₁sub (Metric.mem_thickening_iff.mpr ⟨f_core p, ⟨p, hp, rfl⟩,
      lt_of_lt_of_le (hclose p (hAlo_sub hp)) (min_le_left _ _)⟩)
  · intro p hp
    exact hδ₂sub (Metric.mem_thickening_iff.mpr ⟨f_core p, ⟨p, hp, rfl⟩,
      lt_of_lt_of_le (hclose p hp.1) (min_le_right _ _)⟩)

/-- **Corridor-Preserving Triple-Point Elimination (`v6attack_eliminate_triple_points_corridor_4d`)**:
Runs `eliminate_whitney_triple_points_preserving_germs_4d` with `L := L_safe ∪ L_keep`,
eliminating ALL triple points of `S` while preserving exact germs on `L_keep` AND preserving BOTH
downward-corridor (`A_lo → ∉ K_bB`) and upward-corridor (`A_hi → ∉ K_MB`) clearances verbatim! -/
theorem v6attack_eliminate_triple_points_corridor_4d
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hK_cl : IsClosed K_disj)
    (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    (hext_cpt : ∀ j, IsCompact (extDom j))
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom)
    {L_keep : Set M} (hLkeep_cl : IsClosed L_keep)
    (hLkeep_tr : ∀ p ∈ S.tripleSet, S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ L_keep)
    {A_lo A_hi : Set (Euc 2)}
    (hAlo_cpt : IsCompact A_lo) (hAlo_sub : A_lo ⊆ parabLens2D)
    (hAlo_down : ∀ p ∈ A_lo, ∀ q ∈ parabLens2D, q 0 = p 0 → q 1 ≤ p 1 → q ∈ A_lo)
    (hAhi_cpt : IsCompact A_hi) (hAhi_sub : A_hi ⊆ parabLens2D)
    (hAhi_up : ∀ p ∈ A_hi, ∀ q ∈ parabLens2D, q 0 = p 0 → p 1 ≤ q 1 → q ∈ A_hi)
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hLo_clear : ∀ p ∈ A_lo, S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_bB)
    (hHi_clear : ∀ p ∈ A_hi, S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB) :
    ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
      r_top' ≤ r_top ∧ S'.img_sub = S.img_sub ∧ S'.tripleSet = ∅ ∧
      (∀ p ∈ parabLens2D,
        (S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ L_keep ∨
          S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ L_keep) →
        (fun q : Euc 2 => S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) =ᶠ[𝓝 p]
        (fun q : Euc 2 => S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))) ∧
      (∀ p ∈ A_lo, S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_bB) ∧
      (∀ p ∈ A_hi, S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB) := by
  classical
  let w₀ : Euc 2 → M := fun p => S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hw₀_cont : ContinuousOn w₀ parabLens2D :=
    S.sm.continuousOn.comp v6_euc2_core_embed_cont.continuousOn fun p hp =>
      Metric.self_subset_thickening S.rW_pos _ (v6_parabLens4D_of_2D hp)
  let Y : Set M := w₀ '' S.tripleSet
  have hY_fin : Y.Finite := S.tripleSet_finite.image w₀
  have hWlo_cl : IsClosed (w₀ '' A_lo) :=
    (hAlo_cpt.image_of_continuousOn (hw₀_cont.mono hAlo_sub)).isClosed
  have hWhi_cl : IsClosed (w₀ '' A_hi) :=
    (hAhi_cpt.image_of_continuousOn (hw₀_cont.mono hAhi_sub)).isClosed
  obtain ⟨ρ₁, hρ₁0, hρ₁⟩ := v6_finite_pair_sep hY_fin
  obtain ⟨ρ₂, hρ₂0, hρ₂⟩ := v6_finite_pos_dist_of_closed hY_fin hKbB_cl
  obtain ⟨ρ₃, hρ₃0, hρ₃⟩ := v6_finite_pos_dist_of_closed hY_fin hKMB_cl
  obtain ⟨ρ₄, hρ₄0, hρ₄⟩ := v6_finite_pos_dist_of_closed hY_fin hWlo_cl
  obtain ⟨ρ₅, hρ₅0, hρ₅⟩ := v6_finite_pos_dist_of_closed hY_fin hWhi_cl
  let ρ : ℝ := min (min ρ₁ (min ρ₂ ρ₃)) (min ρ₄ ρ₅)
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁0 (lt_min hρ₂0 hρ₃0)) (lt_min hρ₄0 hρ₅0)
  have hρ_le1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le2 : ρ ≤ ρ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_le3 : ρ ≤ ρ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_le4 : ρ ≤ ρ₄ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le5 : ρ ≤ ρ₅ := (min_le_right _ _).trans (min_le_right _ _)
  let L_safe : Set M := ⋂ y ∈ Y, {z : M | ρ ≤ dist z y}
  have hLsafe_cl : IsClosed L_safe :=
    isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hLsafe_tr : ∀ p ∈ S.tripleSet, w₀ p ∉ L_safe := fun p hp hmem => by
    have h1 := Set.mem_iInter₂.mp hmem (w₀ p) ⟨p, hp, rfl⟩
    change ρ ≤ dist (w₀ p) (w₀ p) at h1
    rw [dist_self] at h1; linarith
  let L : Set M := L_safe ∪ L_keep
  have hL_cl : IsClosed L := hLsafe_cl.union hLkeep_cl
  have hL_tr : ∀ p ∈ S.tripleSet, w₀ p ∉ L := fun p hp hmem =>
    hmem.elim (hLsafe_tr p hp) (hLkeep_tr p hp)
  obtain ⟨r_W', r_top', S', hrtop_le, himg_eq, hclean, hpres⟩ :=
    eliminate_whitney_triple_points_preserving_germs_4d hK_cl hext_sm hext_cpt S hL_cl hL_tr
  let w' : Euc 2 → M := fun p => S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hw'_cont : ContinuousOn w' parabLens2D :=
    S'.sm.continuousOn.comp v6_euc2_core_embed_cont.continuousOn fun p hp =>
      Metric.self_subset_thickening S'.rW_pos _ (v6_parabLens4D_of_2D hp)
  have hw'_bdry_eq : ∀ p ∈ parabLensBdry2D, w' p = w₀ p := fun p hp => by
    dsimp only [w', w₀]
    have h4 := v6_parabLensBdry4D_of_2D hp
    rw [S'.eq_top _ (Metric.self_subset_thickening S'.rtop_pos _ h4),
      S.eq_top _ (Metric.self_subset_thickening S.rtop_pos _ h4)]
  have hpres_safe : ∀ p ∈ parabLens2D, w' p ∈ L_safe → w' p = w₀ p := fun p hp hmem =>
    (hpres p hp (Or.inr (Or.inl hmem))).self_of_nhds
  -- Lower corridor preservation (`p ∈ A_lo → w' p ∉ K_bB`):
  have hLo' : ∀ p ∈ A_lo, w' p ∉ K_bB := by
    intro p hpA hmem_bB
    have hp : p ∈ parabLens2D := hAlo_sub hpA
    by_cases hsafe : w' p ∈ L_safe
    · have heq := hpres_safe p hp hsafe
      exact hLo_clear p hpA (show w₀ p ∈ K_bB from heq ▸ hmem_bB)
    · simp only [L_safe, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hsafe
      obtain ⟨y', hy'Y, hdist_lt⟩ := hsafe
      have hy'_bB : y' ∈ K_bB := by
        by_contra hnot
        have hgt := hρ₂ y' hy'Y hnot (w' p) hmem_bB
        rw [dist_comm] at hgt; linarith
      have hy'_not_lo : y' ∉ w₀ '' A_lo := by
        rintro ⟨q, hq, rfl⟩; exact hLo_clear q hq hy'_bB
      have hdist_lo : ∀ q ∈ A_lo, 2 * ρ < dist y' (w₀ q) := fun q hq =>
        lt_of_le_of_lt (by linarith [hρ_le4]) (hρ₄ y' hy'Y hy'_not_lo (w₀ q) ⟨q, hq, rfl⟩)
      let γ : ℝ → Euc 2 := fun t =>
        WithLp.toLp 2 ![p 0, (p 0 ^ 2 - 1) + t * (p 1 - (p 0 ^ 2 - 1))]
      have hγ_cont : Continuous γ :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact continuous_const
          · exact continuous_const.add (continuous_id.mul continuous_const))
      have hγ_Alo : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A_lo := fun t ht => by
        have hL_nn : 0 ≤ p 1 - (p 0 ^ 2 - 1) := by linarith [hp.2.1]
        have hpar : γ t ∈ parabLens2D :=
          ⟨hp.1, by change p 0 ^ 2 - 1 ≤ (p 0 ^ 2 - 1) + t * (p 1 - (p 0 ^ 2 - 1)); nlinarith [ht.1],
            by change (p 0 ^ 2 - 1) + t * (p 1 - (p 0 ^ 2 - 1)) ≤ 1 - p 0 ^ 2; nlinarith [ht.2, hp.2.2]⟩
        exact hAlo_down p hpA (γ t) hpar rfl (by
          change (p 0 ^ 2 - 1) + t * (p 1 - (p 0 ^ 2 - 1)) ≤ p 1; nlinarith [ht.2, hL_nn])
      have hγ0_bdry : γ 0 ∈ parabLensBdry2D := ⟨hp.1, Or.inl (by simp [γ])⟩
      have hγ1 : γ 1 = p := by ext i; fin_cases i <;> simp [γ]
      let g : ℝ → ℝ := fun t => dist (w' (γ t)) y'
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
        continuous_dist.comp_continuousOn
          ((hw'_cont.comp hγ_cont.continuousOn fun t ht => hAlo_sub (hγ_Alo t ht)).prodMk
            continuousOn_const)
      have hg0 : ρ < g 0 := by
        dsimp only [g]; rw [hw'_bdry_eq (γ 0) hγ0_bdry, dist_comm]
        have hgt := hdist_lo (γ 0) (hγ_Alo 0 ⟨le_rfl, zero_le_one⟩)
        linarith
      have hg1 : g 1 < ρ := by dsimp only [g]; rw [hγ1]; exact hdist_lt
      obtain ⟨t_star, ht_mem, hgt_eq⟩ :=
        intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont ⟨hg1.le, hg0.le⟩
      have hsafe_star : w' (γ t_star) ∈ L_safe := by
        simp only [L_safe, Set.mem_iInter, Set.mem_ofPred_eq]
        intro y'' hy''Y
        by_cases heq : y'' = y'
        · subst heq; exact hgt_eq.ge
        · have hsep := hρ₁ y' hy'Y y'' hy''Y (Ne.symm heq)
          have htri := dist_triangle y' (w' (γ t_star)) y''
          have hd1 : dist y' (w' (γ t_star)) = ρ := by rw [dist_comm]; exact hgt_eq
          linarith
      have heq_star : w' (γ t_star) = w₀ (γ t_star) :=
        hpres_safe (γ t_star) (hAlo_sub (hγ_Alo t_star ht_mem)) hsafe_star
      have hcontra := hdist_lo (γ t_star) (hγ_Alo t_star ht_mem)
      rw [← heq_star, dist_comm] at hcontra
      change 2 * ρ < g t_star at hcontra
      linarith
  -- Upper corridor preservation (`p ∈ A_hi → w' p ∉ K_MB`):
  have hHi' : ∀ p ∈ A_hi, w' p ∉ K_MB := by
    intro p hpA hmem_MB
    have hp : p ∈ parabLens2D := hAhi_sub hpA
    by_cases hsafe : w' p ∈ L_safe
    · have heq := hpres_safe p hp hsafe
      exact hHi_clear p hpA (show w₀ p ∈ K_MB from heq ▸ hmem_MB)
    · simp only [L_safe, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hsafe
      obtain ⟨y', hy'Y, hdist_lt⟩ := hsafe
      have hy'_MB : y' ∈ K_MB := by
        by_contra hnot
        have hgt := hρ₃ y' hy'Y hnot (w' p) hmem_MB
        rw [dist_comm] at hgt; linarith
      have hy'_not_hi : y' ∉ w₀ '' A_hi := by
        rintro ⟨q, hq, rfl⟩; exact hHi_clear q hq hy'_MB
      have hdist_hi : ∀ q ∈ A_hi, 2 * ρ < dist y' (w₀ q) := fun q hq =>
        lt_of_le_of_lt (by linarith [hρ_le5]) (hρ₅ y' hy'Y hy'_not_hi (w₀ q) ⟨q, hq, rfl⟩)
      let γ : ℝ → Euc 2 := fun t =>
        WithLp.toLp 2 ![p 0, (1 - t) * p 1 + t * (1 - p 0 ^ 2)]
      have hγ_cont : Continuous γ :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact continuous_const
          · exact ((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))
      have hγ_Ahi : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A_hi := fun t ht => by
        have hpar : γ t ∈ parabLens2D :=
          ⟨hp.1, by change p 0 ^ 2 - 1 ≤ (1 - t) * p 1 + t * (1 - p 0 ^ 2); nlinarith [ht.1, ht.2, hp.2.1, hp.2.2],
            by change (1 - t) * p 1 + t * (1 - p 0 ^ 2) ≤ 1 - p 0 ^ 2; nlinarith [ht.1, ht.2, hp.2.2]⟩
        exact hAhi_up p hpA (γ t) hpar rfl (by
          change p 1 ≤ (1 - t) * p 1 + t * (1 - p 0 ^ 2); nlinarith [ht.1, hp.2.2])
      have hγ1_bdry : γ 1 ∈ parabLensBdry2D := ⟨hp.1, Or.inr (by simp [γ])⟩
      have hγ0 : γ 0 = p := by ext i; fin_cases i <;> simp [γ]
      let g : ℝ → ℝ := fun t => dist (w' (γ t)) y'
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
        continuous_dist.comp_continuousOn
          ((hw'_cont.comp hγ_cont.continuousOn fun t ht => hAhi_sub (hγ_Ahi t ht)).prodMk
            continuousOn_const)
      have hg0 : g 0 < ρ := by dsimp only [g]; rw [hγ0]; exact hdist_lt
      have hg1 : ρ < g 1 := by
        dsimp only [g]; rw [hw'_bdry_eq (γ 1) hγ1_bdry, dist_comm]
        have hgt := hdist_hi (γ 1) (hγ_Ahi 1 ⟨zero_le_one, le_rfl⟩)
        linarith
      obtain ⟨t_star, ht_mem, hgt_eq⟩ :=
        intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont ⟨hg0.le, hg1.le⟩
      have hsafe_star : w' (γ t_star) ∈ L_safe := by
        simp only [L_safe, Set.mem_iInter, Set.mem_ofPred_eq]
        intro y'' hy''Y
        by_cases heq : y'' = y'
        · subst heq; exact hgt_eq.ge
        · have hsep := hρ₁ y' hy'Y y'' hy''Y (Ne.symm heq)
          have htri := dist_triangle y' (w' (γ t_star)) y''
          have hd1 : dist y' (w' (γ t_star)) = ρ := by rw [dist_comm]; exact hgt_eq
          linarith
      have heq_star : w' (γ t_star) = w₀ (γ t_star) :=
        hpres_safe (γ t_star) (hAhi_sub (hγ_Ahi t_star ht_mem)) hsafe_star
      have hcontra := hdist_hi (γ t_star) (hγ_Ahi t_star ht_mem)
      rw [← heq_star, dist_comm] at hcontra
      change 2 * ρ < g t_star at hcontra
      linarith
  exact ⟨r_W', r_top', S', hrtop_le, himg_eq, hclean,
    fun p hp h => hpres p hp (h.imp Or.inr Or.inr), hLo', hHi'⟩

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
/-- **Zero-Slope Corridor Derivation (`v6attack_slope_zero_of_corridor`)**:
5-line derivation of `hDisc_open_slope_off_capBdy` (`c = 0`) from `(A_lo, A_hi)` corridor! -/
theorem v6attack_slope_zero_of_corridor
    {wCore : Euc 2 → M} {A_lo A_hi : Set (Euc 2)} {K_bB K_MB : Set M}
    (hAlo_down : ∀ p ∈ A_lo, ∀ q ∈ parabLens2D, q 0 = p 0 → q 1 ≤ p 1 → q ∈ A_lo)
    (hUnion : A_lo ∪ A_hi = parabLens2D)
    (hLo : ∀ p ∈ A_lo, wCore p ∉ K_bB)
    (hHi : ∀ p ∈ A_hi, wCore p ∉ K_MB)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D) (hMB : wCore p_q ∈ K_MB) :
    ∃ c : ℝ, |p_q 0 + c| < 1 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB := by
  have hpq_lens : p_q ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hpq
  have hpq_Alo : p_q ∈ A_lo := by
    have hmem : p_q ∈ A_lo ∪ A_hi := by rw [hUnion]; exact hpq_lens
    rcases hmem with h1 | h2
    · exact h1
    · exact absurd hMB (hHi p_q h2)
  refine ⟨0, by simpa using hpq.1, fun τ hτ => ?_⟩
  let q := parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])
  have hq_lens : q ∈ parabLens2D := v6_parabGuiding0_mem_lens hpq_lens hτ
  have hq0 : q 0 = p_q 0 := by simp [q, v6_parabGuiding0_apply]
  have hq1 : q 1 ≤ p_q 1 := by
    have hq_eq : q = WithLp.toLp 2 ![p_q 0, (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1))] :=
      v6_parabGuiding0_apply p_q τ
    rw [hq_eq]
    change (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) ≤ p_q 1
    have hL : 0 ≤ p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
    nlinarith [hτ.2]
  exact hLo q (hAlo_down p_q hpq_Alo q hq_lens hq0 hq1)

/-- **Collar-Contained Rebase (`v6attack_rebase_and_shrink_collar_4d`)**:
Rebases a cleaned `CleanWhitneyState` via `CleanWhitneyState.exists_rebased_framed_whitney` and
shrinks `ρ'' ∈ (0, ρ']` so `C.Ψ_W '' Metric.thickening ρ'' parabLensBdry4D ⊆
Φ_col '' Metric.thickening ρ_c parabLensBdry4D` (preserving `hCol_bdry_pw`!) while keeping
`W'.wCore = C.coreMap`, `W'.Ψ_W '' thickening W'.r_W parabLens4D ⊆ C.img_sub`, and exact
`parabSheetF`/`parabSheetG` agreement with `Φ_col`! -/
theorem v6attack_rebase_and_shrink_collar_4d
    {m : ℤ} {r_W r_top ρ_c : ℝ} {Φ_col : Euc4 → M} {K : Set M}
    {B : ℕ} {extSurf : Fin B → Euc 2 → M} {extDom : Fin B → Set (Euc 2)}
    (C : CleanWhitneyState m r_W r_top Φ_col K extSurf extDom)
    {r : M → HalfLine} {δ : ControlRadius}
    (hK : IsClosed K) (hsmall : HasControlDiameter r δ C.img_sub)
    (hρc0 : 0 < ρ_c) (hΦinj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D)) :
    ∃ (ρ'' : ℝ) (W' : FramedWhitneyDiscOnCollar4D r δ K ρ'' C.Ψ_W),
      0 < ρ'' ∧ ρ'' < 1 / 4 ∧
      Set.InjOn C.Ψ_W (Metric.thickening ρ'' parabLensBdry4D) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.Ψ_W (Metric.thickening ρ'' parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ'' parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.Ψ_W z) ∘ C.Ψ_W) z)) ∧
      C.Ψ_W '' Metric.thickening ρ'' parabLensBdry4D ⊆ Φ_col '' Metric.thickening ρ_c parabLensBdry4D ∧
      W'.Ψ_W = C.Ψ_W ∧
      W'.wCore = (fun p : Euc 2 => C.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D ⊆ C.img_sub ∧
      (∀ s t : ℝ, |s| ≤ 1 + W'.r_top / 8 → |t| ≤ W'.r_top / 8 →
        C.Ψ_W (parabSheetF (WithLp.toLp 2 ![s, t])) = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + W'.r_top / 8 → |t| ≤ W'.r_top / 8 →
        C.Ψ_W (parabSheetG (WithLp.toLp 2 ![t, s])) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) := by
  obtain ⟨ρ', W, hρ'0, hρ'lt, hΨ_inj, hΨ_sm, hΨ_bij, hWΨ, _, hWimg, hF_eq, hG_eq⟩ :=
    C.exists_rebased_framed_whitney hK hsmall hρc0 hΦinj
  have hTT_cont : ContinuousOn (topTwistDiffeo m) (Metric.thickening r_top parabLensBdry4D) :=
    (topTwistDiffeo_contDiffOn m C.rtop_lt).continuousOn
  have hopen_pre : IsOpen (Metric.thickening r_top parabLensBdry4D ∩
      topTwistDiffeo m ⁻¹' Metric.thickening ρ_c parabLensBdry4D) :=
    hTT_cont.isOpen_inter_preimage Metric.isOpen_thickening Metric.isOpen_thickening
  have hbdry_pre : parabLensBdry4D ⊆ Metric.thickening r_top parabLensBdry4D ∩
      topTwistDiffeo m ⁻¹' Metric.thickening ρ_c parabLensBdry4D := fun z hz => by
    refine ⟨Metric.self_subset_thickening C.rtop_pos _ hz, ?_⟩
    change topTwistDiffeo m z ∈ Metric.thickening ρ_c parabLensBdry4D
    rw [topTwistDiffeo_fixes_parabLensBdry4D m hz]
    exact Metric.self_subset_thickening hρc0 _ hz
  obtain ⟨ρ_sub, hρsub0, hρsub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hopen_pre hbdry_pre
  let ρ'' : ℝ := min ρ' (min (ρ_sub / 2) (r_top / 2))
  have hρ''0 : 0 < ρ'' := lt_min hρ'0 (lt_min (half_pos hρsub0) (half_pos C.rtop_pos))
  have hρ''_le_ρ' : ρ'' ≤ ρ' := min_le_left _ _
  have hρ''_lt_sub : ρ'' < ρ_sub :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hρ''_lt_top : ρ'' < r_top :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith [C.rtop_pos])
  have hρ''_lt : ρ'' < 1 / 4 := lt_of_le_of_lt hρ''_le_ρ' hρ'lt
  have hth_sub' : Metric.thickening ρ'' parabLensBdry4D ⊆ Metric.thickening ρ' parabLensBdry4D :=
    Metric.thickening_mono hρ''_le_ρ' _
  have hCol_sub : C.Ψ_W '' Metric.thickening ρ'' parabLensBdry4D ⊆
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_top : z ∈ Metric.thickening r_top parabLensBdry4D :=
      Metric.thickening_mono hρ''_lt_top.le _ hz
    have hz_sub : z ∈ Metric.thickening ρ_sub parabLensBdry4D :=
      Metric.thickening_mono hρ''_lt_sub.le _ hz
    rw [C.eq_top z hz_top]
    exact ⟨topTwistDiffeo m z, (hρsub hz_sub).2, rfl⟩
  let rW'' : ℝ := min W.r_W (ρ'' / 16)
  have hrW''0 : 0 < rW'' := lt_min W.hrW_pos (by positivity)
  have hrW''_le : rW'' ≤ W.r_W := min_le_left _ _
  have hrW''_lt : rW'' < ρ'' / 8 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let rtop'' : ℝ := min W.r_top rW''
  have hrtop''0 : 0 < rtop'' := lt_min W.hrtop_pos hrW''0
  have hrtop''_le_W : rtop'' ≤ W.r_top := min_le_left _ _
  have hrtop''_le_rW : rtop'' ≤ rW'' := min_le_right _ _
  let ε'' : ℝ := min (ρ'' / 64) (1 / 32)
  have hε''0 : 0 < ε'' := lt_min (by positivity) (by norm_num)
  have hth_rW_sub : Metric.thickening rW'' parabLens4D ⊆ Metric.thickening W.r_W parabLens4D :=
    Metric.thickening_mono hrW''_le _
  let W' : FramedWhitneyDiscOnCollar4D r δ K ρ'' C.Ψ_W :=
    { m := 0
      ε := ε''
      lam_box := 1 / 2000
      r_W := rW''
      r_top := min rtop'' (1 / 64000 : ℝ)
      hε_pos := hε''0
      hε_le := le_rfl
      hlam_pos := by norm_num
      hlam_lt := by norm_num
      hrW_pos := hrW''0
      hrW_lt := hrW''_lt
      hrtop_pos := lt_min hrtop''0 (by norm_num)
      hrtop_le := (min_le_left _ _).trans hrtop''_le_rW
      hrtop_lt := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      Ψ_W := C.Ψ_W
      contMDiffOn_Ψ := by rw [← hWΨ]; exact W.contMDiffOn_Ψ.mono hth_rW_sub
      bij_fderiv_Ψ := fun z hz => by rw [← hWΨ]; exact W.bij_fderiv_Ψ z (hth_rW_sub hz)
      eq_topTwist_near_bdry := fun z _ => by
        have h0 : topTwistDiffeo 0 z = z := by
          unfold topTwistDiffeo; split_ifs
          · have h : rot23By (multiBdyTwistAngle 0) (parabToTopBox z) = parabToTopBox z := by
              ext i; fin_cases i <;> simp [rot23By, multiBdyTwistAngle]
            rw [h, topBoxToParab_parabToTopBox]
          · rfl
        rw [h0]
      eq_parabSheetF := fun _ _ _ _ => rfl
      eq_parabSheetG := fun _ _ _ _ => rfl
      disj_K := by
        rw [← hWΨ]; exact W.disj_K.mono_left (Set.image_mono hth_rW_sub)
      small := by
        rw [← hWΨ]; exact W.small.mono (Set.image_mono hth_rW_sub)
      core_imm := fun p hp => by
        have h := W.core_imm p hp
        rw [hWΨ] at h; exact h
      core_self_transv := fun p hp q hq hne => by
        have h := W.core_self_transv p hp q hq hne
        rw [hWΨ] at h; exact h
      core_finite_dp := by
        have h := W.core_finite_dp
        rw [hWΨ] at h; exact h
      core_dp_int := fun p hp q hq hne => by
        have h := W.core_dp_int p hp q hq hne
        rw [hWΨ] at h; exact h
      core_outer_eq_collarTwist := fun p _ _ => by
        let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
        have h0 : collarTwistMap 0 (1 / 2000) z = z := by
          unfold collarTwistMap; split_ifs
          · have hmt : multiBdyTwist4D 0 (1 / 2000)
                (WithLp.toLp 2 ![z 1, 1 - z 1 ^ 2 - z 2, z 0, z 3]) = parabToTopBox z := by
              simp [multiBdyTwist4D, parabToTopBox]
            rw [hmt, topBoxToParab_parabToTopBox]
          · rfl
        change C.Ψ_W z = C.Ψ_W (collarTwistMap 0 (1 / 2000) z)
        rw [h0] }
  have hWimg' : C.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ C.img_sub := by
    rwa [hWΨ] at hWimg
  refine ⟨ρ'', W', hρ''0, hρ''_lt, hΨ_inj.mono hth_sub', hΨ_sm.mono hth_sub',
    fun z hz => hΨ_bij z (hth_sub' hz), hCol_sub, rfl, rfl,
    (Set.image_mono hth_rW_sub).trans hWimg', ?_, ?_⟩
  · intro s t hs ht
    have hle : W'.r_top ≤ W.r_top := (min_le_left _ _).trans hrtop''_le_W
    exact hF_eq s t (hs.trans (by linarith)) (ht.trans (by linarith))
  · intro t s hs ht
    have hle : W'.r_top ≤ W.r_top := (min_le_left _ _).trans hrtop''_le_W
    exact hG_eq t s (hs.trans (by linarith)) (ht.trans (by linarith))

end SlopeBarrierAndRebase

#print axioms v6attack_corridor_of_vertical_clear
#print axioms v6attack_eliminate_triple_points_corridor_4d
#print axioms v6attack_slope_zero_of_corridor
#print axioms v6attack_rebase_and_shrink_collar_4d

end Poincare4DModern.Core
