import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Close3 Module 03B — Framed Whitney Disc Tubing Into Transverse Spheres
(`BKKPR15_16Stage4_SwarmTorusClose3_03B_WhitneyTubeSpheres`)

Provides the clean, reusable 4D pipe-tubing + lens-splicing bridge taking ANY smooth regular framed
Whitney disc `Ψ_W` on `Metric.thickening r_W parabLens4D` (such as `W.Ψ_W` from
`FramedWhitneyDiscOnCollar4D`) hitting finitely many transverse surfaces/strips `F j` at interior
points `p_hit j ∈ parabLensInt2D`, tubing all hits simultaneously into transverse framed 2-spheres
`g j : CInfFramedSphere M K_obs` via hot
`swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs`, and splicing back into `parabLens4D`
via hot `swarmW04H2_splice_disc_into_lens`:

1. `close3_exists_disjoint_caps_in_ball`: selects `R_mod ∈ (0, 1)` and pairwise-disjoint closed
   balls `closedBall (y j) (ρ_cap j) ⊆ ball 0 R_mod` around any injective `y : Fin n → OpenD2`.
2. `close3_strip_chart_to_cinfFramedDisc`: packages ANY smooth regular injective 4D strip chart
   `E : Euc4 → M` on open `U_E ⊇ handleToEuc4 '' Set.univ` avoiding `K_obs` into a literal
   `CInfFramedDisc b_E` with full `bij_fderiv` and `InjOn (discCoreMap4D D_E) OpenD2` (enabling
   tubing along arbitrary embedded 1D arcs inside any embedded Stage-1 surface `S1.T m`!).
3. `close3_tube_whitney_disc_along_charts`: full multi-hit pipe tubing + lens splice preserving
   `Ψ_new = Ψ_W` verbatim on `Metric.thickening r_top_new parabLensBdry4D`, regularity on
   `Metric.thickening r_W_new parabLens4D`, and explicit pipe/sphere image containment.
4. `close3_tubed_core_avoids_target`: proves global 2D core avoidance `∀ p ∈ parabLens2D,
   Ψ_new (swarmW04LensLift p) ∉ S_avoid` whenever `Ψ_W` met `S_avoid` only at `{p_hit j}`,
   each pipe meets `S_avoid` only along its axis `PlaneA`, and each `g j` meets `S_avoid` only at
   its unique transverse hit `u_g j`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Close3WhitneyTubeSpheres

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- Given finitely many distinct points `y : Fin n → Euc 2` in `OpenD2`, selects `R_mod ∈ (0, 1)`
and pairwise-disjoint closed balls `closedBall (y j) (ρ_cap j) ⊆ ball 0 R_mod`. -/
lemma close3_exists_disjoint_caps_in_ball {n : ℕ}
    (y : Fin n → Euc 2) (hy_inj : Function.Injective y) (hy_open : ∀ j : Fin n, y j ∈ OpenD2) :
    ∃ (R_mod : ℝ) (ρ_cap : Fin n → ℝ),
      0 < R_mod ∧ R_mod < 1 ∧
      (∀ j, 0 < ρ_cap j) ∧
      (∀ j, ‖y j‖ + ρ_cap j < R_mod) ∧
      Pairwise fun j l : Fin n =>
        Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l) (ρ_cap l)) := by
  classical
  have hR_ex : ∃ R_mod : ℝ, 0 < R_mod ∧ R_mod < 1 ∧ ∀ j : Fin n, ‖y j‖ < R_mod := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1 / 2, by norm_num, by norm_num, fun j => Fin.elim0 j⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M_n : ℝ := Finset.univ.sup' hne fun j => ‖y j‖
      have hM_lt : M_n < 1 := (Finset.sup'_lt_iff hne).mpr fun j _ => mem_ball_zero_iff.mp (hy_open j)
      have hM_nn : 0 ≤ M_n := le_trans (norm_nonneg (y ⟨0, Nat.pos_of_ne_zero hn⟩))
        (Finset.le_sup' (fun j => ‖y j‖) (Finset.mem_univ _))
      refine ⟨(M_n + 1) / 2, by linarith, by linarith, fun j => ?_⟩
      have hle : ‖y j‖ ≤ M_n := Finset.le_sup' (fun j => ‖y j‖) (Finset.mem_univ j)
      linarith
  obtain ⟨R_mod, hR0, hR1, hy_lt⟩ := hR_ex
  have h_one : ∀ j : Fin n, ∃ ρ : ℝ, 0 < ρ ∧ ‖y j‖ + ρ < R_mod ∧
      ∀ l : Fin n, l ≠ j → 3 * ρ < dist (y j) (y l) := by
    intro j
    let S : Finset (Fin n) := Finset.univ.erase j
    set m_rad : ℝ := (R_mod - ‖y j‖) / 2 with hm_def
    have hm_pos : 0 < m_rad := half_pos (sub_pos.mpr (hy_lt j))
    by_cases hS : S.Nonempty
    · let d_min : ℝ := S.inf' hS fun l => dist (y j) (y l)
      have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hS).mpr fun l hl =>
        dist_pos.mpr fun hEq => (Finset.ne_of_mem_erase hl) (hy_inj hEq).symm
      refine ⟨min m_rad (d_min / 4), lt_min hm_pos (by positivity),
        by linarith [hm_def, min_le_left m_rad (d_min / 4)], fun l hl => ?_⟩
      have hle : d_min ≤ dist (y j) (y l) :=
        Finset.inf'_le (f := fun l => dist (y j) (y l)) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
      linarith [min_le_right m_rad (d_min / 4)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨m_rad, hm_pos, by linarith [hm_def], fun l hl => ?_⟩
      have hmem : l ∈ S := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      rw [hS] at hmem; exact (Finset.notMem_empty l hmem).elim
  choose ρ_cap hρ_pos hρ_ball hρ_sep using h_one
  refine ⟨R_mod, ρ_cap, hR0, hR1, hρ_pos, hρ_ball, fun j l hjl => ?_⟩
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro z hzj hzl
  have h1 : dist z (y j) ≤ ρ_cap j := Metric.mem_closedBall.mp hzj
  have h2 : dist z (y l) ≤ ρ_cap l := Metric.mem_closedBall.mp hzl
  have htri : dist (y j) (y l) ≤ ρ_cap j + ρ_cap l := by
    calc dist (y j) (y l) ≤ dist (y j) z + dist z (y l) := dist_triangle _ _ _
      _ = dist z (y j) + dist z (y l) := by rw [dist_comm]
      _ ≤ ρ_cap j + ρ_cap l := add_le_add h1 h2
  have hs1 := hρ_sep j l hjl.symm
  have hs2 := hρ_sep l j hjl
  rw [dist_comm] at hs2
  linarith [hρ_pos j, hρ_pos l]

omit [SecondCountableTopology M] in
/-- **Regular Strip-Chart Packaging (`close3_strip_chart_to_cinfFramedDisc`)**:
Packages ANY smooth regular injective 4D embedding `E : Euc4 → M` on an open neighborhood
`U_E ⊇ handleToEuc4 '' Set.univ` avoiding `K_obs` into a literal `CInfFramedDisc b_E` with global
`ContMDiff ∞` extension `D_E.extMap`, full `bij_fderiv` on `StandardHandle`, exact agreement
`D_E.extMap z = E z` on `handleToEuc4 '' Set.univ`, and global core injectivity on `OpenD2`! -/
theorem close3_strip_chart_to_cinfFramedDisc
    {K_obs : Set M} {U_E : Set Euc4} {E : Euc4 → M}
    (hUE_open : IsOpen U_E)
    (hH_sub : handleToEuc4 '' Set.univ ⊆ U_E)
    (hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ z ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hE_inj : Set.InjOn E U_E)
    (hE_disjK : Disjoint (E '' (handleToEuc4 '' Set.univ)) K_obs) :
    ∃ (b_E : FramedDiskBoundary M K_obs) (D_E : CInfFramedDisc b_E),
      (∀ p : StandardHandle, D_E.framing p = E (handleToEuc4 p)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → discCoreMap4D D_E u = E (euc2ProdToEuc4 (u, 0))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_E.extMap (handleToEuc4 p)) ∘ D_E.extMap) (handleToEuc4 p))) ∧
      Set.InjOn (discCoreMap4D D_E) OpenD2 ∧
      Set.range D_E.framing = E '' (handleToEuc4 '' Set.univ) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have hH_cpt : IsCompact (handleToEuc4 '' Set.univ) :=
    isCompact_univ.image isEmbedding_handleToEuc4.continuous
  obtain ⟨δ, hδ0, hδ_sub⟩ := hH_cpt.exists_thickening_subset_open hUE_open hH_sub
  -- Smooth radial clamp keeping `{‖u‖ ≤ 1 + δ/4, ‖v‖ ≤ 1 + δ/4}` fixed and staying inside `thickening δ`!
  let a : ℝ := 1 + δ / 4
  let τ : ℝ := min (δ / 8) (1 / 4)
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hτ_pos : 0 < τ := lt_min (by positivity) (by norm_num)
  let clamp4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (swarmW04DSqR a τ (euc4ToEuc2Prod z).1, swarmW04DSqR a τ (euc4ToEuc2Prod z).2)
  have hcl_cd : ContDiff ℝ ∞ clamp4 :=
    swarmW04C_contDiff_euc2ProdToEuc4.comp
      (((swarmW04D_contDiff_sqR hτ_pos).comp swarmW04C_contDiff_fst).prodMk
        ((swarmW04D_contDiff_sqR hτ_pos).comp swarmW04C_contDiff_snd))
  have hcl_mem : ∀ z : Euc4, clamp4 z ∈ U_E := fun z => by
    apply hδ_sub
    have hnorm_le : ∀ w : Euc 2, ‖swarmW04DSqR a τ w‖ ≤ a * Real.sqrt (1 + τ) := fun w => by
      have hsq := swarmW04D_sqR_normSq_le ha_pos hτ_pos w
      have h1 : ‖swarmW04DSqR a τ w‖ ^ 2 ≤ (a * Real.sqrt (1 + τ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hsq
      nlinarith [norm_nonneg (swarmW04DSqR a τ w), mul_nonneg ha_pos.le (Real.sqrt_nonneg (1 + τ))]
    have hsqrt_le : Real.sqrt (1 + τ) ≤ 1 + τ / 2 := by
      have h1 : (Real.sqrt (1 + τ)) ^ 2 ≤ (1 + τ / 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg τ]
      nlinarith [Real.sqrt_nonneg (1 + τ), hτ_pos]
    have ha_rad : a * Real.sqrt (1 + τ) < 1 + δ / 2 := by
      have hτ_le1 : τ ≤ δ / 8 := min_le_left _ _
      have hτ_le2 : τ ≤ 1 / 4 := min_le_right _ _
      have h1 : a * Real.sqrt (1 + τ) ≤ a * (1 + τ / 2) := mul_le_mul_of_nonneg_left hsqrt_le ha_pos.le
      dsimp [a] at h1 ⊢; nlinarith [hδ0, hτ_pos, hτ_le1, hτ_le2]
    let u₁ := swarmW04DSqR a τ (euc4ToEuc2Prod z).1
    let v₁ := swarmW04DSqR a τ (euc4ToEuc2Prod z).2
    let u0 : Euc 2 := if ‖u₁‖ ≤ 1 then u₁ else ‖u₁‖⁻¹ • u₁
    let v0 : Euc 2 := if ‖v₁‖ ≤ 1 then v₁ else ‖v₁‖⁻¹ • v₁
    have hu0 : ‖u0‖ ≤ 1 := by
      dsimp only [u0]; split_ifs with h
      · exact h
      · have hp : 0 < ‖u₁‖ := lt_trans zero_lt_one (not_le.mp h)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hv0 : ‖v0‖ ≤ 1 := by
      dsimp only [v0]; split_ifs with h
      · exact h
      · have hp : 0 < ‖v₁‖ := lt_trans zero_lt_one (not_le.mp h)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hdu : ‖u₁ - u0‖ < δ / 2 := by
      dsimp only [u0]; split_ifs with h
      · rw [sub_self, norm_zero]; positivity
      · have hp : 0 < ‖u₁‖ := lt_trans zero_lt_one (not_le.mp h)
        have hsub : u₁ - ‖u₁‖⁻¹ • u₁ = (1 - ‖u₁‖⁻¹) • u₁ := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (not_le.mp h)))]
        have hmul : (1 - ‖u₁‖⁻¹) * ‖u₁‖ = ‖u₁‖ - 1 := by field_simp [hp.ne']
        rw [hmul]; linarith [hnorm_le (euc4ToEuc2Prod z).1, ha_rad]
    have hdv : ‖v₁ - v0‖ < δ / 2 := by
      dsimp only [v0]; split_ifs with h
      · rw [sub_self, norm_zero]; positivity
      · have hp : 0 < ‖v₁‖ := lt_trans zero_lt_one (not_le.mp h)
        have hsub : v₁ - ‖v₁‖⁻¹ • v₁ = (1 - ‖v₁‖⁻¹) • v₁ := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (not_le.mp h)))]
        have hmul : (1 - ‖v₁‖⁻¹) * ‖v₁‖ = ‖v₁‖ - 1 := by field_simp [hp.ne']
        rw [hmul]; linarith [hnorm_le (euc4ToEuc2Prod z).2, ha_rad]
    let p0 : StandardHandle := (⟨u0, mem_closedBall_zero_iff.mpr hu0⟩, ⟨v0, mem_closedBall_zero_iff.mpr hv0⟩)
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p0, ⟨p0, trivial, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u₁ v₁ u0 v0
    change ‖euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u0, v0)‖ < δ
    linarith
  have hcl_eq : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < a → ‖(euc4ToEuc2Prod z).2‖ < a → clamp4 z = z := by
    intro z h1 h2
    dsimp only [clamp4]
    rw [swarmW04D_sqR_eq ha_pos hτ_pos h1.le, swarmW04D_sqR_eq ha_pos hτ_pos h2.le,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  let extE : Euc4 → M := E ∘ clamp4
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extE :=
    hE_sm.comp_contMDiff hcl_cd.contMDiff hcl_mem
  have hext_eq_H : ∀ p : StandardHandle, extE (handleToEuc4 p) = E (handleToEuc4 p) := fun p => by
    change E (clamp4 (handleToEuc4 p)) = E (handleToEuc4 p)
    have ha_gt1 : 1 < a := by dsimp [a]; linarith
    congr 1; apply hcl_eq <;> rw [euc4ToEuc2Prod_handleToEuc4]
    · exact lt_of_le_of_lt (norm_le_one_of_closedD2 p.1) ha_gt1
    · exact lt_of_le_of_lt (norm_le_one_of_closedD2 p.2) ha_gt1
  let b_E : FramedDiskBoundary M K_obs := {
    map := fun p => E (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion => E (handleToEuc4 p.1)) :=
        hE_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
          (fun p => hH_sub ⟨p.1, trivial, rfl⟩)
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      exact Subtype.ext (isEmbedding_handleToEuc4.injective
        (hE_inj (hH_sub ⟨p₁.1, trivial, rfl⟩) (hH_sub ⟨p₂.1, trivial, rfl⟩) hEq))
    disjoint_obstacle := hE_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, trivial, rfl⟩, rfl⟩)
  }
  let D_E : CInfFramedDisc b_E := {
    framing := ⟨fun p => E (handleToEuc4 p),
      hE_sm.continuousOn.comp_continuous isEmbedding_handleToEuc4.continuous
        (fun p => hH_sub ⟨p, trivial, rfl⟩)⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := hE_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩)
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ hEq =>
      isEmbedding_handleToEuc4.injective
        (hE_inj (hH_sub ⟨p₁, trivial, rfl⟩) (hH_sub ⟨p₂, trivial, rfl⟩) hEq)⟩
    extMap := extE
    contMDiff_extMap := hext_sm
    extMap_eq := hext_eq_H
  }
  refine ⟨b_E, D_E, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro u hu
    let u' : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu⟩
    rw [discCoreMap4D_eq_core D_E u']
    rfl
  · intro p
    let U_loc : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < a ∧ ‖(euc4ToEuc2Prod z).2‖ < a}
    have hUloc_open : IsOpen U_loc :=
      (isOpen_lt swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
        (isOpen_lt swarmW04C_contDiff_snd.continuous.norm continuous_const)
    have ha_gt1 : 1 < a := by dsimp [a]; linarith
    have hp_U : handleToEuc4 p ∈ U_loc := by
      refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
      · exact lt_of_le_of_lt (norm_le_one_of_closedD2 p.1) ha_gt1
      · exact lt_of_le_of_lt (norm_le_one_of_closedD2 p.2) ha_gt1
    have hev : (chartAt Euc4 (extE (handleToEuc4 p)) ∘ extE) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) := by
      rw [hext_eq_H p]
      filter_upwards [hUloc_open.mem_nhds hp_U] with z hz
      change chartAt Euc4 (E (handleToEuc4 p)) (E (clamp4 z)) = chartAt Euc4 (E (handleToEuc4 p)) (E z)
      rw [hcl_eq z hz.1 hz.2]
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (extE (handleToEuc4 p)) ∘ extE) (handleToEuc4 p))
    rw [hev.fderiv_eq]
    exact hE_bij (handleToEuc4 p) (hH_sub ⟨p, trivial, rfl⟩)
  · intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : discCoreMap4D D_E u₁ = E (euc2ProdToEuc4 (u₁, 0)) := by
      let u₁' : ClosedD2 := ⟨u₁, Metric.ball_subset_closedBall hu₁⟩
      rw [discCoreMap4D_eq_core D_E u₁']
      rfl
    have h2 : discCoreMap4D D_E u₂ = E (euc2ProdToEuc4 (u₂, 0)) := by
      let u₂' : ClosedD2 := ⟨u₂, Metric.ball_subset_closedBall hu₂⟩
      rw [discCoreMap4D_eq_core D_E u₂']
      rfl
    rw [h1, h2] at hEq
    have h4 := hE_inj
      (hH_sub ⟨(⟨u₁, Metric.ball_subset_closedBall hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩)
      (hH_sub ⟨(⟨u₂, Metric.ball_subset_closedBall hu₂⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩)
      hEq
    exact congrArg (fun p : StandardHandle => (p.1 : Euc 2)) (isEmbedding_handleToEuc4.injective h4)
  · ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨p, rfl⟩

omit [SecondCountableTopology M] in
set_option maxHeartbeats 800000 in
/-- **Multi-Hit Framed Whitney Disc Tubing & Lens Splice (`close3_tube_whitney_disc_along_charts`)**:
Given ANY smooth regular framed Whitney disc `W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col`
(with `K_obs ⊆ K_fill`) hitting `n` framed transverse discs/strips `F j` at distinct interior points
`p_hit j ∈ parabLensInt2D`, each `F j` met transversely by a framed sphere `g j : CInfFramedSphere M K_obs`
at `(u_g j, x_end j)`, extracts the inner `CInfFramedDisc` `D₀` via `swarmW04GHandleMap r_e`, runs
`swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs` to tube all `n` hits into `g j`,
and splices the tubed disc `D_new` back into `parabLens4D` via `swarmW04H2_splice_disc_into_lens`! -/
theorem close3_tube_whitney_disc_along_charts
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_W : ControlRadius} {K_obs K_fill : Set M} (hK_sub : K_obs ⊆ K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (n : ℕ)
    (p_hit : Fin n → Euc 2)
    (hp_int : ∀ j : Fin n, p_hit j ∈ parabLensInt2D)
    (hp_inj : Function.Injective p_hit)
    {b_F : Fin n → FramedDiskBoundary M K_obs}
    (F : ∀ j : Fin n, CInfFramedDisc (b_F j))
    (hF_bij : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F j).extMap (handleToEuc4 p)) ∘ (F j).extMap) (handleToEuc4 p)))
    (g : Fin n → CInfFramedSphere M K_obs)
    (hg_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g j).framing (y, v)) ∘ sphereLocalFramedMap4D (g j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (x_start x_end : Fin n → Euc 2)
    (hx_start : ∀ j, x_start j ∈ OpenD2) (hx_end : ∀ j, x_end j ∈ OpenD2)
    (hx_ne : ∀ j, x_start j ≠ x_end j)
    (Z : Fin n → Set (Euc 2)) (hZ_fin : ∀ j, (Z j).Finite)
    (hx_start_Z : ∀ j, x_start j ∉ Z j) (hx_end_Z : ∀ j, x_end j ∉ Z j)
    (hWF_eq : ∀ j, W.wCore (p_hit j) = discCoreMap4D (F j) (x_start j))
    (hWF_transv : ∀ j, IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (F j)) (p_hit j) (x_start j))
    (u_g : Fin n → SphereS2)
    (hgF_eq : ∀ j, (g j).core (u_g j) = discCoreMap4D (F j) (x_end j))
    (hgF_transv : ∀ j, manifoldTransverseSign4D orient (discCoreMap4D (F j))
      (sphereLocalCoreMap4D (g j) (u_g j)) (x_end j) (sphereLocalCoord4D (u_g j)) ≠ 0)
    (hF_arc_inj : ∀ j (x₁ x₂ : Euc 2), x₁ ∈ OpenD2 \ Z j → x₂ ∈ OpenD2 \ Z j →
      discCoreMap4D (F j) x₁ = discCoreMap4D (F j) x₂ → x₁ = x₂)
    (C_avoid : Fin n → Set M) (hC_cpt : ∀ j, IsCompact (C_avoid j))
    (hC_disj : ∀ j, Disjoint (discCoreMap4D (F j) '' (OpenD2 \ Z j)) (C_avoid j))
    (r_tube_max : Fin n → ℝ) (hr_tube_max : ∀ j, 0 < r_tube_max j) :
    ∃ (r_W_new r_top_new r_e : ℝ) (Ψ_new : Euc4 → M)
      (b_aux : FramedDiskBoundary M K_obs) (D₀ D_all : CInfFramedDisc b_aux)
      (g_m : Fin n → CInfFramedSphere M K_obs) (D : ℕ → CInfFramedDisc b_aux)
      (y : Fin n → Euc 2) (ρ_cap r_out : Fin n → ℝ) (K_arc : Fin n → Set (Euc 2)),
      0 < r_W_new ∧ r_W_new ≤ W.r_W ∧
      0 < r_top_new ∧ r_top_new ≤ min r_W_new r_e ∧
      0 < r_e ∧ r_e ≤ min (W.r_top / 2) (1 / 4) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_new (Metric.thickening r_W_new parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W_new parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_new z) ∘ Ψ_new) z)) ∧
      (∀ z ∈ Metric.thickening r_top_new parabLensBdry4D, Ψ_new z = W.Ψ_W z) ∧
      D 0 = D_all ∧
      D_all.core = D₀.core ∧
      (∀ p : StandardHandle, D₀.framing p = W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 p))) ∧
      (∀ j, y j ∈ OpenD2 ∧ swarmW04GCoreParam r_e (y j) = p_hit j ∧ 0 < ρ_cap j) ∧
      (Pairwise fun j l : Fin n =>
        Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l) (ρ_cap l))) ∧
      (∀ u : Euc 2, ∀ hu : u ∈ OpenD2,
        Ψ_new (swarmW04LensLift (swarmW04GCoreParam r_e u)) =
          (D n).core ⟨u, Metric.ball_subset_closedBall hu⟩) ∧
      (∀ p ∈ parabLensInt2D, p ∉ swarmW04GCoreParam r_e '' OpenD2 →
        Ψ_new (swarmW04LensLift p) = W.wCore p) ∧
      (∀ p : StandardHandle, (∀ j, ρ_cap j ≤ ‖(p.1 : Euc 2) - y j‖) →
        (D n).framing p = D₀.framing p) ∧
      (∀ j, Set.range (g_m j).core = Set.range (g j).core ∧ Set.range (g_m j).framing ⊆ Set.range (g j).framing) ∧
      (∀ (m : ℕ) (hm : m < n),
        ∃ Tm : SmoothPipeTubingData (D m) (g_m ⟨m, hm⟩),
          Tm.x₀ = y ⟨m, hm⟩ ∧ Tm.ρ₀ < ρ_cap ⟨m, hm⟩ ∧ Tm.u₀ = u_g ⟨m, hm⟩ ∧
          Tm.η ≤ swarmW04CEtaTube ∧
          Tm.pipeChart.imgBall ⊆ (F ⟨m, hm⟩).extMap ''
            (euc2ProdToEuc4 '' (K_arc ⟨m, hm⟩ ×ˢ Metric.ball (0 : Euc 2) (r_out ⟨m, hm⟩))) ∧
          Disjoint Tm.pipeChart.imgBall (C_avoid ⟨m, hm⟩) ∧
          (∀ p : StandardHandle, Tm.ρ₀ ≤ ‖(p.1 : Euc 2) - Tm.x₀‖ →
            (D (m + 1)).framing p = (D m).framing p) ∧
          (∀ p : StandardHandle, 1 / 2 * Tm.ρ₀ < ‖(p.1 : Euc 2) - Tm.x₀‖ →
            ‖(p.1 : Euc 2) - Tm.x₀‖ < Tm.ρ₀ →
            (D (m + 1)).framing p = Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
              (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀), (p.2 : Euc 2))))) ∧
          (∀ p : StandardHandle, ‖(p.1 : Euc 2) - Tm.x₀‖ ≤ 1 / 2 * Tm.ρ₀ →
            (D (m + 1)).framing p =
              (g_m ⟨m, hm⟩).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀)))),
                WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))) ∧
      (∀ j, IsCompact (K_arc j) ∧ K_arc j ⊆ OpenD2 \ Z j ∧ 0 < r_out j ∧ r_out j ≤ min 1 (r_tube_max j)) ∧
      Ψ_new '' Metric.thickening r_W_new parabLens4D ⊆
        W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∪
          ⋃ j : Fin n, ((F j).extMap '' (euc2ProdToEuc4 '' (K_arc j ×ˢ Metric.ball (0 : Euc 2) (r_out j))) ∪
            Set.range (g j).framing) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Choose `r_e > 0` below twist-inverse radius, `W.r_top / 2`, `1/4`, AND away from all `p_hit j`!
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, _, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρc0 hρc1
  have hP_fin : (Set.range p_hit).Finite := Set.finite_range p_hit
  have hBdry_sub : parabLensBdry2D ⊆ (Set.range p_hit)ᶜ := by
    intro q hq ⟨j, hj⟩
    have hint := hp_int j
    rw [hj] at hint
    rcases hq.2 with hF | hG
    · linarith [hint.2.1]
    · linarith [hint.2.2]
  obtain ⟨δ_hit, hδhit_pos, hδhit_sub⟩ :=
    swarmW04G_isCompact_parabLensBdry2D.exists_thickening_subset_open hP_fin.isClosed.isOpen_compl hBdry_sub
  let r_e : ℝ := min (δ_hit / 2) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))
  have hre0 : 0 < r_e := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by linarith [W.hrtop_pos]) (by norm_num)))
  have hre4 : r_e ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hre_top_half : r_e ≤ W.r_top / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hre_top : r_e ≤ W.r_top := hre_top_half.trans (by linarith [W.hrtop_pos])
  have hre_W : r_e ≤ W.r_W := hre_top.trans W.hrtop_le
  have hre_ρ' : r_e ≤ ρ'_top := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hre_hit : r_e < δ_hit := (min_le_left _ _).trans_lt (half_lt_self hδhit_pos)
  have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_left _ _)) hρc1
  -- Step 2: Build `b_aux : FramedDiskBoundary M K_obs` and inner `D₀ : CInfFramedDisc b_aux` via `swarmW04GHandleMap r_e`!
  let collarExt : Euc4 → M := fun z => Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z))
  have hce_th : Set.MapsTo (close2CollarEmbed r_e) close2CollarDomain
      (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
    Metric.thickening_mono hre_ρ' _ (close2CollarEmbed_mem_thickening hre0 hre4 hz)
  have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening ρ_c parabLensBdry4D) := fun z hz => htw_maps ⟨z, hz, rfl⟩
  have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain :=
    (hΦ_sm.comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc).comp
      (contDiff_close2CollarEmbed hre0 hre4).contMDiff.contMDiffOn hce_th
  have hce_inj : Set.InjOn collarExt close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
    injective_close2CollarEmbed hre0 hre4
      (htw_inj (hce_th hz₁) (hce_th hz₂)
        (hΦ_inj (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
  have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z) :=
    fun z hz =>
      (W.eq_topTwist_near_bdry (close2CollarEmbed r_e z)
        (Metric.thickening_mono hre_top _ (close2CollarEmbed_mem_thickening hre0 hre4 hz))).symm
  have hAtt_sub_dom : ∀ p : attachingRegion,
      handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
    · change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · linarith [norm_le_one_of_closedD2 p.1.2]
  let ext_aux : Euc4 → M := W.Ψ_W ∘ swarmW04GHandleMap r_e
  have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening W.r_W parabLens4D :=
    fun z => Metric.thickening_mono hre_W _ (swarmW04G_handleMap_mem_thickening hre0 hre4 z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_aux := fun z =>
    (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
      (swarmW04G_contDiff_handleMap hre0 hre4).contMDiff.contMDiffAt
  have hext_bij_omega : ∀ z ∈ swarmW04GHandleOmega, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ext_aux z) ∘ ext_aux) z) := fun z hz => by
    obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hre0 hre4 hz
    exact swarmW04D_bij_comp
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
      (W.bij_fderiv_Ψ _ (hmem_W z)) hd hb
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ext_aux (handleToEuc4 p)) ∘ ext_aux) (handleToEuc4 p)) := fun p =>
    hext_bij_omega _ (swarmW04G_handleToEuc4_mem_omega p)
  have hrange_aux : Set.range (fun p : StandardHandle => ext_aux (handleToEuc4 p)) ⊆
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W _, rfl⟩
  let b_aux : FramedDiskBoundary M K_obs := {
    map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion =>
          collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
        change Continuous (fun p : attachingRegion =>
          collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2))))
        refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
        exact continuous_euc2ProdToEuc4.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have h2 := isEmbedding_handleToEuc4.injective (hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq)
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
          (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2)
      · exact (Prod.mk.inj h2).2
    disjoint_obstacle := by
      refine (W.disj_K.mono_right hK_sub).mono_left ?_
      rintro _ ⟨p, rfl⟩
      have hsub := hce_eq_W _ (hAtt_sub_dom p)
      change collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), _⟩, p.1.2)) ∈ _
      rw [hsub]
      refine ⟨_, Metric.thickening_mono hre_W _ (close2CollarEmbed_mem_thickening hre0 hre4 (hAtt_sub_dom p) |>
        fun h => Metric.thickening_subset_of_subset r_e (fun x hx => by
          rcases hx with ⟨h0, h3, h1, h2⟩
          have h1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
          exact ⟨h0, h3, h1, by rcases h2 with h | h <;> linarith, by rcases h2 with h | h <;> linarith⟩) h), rfl⟩
  }
  let D₀ : CInfFramedDisc b_aux := {
    framing := ⟨fun p => ext_aux (handleToEuc4 p),
      hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 p.1)) = b_aux.map p
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p.1)]
      unfold swarmW04GHandleMapLin
      rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hce_eq_W _ (hAtt_sub_dom p)).symm
    disjoint_K := (W.disj_K.mono_right hK_sub).mono_left hrange_aux
    locally_injective := fun p => by
      obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
        swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij_omega
        swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
      exact ⟨handleToEuc4 ⁻¹' V,
        isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
        fun q₁ h₁ q₂ h₂ hEq => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ hEq)⟩
    extMap := ext_aux
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl
  }
  -- Step 3: Pull back `p_hit j` through `swarmW04GCoreParam r_e` into `y j ∈ OpenD2`!
  have hy_ex : ∀ j : Fin n, ∃ u ∈ OpenD2, swarmW04GCoreParam r_e u = p_hit j := fun j =>
    swarmW04H2_coreParam_surj_away_from_bdry hre0 hre4 (hp_int j) fun hth =>
      hδhit_sub (Metric.thickening_mono hre_hit.le _ hth) ⟨j, rfl⟩
  choose y hy_open hy_eq using hy_ex
  have hy_inj : Function.Injective y := fun j₁ j₂ hEq =>
    hp_inj ((hy_eq j₁).symm.trans ((congrArg (swarmW04GCoreParam r_e) hEq).trans (hy_eq j₂)))
  obtain ⟨R_mod, ρ_cap, hR0, hR1, hρ_pos, hρ_ball, hdisj_cap⟩ :=
    close3_exists_disjoint_caps_in_ball y hy_inj hy_open
  have hD₀_core_eq : ∀ u : Euc 2, ‖u‖ ≤ 1 →
      discCoreMap4D D₀ u = W.wCore (swarmW04GCoreParam r_e u) := fun u hu => by
    change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 (u, 0))) = W.Ψ_W (swarmW04LensLift (swarmW04GCoreParam r_e u))
    rw [swarmW04G_handleMap_core hu]
  have hDF_eq : ∀ j : Fin n, discCoreMap4D D₀ (y j) = discCoreMap4D (F j) (x_start j) := fun j => by
    rw [hD₀_core_eq (y j) (mem_ball_zero_iff.mp (hy_open j)).le, hy_eq j]
    exact hWF_eq j
  have hDF_tr : ∀ j : Fin n,
      manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D (F j)) (y j) (x_start j) ≠ 0 := by
    intro j
    have hev : discCoreMap4D D₀ =ᶠ[𝓝 (y j)] fun v => W.Ψ_W (swarmW04LensLift (swarmW04GCoreParam r_e v)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hy_open j)] with v hv
      exact hD₀_core_eq v (mem_ball_zero_iff.mp hv).le
    have htr0 := swarmW04H2_tr_transport orient W.hrW_pos hre0 hre4 W.contMDiffOn_Ψ
      (mem_ball_zero_iff.mp (hy_open j)).le
      (by rw [hy_eq j]; exact hWF_eq j)
      (by rw [hy_eq j]; exact hWF_transv j)
    have hEq_sign : manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D (F j)) (y j) (x_start j) =
        manifoldTransverseSign4D orient (fun v => W.Ψ_W (swarmW04LensLift (swarmW04GCoreParam r_e v)))
          (discCoreMap4D (F j)) (y j) (x_start j) := by
      unfold manifoldTransverseSign4D transverseSign transverseDiffMap
      have hpt : discCoreMap4D D₀ (y j) = W.Ψ_W (swarmW04LensLift (swarmW04GCoreParam r_e (y j))) := hev.eq_of_nhds
      dsimp only
      rw [hpt, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
    rw [hEq_sign]; exact htr0
  -- Step 4: Run hot `swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs`!
  obtain ⟨D_all, g_m, D, r_out, K_arc, hD0, hDall_core, hgm_props, hD_bij, hDn_out, hSteps, hKarc_props, hDn_rng⟩ :=
    swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs orient D₀ hext_bij n F hF_bij g hg_bij
      x_start x_end hx_start hx_end hx_ne Z hZ_fin hx_start_Z hx_end_Z y hy_open ρ_cap hρ_pos hdisj_cap
      hDF_eq hDF_tr u_g hgF_eq hgF_transv hF_arc_inj C_avoid hC_cpt hC_disj r_tube_max hr_tube_max
  -- Step 5: Splice `D n` back into `parabLens4D` via hot `swarmW04H2_splice_disc_into_lens`!
  have hDn_agree : ∀ p : StandardHandle, R_mod ≤ ‖(p.1 : Euc 2)‖ →
      (D n).framing p = W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 p)) := fun p hp => by
    refine hDn_out p fun j => ?_
    have htri := norm_add_le (y j) ((p.1 : Euc 2) - y j)
    rw [add_sub_cancel] at htri
    linarith [hρ_ball j, hp]
  obtain ⟨r_W_new, r_top_new, Ψ_new, hrWn0, hrWn_le, hrtn0, hrtn_le, hΨ_sm, hΨ_bij, hΨ_bdry,
      hΨ_in, hΨ_out, hΨ_rng⟩ :=
    swarmW04H2_splice_disc_into_lens W.hrW_pos hre0 hre4 hR0 hR1 W.Ψ_W W.contMDiffOn_Ψ W.bij_fderiv_Ψ
      (D n) (hD_bij n le_rfl) hDn_agree
  refine ⟨r_W_new, r_top_new, r_e, Ψ_new, b_aux, D₀, D_all, g_m, D, y, ρ_cap, r_out, K_arc,
    hrWn0, hrWn_le, hrtn0, hrtn_le, hre0, le_min hre_top_half hre4,
    hΨ_sm, hΨ_bij, hΨ_bdry, hD0, hDall_core, fun _ => rfl, fun j => ⟨hy_open j, hy_eq j, hρ_pos j⟩,
    hdisj_cap, hΨ_in, hΨ_out, hDn_out, hgm_props, hSteps, hKarc_props, ?_⟩
  refine hΨ_rng.trans (Set.union_subset Set.subset_union_left ?_)
  exact hDn_rng.trans (Set.union_subset (hrange_aux.trans Set.subset_union_left) Set.subset_union_right)

omit [SecondCountableTopology M] in
/-- **2D Core Avoidance After Multi-Hit Tubing (`close3_tubed_core_avoids_target`)**:
If `W.wCore` met `S_avoid` only at `{p_hit j | j}`, each pipe chart intersects `S_avoid` only along
its axis `DiffTop.PlaneA`, and each sphere `g j` meets `S_avoid` only at `u_g j`, then the spliced
core `Ψ_new ∘ swarmW04LensLift` is **100% disjoint from `S_avoid`** on ALL of `parabLens2D`! -/
theorem close3_tubed_core_avoids_target
    {r : M → HalfLine} {δ_W : ControlRadius} {K_obs K_fill : Set M}
    {ρ_c r_top_new r_e : ℝ} {Φ_col Ψ_new : Euc4 → M}
    (hre0 : 0 < r_e) (hre4 : r_e ≤ 1 / 4)
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {n : ℕ} {p_hit : Fin n → Euc 2}
    {b_aux : FramedDiskBoundary M K_obs} {D₀ D_all : CInfFramedDisc b_aux}
    {g_m : Fin n → CInfFramedSphere M K_obs}
    {D : ℕ → CInfFramedDisc b_aux}
    {y : Fin n → Euc 2} {ρ_cap : Fin n → ℝ} {u_g : Fin n → SphereS2}
    (hΨ_bdry : ∀ z ∈ Metric.thickening r_top_new parabLensBdry4D, Ψ_new z = W.Ψ_W z)
    (hrtn0 : 0 < r_top_new)
    (hD0 : D 0 = D_all) (hDall_core : D_all.core = D₀.core)
    (hD₀_eq : ∀ p : StandardHandle, D₀.framing p = W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 p)))
    (hy_open : ∀ j, y j ∈ OpenD2)
    (hy_eq : ∀ j, swarmW04GCoreParam r_e (y j) = p_hit j)
    (hΨ_in : ∀ u : Euc 2, ∀ hu : u ∈ OpenD2,
      Ψ_new (swarmW04LensLift (swarmW04GCoreParam r_e u)) =
        (D n).core ⟨u, Metric.ball_subset_closedBall hu⟩)
    (hΨ_out : ∀ p ∈ parabLensInt2D, p ∉ swarmW04GCoreParam r_e '' OpenD2 →
      Ψ_new (swarmW04LensLift p) = W.wCore p)
    (hDn_out : ∀ p : StandardHandle, (∀ j, ρ_cap j ≤ ‖(p.1 : Euc 2) - y j‖) →
      (D n).framing p = D₀.framing p)
    (hdisj_cap : Pairwise fun j l : Fin n =>
      Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l) (ρ_cap l)))
    (hSteps : ∀ (m : ℕ) (hm : m < n),
      ∃ Tm : SmoothPipeTubingData (D m) (g_m ⟨m, hm⟩),
        Tm.x₀ = y ⟨m, hm⟩ ∧ Tm.ρ₀ < ρ_cap ⟨m, hm⟩ ∧ Tm.u₀ = u_g ⟨m, hm⟩ ∧
        (∀ p : StandardHandle, Tm.ρ₀ ≤ ‖(p.1 : Euc 2) - Tm.x₀‖ →
          (D (m + 1)).framing p = (D m).framing p) ∧
        (∀ p : StandardHandle, 1 / 2 * Tm.ρ₀ < ‖(p.1 : Euc 2) - Tm.x₀‖ →
          ‖(p.1 : Euc 2) - Tm.x₀‖ < Tm.ρ₀ →
          (D (m + 1)).framing p = Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
            (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀), (p.2 : Euc 2))))) ∧
        (∀ p : StandardHandle, ‖(p.1 : Euc 2) - Tm.x₀‖ ≤ 1 / 2 * Tm.ρ₀ →
          (D (m + 1)).framing p =
            (g_m ⟨m, hm⟩).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
              ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀)))),
              WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])))
    (S_avoid : Set M)
    (hW_only : ∀ p ∈ parabLens2D, W.wCore p ∈ S_avoid → ∃ j : Fin n, p = p_hit j)
    (hBdry_avoid : ∀ p ∈ parabLensBdry2D, W.wCore p ∉ S_avoid)
    (hPipe_axis : ∀ (m : ℕ) (hm : m < n) (Tm : SmoothPipeTubingData (D m) (g_m ⟨m, hm⟩)),
      ∀ x : Euc 2, 1 / 2 < ‖x‖ → ‖x‖ < 1 →
        Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η (euc2ProdToEuc4 (x, 0))) ∉ S_avoid)
    (hg_only : ∀ (j : Fin n) (u : SphereS2), (g_m j).core u ∈ S_avoid → u = u_g j) :
    ∀ p ∈ parabLens2D, Ψ_new (swarmW04LensLift p) ∉ S_avoid := by
  intro p hp hS
  by_cases hpb : p ∈ parabLensBdry2D
  · have hp4 : swarmW04LensLift p ∈ Metric.thickening r_top_new parabLensBdry4D :=
      Metric.self_subset_thickening hrtn0 _ ⟨rfl, rfl, hpb.1, hpb.2⟩
    rw [hΨ_bdry _ hp4] at hS
    exact hBdry_avoid p hpb hS
  · have hp_int : p ∈ parabLensInt2D := by
      have h1lt : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 fun heq => hpb ⟨hp.1, Or.inl heq.symm⟩
      have h2lt : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 fun heq => hpb ⟨hp.1, Or.inr heq⟩
      have h0lt : |p 0| < 1 := by
        have : p 0 ^ 2 < 1 := by linarith
        rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
      exact ⟨h0lt, h1lt, h2lt⟩
    by_cases hpin : p ∈ swarmW04GCoreParam r_e '' OpenD2
    · rcases hpin with ⟨u, hu, rfl⟩
      rw [hΨ_in u hu] at hS
      let u0 : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases hall : ∀ j : Fin n, ρ_cap j ≤ ‖u - y j‖
      · have heq : (D n).core ⟨u, Metric.ball_subset_closedBall hu⟩ = W.wCore (swarmW04GCoreParam r_e u) := by
          change (D n).framing u0 = _
          rw [hDn_out u0 hall, hD₀_eq u0]
          exact congrArg W.Ψ_W (swarmW04G_handleMap_core (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hu)))
        rw [heq] at hS
        obtain ⟨j, hj⟩ := hW_only _ hp hS
        have huy : u = y j := swarmW04G_injective_coreParam hre0 hre4 (hj.trans (hy_eq j).symm)
        have hle := hall j
        rw [huy, sub_self, norm_zero] at hle
        obtain ⟨Tm, hTx, hTρ, _, _, _, _⟩ := hSteps j.1 j.2
        have hρ0_pos : 0 < Tm.ρ₀ := Tm.ρ₀_pos
        linarith
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        -- For every step `m ≠ j₀`, `u` stays outside `closedBall (y m) (ρ_cap m)`, so `(D n).framing u0 = (D (j₀+1)).framing u0`!
        have hother_ge : ∀ m : ℕ, ∀ hm : m < n, m ≠ j₀.1 → ρ_cap ⟨m, hm⟩ ≤ ‖u - y ⟨m, hm⟩‖ := by
          intro m hm hne
          by_contra hlt; push Not at hlt
          exact Set.disjoint_left.mp (hdisj_cap (fun h => hne (congrArg Fin.val h)))
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hj₀.le))
        have hstep_stay : ∀ k : ℕ, k ≤ n → j₀.1 + 1 ≤ k → (D k).framing u0 = (D (j₀.1 + 1)).framing u0 := by
          intro k hkn hjk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = j₀.1
            · subst hk; rfl
            · have hk_lt : k < n := Nat.lt_of_succ_le hkn
              obtain ⟨Tm, hTx, hTρ, _, hT_out, _, _⟩ := hSteps k hk_lt
              have hge : Tm.ρ₀ ≤ ‖(u0.1 : Euc 2) - Tm.x₀‖ := by
                rw [hTx]; exact hTρ.le.trans (hother_ge k hk_lt hk)
              rw [hT_out u0 hge, ih (Nat.le_of_succ_le hkn) (by omega)]
        have hstep_pre : ∀ k : ℕ, k ≤ j₀.1 → (D k).framing u0 = D₀.framing u0 := by
          intro k hkj
          induction k with
          | zero =>
            rw [hD0]
            exact congrFun (congrArg DFunLike.coe hDall_core) u0.1
          | succ k ih =>
            have hk_lt : k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hkj) j₀.2.le
            obtain ⟨Tm, hTx, hTρ, _, hT_out, _, _⟩ := hSteps k hk_lt
            have hge : Tm.ρ₀ ≤ ‖(u0.1 : Euc 2) - Tm.x₀‖ := by
              rw [hTx]; exact hTρ.le.trans (hother_ge k hk_lt (by omega))
            rw [hT_out u0 hge, ih (Nat.le_of_succ_le hkj)]
        have hDn_eq : (D n).framing u0 = (D (j₀.1 + 1)).framing u0 :=
          hstep_stay n le_rfl j₀.2
        obtain ⟨Tm, hTx, hTρ, hTu, hT_out, hT_mid, hT_in⟩ := hSteps j₀.1 j₀.2
        change (D n).framing u0 ∈ S_avoid at hS
        rw [hDn_eq] at hS
        by_cases h1 : Tm.ρ₀ ≤ ‖u - Tm.x₀‖
        · rw [hT_out u0 h1, hstep_pre j₀.1 le_rfl, hD₀_eq u0] at hS
          have hw : W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 u0)) = W.wCore (swarmW04GCoreParam r_e u) :=
            congrArg W.Ψ_W (swarmW04G_handleMap_core (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hu)))
          rw [hw] at hS
          obtain ⟨j, hj⟩ := hW_only _ hp hS
          have huy : u = y j := swarmW04G_injective_coreParam hre0 hre4 (hj.trans (hy_eq j).symm)
          by_cases hjj : j = j₀
          · subst hjj; rw [hTx, huy, sub_self, norm_zero] at h1; linarith [Tm.ρ₀_pos]
          · have hge := hother_ge j.1 j.2 (fun h => hjj (Fin.ext h))
            rw [huy, sub_self, norm_zero] at hge
            obtain ⟨Tj, _, hTjρ, _, _, _, _⟩ := hSteps j.1 j.2
            linarith [Tj.ρ₀_pos]
        · push Not at h1
          by_cases h2 : 1 / 2 * Tm.ρ₀ < ‖u - Tm.x₀‖
          · rw [hT_mid u0 h2 h1] at hS
            have hx1 : 1 / 2 < ‖Tm.ρ₀⁻¹ • (u - Tm.x₀)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Tm.ρ₀_pos, inv_mul_eq_div,
                lt_div_iff₀ Tm.ρ₀_pos]; linarith
            have hx2 : ‖Tm.ρ₀⁻¹ • (u - Tm.x₀)‖ < 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Tm.ρ₀_pos, inv_mul_eq_div,
                div_lt_one Tm.ρ₀_pos]; exact h1
            exact hPipe_axis j₀.1 j₀.2 Tm (Tm.ρ₀⁻¹ • (u - Tm.x₀)) hx1 hx2 hS
          · push Not at h2
            rw [hT_in u0 h2] at hS
            have h0v : (WithLp.toLp 2 ![-(u0.2 : Euc 2) 0, (u0.2 : Euc 2) 1] : Euc 2) = 0 := by
              ext i; fin_cases i <;> simp [u0]
            let spt : SphereS2 := ⟨swarmW04CSpherePt Tm u, swarmW04C_spherePt_mem Tm u⟩
            have hcore : (g_m j₀).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • (u - Tm.x₀)))),
                WithLp.toLp 2 ![-(u0.2 : Euc 2) 0, (u0.2 : Euc 2) 1]) = (g_m j₀).core spt := by
              rw [h0v]; exact (g_m j₀).extMap_eq spt ⟨0, mem_closedBall_self zero_le_one⟩
            rw [hcore] at hS
            have hEq_u := hg_only j₀ spt hS
            rw [← hTu] at hEq_u
            exact swarmW04H2_spherePt_ne_u0 Tm u hEq_u
    · rw [hΨ_out p hp_int hpin] at hS
      obtain ⟨j, hj⟩ := hW_only p hp hS
      exact hpin ⟨y j, hy_open j, (hy_eq j).trans hj.symm⟩

end Close3WhitneyTubeSpheres

#print axioms close3_strip_chart_to_cinfFramedDisc
#print axioms close3_tube_whitney_disc_along_charts
#print axioms close3_tubed_core_avoids_target

end Poincare4DModern.Core
