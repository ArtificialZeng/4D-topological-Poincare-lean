import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1_FingerStripAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04B1B: Shell-vs-Cap Ramp, Core & Annulus Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1B_ShellCapDisjointness4D`)

Uniform shell-vs-cap separation theorems:
- `s2b_cap_ramp_disj_shell`
- `s2b_cap_core_disj_shell_far`
- `s2b_opp_cap_core_disj_shell`
- `s2b_shell_annulus_off_cap_core`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 3: Shell-vs-Cap Ramp, Far-Core, Opposite-Core & Annulus Disjointness -/

section ShellCapDisjointness

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Uniform Outer-Ramp Separation (`s2b_cap_ramp_disj_shell`)**. -/
theorem s2b_cap_ramp_disj_shell
    {G : Euc4 → M} {V_inj : Set Euc4}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    {ε_min : ℝ} (hε : 0 < ε_min) :
    ∃ r_ramp : ℝ, 1 / 2 ≤ r_ramp ∧ r_ramp < 1 ∧
      ∀ p : StandardHandle, r_ramp ≤ ‖(p.1 : Euc 2)‖ →
        handleToEuc4 p ∈ tr.W_col ∧
        ‖torusThickInvV (tr.H (handleToEuc4 p))‖ < 1 + ε_min / 2 := by
  have hnv_cont : ContinuousOn (fun z => ‖torusThickInvV (tr.H z)‖) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm.comp
      tr.hH_cd.continuousOn fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
  let U_good : Set Euc4 := tr.W_col ∩ {z | ‖torusThickInvV (tr.H z)‖ < 1 + ε_min / 2}
  have hUg_open : IsOpen U_good := hnv_cont.isOpen_inter_preimage tr.hW_open isOpen_Iio
  have hAtt_sub : s2bAttachingCompact ⊆ U_good := fun z hz => by
    refine ⟨tr.hAtt_sub hz, ?_⟩
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hH := tr.hH_att p; rw [hpz] at hH
    change ‖torusThickInvV (tr.H z)‖ < 1 + ε_min / 2; rw [hH]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
      set v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
      have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hinv := torusThickInv_leftInverse_open
        (θ := p.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) (v := v)
        (mem_sphere_zero_iff_norm.mp p.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
      rw [hinv.2.2.1, hv]; linarith only [hε]
    · simp only [↓reduceIte, torusBasisBMap]
      set v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
      have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hinv := torusThickInv_leftInverse_open
        (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) (φ := p.1.1.1) (v := v)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
      rw [hinv.2.2.1, hv]; linarith only [hε]
  obtain ⟨δ, hδ0, hδ_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUg_open hAtt_sub
  let r_ramp : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨r_ramp, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun p hp => ?_⟩
  have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hp)
  have hp_le1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  let θ : Euc 2 := ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)
  have hθ_n : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  let z_att : Euc4 := euc2ProdToEuc4 (θ, p.2.1)
  have hz_att : z_att ∈ s2bAttachingCompact :=
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_n],
     by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  have hdist : dist (handleToEuc4 p) z_att < δ := by
    rw [dist_eq_norm]
    have hsub : handleToEuc4 p - z_att = euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0) := by
      have hp_eq : (p.1 : Euc 2) - θ = (‖(p.1 : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [← hp_eq]; ext i; fin_cases i <;>
        simp [handleToEuc4, z_att, euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(p.1 : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnorm : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      nlinarith only [hsq, hp_le1, norm_nonneg (euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0))]
    rw [hnorm]; linarith only [(le_max_right _ _).trans hp, hδ0]
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨z_att, hz_att, hdist⟩)

omit [SecondCountableTopology M] in
/-- **Uniform Same-Cap Far-Shell Core Separation (`s2b_cap_core_disj_shell_far`)**. -/
theorem s2b_cap_core_disj_shell_far
    {G : Euc4 → M} {V_inj : Set Euc4}
    (hG_inj : Set.InjOn G V_inj)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    {r_H : ℝ} (hrH : 0 < r_H) :
    ∃ (r_far δ_far : ℝ), 1 / 2 ≤ r_far ∧ r_far < 1 ∧ 0 < δ_far ∧
      ∀ (u : ClosedD2), r_far ≤ ‖(u : Euc 2)‖ →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
          |φ| < δ_far → |s| < δ_far → ε_s < δ_far →
          (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V_inj) →
          C.disc.core u ∉
            G '' (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' (swarmFullThickTorus4D ∩
              {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})) := by
  obtain ⟨c_pinch, hc_pinch0, hc_pinch⟩ := s2b_pinch_away_min (show 0 < r_H / 4 by linarith only [hrH])
  let d_far : ℝ := min (r_H / 8) (c_pinch / 4)
  have hd_pos : 0 < d_far := lt_min (by linarith only [hrH]) (by linarith only [hc_pinch0])
  let K_core : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ euc4SndCLM z = 0}
  have hKcore_cpt : IsCompact K_core :=
    s2bAttachingCompact_isCompact.of_isClosed_subset
      ((isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
      (fun _ ⟨h1, h2⟩ => ⟨h1, by rw [h2, norm_zero]; norm_num⟩)
  let oth (z : Euc4) : Euc 2 := if isB then torusThickInvTheta (tr.H z) else torusThickInvPhi (tr.H z)
  let v_tgt : Euc 2 := if isB then torusAntiE0 else torusBaseE0
  have hoth_c : ContinuousOn oth tr.W_col := by
    cases isB
    · exact ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp
        tr.hH_cd.continuousOn fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    · exact (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp
        tr.hH_cd.continuousOn fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
  have hv_c : ContinuousOn (fun z => torusThickInvV (tr.H z)) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp
      tr.hH_cd.continuousOn fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
  let U_far : Set Euc4 := tr.W_col ∩ {z | ‖oth z - torusAntiE0‖ < d_far} ∩ {z | ‖torusThickInvV (tr.H z) - v_tgt‖ < d_far}
  have hUfar_open : IsOpen U_far := by
    have h1 := (hoth_c.sub (continuousOn_const (c := torusAntiE0))).norm.isOpen_inter_preimage
      tr.hW_open (isOpen_Iio (a := d_far))
    have h2 := (hv_c.sub (continuousOn_const (c := v_tgt))).norm.isOpen_inter_preimage
      tr.hW_open (isOpen_Iio (a := d_far))
    have hEq : U_far = (tr.W_col ∩ (fun z => ‖oth z - torusAntiE0‖) ⁻¹' Set.Iio d_far) ∩
        (tr.W_col ∩ (fun z => ‖torusThickInvV (tr.H z) - v_tgt‖) ⁻¹' Set.Iio d_far) := by
      ext z; simp only [U_far, mem_inter_iff, mem_preimage, mem_Iio]; tauto
    rw [hEq]; exact h1.inter h2
  have hKcore_sub : K_core ⊆ U_far := fun z ⟨h1, h2⟩ => by
    have hz_att : z ∈ s2bAttachingCompact := ⟨h1, by rw [h2, norm_zero]; norm_num⟩
    set θz : Euc 2 := euc4FstCLM z
    let p : attachingRegion := ⟨(⟨θz, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hpz : handleToEuc4 p.1 = z := by
      have := euc2ProdToEuc4_euc4ToEuc2Prod z; change euc2ProdToEuc4 (euc4FstCLM z, 0) = z
      rw [← h2]; exact this
    have hH := tr.hH_att p; rw [hpz] at hH
    have hinvA := torusThickInv_leftInverse_open (θ := θz) (φ := torusAntiE0) (v := torusBaseE0)
      h1 norm_torusAntiE0 (by simp [torusBaseE0]) (by simp [torusBaseE0])
    have hinvB := torusThickInv_leftInverse_open (θ := torusAntiE0) (φ := θz) (v := torusAntiE0)
      norm_torusAntiE0 h1 (by simp [torusAntiE0]) (by simp [torusAntiE0])
    refine ⟨⟨tr.hAtt_sub hz_att, ?_⟩, ?_⟩
    · change ‖oth z - torusAntiE0‖ < d_far; dsimp only [oth]; rw [hH]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        rw [hinvA.2.1, sub_self, norm_zero]; exact hd_pos
      · simp only [↓reduceIte, torusBasisBMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        rw [hinvB.1, sub_self, norm_zero]; exact hd_pos
    · change ‖torusThickInvV (tr.H z) - v_tgt‖ < d_far; dsimp only [v_tgt]; rw [hH]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        rw [hinvA.2.2.1, sub_self, norm_zero]; exact hd_pos
      · simp only [↓reduceIte, torusBasisBMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        rw [hinvB.2.2.1, sub_self, norm_zero]; exact hd_pos
  obtain ⟨δ_k, hδk0, hδk_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUfar_open hKcore_sub
  let r_far : ℝ := max (1 / 2) (1 - δ_k / 2)
  refine ⟨r_far, d_far / 4, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδk0]), by positivity,
    fun u hu τ φ s ε_s ε_t0 ε_t1 hp sgn hφ hs hεs hS_V hmem => ?_⟩
  rcases hmem with ⟨_, ⟨z, ⟨hz_full, hz_far⟩, rfl⟩, hEq⟩
  have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
  have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
  have hθ_n : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let z_u : Euc4 := euc2ProdToEuc4 (u.1, 0)
  let z_att : Euc4 := euc2ProdToEuc4 (θ, 0)
  have hdist : dist z_u z_att < δ_k := by
    rw [dist_eq_norm]
    have hsub : z_u - z_att = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;>
        simp [z_u, z_att, euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnorm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
    rw [hnorm]; linarith only [(le_max_right _ _).trans hu, hδk0]
  have hzu_far : z_u ∈ U_far := hδk_sub (Metric.mem_thickening_iff.mpr ⟨z_att,
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_n],
     by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, hdist⟩)
  have hCu_eq : C.disc.core u = G (tr.H z_u) := by
    rw [tr.hGH z_u hzu_far.1.1]; exact (C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hHz_eq : tr.H z_u = s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn z :=
    hG_inj (tr.hV_sub_inj (tr.hH_mapsTo hzu_far.1.1)) (hS_V ⟨z, hz_full, rfl⟩) (hCu_eq.symm.trans hEq.symm)
  exact s2b_shellPinched_far_sep isB hp sgn hc_pinch (min_le_left _ _) (min_le_right _ _) hφ hs hεs
    hzu_far.1.2 hzu_far.2 (hHz_eq ▸ ⟨z, ⟨hz_full, hz_far⟩, rfl⟩)

omit [SecondCountableTopology M] in
/-- **Opposite-Cap Full-Shell Core Separation (`s2b_opp_cap_core_disj_shell`)**. -/
theorem s2b_opp_cap_core_disj_shell
    {G : Euc4 → M} {V_inj : Set Euc4}
    (hG_inj : Set.InjOn G V_inj)
    {K_obs : Set M} {b_opp : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b_opp} {isB : Bool}
    (tr_opp : S2BCollarTransition G V_inj C_opp (!isB))
    {τ_min : ℝ} (hτmin : 0 < τ_min) (_hτmin_le : τ_min ≤ 1 / 32) :
    ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
      ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
          τ_min ≤ τ → ε_t1 ≤ τ_min / 4 →
          (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V_inj) →
          C_opp.disc.core u ∉
            G '' (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  let K_core : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ euc4SndCLM z = 0}
  have hKcore_cpt : IsCompact K_core :=
    s2bAttachingCompact_isCompact.of_isClosed_subset
      ((isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
      (fun _ ⟨h1, h2⟩ => ⟨h1, by rw [h2, norm_zero]; norm_num⟩)
  let main (z : Euc4) : Euc 2 := if isB then torusThickInvPhi (tr_opp.H z) else torusThickInvTheta (tr_opp.H z)
  have hmain_c : ContinuousOn main tr_opp.W_col := by
    cases isB
    · exact (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp
        tr_opp.hH_cd.continuousOn fun _ hz => tr_opp.hV_sub_dom (tr_opp.hH_mapsTo hz)
    · exact ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp
        tr_opp.hH_cd.continuousOn fun _ hz => tr_opp.hV_sub_dom (tr_opp.hH_mapsTo hz)
  let U_opp : Set Euc4 := tr_opp.W_col ∩ {z | ‖main z - torusAntiE0‖ < τ_min / 4}
  have hUopp_open : IsOpen U_opp :=
    (hmain_c.sub continuousOn_const).norm.isOpen_inter_preimage tr_opp.hW_open isOpen_Iio
  have hKcore_sub : K_core ⊆ U_opp := fun z ⟨h1, h2⟩ => by
    have hz_att : z ∈ s2bAttachingCompact := ⟨h1, by rw [h2, norm_zero]; norm_num⟩
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hpz : handleToEuc4 p.1 = z := by
      have := euc2ProdToEuc4_euc4ToEuc2Prod z; change euc2ProdToEuc4 (euc4FstCLM z, 0) = z
      rw [← h2]; exact this
    have hH := tr_opp.hH_att p; rw [hpz] at hH
    refine ⟨tr_opp.hAtt_sub hz_att, ?_⟩
    change ‖main z - torusAntiE0‖ < τ_min / 4; dsimp only [main]; rw [hH]
    cases isB
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, torusBasisBMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
      have hinv := torusThickInv_leftInverse_open (θ := torusAntiE0) (φ := p.1.1.1) (v := torusAntiE0)
        norm_torusAntiE0 (mem_sphere_zero_iff_norm.mp p.2) (by simp [torusAntiE0]) (by simp [torusAntiE0])
      rw [hinv.1, sub_self, norm_zero]; positivity
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, torusBasisAMap, p, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
      have hinv := torusThickInv_leftInverse_open (θ := p.1.1.1) (φ := torusAntiE0) (v := torusBaseE0)
        (mem_sphere_zero_iff_norm.mp p.2) norm_torusAntiE0 (by simp [torusBaseE0]) (by simp [torusBaseE0])
      rw [hinv.2.1, sub_self, norm_zero]; positivity
  obtain ⟨δ_o, hδo0, hδo_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUopp_open hKcore_sub
  let r_opp : ℝ := max (1 / 2) (1 - δ_o / 2)
  refine ⟨r_opp, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδo0]),
    fun u hu τ φ s ε_s ε_t0 ε_t1 hp sgn hτ_ge hεt1_le hS_V hmem => ?_⟩
  rcases hmem with ⟨_, ⟨z, hz_full, rfl⟩, hEq⟩
  have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
  have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
  have hθ_n : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let z_u : Euc4 := euc2ProdToEuc4 (u.1, 0)
  let z_att : Euc4 := euc2ProdToEuc4 (θ, 0)
  have hdist : dist z_u z_att < δ_o := by
    rw [dist_eq_norm]
    have hsub : z_u - z_att = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;>
        simp [z_u, z_att, euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnorm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
    rw [hnorm]; linarith only [(le_max_right _ _).trans hu, hδo0]
  have hzu_opp : z_u ∈ U_opp := hδo_sub (Metric.mem_thickening_iff.mpr ⟨z_att,
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_n],
     by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, hdist⟩)
  have hCu_eq : C_opp.disc.core u = G (tr_opp.H z_u) := by
    rw [tr_opp.hGH z_u hzu_opp.1]; exact (C_opp.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hHz_eq : tr_opp.H z_u = s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn z :=
    hG_inj (tr_opp.hV_sub_inj (tr_opp.hH_mapsTo hzu_opp.1)) (hS_V ⟨z, hz_full, rfl⟩) (hCu_eq.symm.trans hEq.symm)
  have hz_pinch : s2bPinchTorus z ∈ swarmFullThickTorus4D := by
    rw [← s2bPinchTorus_image_fullThick]; exact ⟨z, hz_full, rfl⟩
  rcases hz_pinch with ⟨θ_p, φ_p, v_p, hθp, hφp, hvp, hzp_eq⟩
  have hv0 : |v_p 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p (0 : Fin 2)).trans hvp).trans_lt (by norm_num)
  have hv1 : |v_p 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p (1 : Fin 2)).trans hvp).trans_lt (by norm_num)
  let w := tgReflY2D (!sgn) v_p
  have hw_n : ‖w‖ ≤ 1 := by dsimp only [w]; rw [tgReflY2D_norm]; exact hvp
  have hw0 : |w 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw_n).trans_lt (by norm_num)
  have hw1_le : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw_n
  have ht_lo : τ_min / 2 ≤ τ + ε_t1 * w 1 := by
    have h1 : |ε_t1 * w 1| ≤ τ_min / 4 := by
      rw [abs_mul, abs_of_pos hp.hεt1_pos]; nlinarith only [hεt1_le, hw1_le, hp.hεt1_pos]
    linarith only [hτ_ge, (abs_le.mp h1).1, hτmin]
  have ht_hi : τ + ε_t1 * w 1 ≤ 1 / 8 := (abs_lt.mp (hp.ang_bounds (hw1_le.trans_lt (by norm_num)))).2.le
  have hmain_eq : main z_u = rotAngle2D (τ + ε_t1 * w 1) torusAntiE0 := by
    dsimp only [main]; rw [hHz_eq]; unfold s2bShellPinched; rw [hzp_eq]
    have hrad := hp.rad_bounds hw0
    cases isB
    · change torusThickInvTheta (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_p φ_p v_p)) = _
      rw [s2bShellMidA_on_thick τ φ s ε_s ε_t0 ε_t1 sgn hθp hφp hv0 hv1]
      set v_out := (1 + ε_s + ε_t0 * w 0) • rotAngle2D s φ_p
      have hvn : ‖v_out‖ < 17 / 16 := by
        dsimp only [v_out]; rw [norm_smul, Real.norm_of_nonneg (by linarith only [hrad.1]), norm_rotAngle2D, hφp, mul_one]
        exact hrad.2.2
      exact (torusThickInv_leftInverse_open
        (θ := rotAngle2D (τ + ε_t1 * w 1) torusAntiE0) (φ := rotAngle2D φ (-θ_p)) (v := v_out)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_neg, hθp])
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_lt hvn).trans (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_lt hvn).trans (by norm_num))).1
    · change torusThickInvPhi (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_p φ_p v_p)) = _
      rw [s2bShellMidB_on_thick τ φ s ε_s ε_t0 ε_t1 sgn hθp hφp hv0 hv1]
      set v_out := (-(1 + ε_s + ε_t0 * w 0)) • rotAngle2D s φ_p
      have hvn : ‖v_out‖ < 17 / 16 := by
        dsimp only [v_out]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith only [hrad.1]), norm_rotAngle2D, hφp, mul_one]
        exact hrad.2.2
      exact (torusThickInv_leftInverse_open
        (θ := rotAngle2D φ (-θ_p)) (φ := rotAngle2D (τ + ε_t1 * w 1) torusAntiE0) (v := v_out)
        (by rw [norm_rotAngle2D, norm_neg, hθp]) (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_lt hvn).trans (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_lt hvn).trans (by norm_num))).2.1
  have hlt : ‖main z_u - torusAntiE0‖ < τ_min / 4 := hzu_opp.2
  rw [hmain_eq] at hlt
  set t := τ + ε_t1 * w 1
  have hsin_le_norm : Real.sin t ≤ ‖rotAngle2D t torusAntiE0 - torusAntiE0‖ := by
    have h1 := PiLp.norm_apply_le (rotAngle2D t torusAntiE0 - torusAntiE0) (1 : Fin 2)
    have hval : (rotAngle2D t torusAntiE0 - torusAntiE0) 1 = -Real.sin t := by
      rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]; simp [torusAntiE0]
    rw [hval, Real.norm_eq_abs, abs_neg] at h1
    exact (le_abs_self (Real.sin t)).trans h1
  have hsin_lb : t / 2 ≤ Real.sin t := by
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ht_pos
      Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
    rw [Real.sin_zero, sub_zero, sub_zero] at hslope
    have hcos_ξ : (1 / 2 : ℝ) ≤ Real.cos ξ := by
      nlinarith only [Real.one_sub_sq_div_two_le_cos (x := ξ), hξ.1, hξ.2, ht_hi]
    have hmul := congrArg (· * t) hslope; rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
    nlinarith only [hmul, hcos_ξ, ht_pos]
  linarith only [hlt, hsin_le_norm, hsin_lb, ht_lo]

omit [SecondCountableTopology M] in
/-- **Uniform Annulus Clearance (`s2b_shell_annulus_off_cap_core`)**. -/
theorem s2b_shell_annulus_off_cap_core
    {G : Euc4 → M} {V_inj : Set Euc4}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    {S : Euc4 → Euc4} {r_H r_min : ℝ}
    (hrH : 0 < r_H) (hrH_le : r_H ≤ 1 / 4) (hrmin0 : 0 < r_min) (hrmin_le : r_min ≤ r_H / 2)
    (hS_cd : ContDiffOn ℝ ∞ S swarmParTorusOpenDom)
    (hS_V : ∀ w ∈ Metric.ball (0 : Euc4) r_H, S (torusChordMap w) ∈ tr.V_col)
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      euc4SndCLM (tr.H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) :
    ∃ (ρ_ann y_ann : ℝ), 0 < ρ_ann ∧ ρ_ann ≤ r_H / 4 ∧ 0 < y_ann ∧
      ∀ (u v : Euc 2), r_min ≤ ‖u‖ → ‖u‖ ≤ r_H / 2 → ‖v‖ ≤ ρ_ann →
        S (torusChordMap (euc2ProdToEuc4 (u, v))) ∈ tr.V_col ∧
        y_ann ≤ ‖euc4SndCLM (tr.H_inv (S (torusChordMap (euc2ProdToEuc4 (u, v)))))‖ := by
  let f : Euc4 → ℝ := fun w => ‖euc4SndCLM (tr.H_inv (S (torusChordMap w)))‖
  have hch_cd : ContDiffOn ℝ ∞ torusChordMap (Metric.ball (0 : Euc4) r_H) := by
    refine contDiffOn_torusChordMap.mono fun w hw => ?_
    have hwn : ‖w‖ < 1 / 4 := (mem_ball_zero_iff.mp hw).trans_le hrH_le
    have hsq : ‖(euc4ToEuc2Prod w).1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 2), sq_nonneg (w 3)]
    change ‖(euc4ToEuc2Prod w).1‖ < 2
    nlinarith only [hsq, hwn, norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg w]
  have hch_dom : Set.MapsTo torusChordMap (Metric.ball (0 : Euc4) r_H) swarmParTorusOpenDom := fun w hw => by
    have hwn : ‖w‖ < 1 / 4 := (mem_ball_zero_iff.mp hw).trans_le hrH_le
    have hv_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      have hsq : ‖(euc4ToEuc2Prod w).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1)]
      nlinarith only [hsq, hwn, norm_nonneg (euc4ToEuc2Prod w).2, norm_nonneg w]
    exact s2b_fullThick_sub_openDom ⟨chordS1 ((euc4ToEuc2Prod w).1 0), chordS1 ((euc4ToEuc2Prod w).1 1),
      (euc4ToEuc2Prod w).2,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 4)).trans_lt hwn).trans (by norm_num)).le,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 4)).trans_lt hwn).trans (by norm_num)).le,
      hv_le, rfl⟩
  have hf_cont : ContinuousOn f (Metric.ball (0 : Euc4) r_H) :=
    euc4SndCLM.continuous.norm.comp_continuousOn
      (tr.hHinv_cd.continuousOn.comp (hS_cd.continuousOn.comp hch_cd.continuousOn hch_dom) hS_V)
  let K_ann : Set Euc4 := {w : Euc4 | r_min ≤ ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ ≤ r_H / 2 ∧ euc4SndCLM w = 0}
  have hKann_cpt : IsCompact K_ann := by
    refine (isCompact_closedBall (0 : Euc4) (r_H / 2)).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_eq euc4SndCLM.continuous continuous_const))) fun w ⟨_, hhi, h0⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖w‖ ^ 2 = ‖euc4FstCLM w‖ ^ 2 := by
      have hw_eq : w = euc2ProdToEuc4 (euc4FstCLM w, 0) := by
        rw [← h0]; exact (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
      conv_lhs => rw [hw_eq]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hhi, norm_nonneg w, norm_nonneg (euc4FstCLM w), hrH]
  have hKann_ball : K_ann ⊆ Metric.ball (0 : Euc4) r_H := fun w ⟨_, hhi, h0⟩ => by
    rw [mem_ball_zero_iff]
    have hsq : ‖w‖ ^ 2 = ‖euc4FstCLM w‖ ^ 2 := by
      have hw_eq : w = euc2ProdToEuc4 (euc4FstCLM w, 0) := by
        rw [← h0]; exact (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
      conv_lhs => rw [hw_eq]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hhi, norm_nonneg w, norm_nonneg (euc4FstCLM w), hrH]
  have hKann_ne : K_ann.Nonempty := by
    let u0 : Euc 2 := r_min • torusBaseE0
    have hu0 : ‖u0‖ = r_min := by
      dsimp only [u0]; rw [norm_smul, Real.norm_of_nonneg hrmin0.le, norm_torusBaseE0, mul_one]
    refine ⟨euc2ProdToEuc4 (u0, 0), ?_, ?_, ?_⟩
    · change r_min ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ r_H / 2; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu0]; exact hrmin_le
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨w0, hw0_K, hw0_min⟩ := hKann_cpt.exists_isMinOn hKann_ne (hf_cont.mono hKann_ball)
  have hf_w0_pos : 0 < f w0 := by
    have hweq : w0 = euc2ProdToEuc4 (euc4FstCLM w0, 0) := by
      rw [← hw0_K.2.2]; exact (euc2ProdToEuc4_euc4ToEuc2Prod w0).symm
    dsimp only [f]; rw [hweq]
    exact norm_pos_iff.mpr (hHe_axis (euc4FstCLM w0) (lt_of_lt_of_le hrmin0 hw0_K.1)
      (hw0_K.2.1.trans_lt (by linarith only [hrH])))
  let U_pos : Set Euc4 := Metric.ball (0 : Euc4) r_H ∩ {w | f w0 / 2 < f w}
  have hUpos_open : IsOpen U_pos := hf_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKann_cpt.exists_thickening_subset_open hUpos_open
    fun w hw => ⟨hKann_ball hw, lt_of_lt_of_le (half_lt_self hf_w0_pos) (hw0_min hw)⟩
  let ρ_ann : ℝ := min (δ / 2) (r_H / 4)
  refine ⟨ρ_ann, f w0 / 2, lt_min (half_pos hδ0) (by positivity), min_le_right _ _, half_pos hf_w0_pos,
    fun u v hu_lo hu_hi hv_le => ?_⟩
  have hmem : euc2ProdToEuc4 (u, v) ∈ U_pos := by
    apply hδ_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
      ⟨by change r_min ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_lo,
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ r_H / 2; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_hi,
       by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := by
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v)), norm_nonneg v]
    rw [hnm]; exact hv_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0))
  exact ⟨hS_V _ hmem.1, hmem.2.le⟩

end ShellCapDisjointness
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2b_cap_ramp_disj_shell
#print axioms Poincare4DModern.Core.s2b_cap_core_disj_shell_far
#print axioms Poincare4DModern.Core.s2b_opp_cap_core_disj_shell
#print axioms Poincare4DModern.Core.s2b_shell_annulus_off_cap_core
