import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_BasisPushPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — Zero-Hop Push-Off From `step1_surfaceBasisCoreSet S_B`
(`OAI_SwarmP1BDirect_Step1_BasisPush4D`)

Builds on `OAI_SwarmP1BDirect_Step1_BasisPushPrep4D` to push all crossings off
`step1_surfaceBasisCoreSet S_B` via a single global `SmoothDiffeo4D M` supported strictly inside
`(⋃ l, S_B.torusMap l '' modelPuncturedTorus4DInt) \ Z_prot` (0-hop!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section SingleBasisPush

/-- Helper: push a single interior crossing `p ∈ A' ∩ Set.range (basisCoreTransport S_B l side)` off
`Set.range (basisCoreTransport S_B l side)` along `step1_exists_radial_basis_exit_arc` while fixing
`Z_side` (including `basisCoreTransport S_B l (!side)` when needed) and everything outside
`S_B.torusMap l '' modelPuncturedTorus4DInt`! -/
private lemma step1_basis_single_push
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    (A' Z_prot : Set M) (hA'_closed : IsClosed A') (_hZ_closed : IsClosed Z_prot)
    (hZ_disj_int : Disjoint Z_prot (S_B.torusMap l '' modelPuncturedTorus4DInt))
    (hFin : (A' ∩ Set.range (basisCoreTransport S_B l side)).Finite)
    (hAll_int : ∀ y ∈ A' ∩ Set.range (basisCoreTransport S_B l side),
      ∃ u : Euc2, 3 / 4 < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖u‖⁻¹ • u ≠ torusAntiE0 ∧
        y = S_B.torusMap l (basisFramedTransport4D side (euc2ProdToEuc4 (u, 0))))
    {p : M} (hp : p ∈ A' ∩ Set.range (basisCoreTransport S_B l side)) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ Set.range (basisCoreTransport S_B l (!side)), Φ x = x) ∧
      (Φ '' A') ∩ Set.range (basisCoreTransport S_B l side) =
        (A' ∩ Set.range (basisCoreTransport S_B l side)) \ {p} := by
  classical
  let Ann : Set M := Set.range (basisCoreTransport S_B l side)
  let OtherAnn : Set M := Set.range (basisCoreTransport S_B l (!side))
  have hOther_cl : IsClosed OtherAnn := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isCompact_range ((S_B.contMDiffOn_torusMap l).continuousOn.comp_continuous (basisCoreModelPoint_continuous (!side))
      fun p => S_B.torus_subset_dom l (basisCoreModelPoint_mem (!side) p))).isClosed
  let F_l : Euc4 → M := S_B.torusMap l ∘ basisFramedTransport4D side
  have hFl_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_l step1_basisDom4D :=
    (S_B.contMDiffOn_torusMap l).comp ((basisFramedTransport4D_contDiffOn side).mono step1_basisDom4D_sub_transportDom).contMDiffOn
      fun z hz => S_B.torus_subset_dom l (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz) (step1_basisDom4D_absT_lt1 hz).le)
  have hFl_bij : ∀ z ∈ step1_basisDom4D, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_l z) ∘ F_l) z) := fun z hz => by
    have hdom := step1_basisDom4D_sub_transportDom hz
    have htor := S_B.torus_subset_dom l (basisFramedTransport4D_mem_torus side hdom (step1_basisDom4D_absT_lt1 hz).le)
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_l z) ∘ S_B.torusMap l) (basisFramedTransport4D side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_l z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (basisFramedTransport4D side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds htor))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_l z) ∘ S_B.torusMap l) ∘ basisFramedTransport4D side) z)
    rw [fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp))
      ((basisFramedTransport4D_contDiffAt side hdom).differentiableAt (by simp))]
    exact (S_B.bij_fderiv_torusMap l _ htor).comp (basisFramedTransport4D_bijective_fderiv side hdom)
  have hFl_inj : Set.InjOn F_l step1_basisDom4D := fun z₁ hz₁ z₂ hz₂ hEq =>
    basisFramedTransport4D_injOn side (step1_basisDom4D_sub_transportDom hz₁) (step1_basisDom4D_sub_transportDom hz₂)
      (S_B.injOn_torus l
        (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz₁) (step1_basisDom4D_absT_lt1 hz₁).le)
        (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz₂) (step1_basisDom4D_absT_lt1 hz₂).le) hEq)
  obtain ⟨u₀, hu₀_lo, hu₀_hi, hu₀_ne, hp_eq⟩ := hAll_int p hp
  let B : Set Euc2 := {u : Euc2 | 3 / 4 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧ u ≠ u₀ ∧ F_l (euc2ProdToEuc4 (u, 0)) ∈ A'}
  have hB_fin : B.Finite := by
    have hinj : Set.InjOn (fun u : Euc2 => F_l (euc2ProdToEuc4 (u, 0))) B := fun u₁ hu₁ u₂ hu₂ hEq => by
      have hz1 : euc2ProdToEuc4 (u₁, 0) ∈ step1_basisDom4D := ⟨by simpa using hu₁.1, by simpa using hu₁.2.1.trans_lt (by norm_num), by simp⟩
      have hz2 : euc2ProdToEuc4 (u₂, 0) ∈ step1_basisDom4D := ⟨by simpa using hu₂.1, by simpa using hu₂.2.1.trans_lt (by norm_num), by simp⟩
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hFl_inj hz1 hz2 hEq)
      simpa using this
    refine Finite.of_finite_image (hFin.subset ?_) hinj
    rintro _ ⟨u, hu, rfl⟩
    have hz : euc2ProdToEuc4 (u, 0) ∈ step1_basisDom4D := ⟨by simpa using hu.1, by simpa using hu.2.1.trans_lt (by norm_num), by simp⟩
    exact ⟨hu.2.2.2, (step1_basisFramedTransport4D_hit_core_iff S_B l side hz).mpr ⟨by simp, by simpa using hu.2.1⟩⟩
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, _, hγ_props, t_bdy, ht_Ioo, ht_le, ht_gt⟩ :=
    step1_exists_radial_basis_exit_arc hu₀_lo hu₀_hi hu₀_ne hB_fin (fun h => h.2.2.1 rfl) (fun _ h => h.2.1)
  -- Find `t_ex ∈ (t_bdy, 1]` such that `F_l (γ s, 0) ∉ A'` for all `s ∈ (0, t_ex]`!
  have htb_notA : F_l (euc2ProdToEuc4 (γ t_bdy, 0)) ∉ A' := fun hA => by
    have hpr := hγ_props t_bdy ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    have hne0 : γ t_bdy ≠ u₀ := fun h => by rw [← hγ0] at h; exact ht_Ioo.1.ne' (hγ_inj h)
    exact hpr.2.2.2 ⟨hpr.1, ht_le t_bdy ⟨ht_Ioo.1.le, le_rfl⟩, hne0, hA⟩
  let g_arc : ℝ → Euc4 := fun s => euc2ProdToEuc4 (γ s, 0)
  have hgarc_cont : Continuous g_arc := euc2ProdToEuc4CLM.continuous.comp (hγ_cd.continuous.prodMk continuous_const)
  have hO_t : IsOpen (g_arc ⁻¹' (step1_basisDom4D ∩ F_l ⁻¹' A'ᶜ)) :=
    (hFl_cd.continuousOn.isOpen_inter_preimage step1_isOpen_basisDom4D hA'_closed.isOpen_compl).preimage hgarc_cont
  have htb_mem : t_bdy ∈ g_arc ⁻¹' (step1_basisDom4D ∩ F_l ⁻¹' A'ᶜ) := by
    have hpr := hγ_props t_bdy ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    exact ⟨⟨by simpa [g_arc] using hpr.1, by simpa [g_arc] using hpr.2.1, by simp [g_arc]⟩, htb_notA⟩
  obtain ⟨δ_ex, hδex0, hδex_sub⟩ := Metric.isOpen_iff.mp hO_t t_bdy htb_mem
  let t_ex : ℝ := min 1 (t_bdy + δ_ex / 2)
  have htex_gt : t_bdy < t_ex := lt_min ht_Ioo.2 (by linarith)
  have htex_le1 : t_ex ≤ 1 := min_le_left _ _
  have htex_pos : 0 < t_ex := ht_Ioo.1.trans htex_gt
  let γ' : ℝ → Euc2 := fun s => γ (t_ex * s)
  have hγ'_cd : ContDiff ℝ ∞ γ' := hγ_cd.comp (contDiff_const.mul contDiff_id)
  have hγ'_inj : Function.Injective γ' := fun s₁ s₂ h => mul_left_cancel₀ htex_pos.ne' (hγ_inj h)
  have hγ'_imm : ∀ s, deriv γ' s ≠ 0 := fun s => by
    have hlin : HasDerivAt (fun t : ℝ => t_ex * t) t_ex s := by simpa using (hasDerivAt_id s).const_mul t_ex
    have hd : deriv γ' s = t_ex • deriv γ (t_ex * s) := by
      simpa [γ', Function.comp_def] using ((hγ_cd.differentiable (by simp) (t_ex * s)).hasDerivAt.scomp s hlin).deriv
    rw [hd]; exact smul_ne_zero htex_pos.ne' (hγ_imm _)
  have hγ'_notA : ∀ s ∈ Set.Ioc (0 : ℝ) 1, F_l (euc2ProdToEuc4 (γ' s, 0)) ∉ A' := fun s hs => by
    have hts_mem : t_ex * s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg htex_pos.le hs.1.le, by nlinarith [hs.2]⟩
    by_cases hle : t_ex * s ≤ t_bdy
    · intro hA
      have hpr := hγ_props (t_ex * s) hts_mem
      have hne0 : γ (t_ex * s) ≠ u₀ := fun h => by
        rw [← hγ0] at h; have := hγ_inj h; nlinarith [hs.1, htex_pos]
      exact hpr.2.2.2 ⟨hpr.1, ht_le (t_ex * s) ⟨hts_mem.1, hle⟩, hne0, hA⟩
    · push Not at hle
      have hball : t_ex * s ∈ Metric.ball t_bdy δ_ex := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : t_ex * s ≤ t_ex := by nlinarith [hs.2, htex_pos]
        have : t_ex ≤ t_bdy + δ_ex / 2 := min_le_right _ _
        linarith
      exact (hδex_sub hball).2
  -- Build open chart `(W, inv)` around `Q_arc := {euc2ProdToEuc4 (γ' s, 0) | s ∈ [0, 1]}` avoiding `OtherAnn`!
  let U_safe : Set Euc4 := step1_basisDom4D ∩ F_l ⁻¹' OtherAnnᶜ
  have hUsafe_open : IsOpen U_safe := hFl_cd.continuousOn.isOpen_inter_preimage step1_isOpen_basisDom4D hOther_cl.isOpen_compl
  let Q_arc : Set Euc4 := (fun s : ℝ => euc2ProdToEuc4 (γ' s, 0)) '' Set.Icc 0 1
  have hQarc_cpt : IsCompact Q_arc := isCompact_Icc.image (euc2ProdToEuc4CLM.continuous.comp (hγ'_cd.continuous.prodMk continuous_const))
  have hQarc_sub : Q_arc ⊆ U_safe := by
    rintro _ ⟨s, hs, rfl⟩
    have hpr := hγ_props (t_ex * s) ⟨mul_nonneg htex_pos.le hs.1, by nlinarith [hs.2]⟩
    exact ⟨⟨by simpa [γ'] using hpr.1, by simpa [γ'] using hpr.2.1, by simp⟩,
      step1_basisFramedTransport4D_zero_ne_otherSide S_B l side hpr.1 hpr.2.1 hpr.2.2.1⟩
  obtain ⟨W, inv, hWo, hQ_W, hW_Usafe, _, hFWo, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hUsafe_open hQarc_cpt hQarc_sub
      (hFl_cd.mono inter_subset_left) (fun z hz => hFl_bij z hz.1)
      (Set.InjOn.mono (hQarc_sub.trans inter_subset_left) hFl_inj)
  -- Open `U_arc_raw` around `K_arc := γ' '' [0, 1]` where `F_l (u, 0) ∈ A' → u = u₀`!
  let K_arc : Set Euc2 := γ' '' Set.Icc 0 1
  have hKarc_cpt : IsCompact K_arc := isCompact_Icc.image hγ'_cd.continuous
  let zeroLoc : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
  have hzl_cont : Continuous zeroLoc := euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
  let U_zero : Set Euc2 := zeroLoc ⁻¹' W
  have hUzero_open : IsOpen U_zero := hWo.preimage hzl_cont
  let U_iso : Set Euc2 := ({u : Euc2 | 3 / 4 < ‖u‖ ∧ ‖u‖ < 1}) \ B
  have hUiso_open : IsOpen U_iso :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).sdiff hB_fin.isClosed
  let U_arc_raw : Set Euc2 := (U_zero ∩ U_iso) ∪ (U_zero ∩ (F_l ∘ zeroLoc) ⁻¹' A'ᶜ)
  have hUraw_open : IsOpen U_arc_raw := by
    have hcont : ContinuousOn (F_l ∘ zeroLoc) U_zero :=
      (hFl_cd.continuousOn.mono (hW_Usafe.trans inter_subset_left)).comp hzl_cont.continuousOn fun _ hu => hu
    exact (hUzero_open.inter hUiso_open).union (hcont.isOpen_inter_preimage hUzero_open hA'_closed.isOpen_compl)
  have hKarc_Uraw : K_arc ⊆ U_arc_raw := by
    rintro _ ⟨s, hs, rfl⟩
    have hzW : zeroLoc (γ' s) ∈ W := hQ_W ⟨s, hs, rfl⟩
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : γ' 0 = u₀ := by simpa [γ'] using hγ0
      exact Or.inl ⟨hzW, by rw [h0]; exact ⟨⟨hu₀_lo, hu₀_hi⟩, fun h => h.2.2.1 rfl⟩⟩
    · exact Or.inr ⟨hzW, hγ'_notA s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩⟩
  obtain ⟨s_W, hsW0, hsW_sub⟩ := hQarc_cpt.exists_thickening_subset_open hWo hQ_W
  obtain ⟨s_U, hsU0, hsU_sub⟩ := hKarc_cpt.exists_thickening_subset_open hUraw_open hKarc_Uraw
  let r_u : ℝ := min (s_W / 4) (s_U / 2)
  let r_out : ℝ := s_W / 4
  let r_in : ℝ := s_W / 8
  have hru0 : 0 < r_u := lt_min (by positivity) (by positivity)
  have hrin : 0 < r_in := by positivity
  have hrio : r_in < r_out := by dsimp [r_in, r_out]; linarith
  let U_arc : Set Euc2 := Metric.thickening r_u K_arc
  have hUarc_open : IsOpen U_arc := Metric.isOpen_thickening
  have hUarc_Uraw : U_arc ⊆ U_arc_raw :=
    (Metric.thickening_mono (by show r_u ≤ s_U; linarith [min_le_right (s_W / 4) (s_U / 2), hsU0]) K_arc).trans hsU_sub
  have hγ'_Uarc : K_arc ⊆ U_arc := Metric.self_subset_thickening hru0 K_arc
  have hγ'W : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ' t, w) ∈ W := fun t ht w hw => by
    refine hsW_sub (Metric.mem_thickening_iff.mpr ⟨zeroLoc (γ' t), ⟨t, ht, rfl⟩, ?_⟩)
    dsimp only [zeroLoc]; rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le (γ' t) w (γ' t) 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    have hr : r_out = s_W / 4 := rfl
    linarith
  have hp_eq' : F_l (euc2ProdToEuc4 (γ' 0, 0)) = p := by
    have h0 : γ' 0 = u₀ := by simpa [γ'] using hγ0
    rw [h0]; exact hp_eq.symm
  have hT_axis : Ann ∩ (F_l '' W) ⊆ F_l '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0} := by
    rintro _ ⟨hAnn, ⟨z, hzW, rfl⟩⟩
    exact ⟨z, ⟨hzW, ((step1_basisFramedTransport4D_hit_core_iff S_B l side (hW_Usafe hzW).1).mp hAnn).1⟩, rfl⟩
  have hAone : A' ∩ (F_l '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}) ∩
      (F_l '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆ {F_l (euc2ProdToEuc4 (γ' 0, 0))} := by
    rintro y ⟨⟨hyA, ⟨z, hzL, rfl⟩⟩, ⟨w, hw, hEq⟩⟩
    have hwz : w = z := by rw [← hleft w hw.1, ← hleft z hzL.1, hEq]
    have hz0 : (euc4ToEuc2Prod z).2 = 0 := hwz ▸ hw.2
    have hzu : zeroLoc (euc4ToEuc2Prod z).1 = z := by unfold zeroLoc; rw [← hz0, euc2ProdToEuc4_euc4ToEuc2Prod]
    have huU : (euc4ToEuc2Prod z).1 ∈ U_arc_raw := hUarc_Uraw hzL.2.1
    have hu_eq : (euc4ToEuc2Prod z).1 = u₀ := by
      rcases huU with ⟨_, huI⟩ | ⟨_, hnotA⟩
      · by_contra hne; exact huI.2 ⟨huI.1.1, huI.1.2.le, hne, by change F_l (zeroLoc _) ∈ A'; rw [hzu]; exact hyA⟩
      · exact absurd (by change F_l (zeroLoc _) ∈ A'; rw [hzu]; exact hyA) hnotA
    have h0 : γ' 0 = u₀ := by simpa [γ'] using hγ0
    rw [mem_singleton_iff, ← hzu, hu_eq, ← h0]
  have hq_not_T : F_l (euc2ProdToEuc4 (γ' 1, 0)) ∉ Ann := fun hAnn => by
    have hzW : euc2ProdToEuc4 (γ' 1, 0) ∈ W := hQ_W ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hle1 : ‖γ' 1‖ ≤ 1 := by
      simpa using ((step1_basisFramedTransport4D_hit_core_iff S_B l side (hW_Usafe hzW).1).mp hAnn).2
    have hgt1 : 1 < ‖γ' 1‖ := ht_gt (t_ex * 1) ⟨by linarith, by linarith⟩
    linarith
  have hL_sub_int : F_l '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out} ⊆
      S_B.torusMap l '' modelPuncturedTorus4DInt := by
    rintro _ ⟨z, hzL, rfl⟩
    exact ⟨basisFramedTransport4D side z, step1_basisFramedTransport4D_mem_torusInt side (hW_Usafe hzL.1).1, rfl⟩
  have hL_disj_ZO : Disjoint (F_l '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out})
      (Z_prot ∪ OtherAnn) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hzL, rfl⟩ (hZ | hO)
    · exact Set.disjoint_left.mp hZ_disj_int hZ ⟨_, step1_basisFramedTransport4D_mem_torusInt side (hW_Usafe hzL.1).1, rfl⟩
    · exact (hW_Usafe hzL.1).2 hO
  obtain ⟨Φ, hΦ_out, _, _, _, _, hΦ_int⟩ := exists_singleCrossing_pushDown_of_flatArc
    hWo hFWo (hFl_cd.mono (hW_Usafe.trans inter_subset_left)) hinv_cd hleft hright
    hγ'_cd hγ'_inj hγ'_imm hrin hrio hγ'W hUarc_open hγ'_Uarc
    A' Ann (Z_prot ∪ OtherAnn) (S_B.torusMap l '' modelPuncturedTorus4DInt)
    ⟨hp_eq'.symm ▸ hp.1, hp_eq'.symm ▸ hp.2⟩ (fun x hx => hT_axis ⟨hx.1, image_mono (by exact fun _ hz => (by exact hz.1)) hx.2⟩)
    hAone hq_not_T hL_disj_ZO hL_sub_int
  refine ⟨Φ, fun x hx => hΦ_out x fun h => hx (hL_sub_int h),
    fun x hx => hΦ_out x fun h => Set.disjoint_left.mp hL_disj_ZO h (Or.inl hx),
    fun x hx => hΦ_out x fun h => Set.disjoint_left.mp hL_disj_ZO h (Or.inr hx),
    by rw [hΦ_int, hp_eq']⟩

end SingleBasisPush

/-! ## Section 3 — Master Zero-Hop Basis-Core Clearing Diffeomorphism -/

section MasterBasisPush

/-- **Master Zero-Hop Basis-Core Clearing (`step1_push_family_off_surfaceBasisCoreSet`)**:
Given `S_B : SmoothModelSurfaceStage4D b_B`, finitely many smooth 2D maps `α : Fin N → Euc2 → M`,
finite `P_dp : Set M`, and closed `Z_prot : Set M` disjoint from every
`S_B.torusMap l '' modelPuncturedTorus4DInt`, such that `A₀ := (⋃ i, α i '' ClosedD2) ∪ P_dp`
avoids all `t = 1` attaching circles `basisCoreTransport S_B l side '' {p | p.2 = 1}`:
produces a **SINGLE global `SmoothDiffeo4D M` `Φ`** supported strictly inside
`(⋃ l, S_B.torusMap l '' modelPuncturedTorus4DInt) \ Z_prot` (0-hop!) making `Φ '' A₀`
**100% DISJOINT** from `step1_surfaceBasisCoreSet S_B`! -/
theorem step1_push_family_off_surfaceBasisCoreSet
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {N : ℕ} (α : Fin N → Euc2 → M) (hα_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i))
    (P_dp : Set M) (hPdp_fin : P_dp.Finite)
    (Z_prot : Set M) (hZ_closed : IsClosed Z_prot)
    (hZ_disj_torusInt : ∀ l : Fin S_B.toThickened.genus, Disjoint Z_prot (S_B.torusMap l '' modelPuncturedTorus4DInt))
    (hA_disj_t1 : ∀ (l : Fin S_B.toThickened.genus) (side : Bool),
      Disjoint ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)
        (basisCoreTransport S_B l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1})) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ ⋃ l : Fin S_B.toThickened.genus, S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      Disjoint (Φ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)) (step1_surfaceBasisCoreSet S_B) := by
  classical
  -- Helper: clear a single `(l, side)` fixing `Z_prot` and `OtherAnn` (when `side = true`) and everything outside handle `l`!
  have hClearSide : ∀ (l : Fin S_B.toThickened.genus) (side : Bool)
      (α' : Fin N → Euc2 → M) (hα' : ∀ i, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α' i))
      (P' : Set M) (hP' : P'.Finite) (Z_side : Set M) (hZs_cl : IsClosed Z_side)
      (hZs_sub : Z_prot ⊆ Z_side),
      Disjoint ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P')
        (basisCoreTransport S_B l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1}) →
      Disjoint (((⋃ i : Fin N, α' i '' ClosedD2) ∪ P') ∩ Set.range (basisCoreTransport S_B l side)) Z_side →
      (Z_side ⊆ Z_prot ∪ Set.range (basisCoreTransport S_B l (!side))) →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x ∉ S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
        (∀ x ∈ Z_side, Φ x = x) ∧
        Disjoint (Φ '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P')) (Set.range (basisCoreTransport S_B l side)) := by
    intro l side α' hα' P' hP' Z_side hZs_cl hZs_sub hDisj_t1 hHit_Z hZs_upper
    obtain ⟨Φ₁, hΦ₁_int, hΦ₁_Z, hFin₁, hAll₁⟩ :=
      step1_basis_single_transverse S_B l side α' hα' P' hP' Z_side hZs_cl hDisj_t1 hHit_Z
    let A₁ : Set M := Φ₁ '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P')
    have hA₁_cl : IsClosed A₁ :=
      (((isCompact_iUnion fun i => (isCompact_closedBall (0 : Euc2) 1).image (hα' i).continuous).union hP'.isCompact).image
        Φ₁.toHomeomorph.continuous).isClosed
    have hind : ∀ n : ℕ, ∀ B : Set M, IsClosed B →
        (B ∩ Set.range (basisCoreTransport S_B l side)).Finite →
        (∀ y ∈ B ∩ Set.range (basisCoreTransport S_B l side),
          ∃ u : Euc2, 3 / 4 < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖u‖⁻¹ • u ≠ torusAntiE0 ∧
            y = S_B.torusMap l (basisFramedTransport4D side (euc2ProdToEuc4 (u, 0)))) →
        (B ∩ Set.range (basisCoreTransport S_B l side)).ncard ≤ n →
        ∃ Ψ : SmoothDiffeo4D M,
          (∀ x ∉ S_B.torusMap l '' modelPuncturedTorus4DInt, Ψ x = x) ∧
          (∀ x ∈ Z_side, Ψ x = x) ∧
          Disjoint (Ψ '' B) (Set.range (basisCoreTransport S_B l side)) := by
      intro n; induction n with
      | zero =>
        intro B _ hBf _ hnc
        refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
        rw [show (SmoothDiffeo4D.refl M) '' B = B by simp [SmoothDiffeo4D.refl], Set.disjoint_iff_inter_eq_empty]
        exact (Set.ncard_eq_zero hBf).mp (Nat.le_zero.mp hnc)
      | succ n ih =>
        intro B hBcl hBf hBall hnc
        by_cases hE : (B ∩ Set.range (basisCoreTransport S_B l side)) = ∅
        · exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, by
            rw [show (SmoothDiffeo4D.refl M) '' B = B by simp [SmoothDiffeo4D.refl], Set.disjoint_iff_inter_eq_empty]; exact hE⟩
        · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hE
          obtain ⟨Ψ₁, hΨ₁_int, hΨ₁_Zp, hΨ₁_other, hΨ₁_eq⟩ :=
            step1_basis_single_push S_B l side B Z_prot hBcl hZ_closed (hZ_disj_torusInt l) hBf hBall hp
          have hΨ₁_Zs : ∀ x ∈ Z_side, Ψ₁ x = x := fun x hx => by
            rcases hZs_upper hx with h1 | h2; exact hΨ₁_Zp x h1; exact hΨ₁_other x h2
          have hB₂_cl : IsClosed (Ψ₁ '' B) := (Ψ₁.toHomeomorph.isClosedMap _ hBcl)
          have hB₂_fin : (Ψ₁ '' B ∩ Set.range (basisCoreTransport S_B l side)).Finite := hΨ₁_eq ▸ hBf.subset sdiff_subset
          have hB₂_nc : (Ψ₁ '' B ∩ Set.range (basisCoreTransport S_B l side)).ncard ≤ n := by
            rw [hΨ₁_eq, Set.ncard_sdiff_singleton_of_mem hp]; omega
          obtain ⟨Ψ₂, hΨ₂_int, hΨ₂_Zs, hΨ₂_disj⟩ :=
            ih (Ψ₁ '' B) hB₂_cl hB₂_fin (fun y hy => hBall y (hΨ₁_eq ▸ hy).1) hB₂_nc
          refine ⟨Ψ₁.trans Ψ₂, fun x hx => by change Ψ₂ (Ψ₁ x) = x; rw [hΨ₁_int x hx, hΨ₂_int x hx],
            fun x hx => by change Ψ₂ (Ψ₁ x) = x; rw [hΨ₁_Zs x hx, hΨ₂_Zs x hx], ?_⟩
          have hcomp : (Ψ₁.trans Ψ₂) '' B = Ψ₂ '' (Ψ₁ '' B) := by ext y; simp [SmoothDiffeo4D.trans]
          rw [hcomp]; exact hΨ₂_disj
    obtain ⟨Ψ, hΨ_int, hΨ_Zs, hΨ_disj⟩ := hind _ A₁ hA₁_cl hFin₁ hAll₁ le_rfl
    refine ⟨Φ₁.trans Ψ, fun x hx => by change Ψ (Φ₁ x) = x; rw [hΦ₁_int x hx, hΨ_int x hx],
      fun x hx => by change Ψ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΨ_Zs x hx], ?_⟩
    have hcomp : (Φ₁.trans Ψ) '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P') = Ψ '' A₁ := by
      ext y; simp [A₁, SmoothDiffeo4D.trans]
    rw [hcomp]; exact hΨ_disj
  -- Clear BOTH sides on handle `l`, fixing `Z_prot` and everything outside `S_B.torusMap l '' modelPuncturedTorus4DInt`!
  have hClearHandle : ∀ (l : Fin S_B.toThickened.genus)
      (α' : Fin N → Euc2 → M) (hα' : ∀ i, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α' i))
      (P' : Set M) (hP' : P'.Finite),
      (∀ side : Bool, Disjoint ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P')
        (basisCoreTransport S_B l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1})) →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x ∉ S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
        (∀ x ∈ Z_prot, Φ x = x) ∧
        (∀ side : Bool, Disjoint (Φ '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P'))
          (Set.range (basisCoreTransport S_B l side))) := by
    intro l α' hα' P' hP' hDisj_t1
    have hHit_Zp : ∀ side : Bool, Disjoint (((⋃ i : Fin N, α' i '' ClosedD2) ∪ P') ∩
        Set.range (basisCoreTransport S_B l side)) Z_prot := fun side => by
      rw [Set.disjoint_left]; rintro y ⟨hyA, ⟨p, rfl⟩⟩ hZ
      have hlt1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h1 => Set.disjoint_left.mp (hDisj_t1 side) hyA ⟨p, h1, rfl⟩
      let z : Euc4 := euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
      have hn : ‖(euc4ToEuc2Prod z).1‖ = 1 - (p.2 : ℝ) / 4 := by
        dsimp [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have hz : z ∈ step1_basisDom4D := ⟨by linarith, by linarith [p.2.2.1], by simp [z]⟩
      have hmem : basisCoreTransport S_B l side p ∈ S_B.torusMap l '' modelPuncturedTorus4DInt := by
        unfold basisCoreTransport; rw [← basisFramedTransport_at_core side p]
        exact ⟨_, step1_basisFramedTransport4D_mem_torusInt side hz, rfl⟩
      exact Set.disjoint_left.mp (hZ_disj_torusInt l) hZ hmem
    obtain ⟨Φ_f, hΦf_int, hΦf_Z, hΦf_disj⟩ := hClearSide l false α' hα' P' hP' Z_prot hZ_closed subset_rfl
      (hDisj_t1 false) (hHit_Zp false) subset_union_left
    have hAnnF_cl : IsClosed (Set.range (basisCoreTransport S_B l false)) := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
      exact (isCompact_range ((S_B.contMDiffOn_torusMap l).continuousOn.comp_continuous (basisCoreModelPoint_continuous false)
        fun p => S_B.torus_subset_dom l (basisCoreModelPoint_mem false p))).isClosed
    have hImg_eq : (⋃ i : Fin N, (Φ_f ∘ α' i) '' ClosedD2) ∪ (Φ_f '' P') =
        Φ_f '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P') := by
      rw [Set.image_union, Set.image_iUnion]; congr 1; ext x; simp
    have hDisj_t1' : Disjoint ((⋃ i : Fin N, (Φ_f ∘ α' i) '' ClosedD2) ∪ (Φ_f '' P'))
        (basisCoreTransport S_B l true '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1}) := by
      rw [hImg_eq, Set.disjoint_left]; rintro _ ⟨x, hxA, rfl⟩ ⟨p, hp1, hEq⟩
      have hp_notInt : basisCoreTransport S_B l true p ∉ S_B.torusMap l '' modelPuncturedTorus4DInt := by
        rintro ⟨w, ⟨⟨⟨θ, φ⟩, ⟨v, hv⟩⟩, ⟨htorInt, hvlt⟩, rfl⟩, hweq⟩
        have htm := S_B.injOn_torus l (basisCoreModelPoint_mem true p)
          ⟨((θ, φ), ⟨v, hv⟩), ⟨le_of_lt (show (1 / 16 : ℝ) < _ from htorInt), trivial⟩, rfl⟩ hweq.symm
        have hinv1 := basisCoreModelPoint_inv true p
        have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
          (mem_closedBall_zero_iff.mp hv)
        have hveq : (p.2 : ℝ) • basisCoreNormal true = v := by
          have := congrArg torusThickInvV htm; rwa [hinv1.2.2, hinv2.2.2] at this
        have hvn : ‖v‖ = 1 := by
          have hp1' : (p.2 : ℝ) = 1 := hp1
          have hanti1 : ‖torusAntiE0‖ = 1 := by
            have : ‖torusAntiE0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
            nlinarith [norm_nonneg torusAntiE0]
          rw [← hveq, hp1', one_smul]; simp [basisCoreNormal, hanti1]
        change v ∈ OpenD2 at hvlt
        rw [OpenD2, mem_ball_zero_iff, hvn] at hvlt; exact lt_irrefl 1 hvlt
      have hxEq : Φ_f x = x := by
        by_contra hne
        have h1 : Φ_f x ∈ S_B.torusMap l '' modelPuncturedTorus4DInt := by
          by_contra hnot; exact hne (Φ_f.injective (hΦf_int (Φ_f x) hnot))
        exact hp_notInt (hEq ▸ h1)
      rw [hxEq] at hEq
      exact Set.disjoint_left.mp (hDisj_t1 true) hxA ⟨p, hp1, hEq⟩
    have hHit_Zt : Disjoint (((⋃ i : Fin N, (Φ_f ∘ α' i) '' ClosedD2) ∪ (Φ_f '' P')) ∩
        Set.range (basisCoreTransport S_B l true)) (Z_prot ∪ Set.range (basisCoreTransport S_B l false)) := by
      rw [Set.disjoint_left]; rintro y ⟨hyA, ⟨p, rfl⟩⟩ (hZ | hF)
      · have hlt1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h1 => Set.disjoint_left.mp hDisj_t1' hyA ⟨p, h1, rfl⟩
        let z : Euc4 := euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
        have hn : ‖(euc4ToEuc2Prod z).1‖ = 1 - (p.2 : ℝ) / 4 := by
          dsimp [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
        have hz : z ∈ step1_basisDom4D := ⟨by linarith, by linarith [p.2.2.1], by simp [z]⟩
        have hmem : basisCoreTransport S_B l true p ∈ S_B.torusMap l '' modelPuncturedTorus4DInt := by
          unfold basisCoreTransport; rw [← basisFramedTransport_at_core true p]
          exact ⟨_, step1_basisFramedTransport4D_mem_torusInt true hz, rfl⟩
        exact Set.disjoint_left.mp (hZ_disj_torusInt l) hZ hmem
      · rw [hImg_eq] at hyA; exact Set.disjoint_left.mp hΦf_disj hyA hF
    obtain ⟨Φ_t, hΦt_int, hΦt_Zs, hΦt_disj⟩ := hClearSide l true (fun i => Φ_f ∘ α' i)
      (fun i => Φ_f.contMDiff_fwd.comp (hα' i)) (Φ_f '' P') (hP'.image _)
      (Z_prot ∪ Set.range (basisCoreTransport S_B l false)) (hZ_closed.union hAnnF_cl) subset_union_left
      hDisj_t1' hHit_Zt (by simp)
    refine ⟨Φ_f.trans Φ_t, fun x hx => by change Φ_t (Φ_f x) = x; rw [hΦf_int x hx, hΦt_int x hx],
      fun x hx => by change Φ_t (Φ_f x) = x; rw [hΦf_Z x hx, hΦt_Zs x (Or.inl hx)], fun side => ?_⟩
    cases side
    · rw [Set.disjoint_left]; rintro _ ⟨x, hxA, rfl⟩ hF
      change Φ_t (Φ_f x) ∈ Set.range (basisCoreTransport S_B l false) at hF
      have hEq : Φ_t (Φ_f x) = Φ_f x := Φ_t.injective (hΦt_Zs _ (Or.inr hF))
      exact Set.disjoint_left.mp hΦf_disj ⟨x, hxA, rfl⟩ (hEq ▸ hF)
    · have h1 : (Φ_f.trans Φ_t) '' ((⋃ i : Fin N, α' i '' ClosedD2) ∪ P') =
          Φ_t '' ((⋃ i : Fin N, (Φ_f ∘ α' i) '' ClosedD2) ∪ (Φ_f '' P')) := by
        rw [hImg_eq]; ext y; simp [SmoothDiffeo4D.trans]
      rw [h1]; exact hΦt_disj
  -- Induct over `k : ℕ` (`k ≤ S_B.toThickened.genus`) clearing handles `l.1 < k`!
  have hind_g : ∀ k : ℕ, k ≤ S_B.toThickened.genus →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x ∉ ⋃ l : Fin S_B.toThickened.genus, S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
        (∀ x ∈ Z_prot, Φ x = x) ∧
        (∀ (l : Fin S_B.toThickened.genus) (side : Bool), l.1 < k →
          Disjoint (Φ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)) (Set.range (basisCoreTransport S_B l side))) ∧
        (∀ (l : Fin S_B.toThickened.genus) (side : Bool), k ≤ l.1 →
          Disjoint (Φ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp))
            (basisCoreTransport S_B l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1})) := by
    intro k; induction k with
    | zero =>
      intro _; exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ h => absurd h (Nat.not_lt_zero _), fun l side _ => by
          rw [show (SmoothDiffeo4D.refl M) '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp) =
            (⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp by simp [SmoothDiffeo4D.refl]]; exact hA_disj_t1 l side⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ₁, hΦ₁_out, hΦ₁_Z, hΦ₁_done, hΦ₁_rem⟩ := ih (Nat.le_of_succ_le hk)
      let l₀ : Fin S_B.toThickened.genus := ⟨k, hk⟩
      have hImg₁ : (⋃ i : Fin N, (Φ₁ ∘ α i) '' ClosedD2) ∪ (Φ₁ '' P_dp) =
          Φ₁ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp) := by
        rw [Set.image_union, Set.image_iUnion]; congr 1; ext x; simp
      obtain ⟨Φ₂, hΦ₂_int, hΦ₂_Z, hΦ₂_disj⟩ := hClearHandle l₀ (fun i => Φ₁ ∘ α i)
        (fun i => Φ₁.contMDiff_fwd.comp (hα_sm i)) (Φ₁ '' P_dp) (hPdp_fin.image _)
        (fun side => by rw [hImg₁]; exact hΦ₁_rem l₀ side le_rfl)
      have hΦ₂_other : ∀ (l : Fin S_B.toThickened.genus), l ≠ l₀ → ∀ x ∈ S_B.torusMap l '' modelPuncturedTorus4D, Φ₂ x = x := by
        intro l hne x hx
        exact hΦ₂_int x fun hint => Set.disjoint_left.mp (S_B.torus_pw_disjoint hne) hx
          (by rcases hint with ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨ht1, _⟩, rfl⟩, rfl⟩;
              exact ⟨_, ⟨((θ, φ), v), ⟨le_of_lt (show (1 / 16 : ℝ) < _ from ht1), trivial⟩, rfl⟩, rfl⟩)
      refine ⟨Φ₁.trans Φ₂,
        fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_int x fun h => hx (mem_iUnion.mpr ⟨l₀, h⟩)],
        fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx], ?_, ?_⟩
      · intro l side hl
        have hcomp : (Φ₁.trans Φ₂) '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp) =
            Φ₂ '' ((⋃ i : Fin N, (Φ₁ ∘ α i) '' ClosedD2) ∪ (Φ₁ '' P_dp)) := by
          rw [hImg₁]; ext y; simp [SmoothDiffeo4D.trans]
        by_cases hll : l = l₀
        · subst hll; rw [hcomp]; exact hΦ₂_disj side
        · rw [Set.disjoint_left]; rintro _ ⟨x, hxA, rfl⟩ hyAnn
          have hmem : (Φ₁.trans Φ₂) x ∈ S_B.torusMap l '' modelPuncturedTorus4D := by
            rcases hyAnn with ⟨p, hpEq⟩; exact hpEq ▸ ⟨_, basisCoreModelPoint_mem side p, rfl⟩
          have hfix : Φ₂ (Φ₁ x) = Φ₁ x := Φ₂.injective (hΦ₂_other l hll (Φ₂ (Φ₁ x)) hmem)
          have hlt_k : l.1 < k := by
            have hne_val : l.1 ≠ k := fun h => hll (Fin.ext h)
            omega
          exact Set.disjoint_left.mp (hΦ₁_done l side hlt_k) ⟨x, hxA, rfl⟩ (hfix ▸ hyAnn)
      · intro l side hl
        have hne : l ≠ l₀ := fun h => by have := congrArg Fin.val h; dsimp [l₀] at this; omega
        rw [Set.disjoint_left]; rintro _ ⟨x, hxA, rfl⟩ ⟨p, hp1, hEq⟩
        have hmem : (Φ₁.trans Φ₂) x ∈ S_B.torusMap l '' modelPuncturedTorus4D :=
          hEq ▸ ⟨_, basisCoreModelPoint_mem side p, rfl⟩
        have hfix : Φ₂ (Φ₁ x) = Φ₁ x := Φ₂.injective (hΦ₂_other l hne (Φ₂ (Φ₁ x)) hmem)
        exact Set.disjoint_left.mp (hΦ₁_rem l side (by omega)) ⟨x, hxA, rfl⟩ ⟨p, hp1, hEq.trans hfix⟩
  obtain ⟨Φ, hΦ_out, hΦ_Z, hΦ_done, _⟩ := hind_g S_B.toThickened.genus le_rfl
  refine ⟨Φ, hΦ_out, hΦ_Z, ?_⟩
  rw [Set.disjoint_left]; intro y hyA hyB
  rcases mem_iUnion.mp hyB with ⟨l, hl⟩
  rcases mem_iUnion.mp hl with ⟨side, hAnn⟩
  exact Set.disjoint_left.mp (hΦ_done l side l.isLt) hyA hAnn

end MasterBasisPush

end Poincare4DModern.Core
