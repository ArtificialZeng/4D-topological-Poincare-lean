import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_91_E1GuardPreservingRadii4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical
open private sub24_shell920_hasControlDiameter sub24_capA_open_clear_stage1Obs
  sub24_parCap_open_clear_stage1Obs sub24_exists_rad_lt_of_compact_in_ball
  sub24_compact_norm_annulus_euc2 sub24_compact_annulus_closedD2
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05A_OuterAnnulusPullIn4D

/-! Native annulus pull-in, disjoint-support paste, and cap-strip preservation.
The closed guard is preserved by the actual support bounds proved in Cdx24_90. -/
set_option hygiene false in
macro "cdx24_e1_replay3" : tactic => `(tactic| (
    -- Define clean nested radii `r_bad < r0 < r_lo < r_in < 1/2 ≤ r_max < r_hi < r1 < 1`:
    let r0 (d : CapIdx) : ℝ := (r_bad d + 1 / 2) / 2
    let r_lo (d : CapIdx) : ℝ := (r0 d + 1 / 2) / 2
    let r_in (d : CapIdx) : ℝ := (r_lo d + 1 / 2) / 2
    let r_hi (d : CapIdx) : ℝ := (r_max d + 1) / 2
    let r1 (d : CapIdx) : ℝ := (r_hi d + 1) / 2
    have hr_bad_lt_r0 (d : CapIdx) : r_bad d < r0 d := by dsimp only [r0]; linarith [hrbad_lt d]
    have hr0_lt_rlo (d : CapIdx) : r0 d < r_lo d := by dsimp only [r_lo, r0]; linarith [hrbad_lt d]
    have hrlo_lt_rin (d : CapIdx) : r_lo d < r_in d := by dsimp only [r_in, r_lo, r0]; linarith [hrbad_lt d]
    have hrin_lt_half (d : CapIdx) : r_in d < 1 / 2 := by dsimp only [r_in, r_lo, r0]; linarith [hrbad_lt d]
    have hrmax_lt_rhi (d : CapIdx) : r_max d < r_hi d := by dsimp only [r_hi]; linarith [hrmax_lt d]
    have hrhi_lt_r1 (d : CapIdx) : r_hi d < r1 d := by dsimp only [r1, r_hi]; linarith [hrmax_lt d]
    have hr1_lt_one (d : CapIdx) : r1 d < 1 := by dsimp only [r1, r_hi]; linarith [hrmax_lt d]
    -- Step 4: Compact pairwise-disjoint outer annuli `K_d` and pairwise-disjoint open neighborhoods `U_d`:
    let K_ann (d : CapIdx) : Set M :=
      capCore d '' {u : ClosedD2 | r_lo d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_hi d}
    have hKann_sub_range (d : CapIdx) : K_ann d ⊆ capRange d := by
      rintro _ ⟨u, _, rfl⟩; cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩
    have hKann_cpt (d : CapIdx) : IsCompact (K_ann d) :=
      (sub24_compact_annulus_closedD2 (r_lo d) (r_hi d)).image (hCap_cont d)
    have hKann_ne (d : CapIdx) : (K_ann d).Nonempty := by
      have hnorm_half : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
      let u₀ : ClosedD2 := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
        rw [mem_closedBall_zero_iff, hnorm_half]; norm_num⟩
      have hu₀ : ‖(u₀ : Euc 2)‖ = 1 / 2 := hnorm_half
      exact ⟨capCore d u₀, u₀, ⟨by rw [hu₀]; linarith [hrlo_lt_rin d, hrin_lt_half d],
        by rw [hu₀]; linarith [hrmax_ge d, hrmax_lt_rhi d]⟩, rfl⟩
    have hKann_pw : Pairwise (Disjoint on K_ann) := by
      intro d₁ d₂ hne
      change Disjoint (K_ann d₁) (K_ann d₂)
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, _, hEq⟩
      cases d₂ with
      | inl k₂ =>
        have hbad := hCrossM0_bad d₁ (k₂, false) u₁ u₂ (Or.inl hne) hEq.symm
        linarith [hu₁.1, hr_bad_lt_r0 d₁, hr0_lt_rlo d₁]
      | inr c₂ =>
        have hbad := hCrossPar_bad d₁ c₂ u₁ u₂ hne hEq.symm
        linarith [hu₁.1, hr_bad_lt_r0 d₁, hr0_lt_rlo d₁]
    obtain ⟨U₀, hU0_open, hKann_U0, hU0_pw⟩ :=
      sub24_pairwise_disj_open_nhds_of_lf_compact (hCap_lf.subset hKann_sub_range)
        hKann_cpt hKann_ne hKann_pw
    -- Shrink each `U₀ d` to avoid `s24cStage1Obs`, all `M_B0`, all other caps, and `A_avoid d`:
    let Obs_M_all (d : CapIdx) : Set M :=
      s24cStage1Obs Qv hLift S1 K_par ∪
      (⋃ α : {α : Sub24BaseCapIdx Qv // d ≠ Sum.inl α.1 ∨ α.2 = true},
        Set.range (sub24_baseCap0 outCaps α.1).disc.core) ∪
      (⋃ c : {c : Sub24ParCapIdx S1 // d ≠ Sum.inr c}, Set.range (C0.C_par c.1).disc.core) ∪
      (capCore d '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r0 d ∨ r1 d ≤ ‖(u : Euc 2)‖})
    have hObs_cl (d : CapIdx) : IsClosed (Obs_M_all d) := by
      refine (((s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl).union ?_).union ?_).union ?_
      · exact ((C0.hM0_lf.subset fun α => (sub24_baseCap0 outCaps α).disc.range_core_subset).comp_injective
          Subtype.val_injective).isClosed_iUnion fun α =>
            (isCompact_range (sub24_baseCap0 outCaps α.1).disc.core.continuous).isClosed
      · exact ((C0.hCpar_lf.subset fun c => (C0.C_par c).disc.range_core_subset).comp_injective
          Subtype.val_injective).isClosed_iUnion fun c =>
            (isCompact_range (C0.C_par c.1).disc.core.continuous).isClosed
      · exact (((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).union
          (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))).isCompact.image
          (hCap_cont d)).isClosed
    let U_d (d : CapIdx) : Set M := U₀ d \ Obs_M_all d
    have hUd_open (d : CapIdx) : IsOpen (U_d d) := (hU0_open d).sdiff (hObs_cl d)
    have hUd_pw : Pairwise (Disjoint on U_d) :=
      fun d₁ d₂ hne => (hU0_pw hne).mono Set.sdiff_subset Set.sdiff_subset
    have hKann_Ud (d : CapIdx) : K_ann d ⊆ U_d d := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨hKann_U0 d ⟨u, hu, rfl⟩, ?_⟩
      have hrlo_gt : r_bad d < r_lo d := (hr_bad_lt_r0 d).trans (hr0_lt_rlo d)
      have hrhi_lt : r_hi d < 1 := (hrhi_lt_r1 d).trans (hr1_lt_one d)
      rintro (((hS1 | hM) | hP) | ⟨u', hu', hEq⟩)
      · exact Set.disjoint_left.mp (hCap_open_clear_obs d)
          ⟨u, mem_ball_zero_iff.mpr (hu.2.trans_lt hrhi_lt), rfl⟩ hS1
      · rcases Set.mem_iUnion.mp hM with ⟨⟨α, hαne⟩, v, hv⟩
        have := hCrossM0_bad d α u v hαne hv.symm; linarith [hu.1]
      · rcases Set.mem_iUnion.mp hP with ⟨⟨c, hcne⟩, v, hv⟩
        have := hCrossPar_bad d c u v hcne hv.symm; linarith [hu.1]
      · by_cases hu_eq : u = u'
        · subst hu_eq
          rcases hu' with hle | hge
          · linarith [hu.1, hr0_lt_rlo d]
          · linarith [hu.2, hrhi_lt_r1 d]
        · have := hDP_bad d u u' hu_eq hEq.symm; linarith [hu.1]
  ))
set_option hygiene false in
macro "cdx24_e1_replay4" : tactic => `(tactic| (
    -- Step 5: Build per-cap pull-in diffeomorphisms `(Ψ_d, g_d, C_d)` with `C_d ⊆ U_d d`:
    have hExists_pull (d : CapIdx) :
        ∃ (Ψ_d : SmoothDiffeo4D M) (g_d : SmoothEucDiffeo 2) (C_d : Set M),
          IsCompact C_d ∧ C_d ⊆ U_d d ∧ C_d ⊆ capRange d ∧
          (∀ x, x ∉ C_d → Ψ_d x = x) ∧
          (∀ u : ClosedD2, ∃ gu : ClosedD2, gu.1 = g_d.toEquiv u.1 ∧
            Ψ_d (capCore d u) = capCore d gu) ∧
          (∀ u : Euc 2, ‖u‖ ≤ r_lo d ∨ r_hi d ≤ ‖u‖ → g_d.toEquiv u = u) ∧
          (∀ u : Euc 2, ‖u‖ ≤ r_max d → ‖g_d.toEquiv u‖ < 1 / 2) ∧
          (∀ u : Euc 2, ‖g_d.toEquiv u‖ ≤ ‖u‖) := by
      let U_ann4 : Set Euc4 :=
        {z : Euc4 | r_bad d < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1}
      have hUann4_open : IsOpen U_ann4 :=
        (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
          ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      have hUann4_bij : ∀ z ∈ U_ann4,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (capExt d z) ∘ capExt d) z) := by
        intro z hz
        let p : StandardHandle :=
          (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
           ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
        have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        simpa [hpz] using hCap_ext_bij d p
      let K_big : Set Euc4 :=
        (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' {u : Euc 2 | r0 d ≤ ‖u‖ ∧ ‖u‖ ≤ r1 d}
      have hKbig_cpt : IsCompact K_big :=
        (sub24_compact_norm_annulus_euc2 (r0 d) (r1 d)).image
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have hKbig_sub : K_big ⊆ U_ann4 := by
        rintro _ ⟨u, hu, rfl⟩
        have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨?_, ?_, ?_⟩
        · change r_bad d < ‖euc4FstCLM (euc2ProdToEuc4 (u, 0))‖; rw [hf]; linarith [hu.1, hr_bad_lt_r0 d]
        · change ‖euc4FstCLM (euc2ProdToEuc4 (u, 0))‖ < 1; rw [hf]; linarith [hu.2, hr1_lt_one d]
        · change ‖euc4SndCLM (euc2ProdToEuc4 (u, 0))‖ < 1; rw [hs, norm_zero]; norm_num
      have hKbig_inj : Set.InjOn (capExt d) K_big := by
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
        have h1 : ‖u₁‖ ≤ 1 := hu₁.2.trans (hr1_lt_one d).le
        have h2 : ‖u₂‖ ≤ 1 := hu₂.2.trans (hr1_lt_one d).le
        let x₁ : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr h1⟩
        let x₂ : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr h2⟩
        rw [hCap_ext_eq_core d x₁, hCap_ext_eq_core d x₂] at hEq
        by_cases hx : x₁ = x₂
        · have hu_eq : u₁ = u₂ := congrArg Subtype.val hx
          rw [hu_eq]
        · have hbad := hDP_bad d x₁ x₂ hx hEq
          linarith [hu₁.1, hr_bad_lt_r0 d]
      obtain ⟨V, hV_open, hKbig_V, hV_Uann, hV_inj⟩ :=
        sub24_open_injOn_of_compact_regular hUann4_open hKbig_cpt hKbig_sub
          (hCap_ext_cd d).contMDiffOn hUann4_bij hKbig_inj
      -- Find `0 < ρ_n < 1` so `K_supp := {r_lo ≤ ‖u‖ ≤ r_hi} × closedBall 0 ρ_n ⊆ V ∩ capExt ⁻¹' U_d`:
      let W_open : Set (Euc 2 × Euc 2) :=
        euc2ProdToEuc4 ⁻¹' (V ∩ capExt d ⁻¹' U_d d)
      have hWopen_open : IsOpen W_open :=
        (hV_open.inter ((hUd_open d).preimage (hCap_ext_cd d).continuous)).preimage
          euc2ProdToEuc4CLM.continuous
      let A_mid : Set (Euc 2) := {u : Euc 2 | r_lo d ≤ ‖u‖ ∧ ‖u‖ ≤ r_hi d}
      have hAmid_sub : A_mid ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ W_open := by
        rintro ⟨u, w⟩ ⟨hu, hw⟩
        rw [Set.mem_singleton_iff] at hw; subst hw
        have hu1 : ‖u‖ ≤ 1 := hu.2.trans ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le
        refine ⟨hKbig_V ⟨u, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · linarith [hu.1, hr0_lt_rlo d]
        · linarith [hu.2, hrhi_lt_r1 d]
        · let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
          change capExt d (euc2ProdToEuc4 (x.1, 0)) ∈ U_d d
          rw [hCap_ext_eq_core d x]
          exact hKann_Ud d ⟨x, hu, rfl⟩
      obtain ⟨V₁, V₂, _, hV2_open, hAV1, h0V2, hAV2⟩ :=
        generalized_tube_lemma (sub24_compact_norm_annulus_euc2 (r_lo d) (r_hi d))
          isCompact_singleton hWopen_open hAmid_sub
      obtain ⟨δ_n, hδn0, hδn_sub⟩ := Metric.isOpen_iff.mp hV2_open (0 : Euc 2) (h0V2 rfl)
      let ρ_n : ℝ := min (δ_n / 2) (1 / 2)
      have hρn0 : 0 < ρ_n := lt_min (half_pos hδn0) (by norm_num)
      have hρn_lt1 : ρ_n < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let B_dom : Set Euc4 :=
        {z : Euc4 | r_lo d < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < r_hi d ∧ ‖euc4SndCLM z‖ < ρ_n}
      let K_supp : Set Euc4 :=
        {z : Euc4 | r_lo d ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ r_hi d ∧ ‖euc4SndCLM z‖ ≤ ρ_n}
      have hB_open : IsOpen B_dom :=
        (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
          ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      have hKsupp_cpt : IsCompact K_supp := by
        have hEq : K_supp = euc2ProdToEuc4 '' (A_mid ×ˢ Metric.closedBall (0 : Euc 2) ρ_n) := by
          ext z; constructor
          · intro hz
            refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.mpr hz.2.2⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod z⟩
          · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
            have hf : euc4FstCLM (euc2ProdToEuc4 (u, w)) = u := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hs : euc4SndCLM (euc2ProdToEuc4 (u, w)) = w := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            change r_lo d ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u, w))‖ ∧
              ‖euc4FstCLM (euc2ProdToEuc4 (u, w))‖ ≤ r_hi d ∧
              ‖euc4SndCLM (euc2ProdToEuc4 (u, w))‖ ≤ ρ_n
            rw [hf, hs]; exact ⟨hu.1, hu.2, mem_closedBall_zero_iff.mp hw⟩
        rw [hEq]
        exact ((sub24_compact_norm_annulus_euc2 (r_lo d) (r_hi d)).prod
          (isCompact_closedBall (0 : Euc 2) ρ_n)).image euc2ProdToEuc4CLM.continuous
      have hBK : B_dom ⊆ K_supp := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
      have hKsupp_V : K_supp ⊆ V := fun z hz => by
        have h1 : (euc4FstCLM z, euc4SndCLM z) ∈ V₁ ×ˢ V₂ :=
          ⟨hAV1 ⟨hz.1, hz.2.1⟩, hδn_sub (mem_ball_zero_iff.mpr
            (hz.2.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδn0))))⟩
        have h2 := hAV2 h1
        change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) ∈ V ∩ capExt d ⁻¹' U_d d at h2
        have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        rw [hz_eq] at h2
        exact h2.1
      have hKsupp_Ud : capExt d '' K_supp ⊆ U_d d := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 : (euc4FstCLM z, euc4SndCLM z) ∈ V₁ ×ˢ V₂ :=
          ⟨hAV1 ⟨hz.1, hz.2.1⟩, hδn_sub (mem_ball_zero_iff.mpr
            (hz.2.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδn0))))⟩
        have h2 := hAV2 h1
        change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) ∈ V ∩ capExt d ⁻¹' U_d d at h2
        have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        rw [hz_eq] at h2
        exact h2.2
      have hKsupp_range : capExt d '' K_supp ⊆ capRange d := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 : ‖euc4FstCLM z‖ ≤ 1 := hz.2.1.trans ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le
        let p : StandardHandle :=
          (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1⟩,
           ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr (hz.2.2.trans hρn_lt1.le)⟩)
        have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        rw [← hpz]; exact hCap_ext_mem_range d p
      -- Build 4D radial annulus pull-in `Ξ_d` and lift via `SwarmV5.exists_smoothDiffeo4D_of_compact_supported`:
      obtain ⟨Ξ_d, g_d, _, hΞ_supp, hΞ_zero, hg_supp, hg_pull, hg_norm⟩ :=
        sub24_exists_annulusRadialPullIn4D
          (lt_trans (lt_trans (hrbad0 d) (hr_bad_lt_r0 d)) (hr0_lt_rlo d))
          (hrlo_lt_rin d)
          (hrin_lt_half d)
          (hrmax_ge d)
          (hrmax_lt_rhi d)
          hρn0
      have hΞ_id_out : ∀ z, z ∉ B_dom → Ξ_d.toEquiv z = z := fun z hz => by
        apply hΞ_supp z
        by_contra hnot
        push Not at hnot
        exact hz ⟨hnot.1, hnot.2.1, hnot.2.2⟩
      obtain ⟨Ψ_d, hΨ_on, hΨ_out, _⟩ := SwarmV5.exists_smoothDiffeo4D_of_compact_supported
        hV_open hB_open hKsupp_cpt hBK hKsupp_V
        (hCap_ext_cd d).contMDiffOn (fun z hz => hUann4_bij z (hV_Uann hz)) hV_inj Ξ_d hΞ_id_out
      let C_d : Set M := capExt d '' K_supp
      refine ⟨Ψ_d, g_d, C_d, hKsupp_cpt.image (hCap_ext_cd d).continuous, hKsupp_Ud, hKsupp_range,
        fun x hx => hΨ_out x (fun hB => hx (Set.image_mono hBK hB)), ?_, hg_supp, hg_pull, hg_norm⟩
      intro u
      let gu : ClosedD2 :=
        ⟨g_d.toEquiv u.1, mem_closedBall_zero_iff.mpr
          ((hg_norm u.1).trans (mem_closedBall_zero_iff.mp u.2))⟩
      refine ⟨gu, rfl, ?_⟩
      by_cases hmid : r_lo d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_hi d
      · have hzK : euc2ProdToEuc4 (u.1, 0) ∈ K_supp := by
          have hf : euc4FstCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = u.1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).1 = u.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : euc4SndCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = 0 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          change r_lo d ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u.1, 0))‖ ∧
            ‖euc4FstCLM (euc2ProdToEuc4 (u.1, 0))‖ ≤ r_hi d ∧
            ‖euc4SndCLM (euc2ProdToEuc4 (u.1, 0))‖ ≤ ρ_n
          rw [hf, hs, norm_zero]; exact ⟨hmid.1, hmid.2, hρn0.le⟩
        rw [← hCap_ext_eq_core d u, hΨ_on _ hzK, hΞ_zero u.1]
        exact hCap_ext_eq_core d gu
      · have hgu_eq : gu = u := Subtype.ext (hg_supp u.1 (by
          by_contra hnot; push Not at hnot; exact hmid ⟨hnot.1.le, hnot.2.le⟩))
        rw [hgu_eq]
        apply hΨ_out
        rintro ⟨z, hzB, hzEq⟩
        by_cases h01 : r0 d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r1 d
        · have huV : euc2ProdToEuc4 (u.1, 0) ∈ V := hKbig_V ⟨u.1, h01, rfl⟩
          have hzEq' : capExt d z = capExt d (euc2ProdToEuc4 (u.1, 0)) :=
            hzEq.trans (hCap_ext_eq_core d u).symm
          have hz_eq := hV_inj (hKsupp_V (hBK hzB)) huV hzEq'
          have hf := congrArg euc4FstCLM hz_eq
          have hfu : euc4FstCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = u.1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).1 = u.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hfu] at hf
          exact hmid ⟨hf ▸ hzB.1.le, hf ▸ hzB.2.1.le⟩
        · have hnot01 : ‖(u : Euc 2)‖ ≤ r0 d ∨ r1 d ≤ ‖(u : Euc 2)‖ := by
            by_contra hnot; push Not at hnot; exact h01 ⟨hnot.1.le, hnot.2.le⟩
          have hmemU : capCore d u ∈ U_d d := hzEq ▸ hKsupp_Ud ⟨z, hBK hzB, rfl⟩
          exact hmemU.2 (Or.inr ⟨u, hnot01, rfl⟩)
    choose Ψ_d g_d C_d hCd_cpt hCd_Ud hCd_range hΨd_fix hΨd_core hgd_supp hgd_pull hgd_norm
      using hExists_pull
  ))
set_option hygiene false in
macro "cdx24_e1_replay5" : tactic => `(tactic| (
    -- Step 6: Glue ALL `Ψ_d` simultaneously into ONE global `Ψ_all : SmoothDiffeo4D M`:
    obtain ⟨Ψ_all, hΨall_U, hΨall_out, hΨall_move⟩ :=
      sub24_glue_disjoint_smoothDiffeo4D hUd_open hCd_cpt hCd_Ud hUd_pw
        (hCap_lf.subset hCd_range) Ψ_d hΨd_fix
    -- Key pointwise properties of `Ψ_all`:
    have hΨall_fix_stage1Obs : ∀ x ∈ s24cStage1Obs Qv hLift S1 K_par, Ψ_all x = x := fun x hx =>
      hΨall_out x fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inl hx)))
    have hΨall_fix_whit : ∀ l x, x ∈ Set.range (Qv.Q.S.whitney l).core → Ψ_all x = x := fun l x hx =>
      hΨall_out x fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        exact Set.disjoint_left.mp (hCap_disj_whit d l) (hCd_range d hd) hx
    have hΨall_fix_M_B0 : ∀ k x, x ∈ Set.range (sub24_baseCap0 outCaps (k, true)).disc.core →
        Ψ_all x = x := fun k x hx =>
      hΨall_out x fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(k, true), Or.inr rfl⟩, hx⟩))))
    have hΨall_fix_M_B0_nhds : ∀ k (v : ClosedD2),
        (Ψ_all ∘ discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc) =ᶠ[𝓝 v.1]
          discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc := by
      intro k v
      have hC_cl : IsClosed (⋃ d, C_d d) :=
        (hCap_lf.subset hCd_range).isClosed_iUnion fun d => (hCd_cpt d).isClosed
      have hnot : discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc v.1 ∉ ⋃ d, C_d d := by
        rintro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        have hcore : discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc v.1 =
            (sub24_baseCap0 outCaps (k, true)).disc.core v :=
          (sub24_baseCap0 outCaps (k, true)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨⟨(k, true), Or.inr rfl⟩, v, hcore.symm⟩))))
      have hcd : Continuous (discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc) :=
        ((sub24_baseCap0 outCaps (k, true)).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
      filter_upwards [(hC_cl.isOpen_compl.preimage hcd).mem_nhds hnot] with w hw
      exact hΨall_out _ hw
    have hΨall_capCore (d : CapIdx) (u : ClosedD2) :
        ∃ gu : ClosedD2, gu.1 = (g_d d).toEquiv u.1 ∧ Ψ_all (capCore d u) = capCore d gu := by
      obtain ⟨gu, hgu1, hgu_eq⟩ := hΨd_core d u
      refine ⟨gu, hgu1, ?_⟩
      by_cases hmem : capCore d u ∈ C_d d
      · rw [hΨall_U d _ (hCd_Ud d hmem)]; exact hgu_eq
      · have hnot : capCore d u ∉ ⋃ d', C_d d' := by
          rintro hU; rcases Set.mem_iUnion.mp hU with ⟨d', hd'⟩
          by_cases hdd' : d' = d
          · subst hdd'; exact hmem hd'
          · have hU' := hCd_Ud d' hd'
            cases d with
            | inl k =>
              exact hU'.2 (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨⟨(k, false), Or.inl hdd'⟩, u, rfl⟩))))
            | inr c =>
              exact hU'.2 (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨⟨c, hdd'⟩, u, rfl⟩)))
        rw [hΨall_out _ hnot, ← hΨd_fix d _ hmem, hgu_eq]
    have hΨall_capCore_inv (d : CapIdx) (v : ClosedD2) :
        ∃ u : ClosedD2, u.1 = (g_d d).toEquiv.symm v.1 ∧
          Ψ_all (capCore d u) = capCore d v := by
      have hv_norm : ‖(g_d d).toEquiv.symm v.1‖ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hhi : r_hi d ≤ ‖(g_d d).toEquiv.symm v.1‖ :=
          ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le.trans hgt.le
        have hfix := hgd_supp d _ (Or.inr hhi)
        rw [(g_d d).toEquiv.apply_symm_apply] at hfix
        have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        rw [hfix] at hv1
        linarith
      let u : ClosedD2 := ⟨(g_d d).toEquiv.symm v.1, mem_closedBall_zero_iff.mpr hv_norm⟩
      obtain ⟨gu, hgu1, hgu_eq⟩ := hΨall_capCore d u
      have hguv : gu = v := Subtype.ext (by rw [hgu1]; exact (g_d d).toEquiv.apply_symm_apply v.1)
      exact ⟨u, rfl, hguv ▸ hgu_eq⟩
    -- Local congruence `Ψ_all ∘ capCoreMap d ∘ (g_d d).symm = capCoreMap d` on `OpenD2`:
    have hΨall_capCoreMap_nhds (d : CapIdx) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1) :
        (Ψ_all ∘ capCoreMap d ∘ (g_d d).toEquiv.symm) =ᶠ[𝓝 v.1] capCoreMap d := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)] with w hw
      have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
      let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw1⟩
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv d wD
      have hcm_u : capCoreMap d ((g_d d).toEquiv.symm w) = capCore d u := by
        rw [← hu1]
        cases d with
        | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        | inr c => exact (C0.C_par c).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hcm_w : capCoreMap d w = capCore d wD := by
        cases d with
        | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)
        | inr c => exact (C0.C_par c).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)
      change Ψ_all (capCoreMap d ((g_d d).toEquiv.symm w)) = capCoreMap d w
      rw [hcm_u, hcm_w, hu_eq]
    -- `Ψ_all` fixes every `parabSheetF` and `parabSheetG` strip pointwise:
    have hΨall_fix_Fstrip (i : B.Idx) (s t : ℝ) (hs : |s| ≤ 1 + B.δ_strip i) (ht : |t| ≤ B.δ_strip i) :
        Ψ_all (B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))) =
          B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) := by
      apply hΨall_out
      rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      have hball : B.φ_F i (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
        B.hφF_ball i ⟨WithLp.toLp 2 ![s, t], ⟨by simpa using hs, by simpa using ht⟩, rfl⟩
      let v : ClosedD2 := ⟨B.φ_F i (WithLp.toLp 2 ![s, t]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
      have hcore : B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
          (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v := by
        rw [B.hΦ_sheetF i s t hs ht]
        exact (sub24_baseCap0 outCaps (B.baseIdx i)).disc.extMap_eq
          (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hU := hCd_Ud d hd
      by_cases hbi : d = Sum.inl (B.baseIdx i).1 ∧ (B.baseIdx i).2 = false
      · rcases hbi with ⟨hd_eq, hb_eq⟩
        have hbad := hStripF_bad d i s t hs ht v (by
          rw [hcore, hd_eq]
          change (sub24_baseCap0 outCaps ((B.baseIdx i).1, false)).disc.core v = _
          have : ((B.baseIdx i).1, false) = B.baseIdx i := Prod.ext rfl hb_eq.symm
          rw [this])
        have hv_r0 : ‖(v : Euc 2)‖ ≤ r0 d := by
          dsimp only [r0]; linarith [hrbad_lt d]
        exact hU.2 (Or.inr ⟨v, Or.inl hv_r0, by
          rw [hcore, hd_eq]
          change (sub24_baseCap0 outCaps ((B.baseIdx i).1, false)).disc.core v = _
          have : ((B.baseIdx i).1, false) = B.baseIdx i := Prod.ext rfl hb_eq.symm
          rw [this]⟩)
      · have hne : d ≠ Sum.inl (B.baseIdx i).1 ∨ (B.baseIdx i).2 = true := by
          by_cases h1 : d = Sum.inl (B.baseIdx i).1
          · right; cases hb : (B.baseIdx i).2
            · exact False.elim (hbi ⟨h1, hb⟩)
            · rfl
          · exact Or.inl h1
        exact hU.2 (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨⟨B.baseIdx i, hne⟩, v, hcore.symm⟩))))
    have hΨall_fix_Gstrip (i : B.Idx) (t s : ℝ) (hs : |s| ≤ 1 + B.δ_strip i) (ht : |t| ≤ B.δ_strip i) :
        Ψ_all (B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))) =
          B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) := by
      apply hΨall_out
      rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      have hball : B.φ_G i (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
        B.hφG_ball i ⟨WithLp.toLp 2 ![t, s], ⟨by simpa using ht, by simpa using hs⟩, rfl⟩
      let v : ClosedD2 := ⟨B.φ_G i (WithLp.toLp 2 ![t, s]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
      have hcore : B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
          (C0.C_par (B.parIdx i)).disc.core v := by
        rw [B.hΦ_sheetG i t s hs ht]
        exact (C0.C_par (B.parIdx i)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hU := hCd_Ud d hd
      by_cases hpi : d = Sum.inr (B.parIdx i)
      · have hbad := hStripG_bad d i t s hs ht v (by rw [hcore, hpi]; rfl)
        have hv_r0 : ‖(v : Euc 2)‖ ≤ r0 d := by
          dsimp only [r0]; linarith [hrbad_lt d]
        exact hU.2 (Or.inr ⟨v, Or.inl hv_r0, by rw [hcore, hpi]; rfl⟩)
      · exact hU.2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨B.parIdx i, hpi⟩, v, hcore.symm⟩)))
    -- Step 7: Shell bound `< (9/20) * R_W` for `Ψ_all ∘ (W0 i).Ψ_W` (NEVER compounds!):
    have hWnew_shell (i : B.Idx) :
        ∀ y ∈ (Ψ_all ∘ (W0 i).Ψ_W) '' Metric.thickening (W0 i).r_W parabLens4D,
          dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
            (9 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
              (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) := by
      rintro _ ⟨z, hz, rfl⟩
      set p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
      set R := extra05_r1SlabClearRadius η_fill (r p₀)
      have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
      have hy0 : dist (r p₀) (r ((W0 i).Ψ_W z)) < (2 / 5 : ℝ) * R :=
        SD.hW_shell i _ (hW0_sub i ⟨z, hz, rfl⟩)
      rcases hΨall_move ((W0 i).Ψ_W z) with hfix | ⟨d, hxC, hΨC⟩
      · change dist (r p₀) (r (Ψ_all ((W0 i).Ψ_W z))) < (9 / 20 : ℝ) * R
        rw [hfix]; linarith
      · change dist (r p₀) (r (Ψ_all ((W0 i).Ψ_W z))) < (9 / 20 : ℝ) * R
        have hη1 := s24c_r1SlabClear_le_of_shell hy0
        have hd12 : dist (r ((W0 i).Ψ_W z)) (r (Ψ_all ((W0 i).Ψ_W z))) <
            extra05_r1SlabClearRadius η_fill (r ((W0 i).Ψ_W z)) / 144 := by
          have h := hCap_small d _ (hCd_range d hxC) _ (hCd_range d hΨC)
          rwa [s24c_r1PreSlab2_eq_div] at h
        have htri := dist_triangle (r p₀) (r ((W0 i).Ψ_W z)) (r (Ψ_all ((W0 i).Ψ_W z)))
        linarith
    -- Step 8: Package `W_new i` via `sub24_whitney_postcompose_global` and verify every invariant:
    let W_new (i : B.Idx) : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
        (s24cStage1Obs Qv hLift S1 K_par) (SD.ρ' i) (Ψ_all ∘ SD.Φ' i) :=
      sub24_whitney_postcompose_global (W0 i) Ψ_all hΨall_fix_stage1Obs
        ((sub24_shell920_hasControlDiameter _).mono (hWnew_shell i))
    have hWnew_core (i : B.Idx) (p : Euc 2) : (W_new i).wCore p = Ψ_all ((SD.W i).wCore p) := rfl
    -- Helper: `W0 i` core smoothness on an open neighborhood of `parabLens2D`:
    have hW_core_sm (i : B.Idx) (p : Euc 2) (hp : p ∈ parabLens2D) :
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (SD.W i).wCore p :=
      (SD.W i).exists_open_smooth_core.choose_spec.2.2.contMDiffAt
        ((SD.W i).exists_open_smooth_core.choose_spec.1.mem_nhds
          ((SD.W i).exists_open_smooth_core.choose_spec.2.1 hp))
    have hCap_coreMap_sm (d : CapIdx) (u : Euc 2) :
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (capCoreMap d) u := by
      cases d with
      | inl k =>
        exact ((sub24_baseCap0 outCaps (k, false)).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
      | inr c =>
        exact ((C0.C_par c).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
    have hM0_coreMap_sm (α : Sub24BaseCapIdx Qv) (u : Euc 2) :
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (sub24_baseCap0 outCaps α).disc) u :=
      ((sub24_baseCap0 outCaps α).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
  ))

end Poincare4DModern.Core
