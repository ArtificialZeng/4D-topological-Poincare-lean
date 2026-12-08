import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_95_GuardedStepDState4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

set_option hygiene false in
macro "cdx24_sd_corridor_setup" : tactic => `(tactic| (
    intro G hG hVert
    let MB : Set M := ⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 outCaps (k,true)).disc.core
    have hMB_cl : IsClosed MB :=
      ((C0.hM0_lf.comp_injective (show Function.Injective (fun k : Qv.Q.S.κ => (k,true) : Qv.Q.S.κ → Sub24BaseCapIdx Qv) from
          fun k l h => congrArg Prod.fst h)).subset
        (fun k => (sub24_baseCap0 outCaps (k,true)).disc.range_core_subset)).isClosed_iUnion
        (fun k => (isCompact_range (sub24_baseCap0 outCaps (k,true)).disc.core.continuous).isClosed)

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
        have hth := cdx24_sd_s24c_parabSheetF_arc_mem_th ((B.hρc_lt_hi j).trans (B.hρhi_lt j))
          (B.hδs0 j) (B.hδs_lt j) (abs_le.mpr hs)
        exact (B.hCol_shell j _ ⟨_, Metric.thickening_mono (B.hρc_lt_hi j).le _ hth, rfl⟩).trans
          (by nlinarith [η_W.pos (r (p₀ j))])
    have hGarc_lf : LocallyFinite fun j : B.Idx =>
        (fun s : ℝ => B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))) ''
          Set.Icc (-(1 + B.δ_strip j)) (1 + B.δ_strip j) :=
      B.hShell920_lf.subset fun j => by
        rintro _ ⟨s, hs, rfl⟩
        have hth := cdx24_sd_s24c_parabSheetG_arc_mem_th ((B.hρc_lt_hi j).trans (B.hρhi_lt j))
          (B.hδs0 j) (B.hδs_lt j) (abs_le.mpr hs)
        exact (B.hCol_shell j _ ⟨_, Metric.thickening_mono (B.hρc_lt_hi j).le _ hth, rfl⟩).trans
          (by nlinarith [η_W.pos (r (p₀ j))])
  ))

set_option hygiene false in
macro "cdx24_sd_corridor_newdisc" : tactic => `(tactic| (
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
        have hth := cdx24_sd_s24c_parabSheetF_arc_mem_th ((B.hρc_lt_hi _).trans (B.hρhi_lt _))
          (B.hδs0 _) (B.hδs_lt _) hs
        exact Set.disjoint_left.mp (B.hCol_bdry_pw (hC_ne c))
          ⟨_, Metric.thickening_mono (B.hρc_lt_hi _).le _ hth, hΦ⟩
          ⟨z, Metric.self_subset_thickening ((B.hρc0 i₀).trans (B.hρc_lt_hi i₀)) _ hz, hEq⟩
      | inr c =>
        rw [hc] at hs hEq
        have hΦ := B.hΦ_sheetG (C_idx c) 0 (s 0) hs (by simp [(B.hδs0 _).le])
        have hth := cdx24_sd_s24c_parabSheetG_arc_mem_th ((B.hρc_lt_hi _).trans (B.hρhi_lt _))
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
        hFn_eq, hGn_eq, hRouten, hPbadn, hCextn, hFarcn, hGarcn,
        hFinBn, hTrBn, hFinTn, hTrTn, hFinWn, hTrWn, hFinQn⟩ :=
      v6attack_single_step_finWhitney_4d P.continuous_r
        (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 12)
        (by norm_num : 2 * (2 / 5 : ℝ) + (2 / 5) * (1 / 12) ≤ 1) hη_lip
        hKfull_cl hG hMB_cl
        (B.hρc0 i₀) (B.hρc_lt_hi i₀) (B.hρhi_lt i₀)
        (B.hΦ_sm i₀) (B.hΦ_inj i₀) (B.hΦ_bij i₀)
        (B.hφF_cd i₀) (B.hφG_cd i₀) (B.hφG_inv i₀) (B.hδs0 i₀) (B.hδs_lt i₀)
        (B.hφF_ball i₀) (B.hφG_ball i₀)
        (SC.hf_cont i₀) (SC.hf_bdry i₀) (SC.hf_disj i₀) (SC.hf_shell i₀)
        (hVert i₀)
        k_self (fun k => swarmW03_contMDiff_discCoreMap4D _) (fun k v hv => hM0_bdy_K (B_idx k) v hv)
        (by
          rintro y ⟨hy, hsh⟩
          obtain ⟨k, v, hv⟩ := Set.mem_iUnion.mp hy
          let α : Sub24BaseCapIdx Qv := (k,true)
          have hα : α ∈ B_fin := Finset.mem_insert_of_mem
            ((C0.hM0_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨y, (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v,hv⟩,
                  le_of_lt (show dist (r (p₀ i₀)) (r y) < (2/5 : ℝ) * η_W (r (p₀ i₀)) from hsh)⟩)
          let kb := eB.symm ⟨α,hα⟩
          have hk : B_idx kb = α := by simp [B_idx,kb]
          refine Set.mem_iUnion.mpr ⟨kb,v.1,v.2,?_⟩
          change discCoreMap4D (sub24_baseCap0 outCaps (B_idx kb)).disc v.1 = y
          rw [hk,discCoreMap4D_eq_core]; exact hv)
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
        (fun q => Set.disjoint_left.mpr fun _ ⟨w,hw,hEq⟩ hy => by
          obtain ⟨k,v,hv⟩ := Set.mem_iUnion.mp hy
          rw [discCoreMap4D_eq_core _ ⟨w,hw⟩] at hEq
          exact Set.disjoint_left.mp (s24c_baseCap0_disj_whitney outCaps (k,true) (Q_idx q))
            ((sub24_baseCap0 outCaps (k,true)).disc.range_core_subset ⟨v,hv⟩) ⟨⟨w,hw⟩,hEq⟩)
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
  ))

end Poincare4DModern.Core
