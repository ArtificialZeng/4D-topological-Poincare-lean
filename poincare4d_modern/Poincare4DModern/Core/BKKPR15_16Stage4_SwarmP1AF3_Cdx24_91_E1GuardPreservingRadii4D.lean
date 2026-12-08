import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D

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

/-! Native Sub24_05A radius and finite intersection estimates.
The state witness is checked in Cdx24_93; these are shared proof fragments. -/
set_option hygiene false in
macro "cdx24_e1_replay1" : tactic => `(tactic| (
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace StandardHandle := inferInstance
    -- Step 1: Narrow each `SD.W i` once so `r_top ≤ B.δ_strip i`:
    let a_nar (i : B.Idx) : ℝ := min (SD.W i).r_W (B.δ_strip i)
    have ha_pos (i : B.Idx) : 0 < a_nar i := lt_min (SD.W i).hrW_pos (B.hδs0 i)
    have ha_le (i : B.Idx) : a_nar i ≤ (SD.W i).r_W := min_le_left _ _
    let W0 (i : B.Idx) : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
        (s24cStage1Obs Qv hLift S1 K_par) (SD.ρ' i) (SD.Φ' i) :=
      (SD.W i).narrow (a_nar i) (ha_pos i) (ha_le i)
    have hW0_rtop (i : B.Idx) : (W0 i).r_top ≤ B.δ_strip i :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hW0_rtop_le_orig (i : B.Idx) : (W0 i).r_top ≤ (SD.W i).r_top := min_le_left _ _
    have hW0_sub (i : B.Idx) :
        (W0 i).Ψ_W '' Metric.thickening (W0 i).r_W parabLens4D ⊆
          (SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D :=
      Set.image_mono (Metric.thickening_mono (ha_le i) _)
    -- Step 2: Index all caps that can have outer hits (`M_A0 k` and `C0.C_par c`):
    let CapIdx := Qv.Q.S.κ ⊕ Sub24ParCapIdx S1
    let capCore (d : CapIdx) : ClosedD2 → M :=
      Sum.elim (fun k => (sub24_baseCap0 outCaps (k, false)).disc.core)
        (fun c => (C0.C_par c).disc.core) d
    let capCoreMap (d : CapIdx) : Euc 2 → M :=
      Sum.elim (fun k => discCoreMap4D (sub24_baseCap0 outCaps (k, false)).disc)
        (fun c => discCoreMap4D (C0.C_par c).disc) d
    let capExt (d : CapIdx) : Euc4 → M :=
      Sum.elim (fun k => (sub24_baseCap0 outCaps (k, false)).disc.extMap)
        (fun c => (C0.C_par c).disc.extMap) d
    let capRange (d : CapIdx) : Set M :=
      Sum.elim (fun k => Set.range (sub24_baseCap0 outCaps (k, false)).disc.framing)
        (fun c => Set.range (C0.C_par c).disc.framing) d
    have hCap_cont (d : CapIdx) : Continuous (capCore d) := by
      cases d with
      | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.core.continuous
      | inr c => exact (C0.C_par c).disc.core.continuous
    have hCap_ext_cd (d : CapIdx) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (capExt d) := by
      cases d with
      | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.contMDiff_extMap
      | inr c => exact (C0.C_par c).disc.contMDiff_extMap
    have hCap_ext_eq_core (d : CapIdx) (u : ClosedD2) :
        capExt d (euc2ProdToEuc4 (u.1, 0)) = capCore d u := by
      cases d with
      | inl k =>
        exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq
          (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      | inr c =>
        exact (C0.C_par c).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hCap_ext_bij (d : CapIdx) (p : StandardHandle) :
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (capExt d (handleToEuc4 p)) ∘ capExt d) (handleToEuc4 p)) := by
      cases d with
      | inl k => exact (sub24_baseCap0 outCaps (k, false)).bij_fderiv p
      | inr c => exact (C0.C_par c).bij_fderiv p
    have hCap_ext_mem_range (d : CapIdx) (p : StandardHandle) :
        capExt d (handleToEuc4 p) ∈ capRange d := by
      cases d with
      | inl k => exact ⟨p, ((sub24_baseCap0 outCaps (k, false)).disc.extMap_eq p).symm⟩
      | inr c => exact ⟨p, ((C0.C_par c).disc.extMap_eq p).symm⟩
    have hCap_range_cpt (d : CapIdx) : IsCompact (capRange d) := by
      cases d with
      | inl k => exact isCompact_range (sub24_baseCap0 outCaps (k, false)).disc.framing.continuous
      | inr c => exact isCompact_range (C0.C_par c).disc.framing.continuous
    have hCap_small (d : CapIdx) : HasControlDiameter r (sub24_r1PreSlab2 η_fill) (capRange d) := by
      cases d with
      | inl k => exact s24c_baseCap0_small outCaps (k, false)
      | inr c => exact C0.hCpar_small c
    have hCap_disj_whit (d : CapIdx) (l : Qv.Q.S.κ) :
        Disjoint (capRange d) (Set.range (Qv.Q.S.whitney l).core) := by
      cases d with
      | inl k => exact s24c_baseCap0_disj_whitney outCaps (k, false) l
      | inr c => exact s24c_parCap_disj_whitney C0 c l
    have hCap_open_clear_obs (d : CapIdx) :
        Disjoint (capCore d '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
          (s24cStage1Obs Qv hLift S1 K_par) := by
      cases d with
      | inl k => exact sub24_capA_open_clear_stage1Obs outCaps hClear hKpar_sub k
      | inr c => exact sub24_parCap_open_clear_stage1Obs C0 hKpar_sub c
    have hCap_bdy_sub_obs (d : CapIdx) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
        capCore d u ∈ s24cStage1Obs Qv hLift S1 K_par := by
      let a : attachingRegion :=
        (⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), by
          show (u : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1; simpa [Metric.mem_sphere] using hu⟩)
      cases d with
      | inl k =>
        have heq : (sub24_baseCap0 outCaps (k, false)).disc.core u =
            (sub24_baseCapBdry Qv (k, false)).map a :=
          (sub24_baseCap0 outCaps (k, false)).disc.agrees_boundary a
        rw [show capCore (Sum.inl k) u = _ from heq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨k, Or.inl ⟨a, rfl⟩⟩))))))
      | inr c =>
        have heq : (C0.C_par c).disc.core u = (sub24_parCapBdry S1 C0.hG_eq c).map a :=
          (C0.C_par c).disc.agrees_boundary a
        rw [show capCore (Sum.inr c) u = _ from heq]
        refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, ?_⟩))
        dsimp only [sub24_parCapBdry]
        cases hc2 : c.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (S1.T c.1.1).stage.toThickened.basisA_subset _ ⟨a, rfl⟩
        · simp only [↓reduceIte]
          exact (S1.T c.1.1).stage.toThickened.basisB_subset _ ⟨a, rfl⟩
    have hCap_lf : LocallyFinite capRange := fun x => by
      obtain ⟨U₁, hU₁, hfin₁⟩ := C0.hM0_lf x
      obtain ⟨U₂, hU₂, hfin₂⟩ := C0.hCpar_lf x
      have hfin₁A : {k : Qv.Q.S.κ |
          (Set.range (sub24_baseCap0 outCaps (k, false)).disc.framing ∩ U₁).Nonempty}.Finite :=
        hfin₁.preimage (f := fun k : Qv.Q.S.κ => (k, false))
          (fun k₁ _ k₂ _ h => congrArg Prod.fst h)
      refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
        ((hfin₁A.image Sum.inl).union (hfin₂.image Sum.inr)).subset ?_⟩
      rintro (k | c) ⟨y, hyR, hy1, hy2⟩
      · left; exact ⟨k, ⟨y, hyR, hy1⟩, rfl⟩
      · right; exact ⟨c, ⟨y, hyR, hy2⟩, rfl⟩
    -- Only finitely many `W i` can meet `capRange d`:
    have hW_meet_fin (d : CapIdx) :
        {i : B.Idx | ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
          capRange d).Nonempty}.Finite := by
      have hfin := B.hShell920_lf.finite_nonempty_inter_compact (hCap_range_cpt d)
      refine hfin.subset fun i ⟨y, hyW, hyR⟩ => ⟨y, ?_, hyR⟩
      have hlt := SD.hW_shell i y hyW
      have hRpos := (extra05_r1SlabClearRadius η_fill).pos
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
      change dist _ _ < (9 / 20 : ℝ) * _
      linarith
  ))
set_option hygiene false in
macro "cdx24_e1_replay2" : tactic => `(tactic| (
    -- Step 3: For each `d : CapIdx`, choose `r_bad d < 1/2 ≤ r_max d < 1`:
    have hExists_rads (d : CapIdx) :
        ∃ (r_bad r_max : ℝ),
          0 < r_bad ∧ r_bad < 1 / 2 ∧ 1 / 2 ≤ r_max ∧ r_max < 1 ∧
          -- Self-DPs of `capCore d` lie in `{‖u‖ ≤ r_bad}`:
          (∀ u v : ClosedD2, u ≠ v → capCore d u = capCore d v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
          -- Cross-hits with every OTHER cap (`M_0 α` or `C0.C_par c`) lie in `{‖u‖ ≤ r_bad}`:
          (∀ (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
            (d ≠ Sum.inl α.1 ∨ α.2 = true) →
            capCore d u = (sub24_baseCap0 outCaps α).disc.core v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
          (∀ (c : Sub24ParCapIdx S1) (u v : ClosedD2),
            d ≠ Sum.inr c → capCore d u = (C0.C_par c).disc.core v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
          -- Attached Whitney strips lie in `{‖u‖ ≤ r_bad}`:
          (∀ i : B.Idx, ∀ s t : ℝ, |s| ≤ 1 + B.δ_strip i → |t| ≤ B.δ_strip i →
            ∀ u : ClosedD2, capCore d u = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
              ‖(u : Euc 2)‖ ≤ r_bad) ∧
          (∀ i : B.Idx, ∀ t s : ℝ, |s| ≤ 1 + B.δ_strip i → |t| ≤ B.δ_strip i →
            ∀ u : ClosedD2, capCore d u = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
              ‖(u : Euc 2)‖ ≤ r_bad) ∧
          -- Every hit of any `SD.W i` with `capCore d` has EITHER `‖u‖ ≤ r_bad` OR `1/2 ≤ ‖u‖ ≤ r_max`:
          (∀ i : B.Idx, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
            (SD.W i).wCore p = capCore d u →
              (‖(u : Euc 2)‖ < 1 / 2 → ‖(u : Euc 2)‖ ≤ r_bad) ∧
              (1 / 2 ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ ≤ r_max)) := by
      -- Build compact set `S_bad ⊆ ball 0 (1/2)` and finite set `S_out ⊆ ball 0 1`:
      let F_M0 : Set (Sub24BaseCapIdx Qv) :=
        {α | (Set.range (sub24_baseCap0 outCaps α).disc.framing ∩ capRange d).Nonempty ∧
          (d ≠ Sum.inl α.1 ∨ α.2 = true)}
      have hFM0_fin : F_M0.Finite :=
        (C0.hM0_lf.finite_nonempty_inter_compact (hCap_range_cpt d)).subset fun _ h => h.1
      let F_par : Set (Sub24ParCapIdx S1) :=
        {c | (Set.range (C0.C_par c).disc.framing ∩ capRange d).Nonempty ∧ d ≠ Sum.inr c}
      have hFpar_fin : F_par.Finite :=
        (C0.hCpar_lf.finite_nonempty_inter_compact (hCap_range_cpt d)).subset fun _ h => h.1
      let S_M0 : Set (Euc 2) :=
        ⋃ α ∈ F_M0, ((↑) : ClosedD2 → Euc 2) ''
          (capCore d ⁻¹' Set.range (sub24_baseCap0 outCaps α).disc.core)
      have hSM0_cpt : IsCompact S_M0 :=
        hFM0_fin.isCompact_biUnion fun α _ =>
          (((isCompact_range (sub24_baseCap0 outCaps α).disc.core.continuous).isClosed.preimage
            (hCap_cont d)).isCompact.image continuous_subtype_val)
      let S_par : Set (Euc 2) :=
        ⋃ c ∈ F_par, ((↑) : ClosedD2 → Euc 2) ''
          (capCore d ⁻¹' Set.range (C0.C_par c).disc.core)
      have hSpar_cpt : IsCompact S_par :=
        hFpar_fin.isCompact_biUnion fun c _ =>
          (((isCompact_range (C0.C_par c).disc.core.continuous).isClosed.preimage
            (hCap_cont d)).isCompact.image continuous_subtype_val)
      let S_dp : Set (Euc 2) :=
        {u : Euc 2 | ∃ x y : ClosedD2, x ≠ y ∧ capCore d x = capCore d y ∧ u = x.1}
      have hSdp_fin : S_dp.Finite := by
        cases d with
        | inl k =>
          refine ((outCaps.capA_finDP k).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
          rintro _ ⟨x, y, hne, hEq, rfl⟩
          exact ⟨(x, y), ⟨hne, hEq⟩, rfl⟩
        | inr c =>
          refine ((C0.hCpar_finDP c).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
          rintro _ ⟨x, y, hne, hEq, rfl⟩
          exact ⟨(x, y), ⟨hne, hEq⟩, rfl⟩
      let S_strip : Set (Euc 2) :=
        match d with
        | Sum.inl k =>
          ⋃ i ∈ {i : B.Idx | B.baseIdx i = (k, false)},
            B.φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + B.δ_strip i ∧ |p 1| ≤ B.δ_strip i}
        | Sum.inr c =>
          ⋃ i ∈ {i : B.Idx | B.parIdx i = c},
            B.φ_G i '' {p : Euc 2 | |p 0| ≤ B.δ_strip i ∧ |p 1| ≤ 1 + B.δ_strip i}
      have hSstrip_cpt : IsCompact S_strip := by
        cases d with
        | inl k =>
          refine (B.hIB_fin (k, false)).isCompact_biUnion fun i _ => ?_
          have hbox : IsCompact {p : Euc 2 | |p 0| ≤ 1 + B.δ_strip i ∧ |p 1| ≤ B.δ_strip i} := by
            refine (isCompact_closedBall (0 : Euc 2) (1 + B.δ_strip i + B.δ_strip i)).of_isClosed_subset
              ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
                (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
              (fun p hp => ?_)
            rw [mem_closedBall_zero_iff]
            have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            have hδ0 := B.hδs0 i
            have h1 : (p 0) ^ 2 ≤ (1 + B.δ_strip i) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
            have h2 : (p 1) ^ 2 ≤ (B.δ_strip i) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
            nlinarith [norm_nonneg p]
          exact hbox.image (B.φ_F i).continuous
        | inr c =>
          refine (B.hIA_fin c).isCompact_biUnion fun i _ => ?_
          have hbox : IsCompact {p : Euc 2 | |p 0| ≤ B.δ_strip i ∧ |p 1| ≤ 1 + B.δ_strip i} := by
            refine (isCompact_closedBall (0 : Euc 2) (B.δ_strip i + (1 + B.δ_strip i))).of_isClosed_subset
              ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
                (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
              (fun p hp => ?_)
            rw [mem_closedBall_zero_iff]
            have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            have hδ0 := B.hδs0 i
            have h1 : (p 0) ^ 2 ≤ (B.δ_strip i) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
            have h2 : (p 1) ^ 2 ≤ (1 + B.δ_strip i) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
            nlinarith [norm_nonneg p]
          exact hbox.image (B.φ_G i).continuous
      let S_Whits : Set (Euc 2) :=
        ⋃ i ∈ {i : B.Idx | ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
          capRange d).Nonempty},
          (fun pu : Euc 2 × ClosedD2 => pu.2.1) ''
            {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (SD.W i).wCore pu.1 = capCore d pu.2}
      have hSWhits_fin : S_Whits.Finite := by
        refine (hW_meet_fin d).biUnion fun i _ => ?_
        cases d with
        | inl k => exact (SD.hFin_M0 i (k, false)).image _
        | inr c => exact (SD.hFin_par i c).image _
      let S_Win : Set (Euc 2) := S_Whits ∩ Metric.ball (0 : Euc 2) (1 / 2)
      let S_Wout : Set (Euc 2) := S_Whits ∩ {u : Euc 2 | 1 / 2 ≤ ‖u‖}
      let S_bad : Set (Euc 2) := S_M0 ∪ S_par ∪ S_dp ∪ S_strip ∪ S_Win
      have hSbad_cpt : IsCompact S_bad :=
        (((hSM0_cpt.union hSpar_cpt).union hSdp_fin.isCompact).union hSstrip_cpt).union
          (hSWhits_fin.subset Set.inter_subset_left).isCompact
      have hSbad_sub : S_bad ⊆ Metric.ball (0 : Euc 2) (1 / 2) := by
        rintro u ((((hM | hP) | hD) | hSt) | hWi)
        · rcases Set.mem_iUnion₂.mp hM with ⟨α, hαF, x, hx, rfl⟩
          rcases hx with ⟨v, hv⟩
          rw [mem_ball_zero_iff]
          cases d with
          | inl k =>
            have hne_pair : ((k, false), x) ≠ (α, v) := fun h => by
              rcases hαF.2 with h1 | h2
              · exact h1 (congrArg (fun p => Sum.inl p.1.1) h)
              · have : (false : Bool) = α.2 := congrArg (fun p => p.1.2) h
                rw [h2] at this; cases this
            exact (C0.hM0_hit_inner (k, false) α x v hne_pair hv.symm).1
          | inr c => exact (C0.hHit_inner c α x v hv.symm).1
        · rcases Set.mem_iUnion₂.mp hP with ⟨c', hc'F, x, hx, rfl⟩
          rcases hx with ⟨v, hv⟩
          rw [mem_ball_zero_iff]
          cases d with
          | inl k => exact (C0.hHit_inner c' (k, false) v x hv).2
          | inr c =>
            have hne : c ≠ c' := fun h => hc'F.2 (by rw [h])
            exact ((C0.hCpar_cross_good c c' hne).1 x v hv.symm).1
        · rcases hD with ⟨x, y, hne, hEq, rfl⟩
          rw [mem_ball_zero_iff]
          cases d with
          | inl k =>
            exact (C0.hM0_hit_inner (k, false) (k, false) x y (fun h => hne (congrArg Prod.snd h)) hEq).1
          | inr c => exact (C0.hCpar_self_inner c x y hne hEq).1
        · cases d with
          | inl k =>
            rcases Set.mem_iUnion₂.mp hSt with ⟨i, _, hi⟩
            exact B.hφF_ball i hi
          | inr c =>
            rcases Set.mem_iUnion₂.mp hSt with ⟨i, _, hi⟩
            exact B.hφG_ball i hi
        · exact hWi.2
      have hSWout_cpt : IsCompact S_Wout := (hSWhits_fin.subset Set.inter_subset_left).isCompact
      have hSWout_sub : S_Wout ⊆ Metric.ball (0 : Euc 2) 1 := by
        rintro u ⟨hWh, _⟩
        rcases Set.mem_iUnion₂.mp hWh with ⟨i, _, ⟨p, x⟩, ⟨hp, hEq⟩, rfl⟩
        rw [mem_ball_zero_iff]
        have hle : ‖(x : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        refine lt_of_le_of_ne hle fun h1 => ?_
        have hmemW : (SD.W i).wCore p ∈ (SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D :=
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (SD.W i).hrW_pos _
              ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
        exact Set.disjoint_left.mp (SD.W i).disj_K hmemW (hEq ▸ hCap_bdy_sub_obs d x h1)
      obtain ⟨r_bad, hrbad0, hrbad_lt, hrbad_ge⟩ :=
        sub24_exists_rad_lt_of_compact_in_ball (by norm_num : (0 : ℝ) < 1 / 2) hSbad_cpt hSbad_sub
      obtain ⟨r_max0, _, hrmax0_lt, hrmax0_ge⟩ :=
        sub24_exists_rad_lt_of_compact_in_ball zero_lt_one hSWout_cpt hSWout_sub
      let r_max : ℝ := max (1 / 2) r_max0
      refine ⟨r_bad, r_max, hrbad0, hrbad_lt, le_max_left _ _,
        max_lt (by norm_num) hrmax0_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v hne hEq
        exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inr ⟨u, v, hne, hEq, rfl⟩)))
      · intro α u v hne hEq
        have hαF : α ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps α).disc.core v,
          (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, rfl⟩,
          hEq ▸ (by cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩)⟩, hne⟩
        exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
          (Set.mem_iUnion₂.mpr ⟨α, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      · intro c u v hne hEq
        have hcF : c ∈ F_par := ⟨⟨(C0.C_par c).disc.core v,
          (C0.C_par c).disc.range_core_subset ⟨v, rfl⟩,
          hEq ▸ (by cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩)⟩, hne⟩
        exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion₂.mpr ⟨c, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      · intro i s t hs ht u hEq
        have hsh := B.hΦ_sheetF i s t hs ht
        have hball : B.φ_F i (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
          B.hφF_ball i ⟨WithLp.toLp 2 ![s, t], ⟨by simpa using hs, by simpa using ht⟩, rfl⟩
        let v : ClosedD2 := ⟨B.φ_F i (WithLp.toLp 2 ![s, t]),
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
        have hcore : B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
            (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v := by
          rw [hsh]
          exact (sub24_baseCap0 outCaps (B.baseIdx i)).disc.extMap_eq
            (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hcore] at hEq
        cases d with
        | inl k =>
          by_cases hbi : B.baseIdx i = (k, false)
          · have hcl := B.hF_strip_clean i (k, false) u s t hs ht (hEq.trans hcore.symm)
            refine hrbad_ge u.1 (Or.inl (Or.inr ?_))
            refine Set.mem_iUnion₂.mpr ⟨i, hbi, WithLp.toLp 2 ![s, t],
              ⟨by simpa using hs, by simpa using ht⟩, hcl.2.symm⟩
          · have hne : (Sum.inl k : CapIdx) ≠ Sum.inl (B.baseIdx i).1 ∨ (B.baseIdx i).2 = true := by
              rcases h : B.baseIdx i with ⟨m, b⟩
              cases b
              · left; intro heq; apply hbi; rw [h]; cases heq; rfl
              · right; rfl
            have hαF : B.baseIdx i ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v,
              (sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨v, rfl⟩,
              hEq ▸ (sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩⟩, hne⟩
            exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
              (Set.mem_iUnion₂.mpr ⟨B.baseIdx i, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
        | inr c =>
          have hαF : B.baseIdx i ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v,
            (sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨v, rfl⟩,
            hEq ▸ (C0.C_par c).disc.range_core_subset ⟨u, rfl⟩⟩, Or.inl (by simp)⟩
          exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion₂.mpr ⟨B.baseIdx i, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      · intro i t s hs ht u hEq
        have hsh := B.hΦ_sheetG i t s hs ht
        have hball : B.φ_G i (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
          B.hφG_ball i ⟨WithLp.toLp 2 ![t, s], ⟨by simpa using ht, by simpa using hs⟩, rfl⟩
        let v : ClosedD2 := ⟨B.φ_G i (WithLp.toLp 2 ![t, s]),
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
        have hcore : B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
            (C0.C_par (B.parIdx i)).disc.core v := by
          rw [hsh]
          exact (C0.C_par (B.parIdx i)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hcore] at hEq
        cases d with
        | inl k =>
          have hcF : B.parIdx i ∈ F_par := ⟨⟨(C0.C_par (B.parIdx i)).disc.core v,
            (C0.C_par (B.parIdx i)).disc.range_core_subset ⟨v, rfl⟩,
            hEq ▸ (sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩⟩, by simp⟩
          exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion₂.mpr ⟨B.parIdx i, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
        | inr c =>
          by_cases hpi : B.parIdx i = c
          · have hcl := B.hG_strip_clean_global i c u t s hs ht (hEq.trans hcore.symm)
            refine hrbad_ge u.1 (Or.inl (Or.inr ?_))
            refine Set.mem_iUnion₂.mpr ⟨i, hpi, WithLp.toLp 2 ![t, s],
              ⟨by simpa using ht, by simpa using hs⟩, hcl.2.symm⟩
          · have hcF : B.parIdx i ∈ F_par := ⟨⟨(C0.C_par (B.parIdx i)).disc.core v,
              (C0.C_par (B.parIdx i)).disc.range_core_subset ⟨v, rfl⟩,
              hEq ▸ (C0.C_par c).disc.range_core_subset ⟨u, rfl⟩⟩, fun h => hpi (Sum.inr.inj h).symm⟩
            exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion₂.mpr ⟨B.parIdx i, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      · intro i p hp u hEq
        have hi_meet : ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
            capRange d).Nonempty := by
          refine ⟨(SD.W i).wCore p, ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (SD.W i).hrW_pos _
              ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ?_⟩
          rw [hEq]; cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩
        have hu_Wh : u.1 ∈ S_Whits := Set.mem_iUnion₂.mpr ⟨i, hi_meet, (p, u), ⟨hp, hEq⟩, rfl⟩
        exact ⟨fun hlt => hrbad_ge u.1 (Or.inr ⟨hu_Wh, mem_ball_zero_iff.mpr hlt⟩),
          fun hge => (hrmax0_ge u.1 ⟨hu_Wh, hge⟩).trans (le_max_right _ _)⟩
    choose r_bad r_max hrbad0 hrbad_lt hrmax_ge hrmax_lt
      hDP_bad hCrossM0_bad hCrossPar_bad hStripF_bad hStripG_bad hWhit_rads using hExists_rads
  ))

end Poincare4DModern.Core
