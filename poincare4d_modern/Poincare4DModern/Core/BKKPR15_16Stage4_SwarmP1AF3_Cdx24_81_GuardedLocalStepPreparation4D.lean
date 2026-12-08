import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_86_ReferenceArcCertificate4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical
open private sub24_e2p_wCore_on_lower_bdry sub24_e2p_wCore_on_upper_bdry
  sub24_e2p_pairCast sub24_e2p_pairCastSgn sub24_e2p_add_two_inv_old
  sub24_e2p_add_two_inv_p1 sub24_e2p_add_two_inv_p2
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1A_StepE2ParamStep4D

/-! Tactic fragment of the native Sub24_05D1A single-hit transition.
The only changed geometric operation is the guarded local move from Cdx24_74.
The surrounding local-radius, finite-bad-set, and cap-strip estimates are unchanged.
Fragments share explicit local names to keep each source module bounded. -/
set_option hygiene false in
macro "cdx24_guarded_prepare1" : tactic => `(tactic| (
    classical
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    set i₀ : B.Idx := h₀.1.1
    set α₀ : Sub24BaseCapIdx Qv := h₀.1.2.1
    set p₀ : Euc 2 := h₀.1.2.2.1
    set v₀ : ClosedD2 := h₀.1.2.2.2
    have hp₀ : p₀ ∈ parabLensInt2D := h₀.2.1
    have hEq₀_M0 : (D.W i₀).wCore p₀ = (sub24_baseCap0 outCaps α₀).disc.core v₀ := h₀.2.2
    have hW_lf : LocallyFinite fun i : B.Idx => (D.W i).wCore '' parabLens2D :=
      B.hShell920_lf.subset fun i _ ⟨p, hp, hEq⟩ =>
        hEq ▸ D.hW_shell i _ (v6attack_wCore_mem_thickening (D.W i) hp)
    have hMcap_lf : LocallyFinite fun α : Sub24BaseCapIdx Qv => Set.range (St.M_cap α).disc.framing := by
      have hCh_fin : {α : Sub24BaseCapIdx Qv | ∃ h : Sub24E2PHitIdx D, e h < n ∧ h.1.2.1 = α}.Finite := by
        let S_lt : Set (Sub24E2PHitIdx D) := e ⁻¹' Set.Iio n
        have hS_fin : S_lt.Finite := (Set.finite_Iio n).preimage e.injective.injOn
        exact (hS_fin.image fun h => h.1.2.1).subset fun α ⟨h, hh, hα⟩ => ⟨h, hh, hα⟩
      intro x
      obtain ⟨U, hUx, hU0⟩ := C0.hM0_lf x
      refine ⟨U, hUx, (hU0.union hCh_fin).subset fun α hα => ?_⟩
      by_cases hch : ∃ h : Sub24E2PHitIdx D, e h < n ∧ h.1.2.1 = α
      · exact Or.inr hch
      · push Not at hch
        change (Set.range (St.M_cap α).disc.framing ∩ U).Nonempty at hα
        rw [St.hUnchanged α hch] at hα; exact Or.inl hα
    -- Step 1: Choose `a_th ∈ (‖v₀‖, 1/2)` and `r_u0 > 0` avoiding boundary, `P_keep`, old hits, other W-hits, and local non-injectivity!
    have hv₀_half : ‖(v₀ : Euc 2)‖ < 1 / 2 := D.hM0_hit_inner i₀ α₀ p₀ v₀ hp₀ hEq₀_M0
    let a_th : ℝ := (‖(v₀ : Euc 2)‖ + 1 / 2) / 2
    have ha0 : 0 < a_th := by dsimp [a_th]; linarith [norm_nonneg (v₀ : Euc 2)]
    have ha_lt : a_th < 1 / 2 := by dsimp [a_th]; linarith
    have hv₀_a : ‖(v₀ : Euc 2)‖ < a_th := by dsimp [a_th]; linarith
    obtain ⟨r_loc, hrloc0, hrloc_eq⟩ := St.hRem_same h₀ (le_of_eq he₀.symm)
    have hEq₀ : (D.W i₀).wCore p₀ = discCoreMap4D (St.M_cap α₀).disc v₀.1 := by
      rw [discCoreMap4D_eq_core, hrloc_eq v₀ (Metric.mem_ball_self hrloc0)]; exact hEq₀_M0
    have htr₀ : IsManifoldTransverseAt 4 (D.W i₀).wCore (discCoreMap4D (St.M_cap α₀).disc) p₀ v₀.1 := by
      have hEv : discCoreMap4D (St.M_cap α₀).disc =ᶠ[𝓝 v₀.1] discCoreMap4D (sub24_baseCap0 outCaps α₀).disc := by
        have hopen : IsOpen (Metric.ball v₀.1 r_loc ∩ OpenD2) := Metric.isOpen_ball.inter Metric.isOpen_ball
        have hmem : v₀.1 ∈ Metric.ball v₀.1 r_loc ∩ OpenD2 :=
          ⟨Metric.mem_ball_self hrloc0, mem_ball_zero_iff.mpr (hv₀_half.trans (by norm_num))⟩
        filter_upwards [hopen.mem_nhds hmem] with u hu
        let uc : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu.2⟩
        rw [discCoreMap4D_eq_core _ uc, discCoreMap4D_eq_core _ uc]
        exact hrloc_eq uc hu.1
      intro hE
      have hbase := D.hTr_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 (by rw [discCoreMap4D_eq_core]; exact hEq₀_M0)
      have hev_c : (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (St.M_cap α₀).disc) =ᶠ[𝓝 v₀.1]
          (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (sub24_baseCap0 outCaps α₀).disc) :=
        hEv.fun_comp _
      change LinearMap.range (fderiv ℝ (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ (D.W i₀).wCore) p₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (St.M_cap α₀).disc) v₀.1).toLinearMap = ⊤
      rw [hev_c.fderiv_eq]; exact hbase
    -- Local injectivity of `(St.M_cap α₀).disc.core` around `v₀`:
    have hLocInj : ∃ r_inj : ℝ, 0 < r_inj ∧ Set.InjOn (St.M_cap α₀).disc.core
        {v : ClosedD2 | v.1 ∈ Metric.ball v₀.1 r_inj} := by
      let pH : StandardHandle := (v₀, ⟨0, mem_closedBall_self zero_le_one⟩)
      obtain ⟨U, hUp, hU_inj⟩ := (St.M_cap α₀).disc.locally_injective pH
      obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhds_iff.mp hUp
      refine ⟨ε, hε0, fun v₁ hv₁ v₂ hv₂ hEq => ?_⟩
      have hm : ∀ v : ClosedD2, v.1 ∈ Metric.ball v₀.1 ε →
          (v, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U := fun v hv =>
        hε_sub (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Subtype.dist_eq] using Metric.mem_ball.mp hv, by simpa [pH] using hε0⟩)
      exact congrArg Prod.fst (hU_inj (hm v₁ hv₁) (hm v₂ hv₂) hEq)
    obtain ⟨r_inj, hrinj0, hrinj⟩ := hLocInj
    -- Protected strip `P_keep α₀` (compact, avoids `v₀.1`):
    let P_keep : Set (Euc 2) :=
      ⋃ j : {j : B.Idx // B.baseIdx j = α₀}, B.φ_F j.1 '' {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1}
    have hPkeep_cl : IsClosed P_keep := by
      have : Finite {j : B.Idx // B.baseIdx j = α₀} := (B.hIB_fin α₀).to_subtype
      refine isClosed_iUnion_of_finite fun j => ?_
      have hcl : IsClosed {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1} :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hsub : {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1} ⊆
          Metric.closedBall (0 : Euc 2) ((1 + δ_s j.1) + δ_s j.1) := fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (q 0) ^ 2 ≤ (1 + δ_s j.1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), hδs_pos j.1]) hq.1
        have h2 : (q 1) ^ 2 ≤ (δ_s j.1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), hδs_pos j.1]) hq.2
        nlinarith [norm_nonneg q, hδs_pos j.1]
      exact (((isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hsub).image (B.φ_F j.1).continuous).isClosed
    have hv₀_not_Pkeep : v₀.1 ∉ P_keep := by
      rintro hv; rcases Set.mem_iUnion.mp hv with ⟨⟨j, hja⟩, q, hq, hqv⟩
      have hqv' : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
      have hF1 := D.hF_eq j (q 0) (q 1) (hq.1.trans (by linarith [hδs_rtop j])) (hq.2.trans (hδs_rtop j))
      have hF2 := B.hΦ_sheetF j (q 0) (q 1) (hq.1.trans (by linarith [hδs_str j])) (hq.2.trans (hδs_str j))
      rw [← hqv', hqv, discCoreMap4D_eq_core] at hF2
      have hM0_eq : (sub24_baseCap0 outCaps (B.baseIdx j)).disc.core v₀ = (sub24_baseCap0 outCaps α₀).disc.core v₀ := by rw [hja]
      exact hF_clr i₀ j p₀ hp₀ (q 0) (q 1) hq.1 hq.2 (hEq₀_M0.trans (hM0_eq.symm.trans (hF2.symm.trans hF1.symm)))
    -- Finite bad points on `α₀` (existing hits + other hits with `D.W i₀` + other `HitIdx` on `α₀`):
    have hβ_meet_fin : {β : Sub24BaseCapIdx Qv |
        (Set.range (St.M_cap α₀).disc.core ∩ Set.range (St.M_cap β).disc.core).Nonempty}.Finite :=
      ((hMcap_lf.subset fun β => (St.M_cap β).disc.range_core_subset).finite_nonempty_inter_compact
        (isCompact_range (St.M_cap α₀).disc.core.continuous)).subset fun β ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    let U_old : Set (Euc 2) := {u : Euc 2 | ∃ v : ClosedD2, v.1 = u ∧
      ∃ β : Sub24BaseCapIdx Qv, ∃ w : ClosedD2, (α₀, v) ≠ (β, w) ∧
        (St.M_cap α₀).disc.core v = (St.M_cap β).disc.core w}
    have hUold_fin : U_old.Finite := by
      refine (hβ_meet_fin.biUnion fun β _ => (St.pair α₀ β).finite.image (fun p => p.1.1)).subset ?_
      rintro u ⟨v, rfl, β, w, hne, hEq⟩
      exact Set.mem_biUnion ⟨(St.M_cap α₀).disc.core v, ⟨v, rfl⟩, ⟨w, hEq.symm⟩⟩ ⟨(v, w), ⟨hne, hEq⟩, rfl⟩
    have hv₀_not_Uold : v₀.1 ∉ U_old := by
      rintro ⟨v, hv1, β, w, hne, hEq⟩
      have hv : v = v₀ := Subtype.ext hv1
      subst hv
      have hM0_v0 : (St.M_cap α₀).disc.core v₀ = (D.W i₀).wCore p₀ := by
        rw [hrloc_eq v₀ (Metric.mem_ball_self hrloc0)]; exact hEq₀_M0.symm
      have hβ_w : (St.M_cap β).disc.core w = (D.W i₀).wCore p₀ := hEq.symm.trans hM0_v0
      have hβ_M0 : (St.M_cap β).disc.core w = (sub24_baseCap0 outCaps β).disc.core w := by
        rcases St.hMov β w with h | ⟨_, hnoW⟩
        · exact h
        · exact absurd ⟨p₀, ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩, hβ_w.symm⟩ (hnoW i₀)
      by_cases hβα : β = α₀
      · subst hβα
        have hw : w = v₀ := D.hNoDP_M0_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 w (hβ_M0.symm.trans hβ_w)
        exact hne (by rw [hw])
      · exact D.hNoCross_M0_M0 i₀ α₀ β (Ne.symm hβα) p₀ v₀ hp₀ hEq₀_M0 ⟨w, hβ_M0.symm.trans hβ_w⟩
    have hI_meet_α₀ : {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩
        Set.range (sub24_baseCap0 outCaps α₀).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact (isCompact_range (sub24_baseCap0 outCaps α₀).disc.core.continuous)
    let U_otherW : Set (Euc 2) := {u : Euc 2 | u ≠ v₀.1 ∧
      ∃ i : B.Idx, ∃ p ∈ parabLensInt2D, ∃ v : ClosedD2, v.1 = u ∧
        (D.W i).wCore p = (sub24_baseCap0 outCaps α₀).disc.core v}
    have hUotherW_fin : U_otherW.Finite := by
      refine (hI_meet_α₀.biUnion fun i _ => (D.hFin_M0 i α₀).image (fun pv => pv.2.1)).subset ?_
      rintro u ⟨_, i, p, hp, v, rfl, hEq⟩
      exact Set.mem_biUnion ⟨(D.W i).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨v, hEq.symm⟩⟩
        ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
    let BadU : Set (Euc 2) := {u : Euc 2 | a_th ≤ ‖u‖} ∪ P_keep ∪ U_old ∪ U_otherW
    have hBadU_cl : IsClosed BadU :=
      (((isClosed_le continuous_const continuous_norm).union hPkeep_cl).union hUold_fin.isClosed).union
        hUotherW_fin.isClosed
    have hv₀_not_BadU : v₀.1 ∉ BadU := by
      rintro (((h1 | h2) | h3) | h4)
      · change a_th ≤ ‖(v₀ : Euc 2)‖ at h1; linarith
      · exact hv₀_not_Pkeep h2
      · exact hv₀_not_Uold h3
      · exact h4.1 rfl
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hBadU_cl.isOpen_compl v₀.1 hv₀_not_BadU
    let r_u0 : ℝ := min (r_b / 4) (min (r_loc / 4) (r_inj / 4))
    have hru0 : 0 < r_u0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hBall2_notBad : ∀ u ∈ Metric.closedBall v₀.1 (2 * r_u0), u ∉ BadU := fun u hu =>
      hrb_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
        (by have := min_le_left (r_b / 4) (min (r_loc / 4) (r_inj / 4)); linarith)))
    have hBall2_loc : Metric.closedBall v₀.1 (2 * r_u0) ⊆ Metric.ball v₀.1 r_loc := fun u hu =>
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
        (by have := (min_le_right (r_b / 4) _).trans (min_le_left (r_loc / 4) (r_inj / 4)); linarith))
    have hBall2_inj : Metric.closedBall v₀.1 (2 * r_u0) ⊆ Metric.ball v₀.1 r_inj := fun u hu =>
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
        (by have := (min_le_right (r_b / 4) _).trans (min_le_right (r_loc / 4) (r_inj / 4)); linarith))
    have hBall2_a : ∀ u ∈ Metric.closedBall v₀.1 (2 * r_u0), ‖u‖ < a_th := fun u hu =>
      lt_of_not_ge fun hge => hBall2_notBad u hu (Or.inl (Or.inl (Or.inl hge)))
    have hBall2_open : Metric.closedBall v₀.1 (2 * r_u0) ⊆ OpenD2 := fun u hu =>
      mem_ball_zero_iff.mpr ((hBall2_a u hu).trans (ha_lt.trans (by norm_num)))
    -- Helper: any `M_cap β` hitting `D.W i₀` on `parabLensBdry2D` is on the `φ_F i₀` arc!
    have hW_bdry_Mcap : ∀ (β : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
        p ∈ parabLensBdry2D → (St.M_cap β).disc.core v = (D.W i₀).wCore p →
          p 1 = p 0 ^ 2 - 1 ∧ β = B.baseIdx i₀ ∧ v.1 = B.φ_F i₀ (WithLp.toLp 2 ![p 0, 0]) := by
      intro β p v hp hEq
      have hM0_eq : (St.M_cap β).disc.core v = (sub24_baseCap0 outCaps β).disc.core v := by
        rcases St.hMov β v with h | ⟨_, hnoW⟩
        · exact h
        · have hpL : p ∈ parabLens2D := by
            have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hp.1]
            rcases hp.2 with h1 | h1 <;> exact ⟨hp.1, by linarith, by linarith⟩
          exact absurd ⟨p, hpL, hEq.symm⟩ (hnoW i₀)
      have hlo : p 1 = p 0 ^ 2 - 1 := by
        rcases hp.2 with hlo | hhi
        · exact hlo
        · by_cases hlt : |p 0| < 1
          · rw [sub24_e2p_wCore_on_upper_bdry (D.W i₀) hp.1 hhi,
                D.hG_eq i₀ 0 (p 0) (by linarith [(D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hEq
            exact absurd (hM0_eq.symm.trans hEq) (B.hG_arc_off_B i₀ β v (p 0) hlt)
          · have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
            have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, hab]; norm_num
            linarith
      rw [sub24_e2p_wCore_on_lower_bdry (D.W i₀) hp.1 hlo,
          D.hF_eq i₀ (p 0) 0 (by linarith [hp.1, (D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hEq
      obtain ⟨hβ, hv⟩ := B.hF_strip_clean i₀ β v (p 0) 0 (by linarith [hp.1, B.hδs0 i₀])
        (by simp [(B.hδs0 i₀).le]) (hM0_eq.symm.trans hEq)
      exact ⟨hlo, hβ, hv⟩
    have hSrcClean : ∀ u ∈ Metric.closedBall v₀.1 r_u0, ∀ p ∈ parabLens2D,
        discCoreMap4D (St.M_cap α₀).disc u = (D.W i₀).wCore p → u = v₀.1 := by
      intro u hu p hp hEq
      have hu2 : u ∈ Metric.closedBall v₀.1 (2 * r_u0) := Metric.closedBall_subset_closedBall (by linarith) hu
      let uc : ClosedD2 := ⟨u, Metric.ball_subset_closedBall (hBall2_open hu2)⟩
      rw [discCoreMap4D_eq_core _ uc] at hEq
      by_cases hpint : p ∈ parabLensInt2D
      · rw [hrloc_eq uc (hBall2_loc hu2)] at hEq
        by_contra hne
        exact hBall2_notBad u hu2 (Or.inr ⟨hne, i₀, p, hpint, uc, rfl, hEq.symm⟩)
      · have hp_bdry : p ∈ parabLensBdry2D := by
          refine ⟨hp.1, ?_⟩
          by_contra hnb; push Not at hnb
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
          have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
          have h0sq : p 0 ^ 2 < 1 := by linarith
          exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
        obtain ⟨_, hα_eq, hu_eq⟩ := hW_bdry_Mcap α₀ p uc hp_bdry hEq
        have hu_Pk : u ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hα_eq.symm⟩, WithLp.toLp 2 ![p 0, 0],
          ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [(hδs_pos i₀).le]⟩, hu_eq.symm⟩
        exact absurd (Or.inl (Or.inl (Or.inr hu_Pk))) (hBall2_notBad u hu2)
  ))

set_option hygiene false in
macro "cdx24_guarded_prepare2" : tactic => `(tactic| (
    -- Step 2: Build `K_avoid` and finite `Z_W` for `D.W i₀`!
    let OpenStripF : Set (Euc 2) := B.φ_F i₀ '' {q : Euc 2 | |q 0| < 1 + δ_s i₀ ∧ |q 1| < δ_s i₀}
    have hOpenStripF : IsOpen OpenStripF :=
      (B.φ_F i₀).isOpenMap _
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
    let K_Wother : Set M := ⋃ j : {j : B.Idx // j ≠ i₀}, (D.W j.1).wCore '' parabLens2D
    have hKWother_cl : IsClosed K_Wother :=
      (hW_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
        (v6attack_wCore_isCompact (D.W j.1)).isClosed
    let K_capOther : Set M :=
      ⋃ β : {β : Sub24BaseCapIdx Qv // β ≠ α₀ ∧ β ≠ B.baseIdx i₀}, Set.range (St.M_cap β.1).disc.core
    have hKcapOther_cl : IsClosed K_capOther :=
      ((hMcap_lf.subset fun β => (St.M_cap β).disc.range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun β =>
          (isCompact_range (St.M_cap β.1).disc.core.continuous).isClosed
    let S_α₀_out : Set ClosedD2 :=
      {v : ClosedD2 | v.1 ∉ Metric.ball v₀.1 r_u0 ∧ (α₀ = B.baseIdx i₀ → v.1 ∉ OpenStripF)}
    have hSα₀_cl : IsClosed S_α₀_out :=
      (Metric.isOpen_ball.isClosed_compl.preimage continuous_subtype_val).inter (by
        by_cases h : α₀ = B.baseIdx i₀
        · simp only [h, true_imp_iff]; exact hOpenStripF.isClosed_compl.preimage continuous_subtype_val
        · simp only [h, false_imp_iff]; exact isClosed_univ)
    let K_α₀_out : Set M := (St.M_cap α₀).disc.core '' S_α₀_out
    have hKα₀_cl : IsClosed K_α₀_out := (hSα₀_cl.isCompact.image (St.M_cap α₀).disc.core.continuous).isClosed
    let S_bot_out : Set ClosedD2 := {v : ClosedD2 | v.1 ∉ OpenStripF}
    have hSbot_cl : IsClosed S_bot_out := hOpenStripF.isClosed_compl.preimage continuous_subtype_val
    let K_bot_out : Set M :=
      if α₀ = B.baseIdx i₀ then ∅ else (St.M_cap (B.baseIdx i₀)).disc.core '' S_bot_out
    have hKbot_cl : IsClosed K_bot_out := by
      dsimp only [K_bot_out]; split_ifs
      · exact isClosed_empty
      · exact (hSbot_cl.isCompact.image (St.M_cap (B.baseIdx i₀)).disc.core.continuous).isClosed
    let K_avoid : Set M :=
      sub24E2PStaticObs Qv hLift outCaps S1 Z_slab C0 K_par ∪ K_Wother ∪ K_capOther ∪ K_α₀_out ∪ K_bot_out
    have hKavoid_cl : IsClosed K_avoid :=
      ((((sub24_e2p_staticObs_isClosed Qv hLift hFull outCaps S1 Z_slab C0 hKpar_cl).union hKWother_cl).union
        hKcapOther_cl).union hKα₀_cl).union hKbot_cl
    let Z_W : Set (Euc 2) :=
      {p ∈ parabLens2D | ∃ l : Qv.Q.S.κ, (D.W i₀).wCore p ∈ Set.range (Qv.Q.S.whitney l).core} ∪
      {p ∈ parabLensInt2D | ∃ c : Sub24ParCapIdx S1, ∃ u : ClosedD2, (D.W i₀).wCore p = (C0.C_par c).disc.core u} ∪
      {p ∈ parabLens2D | ∃ j : B.Idx, j ≠ i₀ ∧ (D.W i₀).wCore p ∈ (D.W j).wCore '' parabLens2D} ∪
      {p ∈ parabLensInt2D | p ≠ p₀ ∧ ∃ β : Sub24BaseCapIdx Qv, ∃ v : ClosedD2,
        (D.W i₀).wCore p = (sub24_baseCap0 outCaps β).disc.core v}
    have hZW_fin : Z_W.Finite := by
      have hL_fin : {l : Qv.Q.S.κ | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (Qv.Q.S.whitney l).core).Nonempty}.Finite :=
        ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).finite_nonempty_inter_compact
          (v6attack_wCore_isCompact (D.W i₀))).subset fun l ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
      have hZ1 : {p ∈ parabLens2D | ∃ l : Qv.Q.S.κ, (D.W i₀).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite :=
        (hL_fin.biUnion fun l _ => D.hFin_whit i₀ l).subset fun p ⟨hp, l, hl⟩ =>
          Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, hp, rfl⟩, hl⟩ ⟨hp, hl⟩
      have hC_fin : {c : Sub24ParCapIdx S1 | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (C0.C_par c).disc.core).Nonempty}.Finite :=
        ((C0.hCpar_lf.subset fun c => (C0.C_par c).disc.range_core_subset).finite_nonempty_inter_compact
          (v6attack_wCore_isCompact (D.W i₀))).subset fun c ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
      have hZ2 : {p ∈ parabLensInt2D | ∃ c : Sub24ParCapIdx S1, ∃ u : ClosedD2, (D.W i₀).wCore p = (C0.C_par c).disc.core u}.Finite :=
        (hC_fin.biUnion fun c _ => (D.hFin_par i₀ c).image Prod.fst).subset fun p ⟨hp, c, u, hEq⟩ =>
          Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨u, hEq.symm⟩⟩
            ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
      have hJ_fin : {j : B.Idx | ((D.W i₀).wCore '' parabLens2D ∩ (D.W j).wCore '' parabLens2D).Nonempty}.Finite :=
        (hW_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (D.W i₀))).subset fun j ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
      have hZ3 : {p ∈ parabLens2D | ∃ j : B.Idx, j ≠ i₀ ∧ (D.W i₀).wCore p ∈ (D.W j).wCore '' parabLens2D}.Finite := by
        let T : B.Idx → Set (Euc 2) := fun j =>
          if i₀ ≠ j then Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
            (D.W i₀).wCore pq.1 = (D.W j).wCore pq.2} else ∅
        refine (hJ_fin.biUnion (t := T) fun j _ => by
          dsimp only [T]; split_ifs with hne
          · exact (D.hFin_cross i₀ j hne).image Prod.fst
          · exact Set.finite_empty).subset ?_
        rintro p ⟨hp, j, hji, q, hq, hEq⟩
        refine Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, hp, rfl⟩, ⟨q, hq, hEq⟩⟩ ?_
        dsimp only [T]; rw [ite_eq_left hji.symm]
        exact ⟨(p, q), ⟨hp, hq, hEq.symm⟩, rfl⟩
      have hB_fin : {β : Sub24BaseCapIdx Qv | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (sub24_baseCap0 outCaps β).disc.core).Nonempty}.Finite :=
        ((C0.hM0_lf.subset fun β => (sub24_baseCap0 outCaps β).disc.range_core_subset).finite_nonempty_inter_compact
          (v6attack_wCore_isCompact (D.W i₀))).subset fun β ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
      have hZ4 : {p ∈ parabLensInt2D | p ≠ p₀ ∧ ∃ β : Sub24BaseCapIdx Qv, ∃ v : ClosedD2,
          (D.W i₀).wCore p = (sub24_baseCap0 outCaps β).disc.core v}.Finite :=
        (hB_fin.biUnion fun β _ => (D.hFin_M0 i₀ β).image Prod.fst).subset fun p ⟨hp, _, β, v, hEq⟩ =>
          Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨v, hEq.symm⟩⟩
            ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
      exact ((hZ1.union hZ2).union hZ3).union hZ4
    have hp₀_not_ZW : p₀ ∉ Z_W := by
      rintro (((⟨_, l, hl⟩ | ⟨_, c, u, hu⟩) | ⟨_, j, hji, hj⟩) | ⟨_, hne, _⟩)
      · exact Set.disjoint_left.mp (s24c_baseCap0_disj_whitney outCaps α₀ l)
          ((sub24_baseCap0 outCaps α₀).disc.range_core_subset ⟨v₀, hEq₀_M0.symm⟩) hl
      · exact D.hNoPar_M0 i₀ α₀ c p₀ v₀ hp₀ hEq₀_M0 ⟨u, hu.symm⟩
      · exact D.hNoM0_cross i₀ j hji.symm α₀ p₀ v₀ hp₀ hEq₀_M0 hj
      · exact hne rfl
    have hKdisj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (D.W i₀).wCore p ∈ K_avoid → p ∈ Z_W := by
      intro p hp hlt hmem
      have hCapHit : ∀ (β : Sub24BaseCapIdx Qv) (v : ClosedD2),
          (St.M_cap β).disc.core v = (D.W i₀).wCore p →
          (p ∈ parabLensInt2D ∧ (St.M_cap β).disc.core v = (sub24_baseCap0 outCaps β).disc.core v) ∨
          (p 1 = p 0 ^ 2 - 1 ∧ β = B.baseIdx i₀ ∧ v.1 = B.φ_F i₀ (WithLp.toLp 2 ![p 0, 0])) := by
        intro β v hEq
        by_cases hpint : p ∈ parabLensInt2D
        · left; refine ⟨hpint, ?_⟩
          rcases St.hMov β v with h | ⟨_, hnoW⟩
          · exact h
          · exact absurd ⟨p, hp, hEq.symm⟩ (hnoW i₀)
        · right
          have hp_bdry : p ∈ parabLensBdry2D := by
            refine ⟨hp.1, ?_⟩
            by_contra hnb; push Not at hnb
            have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
            have h0sq : p 0 ^ 2 < 1 := by linarith
            exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
          exact hW_bdry_Mcap β p v hp_bdry hEq
      rcases hmem with ((((hSt | hWo) | hCo) | hAout) | hBout)
      · rcases hSt with (hObs | hWh) | hPar
        · exact absurd hObs (Set.disjoint_left.mp (D.W i₀).disj_K (v6attack_wCore_mem_thickening (D.W i₀) hp))
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Or.inl (Or.inl (Or.inl ⟨hp, l, hl⟩))
        · rcases Set.mem_iUnion.mp hPar with ⟨c, u, hu⟩
          by_cases hpint : p ∈ parabLensInt2D
          · exact Or.inl (Or.inl (Or.inr ⟨hpint, c, u, hu.symm⟩))
          · have hlo : p 1 = p 0 ^ 2 - 1 := by
              by_contra hne
              have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hne)
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
            have hp0_lt : |p 0| < 1 := by
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            rw [sub24_e2p_wCore_on_lower_bdry (D.W i₀) hp.1 hlo,
                D.hF_eq i₀ (p 0) 0 (by linarith [hp.1, (D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hu
            exact absurd hu (B.hF_arc_off_T i₀ c u (p 0) hp0_lt)
      · rcases Set.mem_iUnion.mp hWo with ⟨⟨j, hji⟩, hj⟩
        exact Or.inl (Or.inr ⟨hp, j, hji, hj⟩)
      · rcases Set.mem_iUnion.mp hCo with ⟨⟨β, hβα, hβb⟩, v, hv⟩
        rcases hCapHit β v hv with ⟨hpint, hM0⟩ | ⟨_, hβeq, _⟩
        · refine Or.inr ⟨hpint, ?_, β, v, (hM0.symm.trans hv).symm⟩
          intro hp0; subst hp0
          exact D.hNoCross_M0_M0 i₀ α₀ β hβα.symm p₀ v₀ hp₀ hEq₀_M0 ⟨v, hM0.symm.trans hv⟩
        · exact absurd hβeq hβb
      · rcases hAout with ⟨v, hv_out, hv⟩
        rcases hCapHit α₀ v hv with ⟨hpint, hM0⟩ | ⟨_, hαeq, hv_eq⟩
        · refine Or.inr ⟨hpint, ?_, α₀, v, (hM0.symm.trans hv).symm⟩
          intro hp0; subst hp0
          have hv_v0 : v = v₀ := D.hNoDP_M0_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 v (hM0.symm.trans hv)
          exact hv_out.1 (by rw [hv_v0]; exact Metric.mem_ball_self hru0)
        · exact False.elim (hv_out.2 hαeq ⟨WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [hδs_pos i₀]⟩, hv_eq.symm⟩)
      · dsimp only [K_bot_out] at hBout
        split_ifs at hBout with hαb
        · exact False.elim hBout
        · rcases hBout with ⟨v, hv_out, hv⟩
          rcases hCapHit (B.baseIdx i₀) v hv with ⟨hpint, hM0⟩ | ⟨_, _, hv_eq⟩
          · refine Or.inr ⟨hpint, ?_, B.baseIdx i₀, v, (hM0.symm.trans hv).symm⟩
            intro hp0; subst hp0
            exact D.hNoCross_M0_M0 i₀ α₀ (B.baseIdx i₀) hαb p₀ v₀ hp₀ hEq₀_M0 ⟨v, hM0.symm.trans hv⟩
          · exact False.elim (hv_out ⟨WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [hδs_pos i₀]⟩, hv_eq.symm⟩)
    -- Step 3: Execute paired filled Fig. 15.9 push-off (`S24C_05A2`) + `SmoothCap4D` wrapper (`S24C_05B1A`)!
    have hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_s i₀ → |q 1| ≤ δ_s i₀ →
        discCoreMap4D (St.M_cap (B.baseIdx i₀)).disc (B.φ_F i₀ q) = D.Φ' i₀ (parabSheetF q) := fun q hq0 hq1 => by
      have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
      have hmem_F : B.φ_F i₀ q ∈ B.φ_F i₀ '' {w : Euc 2 | |w 0| ≤ 1 + δ_s i₀ ∧ |w 1| ≤ δ_s i₀} :=
        ⟨q, ⟨hq0, hq1⟩, rfl⟩
      let vc : ClosedD2 := ⟨B.φ_F i₀ q, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (B.hφF_ball i₀ ⟨q, ⟨hq0.trans (by linarith [hδs_str i₀]), hq1.trans (hδs_str i₀)⟩, rfl⟩))⟩
      rw [discCoreMap4D_eq_core _ vc, St.hKeep i₀ vc hmem_F, ← discCoreMap4D_eq_core _ vc, hqv,
          D.hF_eq i₀ (q 0) (q 1) (hq0.trans (by linarith [hδs_rtop i₀])) (hq1.trans (hδs_rtop i₀))]
      change discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx i₀)).disc (B.φ_F i₀ q) = _
      rw [hqv]
      exact (B.hΦ_sheetF i₀ (q 0) (q 1) (hq0.trans (by linarith [hδs_str i₀])) (hq1.trans (hδs_str i₀))).symm
    have hKD_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') := Qv.Q.S.isClosed_obstacleW
    have hv0_sub_st1 : v0Stage4Obs Qv ⊆ s24cStage1Obs Qv hLift S1 K_par :=
      Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    have hKD_disj_W : ∀ p ∈ parabLens2D, (D.W i₀).wCore p ∈ stage3WhitneyObstacle P Qv.Q.S.F' → p ∈ Z_W := fun p hp hK =>
      absurd (hv0_sub_st1 (Or.inl (Or.inl (Or.inl hK))))
        (Set.disjoint_left.mp (D.W i₀).disj_K (v6attack_wCore_mem_thickening (D.W i₀) hp))
    let W_nar : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
        (s24cStage1Obs Qv hLift S1 K_par) (D.ρ' i₀) (D.Φ' i₀) :=
      { (D.W i₀) with
        r_top := 8 * δ_s i₀
        hrtop_pos := by linarith [hδs_pos i₀]
        hrtop_le := (by linarith [hδs_rtop i₀] : 8 * δ_s i₀ ≤ (D.W i₀).r_top).trans (D.W i₀).hrtop_le
        hrtop_lt := lt_of_le_of_lt (by linarith [hδs_rtop i₀]) (D.W i₀).hrtop_lt
        eq_topTwist_near_bdry := fun z hz => (D.W i₀).eq_topTwist_near_bdry z
          (Metric.thickening_mono (by linarith [hδs_rtop i₀]) _ hz)
        eq_parabSheetF := fun s t hs ht => (D.W i₀).eq_parabSheetF s t
          (by linarith [hδs_rtop i₀]) (by linarith [hδs_rtop i₀])
        eq_parabSheetG := fun t s hs ht => (D.W i₀).eq_parabSheetG t s
          (by linarith [hδs_rtop i₀]) (by linarith [hδs_rtop i₀]) }
    have hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W_nar.r_top / 8 → |q 1| ≤ W_nar.r_top / 8 →
        W_nar.wCore p = D.Φ' i₀ (parabSheetF q) → p ∈ Z_W := fun p hp q hq0 hq1 hEq => by
      have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
      have h0 : |q 0| ≤ 1 + δ_s i₀ := by change |q 0| ≤ 1 + 8 * δ_s i₀ / 8 at hq0; linarith
      have h1 : |q 1| ≤ δ_s i₀ := by change |q 1| ≤ 8 * δ_s i₀ / 8 at hq1; linarith
      exact absurd (hEq.trans (by rw [← hqv])) (hF_clr i₀ i₀ p hp (q 0) (q 1) h0 h1)
    have hfbot_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (St.M_cap (B.baseIdx i₀)).disc) :=
      (St.M_cap (B.baseIdx i₀)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    let Guard : Set M := if α₀.2 = true then cdx24ExactClosedParGuardUnion Qv else ∅
    have hGuard_cl : IsClosed Guard := by
      dsimp only [Guard]
      split_ifs
      · exact cdx24_exactClosedParGuardUnion_isClosed hFull
      · exact isClosed_empty
    obtain ⟨c_ref,hc_ref,hRef⟩ : ∃ c : ℝ, |p₀ 0+c| < 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          W_nar.wCore (parabGuidingArcDiffeo (p₀ 0) (p₀ 1) c
            (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ Guard := by
      by_cases hb : α₀.2 = true
      · obtain ⟨c,hc,hcG⟩ := hReference hb
        refine ⟨c,hc,fun τ ht => ?_⟩
        change (D.W i₀).wCore (parabGuidingArcDiffeo (p₀ 0) (p₀ 1) c
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ Guard
        have hG_eq : Guard = cdx24ExactClosedParGuardUnion Qv := if_pos hb
        rw [hG_eq]
        exact hcG τ ht
      · exact ⟨0,by simpa using hp₀.1,by simp [Guard,hb]⟩
    have hArc0 : Cdx24Fig159Arc W_nar p₀
        ((K_avoid ∪ stage3WhitneyObstacle P Qv.Q.S.F') ∪ Guard) Set.univ :=
      cdx24_fig159_arc_of_reference_guard W_nar hp₀
        (fun p hp hne hEq => D.hNoDP_W_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 p hp hne hEq)
        hZW_fin hp₀_not_ZW hGuard_cl
        (fun p hp hlt hm => hm.elim (hKdisj_W p hp hlt) (hKD_disj_W p hp))
        hF_disj_W (fun _ _ _ _ => trivial) hc_ref hRef
    have hArc : Cdx24Fig159Arc W_nar p₀
        ((K_avoid ∪ Guard) ∪ stage3WhitneyObstacle P Qv.Q.S.F') Set.univ := by
      simpa only [Set.union_assoc, Set.union_comm Guard] using hArc0
    obtain ⟨r_u, r_f, D_raw, H_disc, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
      hru_pos, hru_le, hrf_pos, hrf_le,
      hKsupp_cpt, _, hKsupp_disj_guarded, hKsupp_W,
      hKsupp_Vfill, _, hVfill_disj_guarded, hVfill_W,
      hD'_Vfill, hHdisc_0, hHdisc_1, hHdisc_out_half, hHdisc_out_K, hHdisc_cases,
      hKsupp_half, hD'_out_half, hD'_out_fram, hD'_cases, hD'_rng, hD'_int, hD'_bij,
      hD'_disj_W, hup_rf, hun_rf, hup_ne, hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
      hqp0, hqn0, _, _, hqp1_s, hqn1_s, hqp_ne,
      hqp_eq, hqn_eq, hqp_K, hqn_K, hsgn_ne, hsgn_opp, huniq_F, hD'_inj_ru⟩ :=
      cdx24_fig159_push_disc_with_fill_of_arc W_nar (D.hρ'0 i₀) (D.hρ'1 i₀) (D.hΦ'_inj i₀) P.orient
        (St.M_cap α₀).disc (St.M_cap α₀).bij_fderiv (B.φ_F i₀) hfbot_sm.continuous (hδs_pos i₀) hfbot_eq
        hKD_cl hp₀
        (fun p hp hne hEq => D.hNoDP_W_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 p hp hne hEq)
        (hv₀_half.trans (by norm_num)) hEq₀ htr₀ (hKavoid_cl.union hGuard_cl)
        isOpen_univ hArc hru0 hBall2_open hSrcClean
    have hKsupp_disj_avoid := hKsupp_disj_guarded.mono_right Set.subset_union_left
    have hVfill_disj_avoid := hVfill_disj_guarded.mono_right Set.subset_union_left
    have hKsupp_guard : Disjoint K_supp Guard :=
      hKsupp_disj_guarded.mono_right Set.subset_union_right
  ))

end Poincare4DModern.Core
