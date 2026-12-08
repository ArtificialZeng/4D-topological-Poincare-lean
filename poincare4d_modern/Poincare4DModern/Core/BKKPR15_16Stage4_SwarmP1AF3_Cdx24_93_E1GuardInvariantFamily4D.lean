import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_92_E1GuardPreservingPaste4D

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

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
set_option maxHeartbeats 4800000 in
/-- The native Step-E.1 family can be selected preserving, at every
Whitney parameter, both its exact guard-contact status and its B-cap hit
identity. E.1 adds no new guard-slope burden to Step D. -/
theorem cdx24_pullIn_outerAnnulus_hits_guard_invariant
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SD : S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    ∃ D : Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par,
      (∀ i p, (D.W i).wCore p ∈ cdx24ExactClosedParGuardUnion Qv ↔
        (SD.W i).wCore p ∈ cdx24ExactClosedParGuardUnion Qv) ∧
      (∀ i k p (v : ClosedD2), (D.W i).wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v ↔
        (SD.W i).wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v) := by
  cdx24_e1_replay1
  cdx24_e1_replay2
  cdx24_e1_replay3
  cdx24_e1_replay4
  cdx24_e1_replay5
  have hSuppObs : ∀ d, Disjoint (C_d d) (s24cStage1Obs Qv hLift S1 K_par) := by
    intro d
    rw [Set.disjoint_left]
    intro x hx ho
    exact (hCd_Ud d hx).2 (Or.inl (Or.inl (Or.inl ho)))
  have hGuardIff : ∀ i p, (W_new i).wCore p ∈ cdx24ExactClosedParGuardUnion Qv ↔
      (SD.W i).wCore p ∈ cdx24ExactClosedParGuardUnion Qv := by
    intro i p
    rw [hWnew_core]
    exact cdx24_e1_native_postcompose_guardContact_iff (C0 := C0) C_d hCd_range hSuppObs
      Ψ_all hΨall_out ((SD.W i).wCore p)
  have hBhitIff : ∀ i k p (v : ClosedD2),
      (W_new i).wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v ↔
      (SD.W i).wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v := by
    intro i k p v
    rw [hWnew_core]
    have hFix := hΨall_fix_M_B0 k _ ⟨v,rfl⟩
    constructor
    · intro h
      exact Ψ_all.injective (h.trans hFix.symm)
    · intro h
      rw [h,hFix]
  refine ⟨{
    ρ' := SD.ρ'
    Φ' := fun i => Ψ_all ∘ SD.Φ' i
    W := W_new
    hρ'0 := SD.hρ'0
    hρ'1 := SD.hρ'1
    hΦ'_sm := fun i => Ψ_all.contMDiff_fwd.comp_contMDiffOn (SD.hΦ'_sm i)
    hΦ'_inj := fun i x hx y hy hEq => SD.hΦ'_inj i hx hy (Ψ_all.injective hEq)
    hΦ'_bij := fun i z hz => Ψ_all.bijective_fderiv_comp
      ((SD.hΦ'_sm i).contMDiffAt (Metric.isOpen_thickening.mem_nhds hz)) (SD.hΦ'_bij i z hz)
    hCol_pw := fun i j hne => by
      change Disjoint _ _
      rw [Set.image_comp, Set.image_comp, Set.disjoint_left]
      have hd := (B.hCol_bdry_pw hne).mono
        ((SD.hCol_sub i).trans (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _)))
        ((SD.hCol_sub j).trans (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi j).le _)))
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h2⟩
      exact Set.disjoint_left.mp hd hx ((Ψ_all.injective h2.symm) ▸ hy)
    hCol_disj_stage1Obs := fun i => by
      rw [Set.image_comp, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hObs
      have hx' : x ∈ s24cStage1Obs Qv hLift S1 K_par :=
        (Ψ_all.injective (hΨall_fix_stage1Obs _ hObs).symm) ▸ hObs
      have hsub_obs : s24cStage1Obs Qv hLift S1 K_par ⊆
          s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
        rintro y ((((hV | hC) | hP) | hT) | hL)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hV)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hC)))
        · exact Or.inl (Or.inl (Or.inr (hKpar_sub hP)))
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hL
      exact Set.disjoint_left.mp (B.hCol_disj_stage1Obs i)
        (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _) (SD.hCol_sub i hx))
        (hsub_obs hx')
    hCol_disj_whitney := fun i l => by
      rw [Set.image_comp, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hW
      have hx' : x ∈ Set.range (Qv.Q.S.whitney l).core :=
        (Ψ_all.injective (hΨall_fix_whit l _ hW).symm) ▸ hW
      exact Set.disjoint_left.mp (B.hCol_disj_whitney i l)
        (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _) (SD.hCol_sub i hx)) hx'
    hrtop_le_strip := hW0_rtop
    hW_shell := hWnew_shell
    hF_eq := fun i s t hs ht => by
      have hrt : (W_new i).r_top = (W0 i).r_top := rfl
      rw [hrt] at hs ht
      have hδ0 := B.hδs0 i
      have hs0 : |s| ≤ 1 + (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have ht0 : |t| ≤ (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have hs1 : |s| ≤ 1 + B.δ_strip i := by linarith [hW0_rtop i]
      have ht1 : |t| ≤ B.δ_strip i := by linarith [hW0_rtop i]
      change Ψ_all (SD.Φ' i (parabSheetF (WithLp.toLp 2 ![s, t]))) = _
      rw [SD.hF_eq i s t hs0 ht0, hΨall_fix_Fstrip i s t hs1 ht1]
    hG_eq := fun i t s hs ht => by
      have hrt : (W_new i).r_top = (W0 i).r_top := rfl
      rw [hrt] at hs ht
      have hδ0 := B.hδs0 i
      have hs0 : |s| ≤ 1 + (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have ht0 : |t| ≤ (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have hs1 : |s| ≤ 1 + B.δ_strip i := by linarith [hW0_rtop i]
      have ht1 : |t| ≤ B.δ_strip i := by linarith [hW0_rtop i]
      change Ψ_all (SD.Φ' i (parabSheetG (WithLp.toLp 2 ![t, s]))) = _
      rw [SD.hG_eq i t s hs0 ht0, hΨall_fix_Gstrip i t s hs1 ht1]
    hOff_Farc := fun i j p hp s hs hEq => by
      rw [hWnew_core, ← hΨall_fix_Fstrip j s 0 hs (by simp [(B.hδs0 j).le])] at hEq
      exact SD.hOff_Farc i j p hp s hs (Ψ_all.injective hEq)
    hOff_Garc := fun i j p hp s hs hEq => by
      rw [hWnew_core, ← hΨall_fix_Gstrip j 0 s hs (by simp [(B.hδs0 j).le])] at hEq
      exact SD.hOff_Garc i j p hp s hs (Ψ_all.injective hEq)
    hM0_hit_inner := fun i α p v hp hEq => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        have hSD : (SD.W i).wCore p = capCore (Sum.inl k) u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have hgv : (g_d (Sum.inl k)).toEquiv u.1 = v.1 := by
          rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
        by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
        · have hu_bad := (hWhit_rads (Sum.inl k) i p hp u hSD).1 hu_lt
          have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inl k) := by
            dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inl k)]
          have hfix := hgd_supp (Sum.inl k) u.1 (Or.inl hu_lo)
          rw [← hgv, hfix]; exact hu_lt
        · push Not at hu_lt
          have hu_max := (hWhit_rads (Sum.inl k) i p hp u hSD).2 hu_lt
          rw [← hgv]; exact hgd_pull (Sum.inl k) u.1 hu_max
      · -- `M_B0 k`: `Ψ_all` fixes it pointwise, and `{1/2 ≤ ‖v‖}` lies in `exactNeckAndSlab ⊆ s24cStage1Obs`:
        by_contra hge; push Not at hge
        have hmem_obs : (sub24_baseCap0 outCaps (k, true)).disc.core v ∈
            s24cStage1Obs Qv hLift S1 K_par := by
          have hcol := outCaps.toF3S2.validB.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr ?_⟩)))))
          exact ⟨_, ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hge, rfl⟩, rfl⟩, hcol.symm⟩
        have hmemW : (W_new i).wCore p ∈ (W_new i).Ψ_W '' Metric.thickening (W_new i).r_W parabLens4D :=
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (W_new i).hrW_pos _
              ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
        exact Set.disjoint_left.mp (W_new i).disj_K hmemW (hEq ▸ hmem_obs)
    hPar_hit_inner := fun i c p v hp hEq => by
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      have hSD : (SD.W i).wCore p = capCore (Sum.inr c) u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have hgv : (g_d (Sum.inr c)).toEquiv u.1 = v.1 := by
        rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
      by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
      · have hu_bad := (hWhit_rads (Sum.inr c) i p hp u hSD).1 hu_lt
        have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inr c) := by
          dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inr c)]
        have hfix := hgd_supp (Sum.inr c) u.1 (Or.inl hu_lo)
        rw [← hgv, hfix]; exact hu_lt
      · push Not at hu_lt
        have hu_max := (hWhit_rads (Sum.inr c) i p hp u hSD).2 hu_lt
        rw [← hgv]; exact hgd_pull (Sum.inr c) u.1 hu_max
    hFin_M0 := fun i α => by
      rcases α with ⟨k, b⟩
      cases b
      · let f_map : Euc 2 × ClosedD2 → Euc 2 × ClosedD2 := fun pu =>
          (pu.1, ⟨(g_d (Sum.inl k)).toEquiv pu.2.1, mem_closedBall_zero_iff.mpr
            ((hgd_norm (Sum.inl k) pu.2.1).trans (mem_closedBall_zero_iff.mp pu.2.2))⟩)
        refine ((SD.hFin_M0 i (k, false)).image f_map).subset ?_
        rintro ⟨p, v⟩ ⟨hp, hEq⟩
        obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        refine ⟨(p, u), ⟨hp, Ψ_all.injective (hEq.trans hu_eq.symm)⟩,
          Prod.ext rfl (Subtype.ext ?_)⟩
        change (g_d (Sum.inl k)).toEquiv u.1 = v.1
        rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
      · refine (SD.hFin_M0 i (k, true)).subset ?_
        rintro ⟨p, v⟩ ⟨hp, hEq⟩
        exact ⟨hp, Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)⟩
    hTr_M0 := fun i α p v hp hEq => by
      have hp_lens : p ∈ parabLens2D := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, false)).disc.core u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have hTr0 := SD.hTr_M0 i (k, false) p u hp hSD
        have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
          (hW_core_sm i p hp_lens) (hM0_coreMap_sm (k, false) u.1) hTr0
        have hW_eq : (W_new i).wCore = Ψ_all ∘ (SD.W i).wCore := funext (hWnew_core i)
        have hTr2 : IsManifoldTransverseAt 4 (W_new i).wCore
            ((Ψ_all ∘ capCoreMap (Sum.inl k)) ∘ (g_d (Sum.inl k)).toEquiv.symm) p v.1 :=
          sub24_transverse_precomp_right_diffeo (g_d (Sum.inl k)).symm
            (by rw [hW_eq]; change IsManifoldTransverseAt 4 _ (Ψ_all ∘ discCoreMap4D (sub24_baseCap0 outCaps (k, false)).disc) _ _; simpa [SmoothEucDiffeo.symm, hu1] using hTr1)
            ((Ψ_all.contMDiff_fwd _).comp _ (hCap_coreMap_sm (Sum.inl k) _))
        have hv_lt1 : ‖(v : Euc 2)‖ < 1 := by
          have hv_in : ‖(v : Euc 2)‖ < 1 / 2 := by
            have hgv : (g_d (Sum.inl k)).toEquiv u.1 = v.1 := by
              rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
            by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
            · have hu_bad := (hWhit_rads (Sum.inl k) i p hp u hSD).1 hu_lt
              have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inl k) := by
                dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inl k)]
              rw [← hgv, hgd_supp (Sum.inl k) u.1 (Or.inl hu_lo)]; exact hu_lt
            · push Not at hu_lt
              rw [← hgv]; exact hgd_pull (Sum.inl k) u.1 ((hWhit_rads (Sum.inl k) i p hp u hSD).2 hu_lt)
          linarith
        exact sub24_transverse_congr_nhds_right (hΨall_capCoreMap_nhds (Sum.inl k) v hv_lt1) hTr2
      · have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, true)).disc.core v :=
          Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)
        have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
          (hW_core_sm i p hp_lens) (hM0_coreMap_sm (k, true) v.1) (SD.hTr_M0 i (k, true) p v hp hSD)
        exact sub24_transverse_congr_nhds_right (hΨall_fix_M_B0_nhds k v) hTr1
    hNoDP_W_M0 := fun i α p v hp hEq p' hp' hne hEq' => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, _, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        exact SD.hNoDP_W_M0 i (k, false) p u hp (Ψ_all.injective (hEq.trans hu_eq.symm))
          p' hp' hne (Ψ_all.injective hEq')
      · exact SD.hNoDP_W_M0 i (k, true) p v hp
          (Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm))
          p' hp' hne (Ψ_all.injective hEq')
    hNoDP_M0_M0 := fun i α p v hp hEq v' hv' => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        obtain ⟨u', hu'1, hu'_eq⟩ := hΨall_capCore_inv (Sum.inl k) v'
        have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, false)).disc.core u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have huu' : u' = u := SD.hNoDP_M0_M0 i (k, false) p u hp hSD u'
          (Ψ_all.injective (hu'_eq.trans hv'))
        exact Subtype.ext ((g_d (Sum.inl k)).toEquiv.symm.injective (by rw [← hu'1, ← hu1, huu']))
      · have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, true)).disc.core v :=
          Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)
        exact SD.hNoDP_M0_M0 i (k, true) p v hp hSD v'
          (Ψ_all.injective ((hΨall_fix_M_B0 k _ ⟨v', rfl⟩).trans hv'))
    hNoCross_M0_M0 := fun i α β hne p v hp hEq ⟨w, hw⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      obtain ⟨w₀, hw₀⟩ := hPre β w
      exact SD.hNoCross_M0_M0 i α β hne p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨w₀, Ψ_all.injective (hw₀.trans hw)⟩
    hNoPar_M0 := fun i α c p v hp hEq ⟨w, hw⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      obtain ⟨w₀, _, hw₀⟩ := hΨall_capCore_inv (Sum.inr c) w
      exact SD.hNoPar_M0 i α c p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨w₀, Ψ_all.injective (hw₀.trans hw)⟩
    hFin_par := fun i c => by
      let f_map : Euc 2 × ClosedD2 → Euc 2 × ClosedD2 := fun pu =>
        (pu.1, ⟨(g_d (Sum.inr c)).toEquiv pu.2.1, mem_closedBall_zero_iff.mpr
          ((hgd_norm (Sum.inr c) pu.2.1).trans (mem_closedBall_zero_iff.mp pu.2.2))⟩)
      refine ((SD.hFin_par i c).image f_map).subset ?_
      rintro ⟨p, v⟩ ⟨hp, hEq⟩
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      refine ⟨(p, u), ⟨hp, Ψ_all.injective (hEq.trans hu_eq.symm)⟩,
        Prod.ext rfl (Subtype.ext ?_)⟩
      change (g_d (Sum.inr c)).toEquiv u.1 = v.1
      rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
    hTr_par := fun i c p v hp hEq => by
      have hp_lens : p ∈ parabLens2D := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      have hSD : (SD.W i).wCore p = (C0.C_par c).disc.core u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have hTr0 := SD.hTr_par i c p u hp hSD
      have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
        (hW_core_sm i p hp_lens) (hCap_coreMap_sm (Sum.inr c) u.1) hTr0
      have hW_eq : (W_new i).wCore = Ψ_all ∘ (SD.W i).wCore := funext (hWnew_core i)
      have hTr2 : IsManifoldTransverseAt 4 (W_new i).wCore
          ((Ψ_all ∘ capCoreMap (Sum.inr c)) ∘ (g_d (Sum.inr c)).toEquiv.symm) p v.1 :=
        sub24_transverse_precomp_right_diffeo (g_d (Sum.inr c)).symm
          (by rw [hW_eq]; simpa [SmoothEucDiffeo.symm, hu1] using hTr1)
          ((Ψ_all.contMDiff_fwd _).comp _ (hCap_coreMap_sm (Sum.inr c) _))
      have hv_lt1 : ‖(v : Euc 2)‖ < 1 := by
        have hv_in : ‖(v : Euc 2)‖ < 1 / 2 := by
          have hgv : (g_d (Sum.inr c)).toEquiv u.1 = v.1 := by
            rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
          by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
          · have hu_bad := (hWhit_rads (Sum.inr c) i p hp u hSD).1 hu_lt
            have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inr c) := by
              dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inr c)]
            rw [← hgv, hgd_supp (Sum.inr c) u.1 (Or.inl hu_lo)]; exact hu_lt
          · push Not at hu_lt
            rw [← hgv]; exact hgd_pull (Sum.inr c) u.1 ((hWhit_rads (Sum.inr c) i p hp u hSD).2 hu_lt)
        linarith
      exact sub24_transverse_congr_nhds_right (hΨall_capCoreMap_nhds (Sum.inr c) v hv_lt1) hTr2
    hNoDP_W_par := fun i c p v hp hEq p' hp' hne hEq' => by
      obtain ⟨u, _, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      exact SD.hNoDP_W_par i c p u hp (Ψ_all.injective (hEq.trans hu_eq.symm))
        p' hp' hne (Ψ_all.injective hEq')
    hNoDP_par_par := fun i c p v hp hEq v' hv' => by
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      obtain ⟨u', hu'1, hu'_eq⟩ := hΨall_capCore_inv (Sum.inr c) v'
      have hSD : (SD.W i).wCore p = (C0.C_par c).disc.core u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have huu' : u' = u := SD.hNoDP_par_par i c p u hp hSD u'
        (Ψ_all.injective (hu'_eq.trans hv'))
      exact Subtype.ext ((g_d (Sum.inr c)).toEquiv.symm.injective (by rw [← hu'1, ← hu1, huu']))
    hFin_cross := fun i j hne => (SD.hFin_cross i j hne).subset fun ⟨p, q⟩ ⟨hp, hq, hEq⟩ =>
      ⟨hp, hq, Ψ_all.injective hEq⟩
    hCross_int := fun i j hne p hp q hq hEq => SD.hCross_int i j hne p hp q hq (Ψ_all.injective hEq)
    hTr_cross := fun i j hne p hp q hq =>
      isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
        (hW_core_sm i p hp) (hW_core_sm j q hq) (SD.hTr_cross i j hne p hp q hq)
    hNoDP_cross := fun i j hne p hp q hq hEq p' hp' hne' hEq' =>
      SD.hNoDP_cross i j hne p hp q hq (Ψ_all.injective hEq) p' hp' hne' (Ψ_all.injective hEq')
    hNoM0_cross := fun i j hne α p v hp hEq ⟨q, hq, hqEq⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      exact SD.hNoM0_cross i j hne α p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨q, hq, Ψ_all.injective hqEq⟩
    hNoPar_cross := fun i j hne c p v hp hEq ⟨q, hq, hqEq⟩ => by
      obtain ⟨v₀, _, hv₀⟩ := hΨall_capCore_inv (Sum.inr c) v
      exact SD.hNoPar_cross i j hne c p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨q, hq, Ψ_all.injective hqEq⟩
    hCross_uniq := fun i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 hEq1 hEq2 =>
      SD.hCross_uniq i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 (Ψ_all.injective hEq1) (Ψ_all.injective hEq2)
    hFin_whit := fun i l => (SD.hFin_whit i l).subset fun p ⟨hp, w, hw⟩ =>
      ⟨hp, w, Ψ_all.injective ((hΨall_fix_whit l _ ⟨w, rfl⟩).trans hw)⟩
  },hGuardIff,hBhitIff⟩

end
#print axioms cdx24_pullIn_outerAnnulus_hits_guard_invariant
end Poincare4DModern.Core
