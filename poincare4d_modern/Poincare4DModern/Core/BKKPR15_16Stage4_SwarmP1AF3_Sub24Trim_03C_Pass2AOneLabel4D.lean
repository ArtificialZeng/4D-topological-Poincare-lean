import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03B2_Pass2AGuardSetup4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 03C: Single-Label Pass 2A Base Clearer
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03C_Pass2AOneLabel4D`)

Clears `S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R` preserving `K_cur` (including
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1` and all foreign
carriers/bases), via `sub24Trim_pass2A_preclear_box` + guarded transverse push-down on raw
`F := (S1.B.base l).F (S1.ρ l)` + `sub24Trim_pass2A_meridian_caps_on_Aext` (`03B`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section Pass2ASingleLabel

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2400000 in
/-- **Single-Label Narrow-Shell Retained-Base Clearer (`sub24Trim_pass2A_base_step_narrowShell`)**:
Clears `S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R` preserving `K_cur`. -/
theorem sub24Trim_pass2A_base_step_narrowShell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (c_out : ℝ) {Z_bdry : Set M} (l : Qv.Q.S.κ)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (G : Sub24TrimPass2AGuard Qv hLift S1 c_out Z_bdry l (Set.range sph_l.sphere.core) sph_l.x_hit.1)
    (hLoc_disj_ret : ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j}))
        (S1.B.swarmRetainedBase S1.ρ l))
    (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range sph_l.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hImg_shell : (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_cur K_cur_out : Set M} (hK_cl : IsClosed K_cur) (hKout_cl : IsClosed K_cur_out)
    (hBase_sub_K : s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ⊆ K_cur)
    (hKout_sub_K : K_cur_out ⊆ K_cur)
    (hK_split_shell : K_cur ∩ {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ⊆
      K_cur_out ∪ Qv.swarmClosedTorusCarrier l ∪
        ((Qv.Q.cornerChart l).chart.scaledEmbed ''
          sub24CliffordRadBox (cliffR0 + G.ε_r) G.y_lo G.y_hi G.D_dir))
    (hBout_disj_Kout : Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut G.ε_r G.y_lo G.y_hi G.D_dir)
      K_cur_out)
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_cur ∪ (S1.T l).stage.toThickened.thickening))
    (hSph_avoid : Disjoint K_cur (Set.range sph_l.sphere.core))
    (hK_inter_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillAt S1 l)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_bdry_Z : f '' parabLensBdry2D ⊆ Z_bdry)
    (hf_disj_K : Disjoint (f '' parabLens2D) (K_cur ∪ Qv.swarmClosedTorusCarrier l))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R_W := extra05_r1SlabClearRadius η_fill
  have hc : (0 : ℝ) < 7 / 20 := by norm_num
  have hL : (0 : ℝ) ≤ 1 / 12 := by norm_num
  have hcL : 2 * (7 / 20 : ℝ) + (7 / 20 : ℝ) * (1 / 12 : ℝ) ≤ 1 := by norm_num
  have hη_lip := s24c_r1SlabClear_lipschitz η_fill
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * R_W (r p₀)}
  have hU_open : IsOpen U_shell := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let B_box_M : Set M :=
    (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBox (cliffR0 + G.ε_r) G.y_lo G.y_hi G.D_dir
  -- Step 0: Pre-clear `B_box_M` preserving `K_cur ∪ Qv.swarmClosedTorusCarrier l`.
  obtain ⟨f_pre, hfpre_c, hfpre_b_eq, hfpre_disj_K, hfpre_disj_Bbox, hfpre_u⟩ :=
    sub24Trim_pass2A_preclear_box Qv hLift S1 G hKout_cl hU_open hImg_shell
      hKout_sub_K hK_split_shell hBout_disj_Kout hf_cont hf_bdry_Z hf_disj_K
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_shell p hp)
  have hfpre_b : ∀ p ∈ parabLensBdry2D, f_pre p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => (hfpre_b_eq p hp).trans (hf_bdry p hp)
  -- Step 1: Collar & raw base chart `F := (S1.B.base l).F (S1.ρ l)` setup.
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_K : Disjoint K_col K_cur :=
    (hΦ_disj_K.mono_right Set.subset_union_left).mono_left (Set.image_mono hcth_sub)
  have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
    (hΦ_disj_K.mono_right Set.subset_union_right).mono_left (Set.image_mono hcth_sub)
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  let K_img : Set M := f_pre '' parabLens2D
  have hKimg_cl : IsClosed K_img := (isCompact_parabLens2D.image_of_continuousOn hfpre_c).isClosed
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_handle : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hImg_eq : F '' K_ret = S1.B.swarmRetainedBase S1.ρ l := by rw [hKret_handle]; rfl
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_handle]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_handle]; exact hOK.2.2.2.2.1
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  have hF_mem_S1 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := fun u hu v hv => by
    rw [← hImg_eq]; exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
  let W_col : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' K_colᶜ)
  have hWcol_open : IsOpen W_col :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hKcol_cl.isOpen_compl).preimage euc2ProdToEuc4CLM.continuous
  obtain ⟨η_col, hηcol0, hηcol_sub⟩ :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWcol_open
      (by rintro ⟨u, v⟩ ⟨hu, hv⟩
          exact ⟨hKret_sub ⟨(u, v), ⟨hu, hv⟩, rfl⟩, fun hC =>
            Set.disjoint_left.mp hKcol_disj_S1 hC (hRet_sub_S1 (hF_mem_S1 u hu v (mem_closedBall_zero_iff.mp hv)))⟩)
  let B_nar : Set (Euc 2) := G.D_body.φ '' G.S_w
  have hBnar_cpt : IsCompact B_nar :=
    G.hSw_cpt.image_of_continuousOn (G.D_body.cd_φ.continuousOn.mono
      (G.hSw_sub.trans (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2))))
  have hBnar_ne : B_nar.Nonempty := G.hSw_ne.image _
  have hF_lt1_notK : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) →
      u ∉ B_nar → (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u, v.1)) ∉ K_cur :=
    fun u hu1 hu_ret hnotB hloc v =>
      sub24Trim_pass2A_hF_lt1_notK outCaps probe hCar_sub hProbe_sub hCresc_sub S1 hClear G
        hLoc_disj_ret hK_inter_ret hu_ret hu1 hnotB hloc v
  -- Step 2: Geometric margins & `K_guard` via `sub24Trim_pass2A_exists_guard_setup` (`03B2`).
  obtain ⟨m_rad, m_in, m_gap, m_sep, η_out, r_nar_eff, r_loc, ε_guard,
    hmrad0, hmrad_le, hmin0, hmin_le, hmgap0, hmgap_le, hmsep0, hmsep_sub,
    hηout0, hηout_le8, hηout_in, hηout_xhit, hrnar0, hrnar_sep, hrnar_xhit,
    hrloc0, hrloc_gap, hrloc_xhit, hεg0, hKguard_cl, hKguard_disj_img, hKguard_disj_col⟩ :=
    sub24Trim_pass2A_exists_guard_setup Qv hLift S1 l G sph_l.x_hit_open sph_l.x_hit_ret
      hKimg_cl hKcol_cl hBase_sub_K hfpre_disj_K hfpre_disj_Bbox hKcol_disj_K hrinj0 hηcol0 hηcol_sub
  let B_guard : Set (Euc 2) :=
    {u ∈ A_ret | 1 - 2 * η_out ≤ ‖u‖ ∨ Metric.infDist u B_nar ≤ 2 * r_nar_eff ∨
      ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc}
  let K_guard : Set M := F '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard)))
  -- Step 3: Trimmed base `A_trim`, `W_ok`, `W_sph`, and `.parallelTorus`-extended `A_ext d`.
  let A_trim : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ ≤ 1 - η_out / 2 ∧ r_nar_eff / 2 ≤ Metric.infDist u B_nar ∧
      ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖}
  have hAtrim_cpt : IsCompact A_trim := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then Set.univ else {u : Euc 2 | (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} := by ext u; simp
      rw [hEq]; exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_univ
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (Metric.continuous_infDist_pt B_nar)).inter hLoc_cl))) fun _ h => h.1
  let W_ok : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (U_shell ∩ (K_cur ∪ K_col)ᶜ))
  have hWok_open : IsOpen W_ok :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 (hU_open.inter (hK_cl.union hKcol_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  obtain ⟨δ_ok, hδok0, hδok_sub⟩ := (hAtrim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWok_open (by
    rintro ⟨u, v⟩ ⟨⟨huA, hu_out, hu_nar, hu_loc⟩, hv⟩
    have hy_ret := hF_mem_S1 u huA v (mem_closedBall_zero_iff.mp hv)
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, hS1_shell (hRet_sub_S1 hy_ret), fun h => h.elim
      (hF_lt1_notK u (by linarith) huA.2 ((hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr (by linarith))
        (fun j hnot => by linarith [hu_loc j hnot]) ⟨v, hv⟩)
      (fun hC => Set.disjoint_left.mp hKcol_disj_S1 hC (hRet_sub_S1 hy_ret))⟩)
  let S_ring0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hSring0_cpt : IsCompact S_ring0 := by
    refine (hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter ?_) fun _ h => h.1).prod (isCompact_closedBall (0 : Euc 2) 1)
    have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
        ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by ext u; simp
    change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
    rw [hEq]; exact isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  let W_sph : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (Set.range sph_l.sphere.core)ᶜ)
  have hWsph_open : IsOpen W_sph :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 (isCompact_range sph_l.sphere.core.continuous).isClosed.isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  obtain ⟨δ_sph, hδsph0, hδsph_sub⟩ := hSring0_cpt.exists_thickening_subset_open hWsph_open (by
    rintro ⟨u, v⟩ ⟨⟨huA, j, hdj⟩, hv⟩
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem
    exact fun hS => Set.disjoint_left.mp (sph_l.clear_stage1Tor l j) hS hmem.2)
  let δ_good : ℝ := min (min (min (δ_ok / 4) (r_inj / 8)) (min (η_out / 4) (r_nar_eff / 4)))
    (min (min (m_rad / 4) (m_gap / 4)) (min (min (δ_sph / 4) ε_guard) (r_loc / 4)))
  have hδg0 : 0 < δ_good := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) hεg0) (by positivity)))
  have hδg_ok : δ_good ≤ δ_ok / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_inj : δ_good ≤ r_inj / 8 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_out : δ_good ≤ η_out / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg_nar : δ_good ≤ r_nar_eff / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδg_rad : δ_good ≤ m_rad / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_gap : δ_good ≤ m_gap / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_sph : δ_good ≤ δ_sph / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδg_epsg : δ_good ≤ ε_guard := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδg_rloc : δ_good ≤ r_loc / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let δ_u : ℝ := δ_good / 4
  let ε : ℝ := δ_good / 4
  let δ_max : ℝ := δ_good / 16
  have hδu0 : 0 < δ_u := by positivity
  have hε0 : 0 < ε := by positivity
  have hδmax0 : 0 < δ_max := by positivity
  let A_ext : ℝ → Set (Euc 2) := fun d =>
    {u : Euc 2 | ‖u‖ ≤ 1 - η_out ∧ r_nar_eff ≤ Metric.infDist u B_nar ∧
      (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖) ∧
      (∀ j : Fin (S1.C l).g, S1.isParTorus l j → (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖)}
  have hAext_cpt : ∀ d : ℝ, IsCompact (A_ext d) := fun d => by
    have hL1 : IsClosed {u : Euc 2 | ∀ j, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j, if S1.isParTorus l j then Set.univ else {u : Euc 2 | (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} := by ext u; simp
      rw [hEq]; exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_univ
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hP1 : IsClosed {u : Euc 2 | ∀ j, S1.isParTorus l j → (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j, S1.isParTorus l j → (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j, if S1.isParTorus l j then {u : Euc 2 | (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} else Set.univ := by ext u; simp
      rw [hEq]; exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        · exact isClosed_univ
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter ((isClosed_le continuous_const (Metric.continuous_infDist_pt B_nar)).inter (hL1.inter hP1)))
      fun u hu => mem_closedBall_zero_iff.mpr (by linarith [hu.1])
  have hAext_ne : ∀ d : ℝ, 0 ≤ d → (A_ext d).Nonempty := fun d hd =>
    ⟨sph_l.x_hit.1, by linarith, by linarith, fun j _ => by linarith [hrloc_xhit j, sph_l.x_hit_ret j], fun j _ => by linarith [sph_l.x_hit_ret j]⟩
  have hAext_near_Atrim : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 → ∀ w ∈ A_ext d, ∃ w' ∈ A_trim, dist w w' ≤ d := by
    intro d hd0 hd_le w hw
    by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖w - (S1.C l).u j‖
    · exact ⟨w, ⟨⟨by linarith [hw.1], hret⟩, by linarith [hw.1], by linarith [hw.2.1], fun j hnot => by linarith [hw.2.2.1 j hnot]⟩, by simpa using hd0⟩
    · push Not at hret; rcases hret with ⟨j, hlt⟩
      have hj_par : S1.isParTorus l j := by by_contra hnot; linarith [hw.2.2.1 j hnot]
      have hdw_lo : (S1.δ l).1 j - d ≤ ‖w - (S1.C l).u j‖ := hw.2.2.2 j hj_par
      have hdw_pos : 0 < ‖w - (S1.C l).u j‖ := by linarith [hmrad_le j]
      let w' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖w - (S1.C l).u j‖) • (w - (S1.C l).u j)
      have hw'_dist : dist w w' ≤ d := by
        have hsub : w - w' = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) • (w - (S1.C l).u j) := by
          have hc : (1 : ℝ) - (S1.δ l).1 j / ‖w - (S1.C l).u j‖ = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) := by
            field_simp [hdw_pos.ne']; ring
          rw [← hc]; dsimp only [w']; module
        rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
          div_mul_cancel₀ _ hdw_pos.ne']; linarith
      have hw'_j : ‖w' - (S1.C l).u j‖ = (S1.δ l).1 j := by
        dsimp only [w']; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le), div_mul_cancel₀ _ hdw_pos.ne']
      refine ⟨w', ⟨⟨?_, fun m => ?_⟩, ?_, ?_, fun m hnot => ?_⟩, hw'_dist⟩
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · by_cases hmj : m = j; · rw [hmj, hw'_j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - w')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - w') = w' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) w', hw'_j] at htri; linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · have hlip := Metric.infDist_le_infDist_add_dist (x := w) (y := w') (s := B_nar); linarith [hw.2.1]
      · have htri := norm_sub_norm_le (w - (S1.C l).u m) (w - w')
        rw [show (w - (S1.C l).u m) - (w - w') = w' - (S1.C l).u m by abel, ← dist_eq_norm w w'] at htri; linarith [hw.2.2.1 m hnot]
  have hCth_sub_Wok : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      ∀ u ∈ Metric.cthickening δ_u (A_ext d), ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → (u, v) ∈ W_ok := by
    intro d hd0 hd_le u hu v hv
    obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
    have hduw_le : dist u w ≤ δ_u := by rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
    obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
    obtain ⟨v', hv'1, hdv⟩ := sub24Trim_p2a_radial_proj_unit_dist v (2 * ε) (by positivity) hv
    refine hδok_sub (Metric.mem_thickening_iff.mpr ⟨(w', v'), ⟨hw', mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt ((dist_triangle u w w').trans (add_le_add hduw_le hdww')) (by dsimp only [δ_u]; linarith),
      lt_of_le_of_lt hdv (by dsimp only [ε]; linarith)⟩
  have hCth_sub_inj : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      euc2ProdToEuc4 '' (((A_ret ∪ A_ext d) ∪ Metric.cthickening δ_u (A_ext d)) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ Metric.thickening r_inj K_ret := by
    intro d hd0 hd_le; rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨v', hv'1, hdv⟩ := sub24Trim_p2a_radial_proj_unit_dist v (2 * ε) (by positivity) (mem_closedBall_zero_iff.mp hv)
    have hu_near : ∃ w' ∈ A_ret, dist u w' ≤ δ_u + d := by
      rcases hu with (huR | huE) | huC
      · exact ⟨u, huR, by rw [dist_self]; positivity⟩
      · obtain ⟨w', hw', hdw⟩ := hAext_near_Atrim d hd0 hd_le u huE; exact ⟨w', hw'.1, hdw.trans (by linarith)⟩
      · obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
        have hduw_le : dist u w ≤ δ_u := by rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp huC)
        obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
        exact ⟨w', hw'.1, (dist_triangle u w w').trans (add_le_add hduw_le hdww')⟩
    obtain ⟨w', hw'R, hduw'⟩ := hu_near
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (w', v'), ⟨(w', v'), ⟨hw'R, mem_closedBall_zero_iff.mpr hv'1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, sub24Trim_p2a_euc2ProdToEuc4_sub]
    calc ‖euc2ProdToEuc4 (u - w', v - v')‖ ≤ ‖u - w'‖ + ‖v - v'‖ := sub24Trim_p2a_norm_euc2ProdToEuc4_le _ _
      _ = dist u w' + dist v v' := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ (δ_u + d) + 2 * ε := add_le_add hduw' hdv
      _ < r_inj := by dsimp only [δ_u, ε]; linarith
  -- Step 4: Smooth transversality re-smoothing on `A_ext (2 * δ_max)`.
  let g : Euc 2 → M := fun u => F (euc2ProdToEuc4 (u, 0))
  let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' UF
  have hUg_open : IsOpen U_g := hOK.1.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g :=
    hOK.2.1.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu
  have hA2max_sub_Ug : A_ext (2 * δ_max) ⊆ U_g := fun u hu =>
    (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).1
  obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
    r2b_chart_local_transv_cover hUg_open (hAext_cpt (2 * δ_max)) hA2max_sub_Ug hg_cd
  let Q_core : Set M := g '' A_ext (2 * δ_max)
  have hQcore_cl : IsClosed Q_core :=
    ((hAext_cpt (2 * δ_max)).image_of_continuousOn (hg_cd.continuousOn.mono hA2max_sub_Ug)).isClosed
  have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
    rw [Set.disjoint_left]; rintro y hy ⟨u, hu, rfl⟩
    exact (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).2.2 (Or.inr (Set.image_mono hth'_sub hy))
  obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
    s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip (hK_cl.union hKguard_cl)
      hρ'0 hρ'1 (hΦ_sm.mono (hth'_sub.trans hcth_sub)) (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (Disjoint.union_right (hKcol_disj_K.mono_left (Set.image_mono hth'_sub)) (hKguard_disj_col.mono_left (Set.image_mono hth'_sub)))
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      hfpre_c hfpre_b (Disjoint.union_right hfpre_disj_K hKguard_disj_img)
      (fun p hp => hfpre_u ⟨p, hp, rfl⟩) zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
  -- Step 5: Pick `δ_seam ∈ (0, δ_max)` avoiding the finitely many hit radii.
  have hHit_away_guard : ∀ p ∈ parabLens2D, ∀ x ∈ A_ext (2 * δ_max), f_sm p = g x →
      ‖x‖ < 1 - η_out ∧ r_nar_eff < Metric.infDist x B_nar ∧
      ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc < ‖x - (S1.C l).u j‖ := by
    intro p hp x hx hfx
    refine ⟨lt_of_le_of_ne hx.1 fun hEq => ?_, lt_of_le_of_ne hx.2.1 fun hEq => ?_,
      fun j hnot => lt_of_le_of_ne (hx.2.2.1 j hnot) fun hEq => ?_⟩
    · have hxR : x ∈ A_ret := ⟨by linarith, fun j => by have := norm_sub_norm_le x ((S1.C l).u j); rw [hEq] at this; linarith [hηout_in j]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩ (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inl (by linarith)⟩, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
    · have hx_sep := hmsep_sub ((Metric.mem_thickening_iff_infDist_lt hBnar_ne).mpr (by linarith))
      have hxR : x ∈ A_ret := ⟨(mem_ball_zero_iff.mp hx_sep.1).le, fun j => by
        by_cases hPar : S1.isParTorus l j
        · have h := Set.mem_iInter₂.mp hx_sep.2 j hPar
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at h; exact h.le
        · linarith [hx.2.2.1 j hPar]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩ (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inr (Or.inl (by linarith))⟩, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
    · have hxR : x ∈ A_ret := ⟨by linarith [hx.1], fun m => by
        by_cases hmj : m = j; · rw [hmj, ← hEq]; linarith
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - x)
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - x) = x - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) x, ← hEq] at htri; linarith [hrloc_gap j m (Ne.symm hmj)]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩ (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inr (Or.inr ⟨j, hnot, by linarith⟩)⟩, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
  have hAext_int : ∀ (d : ℝ) (x : Euc 2), ‖x‖ < 1 - η_out → r_nar_eff < Metric.infDist x B_nar →
      (∀ j, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc < ‖x - (S1.C l).u j‖) →
      (∀ j, S1.isParTorus l j → (S1.δ l).1 j - d < ‖x - (S1.C l).u j‖) → x ∈ interior (A_ext d) := by
    intro d x h1 h2 h3 h4
    let V : Set (Euc 2) := {u | ‖u‖ < 1 - η_out} ∩ {u | r_nar_eff < Metric.infDist u B_nar} ∩
      (⋂ j, if S1.isParTorus l j then Set.univ else {u | (S1.δ l).1 j + r_loc < ‖u - (S1.C l).u j‖}) ∩
      (⋂ j, if S1.isParTorus l j then {u | (S1.δ l).1 j - d < ‖u - (S1.C l).u j‖} else Set.univ)
    have hV_open : IsOpen V :=
      (((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_nar))).inter
        (isOpen_iInter_of_finite fun j => by
          split_ifs
          · exact isOpen_univ
          · exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).inter
        (isOpen_iInter_of_finite fun j => by
          split_ifs
          · exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          · exact isOpen_univ)
    refine mem_interior.mpr ⟨V, fun u ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩ => ⟨hu1.le, hu2.le,
      fun j hn => by have h := Set.mem_iInter.mp hu3 j; simp only [hn, ↓reduceIte] at h; exact h.le,
      fun j hp => by have h := Set.mem_iInter.mp hu4 j; simp only [hp, ↓reduceIte] at h; exact h.le⟩, hV_open,
      ⟨⟨⟨h1, h2⟩, Set.mem_iInter.mpr fun j => by by_cases hp : S1.isParTorus l j <;> simp [hp, h3]⟩,
       Set.mem_iInter.mpr fun j => by by_cases hp : S1.isParTorus l j <;> simp [hp, h4]⟩⟩
  let S_hit_max : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_ext δ_max, f_sm p = g x}
  have hShit_max_fin : S_hit_max.Finite := by
    have hK_cpt : IsCompact (g '' A_ext δ_max) :=
      (hAext_cpt δ_max).image_of_continuousOn (hg_cd.continuousOn.mono fun u hu => hA2max_sub_Ug ⟨hu.1, hu.2.1, hu.2.2.1, fun j hp => by linarith [hu.2.2.2 j hp]⟩)
    have hShit_cpt : IsCompact S_hit_max := by
      have hEq : S_hit_max = parabLens2D ∩ f_sm ⁻¹' (g '' A_ext δ_max) := by ext p; simp [S_hit_max, eq_comm]
      rw [hEq]
      exact isCompact_parabLens2D.of_isClosed_subset
        ((hf_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hK_cpt.isClosed)
        Set.inter_subset_left
    have h2_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ext (2 * δ_max) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono (fun _ hu => Or.inl (Or.inr hu)) Set.Subset.rfl)).trans
        (hCth_sub_inj (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith)))
    refine s32c_finite_of_compact_isolated hShit_cpt fun p ⟨hpL, x, hxM, hfx⟩ => ?_
    have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, hxM.2.2.1, fun j hp => by linarith [hxM.2.2.2 j hp]⟩
    have hx_o := hHit_away_guard p hpL x hx2 hfx
    have hxInt : x ∈ interior (A_ext (2 * δ_max)) :=
      hAext_int (2 * δ_max) x hx_o.1 hx_o.2.1 hx_o.2.2 fun j hp => by linarith [hxM.2.2.2 j hp]
    have hpInt : p ∈ parabLensInt2D := by
      by_contra hnotInt
      have hpB : p ∈ parabLensBdry2D := ⟨hpL.1, by
        by_contra hnot; push Not at hnot
        have h1 : |p 0| < 1 := lt_of_le_of_ne hpL.1 fun habs => by
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hnot.1 (le_antisymm (by linarith [hpL.2.2]) (by linarith [hpL.2.1]))
        exact hnotInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩⟩
      have hcol : f_sm p ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D := by
        rw [hf_sm_bdry p hpB]; exact ⟨_, Metric.self_subset_thickening hρ'0 parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
      exact Set.disjoint_left.mp hΦ'_disj_Q hcol ⟨x, hx2, hfx.symm⟩
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    obtain ⟨ρ, _, _, _, hρ0, _, _, _, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hOK.1 (hA2max_sub_Ug hx2) hOK.2.1 (hOK.2.2.1 _ (hA2max_sub_Ug hx2))
        hUf_open (hLens_Uf hpL) hf_cd hfx (hsurf_cov f_sm p (hf_sm_tr p hpL ⟨x, hx2, hfx.symm⟩) x hx2)
        isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
          (Metric.self_subset_cthickening (A_ext (2 * δ_max)) (interior_subset hu)) v (by linarith)).1)
    refine ⟨ρ, hρ0, fun q ⟨hqB, _, x', hx'M, hfqx'⟩ => ?_⟩
    by_contra hqp
    have hx'2 : x' ∈ A_ext (2 * δ_max) := ⟨hx'M.1, hx'M.2.1, hx'M.2.2.1, fun j hp => by linarith [hx'M.2.2.2 j hp]⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z := h2_inj ⟨(x', 0), ⟨hx'2, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩
      ⟨(u, v), ⟨interior_subset huInt, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩ (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
    rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  choose x_of hx_ofM hx_of_eq using fun p : S_hit_max => p.2.2
  let Bad_δ : Set ℝ := ⋃ p : S_hit_max, ⋃ j : Fin (S1.C l).g, {(S1.δ l).1 j - ‖x_of p - (S1.C l).u j‖}
  have hBad_fin : Bad_δ.Finite := by
    let _ : Finite S_hit_max := hShit_max_fin.to_subtype
    exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
  obtain ⟨δ_seam, ⟨hδs0, hδs_lt⟩, hδs_notBad⟩ := ((Set.Ioo_infinite hδmax0).sdiff hBad_fin).nonempty
  -- Step 6: Meridian caps via `sub24Trim_pass2A_meridian_caps_on_Aext` (`03B`).
  have hDinj_inj : Set.InjOn F (euc2ProdToEuc4 ''
      (((A_ret ∪ A_ext δ_seam) ∪ Metric.cthickening δ_u (A_ext δ_seam)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
    hrinj.mono (hCth_sub_inj δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith))
  have hSph_ring : ∀ u ∈ A_ext δ_seam, ∀ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u, v.1)) ∉ Set.range sph_l.sphere.core := by
    intro u huE j hdj v
    have hj_par : S1.isParTorus l j := by by_contra hnot; linarith [huE.2.2.1 j hnot]
    have hdw_lo : (S1.δ l).1 j - δ_seam ≤ ‖u - (S1.C l).u j‖ := huE.2.2.2 j hj_par
    have hdw_pos : 0 < ‖u - (S1.C l).u j‖ := by dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j]
    let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
    have hduu' : dist u u' ≤ δ_seam := by
      have hsub : u - u' = -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
        have hc : (1 : ℝ) - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ = -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) := by
          field_simp [hdw_pos.ne']; ring
        rw [← hc]; dsimp only [u']; module
      rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
        div_mul_cancel₀ _ hdw_pos.ne']; linarith
    have hu'j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u']; rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le), div_mul_cancel₀ _ hdw_pos.ne']
    have hu'A : u' ∈ A_ret := ⟨by have := norm_sub_norm_le u' u; rw [← dist_eq_norm, dist_comm] at this; dsimp only [δ_max] at hδs_lt; linarith [huE.1],
      fun m => by
        by_cases hmj : m = j; · rw [hmj, hu'j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - u')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - u') = u' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) u', hu'j] at htri; linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]⟩
    exact (hδsph_sub (Metric.mem_thickening_iff.mpr ⟨(u', v.1), ⟨⟨hu'A, j, hu'j⟩, v.2⟩, by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; dsimp only [δ_max] at hδs_lt; linarith⟩)).2
  have hCap_all := sub24Trim_pass2A_meridian_caps_on_Aext Qv hLift S1 l sph_l G
    hK_cl hU_open hSph_avoid hSph_shell hS1_shell hηout0 hrnar0 hrloc0 hδs0 hδu0 hε0
    (by dsimp only [δ_u, δ_max] at hδs_lt ⊢; linarith) (by dsimp only [δ_max] at hδs_lt; linarith)
    (by dsimp only [δ_max] at hδs_lt; linarith) (fun j => by dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j])
    (fun j m hjm => by dsimp only [δ_max] at hδs_lt; linarith [hmgap_le j m hjm])
    hF_lt1_notK (hAext_cpt δ_seam) rfl
    (fun u hu v hv => let h := hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v hv
      ⟨h.1, h.2.1, fun hK => h.2.2 (Or.inl hK)⟩)
    hSph_ring hDinj_inj
  -- Step 7: Single-chart transverse push-down via `s32c_single_chart_pushdown_with_u_guard`!
  obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
    s32c_single_chart_pushdown_with_u_guard hOK.1 hOK.2.1 hOK.2.2.1
      (hAext_cpt δ_seam) (hAext_ne δ_seam hδs0.le) Set.subset_union_right
      (fun u ⟨huF, huNot⟩ => by
        rcases huF with huR | huE
        · refine ⟨huR, ?_⟩; by_contra hnot; push Not at hnot
          exact huNot ⟨by linarith, by linarith, fun j hnotJ => by linarith [hnot.2.2 j hnotJ], fun j _ => by linarith [huR.2 j]⟩
        · exact (huNot huE).elim)
      hδu0 hε0
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v (mem_closedBall_zero_iff.mp hv)).1)
      hDinj_inj hUf_open hLens_Uf hf_cd (K_avoid := K_cur) (U_shell := U_shell)
      (hf_sm_disj.mono_right Set.subset_union_left) (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
      (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hK
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inl hK))
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v (mem_closedBall_zero_iff.mp hv)).2.1)
      (fun p hp u huB v hv hEq =>
        Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩ (Or.inr ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huB,
          mem_closedBall_zero_iff.mpr (by dsimp only [ε] at hv; linarith)⟩, rfl⟩, hEq.symm⟩))
      (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
          have hcol : f_sm p ∈ K_col := by
            rw [hf_sm_bdry p hpB]; exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
          rw [← hEq] at hcol
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inr hcol))
      (fun p hp x hxS hfx => by
        have hxM : x ∈ A_ext δ_max := ⟨hxS.1, hxS.2.1, hxS.2.2.1, fun j hpar => by linarith [hxS.2.2.2 j hpar]⟩
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, hxM.2.2.1, fun j hpar => by linarith [hxM.2.2.2 j hpar]⟩
        have hxo := hHit_away_guard p hp x hx2 hfx
        refine hAext_int δ_seam x hxo.1 hxo.2.1 hxo.2.2 fun j hpar => lt_of_le_of_ne (hxS.2.2.2 j hpar) fun hEq => ?_
        have hpS : p ∈ S_hit_max := ⟨hp, x, hxM, hfx⟩
        have hxeq : x = x_of ⟨p, hpS⟩ := by
          have hz := hrinj
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x, 0), ⟨Or.inl (Or.inr hxM), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x_of ⟨p, hpS⟩, 0), ⟨Or.inl (Or.inr (hx_ofM ⟨p, hpS⟩)), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hfx.symm.trans (hx_of_eq ⟨p, hpS⟩))
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz
        exact hδs_notBad (Set.mem_iUnion.mpr ⟨⟨p, hpS⟩, Set.mem_iUnion.mpr ⟨j, by rw [Set.mem_singleton_iff, ← hxeq]; linarith⟩⟩))
      (fun p hp x hxS hfx =>
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxS.1, hxS.2.1, hxS.2.2.1, fun j hpar => by linarith [hxS.2.2.2 j hpar]⟩
        hsurf_cov f_sm p (hf_sm_tr p hp ⟨x, hx2, hfx.symm⟩) x hx2)
      hCap_all
  refine ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB), ?_, fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩
  refine hf'_disj.mono_right (Set.union_subset_union_right _ ?_)
  rw [← hImg_eq]
  exact Set.image_mono (Set.image_mono (Set.prod_mono Set.subset_union_left Set.Subset.rfl))

end Pass2ASingleLabel

#print axioms sub24Trim_pass2A_base_step_narrowShell

end Poincare4DModern.Core
