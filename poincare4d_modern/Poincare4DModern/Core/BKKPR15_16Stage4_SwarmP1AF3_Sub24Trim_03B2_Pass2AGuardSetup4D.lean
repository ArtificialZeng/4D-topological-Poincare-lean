import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03B_Pass2AMeridianCaps4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 03B2: Pass 2A Geometric Margins & `K_guard` Setup
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03B2_Pass2AGuardSetup4D`)

Packages the geometric separation margins `(m_rad, m_in, m_gap, m_sep, η_out, r_nar_eff, r_loc, ε_guard)`
and closed guard set `K_guard` around `{‖u‖ = 1}`, `B_nar`, and `.localFill` puncture seams for
single-label Pass 2A (`Sub24Trim_03C`), keeping every module strictly `< 600` lines.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section Pass2AGuardSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- Constructs all positive Pass-2A geometric margins and proves the closedness & disjointness
of `K_guard := F '' (euc2ProdToEuc4 '' (B_guard × closedBall 0 (1 + 2 * ε_guard)))` from `K_img ∪ K_col`. -/
lemma sub24Trim_pass2A_exists_guard_setup
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {c_out : ℝ} {Z_bdry : Set M} (l : Qv.Q.S.κ) {sphCore : Set M} {x_hit : Euc 2}
    (G : Sub24TrimPass2AGuard Qv hLift S1 c_out Z_bdry l sphCore x_hit)
    (hx_open : x_hit ∈ OpenD2)
    (hx_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x_hit - (S1.C l).u j‖)
    {K_cur K_img K_col : Set M} (hKimg_cl : IsClosed K_img) (hKcol_cl : IsClosed K_col)
    (hBase_sub_K : s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ⊆ K_cur)
    (hfpre_disj_K : Disjoint K_img K_cur)
    (hfpre_disj_Bbox : Disjoint K_img
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBox (cliffR0 + G.ε_r) G.y_lo G.y_hi G.D_dir))
    (hKcol_disj_K : Disjoint K_col K_cur)
    {r_inj η_col : ℝ} (hrinj0 : 0 < r_inj) (hηcol0 : 0 < η_col)
    (hηcol_sub : Metric.thickening η_col
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1) ⊆
      euc2ProdToEuc4 ⁻¹' ((S1.B.base l).UF (S1.ρ l) ∩ (S1.B.base l).F (S1.ρ l) ⁻¹' K_colᶜ)) :
    let F := (S1.B.base l).F (S1.ρ l)
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
    let B_nar : Set (Euc 2) := G.D_body.φ '' G.S_w
    ∃ (m_rad m_in m_gap m_sep η_out r_nar_eff r_loc ε_guard : ℝ),
      0 < m_rad ∧ (∀ j, m_rad ≤ (S1.δ l).1 j) ∧
      0 < m_in ∧ (∀ j, m_in ≤ 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j)) ∧
      0 < m_gap ∧ (∀ j m, j ≠ m → m_gap ≤ ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m)) ∧
      0 < m_sep ∧
      (Metric.thickening m_sep B_nar ⊆ OpenD2 ∩
        ⋂ (j : Fin (S1.C l).g) (_ : S1.isParTorus l j), (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j))ᶜ) ∧
      0 < η_out ∧ η_out ≤ 1 / 8 ∧
      (∀ j, 2 * η_out < 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j)) ∧
      η_out ≤ (1 - ‖x_hit‖) / 4 ∧
      0 < r_nar_eff ∧ 2 * r_nar_eff < m_sep ∧ r_nar_eff ≤ Metric.infDist x_hit B_nar / 4 ∧
      0 < r_loc ∧ (∀ j m, j ≠ m → 4 * r_loc < ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m)) ∧
      (∀ j, r_loc ≤ (‖x_hit - (S1.C l).u j‖ - (S1.δ l).1 j) / 4) ∧
      0 < ε_guard ∧
      let B_guard : Set (Euc 2) :=
        {u ∈ A_ret | 1 - 2 * η_out ≤ ‖u‖ ∨ Metric.infDist u B_nar ≤ 2 * r_nar_eff ∨
          ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc}
      let K_guard : Set M := F '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard)))
      IsClosed K_guard ∧ Disjoint K_img K_guard ∧ Disjoint K_col K_guard := by
  classical
  intro F A_ret B_nar
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  have hKret_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ (S1.B.base l).UF (S1.ρ l) := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
    exact hOK.2.2.2.1 ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
  have hBnar_cpt : IsCompact B_nar :=
    G.hSw_cpt.image_of_continuousOn (G.D_body.cd_φ.continuousOn.mono
      (G.hSw_sub.trans (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2))))
  have hBnar_ne : B_nar.Nonempty := G.hSw_ne.image _
  have hF_outer_K : ∀ u ∈ A_ret, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ ≤ 1 → F (euc2ProdToEuc4 (u, v)) ∈ K_cur :=
    fun u _ hu1 v hv => by
      have h2 : (1 / 2 : ℝ) • u ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
      let p_col : outerCollarAnnulus :=
        ⟨(⟨(1 / 2 : ℝ) • u, h2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
          change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
      have hcol_eq : (Qv.Q.S.outerCollar l).collarMap p_col = F (euc2ProdToEuc4 (u, v)) := by
        rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col (by
          change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num)]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, p_col, smul_smul]
      rw [← hcol_eq]
      refine hBase_sub_K (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨l, p_col, ?_, rfl⟩)))))))
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
  have hF_locSeam_K : ∀ u ∈ A_ret, ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
      ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ∀ v : Euc 2, ‖v‖ ≤ 1 → F (euc2ProdToEuc4 (u, v)) ∈ K_cur :=
    fun u huA j hnot hj v hv => by
      refine hBase_sub_K (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩))
      cases hk : S1.kind l j with
      | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill => exact ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hj.le, rfl⟩, rfl⟩
  let m_rad : ℝ := if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
    (Finset.univ.image fun j => (S1.δ l).1 j).min' (h.image _) else 1
  have hmrad0 : 0 < m_rad := by
    dsimp only [m_rad]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact (S1.C l).size_pos (S1.δ l) j
    · exact zero_lt_one
  have hmrad_le : ∀ j, m_rad ≤ (S1.δ l).1 j := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_rad]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_in : ℝ := if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
    (Finset.univ.image fun j => 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j)).min' (h.image _) else 1
  have hmin0 : 0 < m_in := by
    dsimp only [m_in]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; linarith [(S1.C l).size_in (S1.δ l) j]
    · exact zero_lt_one
  have hmin_le : ∀ j, m_in ≤ 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j) := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_in]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_gap : ℝ := if h : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty then
    (Finset.univ.offDiag.image fun q => ‖(S1.C l).u q.1 - (S1.C l).u q.2‖ - ((S1.δ l).1 q.1 + (S1.δ l).1 q.2)).min' (h.image _) else 1
  have hmgap0 : 0 < m_gap := by
    dsimp only [m_gap]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨⟨j, m⟩, hjm, rfl⟩
      linarith [(S1.C l).size_gap (S1.δ l) (Finset.mem_offDiag.mp hjm).2.2]
    · exact zero_lt_one
  have hmgap_le : ∀ j m, j ≠ m → m_gap ≤ ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m) := fun j m hjm => by
    have hmem : (j, m) ∈ (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)) :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ m, hjm⟩
    have hne : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty := ⟨(j, m), hmem⟩
    dsimp only [m_gap]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  let U_sep : Set (Euc 2) := OpenD2 ∩
    ⋂ (j : Fin (S1.C l).g) (_ : S1.isParTorus l j), (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j))ᶜ
  obtain ⟨m_sep, hmsep0, hmsep_sub⟩ := hBnar_cpt.exists_thickening_subset_open
    (Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      Metric.isClosed_closedBall.isOpen_compl)) (by
      rintro _ ⟨w, hw, rfl⟩
      have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 :=
        Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2) (G.hSw_sub hw)
      have hopen : G.D_body.φ w ∈ G.D_body.openImg := G.D_body.maps_to ▸ ⟨w, hw2, rfl⟩
      exact ⟨Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1) (G.hDsmall hopen),
        Set.mem_iInter₂.mpr fun j hPar hm => Set.disjoint_left.mp (G.hPar_disj j hPar) hm ⟨w, hw, rfl⟩⟩)
  have hxhit_lt1 : ‖x_hit‖ < 1 := mem_ball_zero_iff.mp hx_open
  have hxhit_dB : 0 < Metric.infDist x_hit B_nar :=
    (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mp G.hx_not_Bnar
  let m_xhit_punc : ℝ := if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
    (Finset.univ.image fun j => ‖x_hit - (S1.C l).u j‖ - (S1.δ l).1 j).min' (h.image _) else 1
  have hmxhit0 : 0 < m_xhit_punc := by
    dsimp only [m_xhit_punc]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; linarith [hx_ret j]
    · exact zero_lt_one
  have hmxhit_le : ∀ j, m_xhit_punc ≤ ‖x_hit - (S1.C l).u j‖ - (S1.δ l).1 j := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_xhit_punc]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let S_bad0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ‖u‖ = 1 ∨ ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ×ˢ
      Metric.closedBall (0 : Euc 2) 1
  have hSbad0_cpt : IsCompact S_bad0 := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
          ⋃ j : Fin (S1.C l).g, if S1.isParTorus l j then ∅ else {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by ext u; simp
      rw [hEq]; exact isClosed_iUnion_of_finite fun j => by
        by_cases hp : S1.isParTorus l j
        · simp only [hp, ↓reduceIte]; exact isClosed_empty
        · simp only [hp, ↓reduceIte]; exact isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
    exact (hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter ((isClosed_eq continuous_norm continuous_const).union hLoc_cl))
      fun _ h => h.1).prod (isCompact_closedBall (0 : Euc 2) 1)
  let W_g : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' ((S1.B.base l).UF (S1.ρ l) ∩ F ⁻¹' (K_img ∪ K_col)ᶜ)
  have hWg_open : IsOpen W_g :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 (hKimg_cl.union hKcol_cl).isOpen_compl).preimage euc2ProdToEuc4CLM.continuous
  obtain ⟨η₀, hη₀0, hη₀_sub⟩ := hSbad0_cpt.exists_thickening_subset_open hWg_open (by
    rintro ⟨u, v⟩ ⟨⟨huA, hu1 | ⟨j, hnot, hj⟩⟩, hv⟩
    · refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, fun h => h.elim
        (fun hi => Set.disjoint_left.mp hfpre_disj_K hi (hF_outer_K u huA hu1 v (mem_closedBall_zero_iff.mp hv)))
        (fun hc => Set.disjoint_left.mp hKcol_disj_K hc (hF_outer_K u huA hu1 v (mem_closedBall_zero_iff.mp hv)))⟩
    · refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, fun h => h.elim
        (fun hi => Set.disjoint_left.mp hfpre_disj_K hi (hF_locSeam_K u huA j hnot hj v (mem_closedBall_zero_iff.mp hv)))
        (fun hc => Set.disjoint_left.mp hKcol_disj_K hc (hF_locSeam_K u huA j hnot hj v (mem_closedBall_zero_iff.mp hv)))⟩)
  let η_out : ℝ := min (min (η₀ / 4) (1 / 8)) (min (m_in / 8) ((1 - ‖x_hit‖) / 4))
  have hηout0 : 0 < η_out := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by linarith))
  have hηout_le1 : 2 * η_out < η₀ := by have : η_out ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hηout_le8 : η_out ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  let r_nar_eff : ℝ := min (min G.r_nar (m_sep / 4)) (Metric.infDist x_hit B_nar / 4)
  have hrnar0 : 0 < r_nar_eff := lt_min (lt_min G.hrnar0 (by positivity)) (by positivity)
  have hrnar_G : r_nar_eff ≤ G.r_nar := (min_le_left _ _).trans (min_le_left _ _)
  let r_loc : ℝ := min (min (η₀ / 4) (m_gap / 8)) (min (m_in / 8) (m_xhit_punc / 4))
  have hrloc0 : 0 < r_loc := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hrloc_le : 2 * r_loc < η₀ := by have : r_loc ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  let ε_guard : ℝ := min (min (η₀ / 4) (η_col / 4)) (min G.ε_box (r_inj / 8))
  have hεg0 : 0 < ε_guard := lt_min (lt_min (by positivity) (by positivity)) (lt_min G.hεbox0 (by positivity))
  have hεg_le : 2 * ε_guard < η₀ := by have : ε_guard ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hεg_col : 2 * ε_guard < η_col := by have : ε_guard ≤ η_col / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hεg_box : ε_guard ≤ G.ε_box := (min_le_right _ _).trans (min_le_left _ _)
  let B_guard : Set (Euc 2) :=
    {u ∈ A_ret | 1 - 2 * η_out ≤ ‖u‖ ∨ Metric.infDist u B_nar ≤ 2 * r_nar_eff ∨
      ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc}
  have hBg_cpt : IsCompact B_guard := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} := by
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} =
          ⋃ j : Fin (S1.C l).g, if S1.isParTorus l j then ∅ else {u : Euc 2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} := by ext u; simp
      rw [hEq]; exact isClosed_iUnion_of_finite fun j => by
        by_cases hp : S1.isParTorus l j
        · simp only [hp, ↓reduceIte]; exact isClosed_empty
        · simp only [hp, ↓reduceIte]; exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    exact hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter ((isClosed_le continuous_const continuous_norm).union
        ((isClosed_le (Metric.continuous_infDist_pt B_nar) continuous_const).union hLoc_cl))) fun _ h => h.1
  have hBg_in_Wg : ∀ u ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_guard → (u, v) ∈ W_g := by
    intro u ⟨huA, hcase⟩ v hv
    obtain ⟨v', hv'1, hdv⟩ := sub24Trim_p2a_radial_proj_unit_dist v (2 * ε_guard) (by positivity) hv
    rcases hcase with hout | hnar | ⟨j, hnot, hloc⟩
    · refine hη₀_sub (Metric.mem_thickening_iff.mpr ?_)
      have hu_pos : 0 < ‖u‖ := by linarith
      let u' : Euc 2 := ‖u‖⁻¹ • u
      have hu'1 : ‖u'‖ = 1 := by dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hu'A : u' ∈ A_ret := ⟨hu'1.le, fun j => by have := norm_sub_norm_le u' ((S1.C l).u j); rw [hu'1] at this; linarith [(S1.C l).size_in (S1.δ l) j]⟩
      refine ⟨(u', v'), ⟨⟨hu'A, Or.inl hu'1⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, lt_of_le_of_lt hdv hεg_le⟩
      rw [dist_eq_norm, show u - u' = -(‖u‖⁻¹ - 1) • u by dsimp only [u']; module, norm_smul, norm_neg,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact one_le_inv₀ hu_pos |>.mpr huA.1),
        sub_mul, one_mul, inv_mul_cancel₀ hu_pos.ne']; linarith
    · have hcol_mem : (u, v) ∈ Metric.thickening η_col (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        Metric.mem_thickening_iff.mpr ⟨(u, v'), ⟨huA, mem_closedBall_zero_iff.mpr hv'1⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact lt_of_le_of_lt hdv hεg_col⟩
      have hcol_ok := hηcol_sub hcol_mem
      exact ⟨hcol_ok.1, fun h => h.elim
        (fun hi => Set.disjoint_left.mp hfpre_disj_Bbox hi (G.hNar_in_box u (hnar.trans (by linarith)) v (by linarith)))
        hcol_ok.2⟩
    · refine hη₀_sub (Metric.mem_thickening_iff.mpr ?_)
      have hdu_pos : 0 < ‖u - (S1.C l).u j‖ := lt_of_lt_of_le ((S1.C l).size_pos (S1.δ l) j) (huA.2 j)
      let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
      have hu'j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
        dsimp only [u']; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdu_pos.le), div_mul_cancel₀ _ hdu_pos.ne']
      have hu'A : u' ∈ A_ret := ⟨by
        calc ‖u'‖ = ‖(S1.C l).u j + (u' - (S1.C l).u j)‖ := by abel_nf
          _ ≤ ‖(S1.C l).u j‖ + ‖u' - (S1.C l).u j‖ := norm_add_le _ _
          _ ≤ 1 := by rw [hu'j]; exact ((S1.C l).size_in (S1.δ l) j).le, fun m => by
        by_cases hmj : m = j; · rw [hmj, hu'j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - u')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - u') = u' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) u', hu'j] at htri; linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]⟩
      have hduu' : dist u u' ≤ 2 * r_loc := by
        have hsub : u - u' = ((‖u - (S1.C l).u j‖ - (S1.δ l).1 j) / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
          have hc : (1 : ℝ) - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ = (‖u - (S1.C l).u j‖ - (S1.δ l).1 j) / ‖u - (S1.C l).u j‖ := by
            field_simp [hdu_pos.ne']
          rw [← hc]; dsimp only [u']; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [huA.2 j]) hdu_pos.le),
          div_mul_cancel₀ _ hdu_pos.ne']; linarith
      refine ⟨(u', v'), ⟨⟨hu'A, Or.inr ⟨j, hnot, hu'j⟩⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_le_of_lt hduu' hrloc_le, lt_of_le_of_lt hdv hεg_le⟩
  refine ⟨m_rad, m_in, m_gap, m_sep, η_out, r_nar_eff, r_loc, ε_guard,
    hmrad0, hmrad_le, hmin0, hmin_le, hmgap0, hmgap_le, hmsep0, hmsep_sub,
    hηout0, hηout_le8,
    fun j => by have : η_out ≤ m_in / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith [hmin_le j, hmin0],
    (min_le_right _ _).trans (min_le_right _ _),
    hrnar0,
    by have : r_nar_eff ≤ m_sep / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith,
    min_le_right _ _,
    hrloc0,
    fun j m hjm => by have : r_loc ≤ m_gap / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith [hmgap_le j m hjm, hmgap0],
    fun j => by have : r_loc ≤ m_xhit_punc / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith [hmxhit_le j],
    hεg0, ?_, ?_, ?_⟩
  · have h1 : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard))) :=
      (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_guard))).image euc2ProdToEuc4CLM.continuous
    exact (h1.image_of_continuousOn (hOK.2.1.continuousOn.mono (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).1))).isClosed
  · rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hy)
  · rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hy)

end Pass2AGuardSetup

#print axioms sub24Trim_pass2A_exists_guard_setup

end Poincare4DModern.Core
