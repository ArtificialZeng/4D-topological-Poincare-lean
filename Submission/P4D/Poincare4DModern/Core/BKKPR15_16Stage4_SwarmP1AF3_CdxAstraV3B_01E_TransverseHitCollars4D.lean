import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact transverse-hit neighborhoods for the base and exterior collars for
tori that miss the wall. -/
noncomputable section
namespace Poincare4DModern.Core.Sub32Asm
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma local_isCompact_r2bUnitSqBdry : IsCompact r2bUnitSqBdry :=
  (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset
    (isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const) fun u hu => by
      have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
      have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), norm_nonneg u]

private lemma local_r2bUnitSqBdry_nonempty : r2bUnitSqBdry.Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by change max |(1 : ℝ)| |(0 : ℝ)| = 1; norm_num⟩

private lemma local_r2bUnitSq_norm_le_two {u : Euc 2} (hu : u ∈ r2bUnitSq) : ‖u‖ ≤ 2 := by
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), hu.1, hu.2, norm_nonneg u]

/-- **`ε`-Independent Base Hit Local Data (`sub32Asm_base_hit_local_data`)**:
Extracts `(δ_x, a_loc, b_loc, r_dom, r_tay, sgn)` at a transverse interior base hit `p_hit` with
abstract `Euc 2 × BoundaryS1` hit homotopy `PH_abs` (100% independent of collar thickness `ε`!). -/
theorem cdxAstraV3B_baseHitWallData
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_rim : ℝ} (hηr0 : 0 < η_rim)
    {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    {f_sh : Euc 2 → M} (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    {p_hit x_hit : Euc 2} (hp_mem : p_hit ∈ parabLens2D)
    (hx_lt1 : ‖x_hit‖ < 1 - η_rim / 2)
    (hx_lt2 : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖x_hit - punctureCenter st.toThickened.genus j₂‖)
    (hhit : f_sh p_hit = st.baseMap (euc2ProdToEuc4 (x_hit, 0)))
    {wall : Set M} (hwall : IsClosed wall)
    (hwallFiber : ∀ v ∈ (ClosedD2 : Set (Euc 2)), st.baseMap (euc2ProdToEuc4 (x_hit, v)) ∉ wall)
    (htr : IsManifoldTransverseAt 4 (fun u => st.baseMap (euc2ProdToEuc4 (u, 0))) f_sh x_hit p_hit) :
    let g := st.toThickened.genus
    let A_base : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧ Metric.closedBall x_hit δ_x ⊆ A_base ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2)))
        ((⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D) ∪ wall) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        euc2ProdToEuc4 (a_loc h, b_loc h) ∈ st.baseOpenDom ∧
        st.baseMap (euc2ProdToEuc4 (a_loc h, b_loc h)) = f_sh (p_hit + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball x_hit δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball x_hit δ_x))) := by
  classical
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  let A_base : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  -- Step 1: Choose `δ_x > 0` so `closedBall x_hit δ_x ⊆ A_base` and `closedBall x_hit δ_x × ClosedD2` avoids all tori!
  let O_A : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 - η_rim / 2} ∩
    ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g < ‖u - punctureCenter g j₂‖}
  have hOA_open : IsOpen O_A :=
    (isOpen_lt continuous_norm continuous_const).inter <|
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  obtain ⟨r_in, hrin0, hrin_sub⟩ := Metric.isOpen_iff.mp hOA_open x_hit ⟨hx_lt1, Set.mem_iInter.mpr hx_lt2⟩
  let K_tor : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let Fib0 : Set Euc4 := euc2ProdToEuc4 '' (({x_hit} : Set (Euc 2)) ×ˢ ClosedD2)
  have hFib0_cpt : IsCompact Fib0 :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hFib0_sub : Fib0 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (K_tor ∪ wall)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu_eq : u = x_hit := Set.mem_singleton_iff.mp hu
    rw [hu_eq]
    let p : StandardHandle := (⟨x_hit, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := fun j₂ => (hx_lt2 j₂).le
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, fun hm => ?_⟩
    rcases hm with hm | hw
    swap
    · exact hwallFiber v hv hw
    rcases Set.mem_iUnion.mp hm with ⟨j₂, htor⟩
    have hsm : st.baseMap (handleToEuc4 p) ∈ st.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
      rw [← st.base_inter_torus j₂]; exact ⟨⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩, htor⟩
    rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
    have hEq := st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hgp j₂ hqs, rfl⟩ ⟨p, hp_pb, rfl⟩ hqe
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hq_eq : ‖q.1.1 - punctureCenter g j₂‖ = punctureRadius g := hqs
    rw [h1] at hq_eq; linarith [hx_lt2 j₂]
  obtain ⟨r_sep, hrsep0, hrsep_sub⟩ := hFib0_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom (hKtor_cl.union hwall).isOpen_compl)
    hFib0_sub
  let δ_x : ℝ := min (r_in / 2) (r_sep / 2)
  have hδx0 : 0 < δ_x := lt_min (half_pos hrin0) (half_pos hrsep0)
  have hCB_sub_A : Metric.closedBall x_hit δ_x ⊆ A_base := fun u hu => by
    have h1 := hrin_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      ((min_le_left _ _).trans_lt (half_lt_self hrin0))))
    exact ⟨h1.1.le, fun j₂ => (Set.mem_iInter.mp h1.2 j₂).le⟩
  have hCB_disj_tor : Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2))) (K_tor ∪ wall) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hm
    have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (x_hit, v)) < r_sep := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (x_hit, v) = euc2ProdToEuc4 (u - x_hit, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))‖ ^ 2 = ‖u - x_hit‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hle : ‖u - x_hit‖ ≤ δ_x := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hne : ‖euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))‖ = ‖u - x_hit‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))), norm_nonneg (u - x_hit)]
      rw [hne]; exact lt_of_le_of_lt hle ((min_le_right _ _).trans_lt (half_lt_self hrsep0))
    exact (hrsep_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(x_hit, v), ⟨rfl, hv⟩, rfl⟩, hdist⟩)).2 hm
  -- Step 2: Local transverse pullback + abstract `Euc 2 × BoundaryS1` hit homotopy!
  have hz₀_mem : euc2ProdToEuc4 (x_hit, 0) ∈ st.baseOpenDom :=
    st.base_subset_dom ⟨(⟨x_hit, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
      fun j₂ => (hx_lt2 j₂).le, rfl⟩
  obtain ⟨a_loc, b_loc, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hloc⟩ :=
    sub32Asm_transverse_local_pullback_4d st.isOpen_baseOpenDom hz₀_mem st.contMDiffOn_baseMap
      (st.bij_fderiv_baseMap _ hz₀_mem) hUf_open (hLens_Uf hp_mem) hf_cd hhit htr
  obtain ⟨r_tay0, sgn, hrt0, hrt_dom, hPull⟩ :=
    bdyV2_transverse_pullback_hit_homotopy (M := Euc 2 × BoundaryS1) (fun u z => (u, z)) hδx0
      continuous_id.continuousOn hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
  obtain ⟨r_half, hrh0, hrh_sub⟩ := Metric.mem_nhds_iff.mp
    ((hb_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [hb0]; exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))
  let r_tay : ℝ := min r_tay0 (r_half / 4)
  have hrt_pos : 0 < r_tay := lt_min hrt0 (by positivity)
  have hrt_dom' : 2 * r_tay < r_dom := by linarith [min_le_left r_tay0 (r_half / 4)]
  refine ⟨δ_x, a_loc, b_loc, r_dom, r_tay, sgn, hδx0, hCB_sub_A, hCB_disj_tor, hrt_pos, hrt_dom', hloc,
    fun r_sq hr0 hrle => ?_⟩
  obtain ⟨ha_in, hb_ne, PH_abs, hPH0, hPH1, hPH_sub⟩ := hPull r_sq hr0 (hrle.trans (min_le_left _ _))
  have hb_half : ∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2 := fun u hu => by
    have hnorm : ‖r_sq • u‖ < r_half := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have hle2 := local_r2bUnitSq_norm_le_two hu
      have hrr : r_sq ≤ r_half / 4 := hrle.trans (min_le_right _ _)
      nlinarith
    have hmem : r_sq • u ∈ Metric.ball (0 : Euc 2) r_half := by simpa [Metric.mem_ball, dist_zero_right] using hnorm
    exact (mem_ball_zero_iff.mp (hrh_sub hmem)).le
  have hc_min : ∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖ := by
    have hsmul_c : ContinuousOn (fun u : Euc 2 => r_sq • u) r2bUnitSqBdry :=
      (continuous_id.const_smul r_sq).continuousOn
    have hcont_n : ContinuousOn (fun u : Euc 2 => ‖b_loc (r_sq • u)‖) r2bUnitSqBdry :=
      (ContinuousOn.comp (g := b_loc) (f := fun u : Euc 2 => r_sq • u) hb_c hsmul_c fun u hu => by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
        have := local_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu); nlinarith).norm
    obtain ⟨u_m, hum, hmin⟩ := local_isCompact_r2bUnitSqBdry.exists_isMinOn
      local_r2bUnitSqBdry_nonempty hcont_n
    have hum_ne : u_m ≠ 0 := fun h0 => by subst h0; simp [r2bUnitSqBdry] at hum
    have hpos : 0 < ‖b_loc (r_sq • u_m)‖ :=
      norm_pos_iff.mpr (hb_ne u_m (r2bUnitSqBdry_subset hum) hum_ne)
    exact ⟨‖b_loc (r_sq • u_m)‖, hpos, fun u hu => hmin hu⟩
  refine ⟨ha_in, hb_half, hc_min, PH_abs, hPH0, hPH1, fun p => ?_⟩
  rcases hPH_sub ⟨p, rfl⟩ with ⟨q, hq, hqe⟩
  rw [← hqe]; exact hq.1

theorem cdxAstraV3B_torusWallCollar
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus)
    {wall : Set M} (hwall : IsClosed wall)
    (htor : Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) wall)
    {η_Q_hit : ℝ} (hηQhit0 : 0 < η_Q_hit)
    {U_sep U_sh K_avoid K_bad_box : Set M}
    (hUsep_open : IsOpen U_sep) (hTor_sep : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ U_sep)
    (hUsh_open : IsOpen U_sh) (hTor_sh : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ U_sh)
    (hKav_cl : IsClosed K_avoid) (hKbad_cl : IsClosed K_bad_box)
    (hOpen_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hBad_disj_strict : ∀ η₀ : ℝ, 0 < η₀ →
      Disjoint (st.torusMap j₂ ''
        ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η₀ ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            Set.univ))) K_bad_box)
    {f_mid : Euc 2 → M} (hfm_cont : ContinuousOn f_mid parabLens2D)
    {F_out : Set (Euc 2)} (hFout_cpt : IsCompact F_out) (hFout_sub : F_out ⊆ parabLens2D)
    (hFout_noBase : Disjoint (f_mid '' F_out)
      (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)))
    (hFout_noTorCore : ∀ q ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_mid q ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 0))
    {M_t : ℕ} (θ_hit φ_hit : Fin M_t → BoundaryS1) (δ_x c_min : Fin M_t → ℝ)
    (hδx0 : ∀ i, 0 < δ_x i) (hcmin0 : ∀ i, 0 < c_min i)
    (hHit_Q : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x i),
      1 / 16 + η_Q_hit ≤
        ‖(s32cRotS1 (u 0) (θ_hit i)).1 - torusBaseE0‖ ^ 2 +
        ‖(s32cRotS1 (u 1) (φ_hit i)).1 - torusBaseE0‖ ^ 2) :
    ∃ (η_Q r_lo ε : ℝ) (P : C(M, M)),
      0 < η_Q ∧ η_Q ≤ η_Q_hit ∧ 0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ c_min i) ∧
      0 < ε ∧ ε < 1 / 4 ∧
      let B_tor : Set Euc4 :=
        (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := st.torusMap j₂ '' B_tor
      S_box ⊆ U_sep ∧ S_box ⊆ U_sh ∧
      Disjoint S_box (K_avoid ∪ wall) ∧ Disjoint S_box K_bad_box ∧
      (∀ x ∉ S_box, P x = x) ∧
      (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (st.torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_mid q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D) ∧
      (∀ i : Fin M_t, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1)) ∈ st.torusOpenDom j₂ ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid ∪ wall ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉ K_bad_box ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉
            st.toThickened.thickening) := by
  obtain ⟨η, lo, ε, P, hη, hη', hlo, hlo', hmin, hε, hε', hsep, hsh, hav, hbad,
      hout, hin, hrad, hclr, hcol⟩ := sub32Asm_torus_collar_params st j₂ hηQhit0
    hUsep_open hTor_sep (hUsh_open.inter hwall.isOpen_compl)
    (fun y hy => ⟨hTor_sh hy, Set.disjoint_left.mp htor hy⟩)
    hKav_cl hKbad_cl hOpen_disj_av hBad_disj_strict hfm_cont hFout_cpt hFout_sub
    hFout_noBase hFout_noTorCore θ_hit φ_hit δ_x c_min hδx0 hcmin0 hHit_Q
  refine ⟨η, lo, ε, P, hη, hη', hlo, hlo', hmin, hε, hε', hsep,
    fun y hy => (hsh hy).1, hav.union_right (Set.disjoint_left.mpr fun y hy => (hsh hy).2),
    hbad, hout, hin, hrad, hclr, ?_⟩
  intro i u hu s hs hs' w
  obtain ⟨hD, hS, ⟨hU, hW⟩, hA, hB, hSt⟩ := hcol i u hu s hs hs' w
  exact ⟨hD, hS, hU, fun h => h.elim hA hW, hB, hSt⟩

#print axioms cdxAstraV3B_baseHitWallData
#print axioms cdxAstraV3B_torusWallCollar

end Poincare4DModern.Core.Sub32Asm
