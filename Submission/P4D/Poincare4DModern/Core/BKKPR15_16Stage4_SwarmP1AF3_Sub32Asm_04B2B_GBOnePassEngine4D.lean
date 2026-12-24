import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2A_GBPushoutHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Assembly — Module 04B2B: Acyclic One-Pass Simultaneous Stage-2 `GB` Engine
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D`)

Implements Steps 3–4 of the acyclic ONE-PASS simultaneous Stage-2 `GB` push-down engine:
1. `sub32Asm_base_hit_local_data` & `sub32Asm_torus_hit_local_data`: extracts local transverse
   pullback coordinates `(a_loc, b_loc)`, collar clearance radius `δ_x`, Taylor radius `r_tay`,
   and an `ε`-independent abstract homotopy `PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1)`
   via `BdyV2_06A.bdyV2_transverse_pullback_hit_homotopy` on `Euc 2 × BoundaryS1`.
2. `sub32Asm_onePass_GB_family_engine`: given a finite family of pairwise-disjoint
   `SmoothModelSurfaceStage4D` stages with small-radius vertical-corridor cap data (`BdyV2_06A`),
   a `K_pre_nobB ∪ K_bB`-clear continuous disc `f₂`, and clean collar-vs-`M_B` strip data:
   - calls `sub32Asm_gb_resmooth_and_shear` (04B1),
   - picks pairwise-disjoint vertical-strip square radii `r_sq` avoiding `P_MB_int`,
   - runs simultaneous base pushouts (`sub32Asm_base_collar_params` + `sub32Asm_foldr_pushout_props`),
   - runs simultaneous torus pushouts (`sub32Asm_torus_collar_params` + `sub32Asm_foldr_pushout_props`),
   - lifts per-hit vertical-corridor cap data via `BdyV2_06A.bdyV2_lift_stage_base/torus_corridor_radius`
     + `BdyV2_06A.bdyV2_hit_homotopy_to_corridor_cap_sq`, and
   - executes ONE `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor` to clear ALL stages simultaneously
     while preserving `K_pre_nobB`, boundary `Φ_col`, the strict `(c, L)`-shell, and literal `03D2C`
     vertical corridor `hf_vert_corridor`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: `ε`-Independent Per-Hit Local Transverse Pullbacks & Abstract Homotopies -/

section LocalHitData

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub32Asm_rad_smul_eq_projS1 (c : ℝ) {v : Euc 2} (hv : v ≠ 0) :
    (c / ‖v‖) • v = c • (r2bProjS1 v).1 := by
  have hproj : (r2bProjS1 v : Euc 2) = ‖v‖⁻¹ • v := by
    unfold r2bProjS1; rw [dite_eq_right hv]
  rw [hproj, smul_smul, div_eq_mul_inv]

private lemma sub32Asm_isCompact_r2bUnitSqBdry : IsCompact r2bUnitSqBdry :=
  (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset
    (isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const) fun u hu => by
      have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
      have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), norm_nonneg u]

private lemma sub32Asm_r2bUnitSqBdry_nonempty : r2bUnitSqBdry.Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by change max |(1 : ℝ)| |(0 : ℝ)| = 1; norm_num⟩

private lemma sub32Asm_r2bUnitSq_norm_le_two {u : Euc 2} (hu : u ∈ r2bUnitSq) : ‖u‖ ≤ 2 := by
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), hu.1, hu.2, norm_nonneg u]

/-- **`ε`-Independent Base Hit Local Data (`sub32Asm_base_hit_local_data`)**:
Extracts `(δ_x, a_loc, b_loc, r_dom, r_tay, sgn)` at a transverse interior base hit `p_hit` with
abstract `Euc 2 × BoundaryS1` hit homotopy `PH_abs` (100% independent of collar thickness `ε`!). -/
lemma sub32Asm_base_hit_local_data
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_rim : ℝ} (hηr0 : 0 < η_rim)
    {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    {f_sh : Euc 2 → M} (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    {p_hit x_hit : Euc 2} (hp_mem : p_hit ∈ parabLens2D)
    (hx_lt1 : ‖x_hit‖ < 1 - η_rim / 2)
    (hx_lt2 : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖x_hit - punctureCenter st.toThickened.genus j₂‖)
    (hhit : f_sh p_hit = st.baseMap (euc2ProdToEuc4 (x_hit, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u => st.baseMap (euc2ProdToEuc4 (u, 0))) f_sh x_hit p_hit) :
    let g := st.toThickened.genus
    let A_base : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧ Metric.closedBall x_hit δ_x ⊆ A_base ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2)))
        (⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D) ∧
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
  have hFib0_sub : Fib0 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' K_torᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu_eq : u = x_hit := Set.mem_singleton_iff.mp hu
    rw [hu_eq]
    let p : StandardHandle := (⟨x_hit, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := fun j₂ => (hx_lt2 j₂).le
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, fun hm => ?_⟩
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
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtor_cl.isOpen_compl)
    hFib0_sub
  let δ_x : ℝ := min (r_in / 2) (r_sep / 2)
  have hδx0 : 0 < δ_x := lt_min (half_pos hrin0) (half_pos hrsep0)
  have hCB_sub_A : Metric.closedBall x_hit δ_x ⊆ A_base := fun u hu => by
    have h1 := hrin_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      ((min_le_left _ _).trans_lt (half_lt_self hrin0))))
    exact ⟨h1.1.le, fun j₂ => (Set.mem_iInter.mp h1.2 j₂).le⟩
  have hCB_disj_tor : Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2))) K_tor := by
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
      have hle2 := sub32Asm_r2bUnitSq_norm_le_two hu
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
        have := sub32Asm_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu); nlinarith).norm
    obtain ⟨u_m, hum, hmin⟩ := sub32Asm_isCompact_r2bUnitSqBdry.exists_isMinOn
      sub32Asm_r2bUnitSqBdry_nonempty hcont_n
    have hum_ne : u_m ≠ 0 := fun h0 => by subst h0; simp [r2bUnitSqBdry] at hum
    have hpos : 0 < ‖b_loc (r_sq • u_m)‖ :=
      norm_pos_iff.mpr (hb_ne u_m (r2bUnitSqBdry_subset hum) hum_ne)
    exact ⟨‖b_loc (r_sq • u_m)‖, hpos, fun u hu => hmin hu⟩
  refine ⟨ha_in, hb_half, hc_min, PH_abs, hPH0, hPH1, fun p => ?_⟩
  rcases hPH_sub ⟨p, rfl⟩ with ⟨q, hq, hqe⟩
  rw [← hqe]; exact hq.1

/-- **`ε`-Independent Torus Hit Local Data (`sub32Asm_torus_hit_local_data`)**:
Extracts `(δ_x, a_loc, b_loc, r_dom, r_tay, sgn)` at a transverse torus hit `p_hit` with
`1/16 + 2 * η_Q_hit ≤ Q(θ_hit, φ_hit)` and abstract `Euc 2 × BoundaryS1` hit homotopy `PH_abs`! -/
lemma sub32Asm_torus_hit_local_data
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus)
    {η_Q_hit : ℝ} (hηQh0 : 0 < η_Q_hit)
    {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    {f_sh : Euc 2 → M} (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    {p_hit : Euc 2} {θ_hit φ_hit : BoundaryS1} (hp_mem : p_hit ∈ parabLens2D)
    (hQ_ge : 1 / 16 + 2 * η_Q_hit ≤ ‖θ_hit.1 - torusBaseE0‖ ^ 2 + ‖φ_hit.1 - torusBaseE0‖ ^ 2)
    (hhit : f_sh p_hit = st.torusMap j₂ (torusThickMap θ_hit.1 φ_hit.1 0))
    (htr : IsManifoldTransverseAt 4
      (fun u => st.torusMap j₂ (r2bTorusLocalMap θ_hit φ_hit (euc2ProdToEuc4 (u, 0)))) f_sh 0 p_hit) :
    ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x,
        1 / 16 + η_Q_hit ≤
          ‖(s32cRotS1 (u 0) θ_hit).1 - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (u 1) φ_hit).1 - torusBaseE0‖ ^ 2) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        r2bTorusLocalMap θ_hit φ_hit (euc2ProdToEuc4 (a_loc h, b_loc h)) ∈ st.torusOpenDom j₂ ∧
        st.torusMap j₂ (r2bTorusLocalMap θ_hit φ_hit (euc2ProdToEuc4 (a_loc h, b_loc h))) = f_sh (p_hit + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball (0 : Euc 2) δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) δ_x))) := by
  classical
  -- Step 1: Choose `δ_x > 0` keeping `Q(rot (u 0) θ_hit, rot (u 1) φ_hit) ≥ 1/16 + η_Q_hit`!
  let Q_loc : Euc 2 → ℝ := fun u =>
    ‖(s32cRotS1 (u 0) θ_hit).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ_hit).1 - torusBaseE0‖ ^ 2
  have hQloc_c : Continuous Q_loc := by
    have hrot : ∀ θ : BoundaryS1, Continuous (fun t : ℝ => (s32cRotS1 t θ).1) := fun θ => by
      have hEq : (fun t : ℝ => (s32cRotS1 t θ).1) = fun t =>
          WithLp.toLp 2 ![Real.cos t * θ.1 0 - Real.sin t * θ.1 1, Real.sin t * θ.1 0 + Real.cos t * θ.1 1] := rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
        · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
    exact (((hrot θ_hit).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub continuous_const).norm.pow 2
      |>.add
      ((((hrot φ_hit).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).norm.pow 2)
  have hQ0 : 1 / 16 + η_Q_hit < Q_loc 0 := by
    have h0 : Q_loc 0 = ‖θ_hit.1 - torusBaseE0‖ ^ 2 + ‖φ_hit.1 - torusBaseE0‖ ^ 2 := by
      dsimp only [Q_loc, s32cRotS1]; simp [rotAngle2D_zero]
    linarith
  obtain ⟨r_q, hrq0, hrq_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hQloc_c) 0 hQ0
  let δ_x : ℝ := r_q / 2
  have hδx0 : 0 < δ_x := half_pos hrq0
  have hCB_Q : ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x, 1 / 16 + η_Q_hit ≤ Q_loc u := fun u hu =>
    (hrq_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (half_lt_self hrq0)))).le
  -- Step 2: Local transverse pullback + abstract `Euc 2 × BoundaryS1` hit homotopy!
  let Ψ_loc : Euc4 → M := fun z => st.torusMap j₂ (r2bTorusLocalMap θ_hit φ_hit z)
  let U_loc : Set Euc4 := r2bTorusLocalMap θ_hit φ_hit ⁻¹' st.torusOpenDom j₂
  have hUloc_open : IsOpen U_loc :=
    (st.isOpen_torusOpenDom j₂).preimage (contDiff_r2bTorusLocalMap θ_hit φ_hit).continuous
  have hq_mem : (θ_hit, φ_hit) ∈ torusPunctured2D := by
    show (1 / 16 : ℝ) ≤ _; linarith
  have h0_tor : torusThickMap θ_hit.1 φ_hit.1 0 ∈ st.torusOpenDom j₂ :=
    st.torus_subset_dom j₂ ⟨((θ_hit, φ_hit), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq_mem, trivial⟩, rfl⟩
  have hz₀_mem : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc := by
    change r2bTorusLocalMap θ_hit φ_hit (euc2ProdToEuc4 (0, 0)) ∈ st.torusOpenDom j₂
    rw [r2bTorusLocalMap_zero_left]; exact h0_tor
  have hΨloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_loc U_loc :=
    (st.contMDiffOn_torusMap j₂).comp (contDiff_r2bTorusLocalMap θ_hit φ_hit).contMDiff.contMDiffOn fun _ hz => hz
  have hΨloc_bij := sub32Asm_torusLocal_bij_fderiv_zero (st.isOpen_torusOpenDom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) h0_tor
  have hhit' : f_sh p_hit = Ψ_loc (euc2ProdToEuc4 (0, 0)) := by
    dsimp only [Ψ_loc]; rw [r2bTorusLocalMap_zero_left]; exact hhit
  obtain ⟨a_loc, b_loc, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hloc⟩ :=
    sub32Asm_transverse_local_pullback_4d hUloc_open hz₀_mem hΨloc_cd hΨloc_bij
      hUf_open (hLens_Uf hp_mem) hf_cd hhit' htr
  obtain ⟨r_tay0, sgn, hrt0, hrt_dom, hPull⟩ :=
    bdyV2_transverse_pullback_hit_homotopy (M := Euc 2 × BoundaryS1) (fun u z => (u, z)) hδx0
      continuous_id.continuousOn hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
  obtain ⟨r_half, hrh0, hrh_sub⟩ := Metric.mem_nhds_iff.mp
    ((hb_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [hb0]; exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))
  let r_tay : ℝ := min r_tay0 (r_half / 4)
  have hrt_pos : 0 < r_tay := lt_min hrt0 (by positivity)
  have hrt_dom' : 2 * r_tay < r_dom := by linarith [min_le_left r_tay0 (r_half / 4)]
  refine ⟨δ_x, a_loc, b_loc, r_dom, r_tay, sgn, hδx0, hCB_Q, hrt_pos, hrt_dom', hloc, fun r_sq hr0 hrle => ?_⟩
  obtain ⟨ha_in, hb_ne, PH_abs, hPH0, hPH1, hPH_sub⟩ := hPull r_sq hr0 (hrle.trans (min_le_left _ _))
  have hb_half : ∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2 := fun u hu => by
    have hnorm : ‖r_sq • u‖ < r_half := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have hle2 := sub32Asm_r2bUnitSq_norm_le_two hu
      have hrr : r_sq ≤ r_half / 4 := hrle.trans (min_le_right _ _)
      nlinarith
    exact (mem_ball_zero_iff.mp (hrh_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))).le
  have hc_min : ∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖ := by
    have hsmul_c : ContinuousOn (fun u : Euc 2 => r_sq • u) r2bUnitSqBdry :=
      (continuous_id.const_smul r_sq).continuousOn
    have hcont_n : ContinuousOn (fun u : Euc 2 => ‖b_loc (r_sq • u)‖) r2bUnitSqBdry :=
      (ContinuousOn.comp (g := b_loc) (f := fun u : Euc 2 => r_sq • u) hb_c hsmul_c fun u hu => by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
        have := sub32Asm_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu); nlinarith).norm
    obtain ⟨u_m, hum, hmin⟩ := sub32Asm_isCompact_r2bUnitSqBdry.exists_isMinOn
      sub32Asm_r2bUnitSqBdry_nonempty hcont_n
    have hum_ne : u_m ≠ 0 := fun h0 => by subst h0; simp [r2bUnitSqBdry] at hum
    have hpos : 0 < ‖b_loc (r_sq • u_m)‖ :=
      norm_pos_iff.mpr (hb_ne u_m (r2bUnitSqBdry_subset hum) hum_ne)
    exact ⟨‖b_loc (r_sq • u_m)‖, hpos, fun u hu => hmin hu⟩
  refine ⟨ha_in, hb_half, hc_min, PH_abs, hPH0, hPH1, fun p => ?_⟩
  rcases hPH_sub ⟨p, rfl⟩ with ⟨q, hq, hqe⟩
  rw [← hqe]; exact hq.1

end LocalHitData

/-! ## Section 2: Acyclic One-Pass Simultaneous Stage-2 `GB` Family Engine -/

section OnePassGBEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub32Asm_build_base_corridor_cap
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {x_hit : Euc 2} {ε_b δ_x : ℝ} (hεb0 : 0 < ε_b) (hδx0 : 0 < δ_x)
    {K_bad_cap K_bB K_MB U_sh : Set M}
    (hCol_open : ∀ u ∈ Metric.closedBall x_hit δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
      euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom)
    (hCol_clr : ∀ u ∈ Metric.closedBall x_hit δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
      let y := st.baseMap (euc2ProdToEuc4 (u, s • w.1))
      y ∉ K_bad_cap ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_sh)
    (hCor : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (x_hit, (1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
        (∀ y ∈ Set.range H_all ∪ Set.range D_outer, y ∈ U_sh) ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (g_bdry : Euc 2 → M) (sgn : Bool)
    (PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1))
    (hPH_in : ∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball x_hit δ_x)
    (hPH0 : ∀ z : BoundaryS1,
      st.baseMap (euc2ProdToEuc4 ((PH_abs (0, z)).1, (1 + ε_b) • (PH_abs (0, z)).2.1)) =
        g_bdry (bdyV2SqLift z))
    (hPH1 : ∀ z : BoundaryS1, PH_abs (1, z) = (x_hit, if sgn then z else r2bReflS1 z)) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = g_bdry u) ∧
      Disjoint (G '' r2bUnitSq) K_bad_cap ∧
      G '' r2bUnitSq ⊆ U_sh ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  obtain ⟨H_all, D_outer, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
    bdyV2_lift_stage_base_corridor_radius st hεb0
      (K_bad := K_bad_cap) (K_bB := K_bB) (K_MB := K_MB) (U_shell := U_sh)
      (fun s hs1 hs2 w => hCol_open x_hit (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w)
      (fun s hs1 hs2 w => hCol_clr x_hit (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w)
      hCor
  let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z => st.baseMap (euc2ProdToEuc4 (u, (1 + ε_b) • z.1))
  have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball x_hit δ_x ×ˢ Set.univ) :=
    st.contMDiffOn_baseMap.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_b)))).continuousOn
      fun p hp => hCol_open p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_b) (by linarith) le_rfl p.2
  have hΨ_clr : ∀ u ∈ Metric.ball x_hit δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad_cap ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_sh :=
    fun u hu z => hCol_clr u (Metric.ball_subset_closedBall hu) (1 + ε_b) (by linarith) le_rfl z
  let g_col : C(BoundaryS1, M) := ⟨fun z => Ψ_norm x_hit z,
    hΨ_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨Metric.mem_ball_self hδx0, trivial⟩⟩
  let PH : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (PH_abs p).1 (PH_abs p).2,
     hΨ_cont.comp_continuous PH_abs.continuous fun p => ⟨hPH_in p, trivial⟩⟩
  exact bdyV2_hit_homotopy_to_corridor_cap_sq g_bdry g_col sgn PH H_all D_outer hδa0 hPH0
    (fun z => by change Ψ_norm (PH_abs (1, z)).1 (PH_abs (1, z)).2 = _; rw [hPH1 z]; rfl)
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.2.1 hm))
    (by rintro _ ⟨p, rfl⟩; exact (hΨ_clr _ (hPH_in p) _).2.2.2)
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.1 hm))
    (by rintro _ ⟨z, rfl⟩; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.2)
    hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc

private lemma sub32Asm_build_torus_corridor_cap
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (q_hit : BoundaryS1 × BoundaryS1)
    {ε_t δ_x : ℝ} (hεt0 : 0 < ε_t) (hδx0 : 0 < δ_x)
    {K_bad_cap K_bB K_MB U_sh : Set M}
    (hCol_open : ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
      r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, s • w.1)) ∈ st.torusOpenDom j₂)
    (hCol_clr : ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
      let y := st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, s • w.1)))
      y ∉ K_bad_cap ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_sh)
    (hCor : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = st.torusMap j₂ (torusThickMap q_hit.1.1 q_hit.2.1 ((1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
        (∀ y ∈ Set.range H_all ∪ Set.range D_outer, y ∈ U_sh) ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (g_bdry : Euc 2 → M) (sgn : Bool)
    (PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1))
    (hPH_in : ∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) δ_x)
    (hPH0 : ∀ z : BoundaryS1,
      st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2
        (euc2ProdToEuc4 ((PH_abs (0, z)).1, (1 + ε_t) • (PH_abs (0, z)).2.1))) =
        g_bdry (bdyV2SqLift z))
    (hPH1 : ∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn then z else r2bReflS1 z)) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = g_bdry u) ∧
      Disjoint (G '' r2bUnitSq) K_bad_cap ∧
      G '' r2bUnitSq ⊆ U_sh ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  obtain ⟨H_all, D_outer, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
    bdyV2_lift_stage_torus_corridor_radius st j₂ hεt0
      (K_bad := K_bad_cap) (K_bB := K_bB) (K_MB := K_MB) (U_shell := U_sh)
      (fun s hs1 hs2 w => by
        have := hCol_open 0 (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w
        rwa [r2bTorusLocalMap_zero_left] at this)
      (fun s hs1 hs2 w => by
        have := hCol_clr 0 (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w
        rwa [r2bTorusLocalMap_zero_left] at this)
      hCor
  let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z =>
    st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, (1 + ε_t) • z.1)))
  have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball (0 : Euc 2) δ_x ×ˢ Set.univ) :=
    (st.contMDiffOn_torusMap j₂).continuousOn.comp
      ((contDiff_r2bTorusLocalMap q_hit.1 q_hit.2).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_t))))).continuousOn
      fun p hp => hCol_open p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_t) (by linarith) le_rfl p.2
  have hΨ_clr : ∀ u ∈ Metric.ball (0 : Euc 2) δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad_cap ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_sh :=
    fun u hu z => hCol_clr u (Metric.ball_subset_closedBall hu) (1 + ε_t) (by linarith) le_rfl z
  let g_col : C(BoundaryS1, M) := ⟨fun z => Ψ_norm (0 : Euc 2) z,
    (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
      ((contDiff_r2bTorusLocalMap q_hit.1 q_hit.2).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp
          (continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε_t)))))
      fun z => hCol_open 0 (Metric.mem_closedBall_self hδx0.le) (1 + ε_t) (by linarith) le_rfl z⟩
  let PH : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (PH_abs p).1 (PH_abs p).2,
     hΨ_cont.comp_continuous PH_abs.continuous fun p => ⟨hPH_in p, trivial⟩⟩
  exact bdyV2_hit_homotopy_to_corridor_cap_sq g_bdry g_col sgn PH H_all D_outer hδa0 hPH0
    (fun z => by change Ψ_norm (PH_abs (1, z)).1 (PH_abs (1, z)).2 = _; rw [hPH1 z]; rfl)
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.2.1 hm))
    (by rintro _ ⟨p, rfl⟩; exact (hΨ_clr _ (hPH_in p) _).2.2.2)
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.1 hm))
    (by rintro _ ⟨z, rfl⟩; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.2)
    (fun z => (hH0 z).trans (by
      change st.torusMap j₂ (torusThickMap q_hit.1.1 q_hit.2.1 ((1 + ε_t) • z.1)) =
        st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 ((0 : Euc 2), (1 + ε_t) • z.1)))
      rw [r2bTorusLocalMap_zero_left]))
    hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc

set_option maxHeartbeats 2400000 in
/-- **Acyclic One-Pass Simultaneous Stage-2 `GB` Engine (`sub32Asm_onePass_GB_family_engine`)**:
Clears ALL `N_st` pairwise-disjoint stages `(st a).toThickened.thickening` in ONE simultaneous pass
from a `K_pre_nobB ∪ K_bB`-clear continuous disc `f₂`, preserving `K_pre_nobB`, boundary `Φ_col`,
strict `(c, L)`-shell membership, and certifying the literal `03D2C` `c = 0` vertical corridor! -/
theorem sub32Asm_onePass_GB_family_engine
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_pre_nobB K_bB K_MB : Set M}
    (hKpre_cl : IsClosed K_pre_nobB) (hKbB_cl : IsClosed K_bB)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_pre : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_pre_nobB ∪ K_bB))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2} {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hKMB_cov : ∀ y ∈ K_MB, dist (r p₀) (r y) < c * η_r2W (r p₀) →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k u = y)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
        B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
          k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ∀ s : ℝ, |s| < 1 →
      B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N_st : ℕ} {K_st : Fin N_st → Set M} {b_st : ∀ a : Fin N_st, FramedDiskBoundary M (K_st a)}
    (st : ∀ a : Fin N_st, SmoothModelSurfaceStage4D (b_st a))
    (hst_pw : Pairwise fun a b : Fin N_st => Disjoint (st a).toThickened.thickening (st b).toThickened.thickening)
    (hBdry_sub_pre : ∀ a : Fin N_st, Set.range (b_st a).map ⊆ K_pre_nobB)
    (hOpen_disj_pre : ∀ a : Fin N_st,
      Disjoint ((st a).toThickened.thickening \ Set.range (b_st a).map) (K_pre_nobB ∪ K_bB))
    (hOpen_disj_MB : ∀ a : Fin N_st,
      Disjoint ((st a).toThickened.thickening \ Set.range (b_st a).map) K_MB)
    (hSt_shell : ∀ a : Fin N_st, ∀ y ∈ (st a).toThickened.thickening,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_st : ∀ a : Fin N_st,
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (st a).toThickened.thickening)
    {f₂ : Euc 2 → M}
    (hf₂_cont : ContinuousOn f₂ parabLens2D)
    (hf₂_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj_pre : Disjoint (f₂ '' parabLens2D) (K_pre_nobB ∪ K_bB))
    (hf₂_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < c * η_r2W (r p₀))
    (hKMB_cl : IsClosed K_MB)
    (hBaseCor : ∀ a : Fin N_st, ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_pre_nobB ∪ ⋃ b : Fin N_st, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hTorCor : ∀ (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_pre_nobB ∪ ⋃ b : Fin N_st, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_core '' parabLens2D) (K_pre_nobB ∪ ⋃ a : Fin N_st, (st a).toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let K_pre : Set M := K_pre_nobB ∪ K_bB
  have hKpre_all_cl : IsClosed K_pre := hKpre_cl.union hKbB_cl
  let K_avoid : Set M := K_pre ∪ K_MB
  have hKav_cl : IsClosed K_avoid := hKpre_all_cl.union hKMB_cl
  let K_st_all : Set M := ⋃ a : Fin N_st, (st a).toThickened.thickening
  let K_bad_cap : Set M := K_pre_nobB ∪ K_st_all
  -- Steps 1–2: Re-smooth + distinct-`x` shear via `04B1`!
  obtain ⟨η_rim, U_f, f_sh, hηr, hUf_open, hLens_Uf, hf_cd, hf_bdry, hf_pre, hf_sh, hf_guard,
      hPb_props, hPb_tr, hPt_props, hPt_tr, hPMB_fin, hf_top_noMB, hInjX⟩ :=
    sub32Asm_gb_resmooth_and_shear hr hc hL hcL hη_lip hKpre_all_cl hρc0 hρc1
      hΦ_sm hΦ_inj hΦ_bij hΦ_disj_pre hΦ_shell hδ0 hδ_lt k_self hB_cd hKMB_cov
      hΦ_sheetF hF_strip_clean hG_arc_off_B st
      (fun a => (hBdry_sub_pre a).trans Set.subset_union_left) hΦ_disj_st
      hf₂_cont hf₂_bdry hf₂_disj_pre hf₂_shell
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let A_base (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧
      ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  let P_base (a : Fin N_st) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}
  let P_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D, f_sh p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}
  let P_MB_int : Set (Euc 2) := {p ∈ parabLensInt2D | f_sh p ∈ K_MB}
  let P_all : Set (Euc 2) := (⋃ a, P_base a) ∪ (⋃ a, ⋃ j₂, P_tor a j₂) ∪ P_MB_int
  have hPall_fin : P_all.Finite :=
    ((Set.finite_iUnion fun a => (hPb_props a).1).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun j₂ => (hPt_props a j₂).1)).union hPMB_fin
  -- Index all base hits & torus hits with `Fin`:
  let S_base (a : Fin N_st) : Finset (Euc 2) := (hPb_props a).1.toFinset
  let eB (a : Fin N_st) : Fin (S_base a).card ≃ S_base a := (S_base a).equivFin.symm
  let p_base (a : Fin N_st) (i : Fin (S_base a).card) : Euc 2 := (eB a i).1
  have hp_base_mem : ∀ a i, p_base a i ∈ P_base a := fun a i => (hPb_props a).1.mem_toFinset.mp (eB a i).2
  let S_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Finset (Euc 2) := (hPt_props a j₂).1.toFinset
  let eT (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Fin (S_tor a j₂).card ≃ S_tor a j₂ :=
    (S_tor a j₂).equivFin.symm
  let p_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) (i : Fin (S_tor a j₂).card) : Euc 2 :=
    (eT a j₂ i).1
  have hp_tor_mem : ∀ a j₂ i, p_tor a j₂ i ∈ P_tor a j₂ :=
    fun a j₂ i => (hPt_props a j₂).1.mem_toFinset.mp (eT a j₂ i).2
  -- Choose hit coordinates `x_hit`, `(θ_hit, φ_hit)` and global torus `η_Q_hit > 0`!
  have hx_each : ∀ a i, ∃ x ∈ A_base a, f_sh (p_base a i) = (st a).baseMap (euc2ProdToEuc4 (x, 0)) :=
    fun a i => (hp_base_mem a i).2
  choose x_hit hx_inA hx_eq using hx_each
  have hθφ_each : ∀ a j₂ i, ∃ q ∈ torusPunctured2D,
      f_sh (p_tor a j₂ i) = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0) :=
    fun a j₂ i => (hp_tor_mem a j₂ i).2
  choose q_hit hq_inT hq_eq using hθφ_each
  let T_idx := Σ a : Fin N_st, Fin (st a).toThickened.genus
  let Hit_tor_idx := Σ t : T_idx, Fin (S_tor t.1 t.2).card
  let S_Q : Finset ℝ := insert (1 / 16 : ℝ) (Finset.univ.image fun h : Hit_tor_idx =>
      (‖(q_hit h.1.1 h.1.2 h.2).1.1 - torusBaseE0‖ ^ 2 +
       ‖(q_hit h.1.1 h.1.2 h.2).2.1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2)
  let η_Q_hit : ℝ := S_Q.min' (Finset.insert_nonempty _ _)
  have hηQhit0 : 0 < η_Q_hit := by
    dsimp only [η_Q_hit]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨⟨⟨a, j₂⟩, i⟩, _, rfl⟩
      have hgt := (hPt_tr a j₂ (p_tor a j₂ i) (hp_tor_mem a j₂ i).1
        (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i) (hq_eq a j₂ i)).1
      linarith
  have hηQhit_le : ∀ a j₂ i, 1 / 16 + 2 * η_Q_hit ≤
      ‖(q_hit a j₂ i).1.1 - torusBaseE0‖ ^ 2 + ‖(q_hit a j₂ i).2.1 - torusBaseE0‖ ^ 2 := fun a j₂ i => by
    have hle : η_Q_hit ≤ (‖(q_hit a j₂ i).1.1 - torusBaseE0‖ ^ 2 +
        ‖(q_hit a j₂ i).2.1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2 :=
      Finset.min'_le S_Q _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨⟨a, j₂⟩, i⟩, Finset.mem_univ _, rfl⟩))
    linarith
  -- Step 3A: Extract `ε`-independent local hit data for EVERY base hit & EVERY torus hit!
  have hBData : ∀ a i, ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧ Metric.closedBall (x_hit a i) δ_x ⊆ A_base a ∧
      Disjoint ((st a).baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (x_hit a i) δ_x ×ˢ ClosedD2)))
        (⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ '' modelPuncturedTorus4D) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        euc2ProdToEuc4 (a_loc h, b_loc h) ∈ (st a).baseOpenDom ∧
        (st a).baseMap (euc2ProdToEuc4 (a_loc h, b_loc h)) = f_sh (p_base a i + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball (x_hit a i) δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit a i, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (x_hit a i) δ_x))) := fun a i => by
    have htr := hPb_tr a (p_base a i) (hp_base_mem a i).1 (x_hit a i) (hx_inA a i) (hx_eq a i)
    exact sub32Asm_base_hit_local_data (st a) (hηr a).1 hUf_open hLens_Uf hf_cd
      (hp_base_mem a i).1 htr.2.1 htr.2.2.1 (hx_eq a i) htr.2.2.2
  choose δx_b a_b b_b rdom_b rtay_b sgn_b hδxb0 hCBb_A hCBb_disj hrtb0 hrtb_dom hloc_b hpull_b using hBData
  have hTData : ∀ a j₂ i, ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x,
        1 / 16 + η_Q_hit ≤
          ‖(s32cRotS1 (u 0) (q_hit a j₂ i).1).1 - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (u 1) (q_hit a j₂ i).2).1 - torusBaseE0‖ ^ 2) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (a_loc h, b_loc h)) ∈ (st a).torusOpenDom j₂ ∧
        (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (a_loc h, b_loc h))) =
          f_sh (p_tor a j₂ i + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball (0 : Euc 2) δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) δ_x))) := fun a j₂ i => by
    have htr := hPt_tr a j₂ (p_tor a j₂ i) (hp_tor_mem a j₂ i).1
      (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i) (hq_eq a j₂ i)
    exact sub32Asm_torus_hit_local_data (st a) j₂ hηQhit0 hUf_open hLens_Uf hf_cd
      (hp_tor_mem a j₂ i).1 (hηQhit_le a j₂ i) (hq_eq a j₂ i) htr.2
  choose δx_t a_t b_t rdom_t rtay_t sgn_t hδxt0 hCBt_Q hrtt0 hrtt_dom hloc_t hpull_t using hTData
  -- Step 3B: Pack all hits `I_hit := (Σ a, Fin (S_base a).card) ⊕ Hit_tor_idx` and pick `r_sq`!
  let Hit_base_idx := Σ a : Fin N_st, Fin (S_base a).card
  let I_hit := Hit_base_idx ⊕ Hit_tor_idx
  let eH : Fin (Fintype.card I_hit) ≃ I_hit := (Fintype.equivFin I_hit).symm
  let p_hit_of : I_hit → Euc 2 := fun h =>
    match h with
    | Sum.inl ⟨a, i⟩ => p_base a i
    | Sum.inr ⟨⟨a, j₂⟩, i⟩ => p_tor a j₂ i
  let rtay_of : I_hit → ℝ := fun h =>
    match h with
    | Sum.inl ⟨a, i⟩ => rtay_b a i
    | Sum.inr ⟨⟨a, j₂⟩, i⟩ => rtay_t a j₂ i
  have hp_hit_all : ∀ h : I_hit, p_hit_of h ∈ P_all := fun h => by
    cases h with
    | inl x => exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1, hp_base_mem x.1 x.2⟩))
    | inr y => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y.1.1, Set.mem_iUnion.mpr ⟨y.1.2, hp_tor_mem y.1.1 y.1.2 y.2⟩⟩))
  have hp_hit_int : ∀ h : I_hit, p_hit_of h ∈ parabLensInt2D := fun h => by
    cases h with
    | inl x => exact (hPb_props x.1).2 (hp_base_mem x.1 x.2)
    | inr y => exact (hPt_props y.1.1 y.1.2).2 (hp_tor_mem y.1.1 y.1.2 y.2)
  have hp_hit_inj : Function.Injective p_hit_of := by
    intro h₁ h₂ hEq
    cases h₁ with
    | inl x₁ =>
      cases h₂ with
      | inl x₂ =>
        have hst_eq : x₁.1 = x₂.1 := by
          by_contra hne
          have h1 : f_sh (p_base x₁.1 x₁.2) ∈ (st x₁.1).toThickened.thickening := by
            rw [hx_eq x₁.1 x₁.2, (st x₁.1).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨x_hit x₁.1 x₁.2, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA x₁.1 x₁.2).1, (hηr x₁.1).1])⟩,
              ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA x₁.1 x₁.2).2, rfl⟩, rfl⟩
          have h2 : f_sh (p_base x₁.1 x₁.2) ∈ (st x₂.1).toThickened.thickening := by
            rw [show p_base x₁.1 x₁.2 = p_base x₂.1 x₂.2 from hEq, hx_eq x₂.1 x₂.2, (st x₂.1).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨x_hit x₂.1 x₂.2, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA x₂.1 x₂.2).1, (hηr x₂.1).1])⟩,
              ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA x₂.1 x₂.2).2, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp (hst_pw hne) h1 h2
        rcases x₁ with ⟨a₁, i₁⟩; rcases x₂ with ⟨a₂, i₂⟩; dsimp only at hst_eq; subst hst_eq
        exact congrArg Sum.inl (congrArg (Sigma.mk a₁) ((eB a₁).injective (Subtype.ext hEq)))
      | inr y₂ =>
        rcases x₁ with ⟨a₁, i₁⟩; rcases y₂ with ⟨⟨a₂, j₂⟩, i₂⟩
        exfalso
        have h1 : f_sh (p_base a₁ i₁) ∈ (st a₁).baseMap ''
            (handleToEuc4 '' puncturedDiscBase (st a₁).toThickened.genus (st a₁).genus_pos) := by
          rw [hx_eq a₁ i₁]
          exact ⟨_, ⟨(⟨x_hit a₁ i₁, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA a₁ i₁).1, (hηr a₁).1])⟩,
            ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA a₁ i₁).2, rfl⟩, rfl⟩
        have h2 : f_sh (p_base a₁ i₁) = (st a₂).torusMap j₂
            (torusThickMap (q_hit a₂ j₂ i₂).1.1 (q_hit a₂ j₂ i₂).2.1 0) :=
          (congrArg f_sh hEq).trans (hq_eq a₂ j₂ i₂)
        by_cases ha : a₁ = a₂
        · subst ha
          exact bdyV2_stage_torusPt_not_base (st a₁) j₂
            (by linarith [hηQhit_le a₁ j₂ i₂]) ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ (h2 ▸ h1)
        · exact Set.disjoint_left.mp (hst_pw ha)
            (by rw [(st a₁).thickening_eq]; exact Or.inl h1)
            (by rw [h2, (st a₂).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨(q_hit a₂ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                ⟨hq_inT a₂ j₂ i₂, trivial⟩, rfl⟩, rfl⟩))
    | inr y₁ =>
      cases h₂ with
      | inl x₂ =>
        rcases x₂ with ⟨a₂, i₂⟩; rcases y₁ with ⟨⟨a₁, j₁⟩, i₁⟩
        exfalso
        have h1 : f_sh (p_base a₂ i₂) ∈ (st a₂).baseMap ''
            (handleToEuc4 '' puncturedDiscBase (st a₂).toThickened.genus (st a₂).genus_pos) := by
          rw [hx_eq a₂ i₂]
          exact ⟨_, ⟨(⟨x_hit a₂ i₂, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA a₂ i₂).1, (hηr a₂).1])⟩,
            ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA a₂ i₂).2, rfl⟩, rfl⟩
        have h2 : f_sh (p_base a₂ i₂) = (st a₁).torusMap j₁
            (torusThickMap (q_hit a₁ j₁ i₁).1.1 (q_hit a₁ j₁ i₁).2.1 0) :=
          (congrArg f_sh hEq.symm).trans (hq_eq a₁ j₁ i₁)
        by_cases ha : a₂ = a₁
        · subst ha
          exact bdyV2_stage_torusPt_not_base (st a₂) j₁
            (by linarith [hηQhit_le a₂ j₁ i₁]) ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ (h2 ▸ h1)
        · exact Set.disjoint_left.mp (hst_pw ha)
            (by rw [(st a₂).thickening_eq]; exact Or.inl h1)
            (by rw [h2, (st a₁).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, _,
              ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩))
      | inr y₂ =>
        rcases y₁ with ⟨⟨a₁, j₁⟩, i₁⟩; rcases y₂ with ⟨⟨a₂, j₂⟩, i₂⟩
        have ha : a₁ = a₂ := by
          by_contra hne
          have h1 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).toThickened.thickening := by
            rw [hq_eq a₁ j₁ i₁, (st a₁).thickening_eq]
            exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, _, ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩)
          have h2 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₂).toThickened.thickening := by
            rw [show p_tor a₁ j₁ i₁ = p_tor a₂ j₂ i₂ from hEq, hq_eq a₂ j₂ i₂, (st a₂).thickening_eq]
            exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨(q_hit a₂ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hq_inT a₂ j₂ i₂, trivial⟩, rfl⟩, rfl⟩)
          exact Set.disjoint_left.mp (hst_pw hne) h1 h2
        subst ha
        have hj : j₁ = j₂ := by
          by_contra hne
          have h1 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).torusMap j₁ '' modelPuncturedTorus4D := by
            rw [hq_eq a₁ j₁ i₁]
            exact ⟨_, ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩
          have h2 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).torusMap j₂ '' modelPuncturedTorus4D := by
            rw [show p_tor a₁ j₁ i₁ = p_tor a₁ j₂ i₂ from hEq, hq_eq a₁ j₂ i₂]
            exact ⟨_, ⟨(q_hit a₁ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq_inT a₁ j₂ i₂, trivial⟩, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp ((st a₁).torus_pw_disjoint hne) h1 h2
        subst hj
        exact congrArg Sum.inr (congrArg (Sigma.mk (⟨a₁, j₁⟩ : T_idx)) ((eT a₁ j₁).injective (Subtype.ext hEq)))
  -- Pick `r_sq_hit : I_hit → ℝ` simultaneously!
  have hRsq_each : ∀ h : I_hit, ∃ r_sq : ℝ, 0 < r_sq ∧ r_sq ≤ rtay_of h ∧
      r2bClosedSq (p_hit_of h) r_sq ⊆ parabLensInt2D ∧
      ∀ z ∈ P_all, z ≠ p_hit_of h → 2 * r_sq < |z 0 - (p_hit_of h) 0| := by
    intro h
    have hopen_int : IsOpen parabLensInt2D :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hopen_int (p_hit_of h) (hp_hit_int h)
    let S_other : Finset (Euc 2) := hPall_fin.toFinset.erase (p_hit_of h)
    have hgap : ∃ d_x > 0, ∀ z ∈ S_other, d_x < |z 0 - (p_hit_of h) 0| := by
      by_cases hne : S_other.Nonempty
      · obtain ⟨z_m, hzm, hmin⟩ := S_other.exists_min_image (fun z : Euc 2 => |z 0 - (p_hit_of h) 0|) hne
        have hpos : 0 < |z_m 0 - (p_hit_of h) 0| := by
          rw [abs_pos, sub_ne_zero]; intro heq
          exact (Finset.mem_erase.mp hzm).1
            (hInjX (hPall_fin.mem_toFinset.mp (Finset.mem_erase.mp hzm).2) (hp_hit_all h) heq)
        exact ⟨|z_m 0 - (p_hit_of h) 0| / 2, half_pos hpos, fun z hz => lt_of_lt_of_le (half_lt_self hpos) (hmin z hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨d_x, hdx0, hdx⟩ := hgap
    have hrt0_h : 0 < rtay_of h := by cases h with | inl x => exact hrtb0 x.1 x.2 | inr y => exact hrtt0 y.1.1 y.1.2 y.2
    refine ⟨min (rtay_of h) (min (r_b / 4) (d_x / 4)),
      lt_min hrt0_h (lt_min (by positivity) (by positivity)), min_le_left _ _, fun q hq => ?_, fun z hz hne => ?_⟩
    · refine hrb_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - p_hit_of h‖ ^ 2 = (q 0 - (p_hit_of h) 0) ^ 2 + (q 1 - (p_hit_of h) 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : |q 0 - (p_hit_of h) 0| ≤ r_b / 4 := hq.1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : |q 1 - (p_hit_of h) 1| ≤ r_b / 4 := hq.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [sq_abs (q 0 - (p_hit_of h) 0), sq_abs (q 1 - (p_hit_of h) 1),
        abs_nonneg (q 0 - (p_hit_of h) 0), abs_nonneg (q 1 - (p_hit_of h) 1), norm_nonneg (q - p_hit_of h)]
    · have h1 := hdx z (Finset.mem_erase.mpr ⟨hne, hPall_fin.mem_toFinset.mpr hz⟩)
      linarith [(min_le_right (rtay_of h) (min (r_b / 4) (d_x / 4))).trans (min_le_right _ _)]
  choose r_sq_hit hrsq0 hrsq_le hrsq_int hrsq_gap using hRsq_each
  -- Extract concrete `c_min` and `PH_abs` at `r_sq_hit` for base hits & torus hits!
  have hBPull : ∀ a i,
      (∀ u ∈ r2bUnitSq, a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u) ∈ Metric.ball (x_hit a i) (δx_b a i)) ∧
      (∀ u ∈ r2bUnitSq, ‖b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u)‖ ≤ 1 / 2) ∧
      (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u)‖) ∧
      (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
        (∀ z : BoundaryS1, PH_abs (0, z) =
          (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z),
           r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z)))) ∧
        (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit a i, if sgn_b a i then z else r2bReflS1 z)) ∧
        (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (x_hit a i) (δx_b a i))) :=
    fun a i => hpull_b a i (r_sq_hit (Sum.inl ⟨a, i⟩)) (hrsq0 (Sum.inl ⟨a, i⟩)) (hrsq_le (Sum.inl ⟨a, i⟩))
  choose cmin_b hcmin_b0 hcmin_b_le using fun a i => (hBPull a i).2.2.1
  choose PH_b hPHb0 hPHb1 hPHb_in using fun a i => (hBPull a i).2.2.2
  have hTPull : ∀ a j₂ i,
      (∀ u ∈ r2bUnitSq, a_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u) ∈ Metric.ball (0 : Euc 2) (δx_t a j₂ i)) ∧
      (∀ u ∈ r2bUnitSq, ‖b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u)‖ ≤ 1 / 2) ∧
      (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u)‖) ∧
      (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
        (∀ z : BoundaryS1, PH_abs (0, z) =
          (a_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • bdyV2SqLift z),
           r2bProjS1 (b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • bdyV2SqLift z)))) ∧
        (∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn_t a j₂ i then z else r2bReflS1 z)) ∧
        (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) (δx_t a j₂ i))) :=
    fun a j₂ i => hpull_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)) (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))
      (hrsq_le (Sum.inr ⟨⟨a, j₂⟩, i⟩))
  choose cmin_t hcmin_t0 hcmin_t_le using fun a j₂ i => (hTPull a j₂ i).2.2.1
  choose PH_t hPHt0 hPHt1 hPHt_in using fun a j₂ i => (hTPull a j₂ i).2.2.2
  -- Define compact `F_out := parabLens2D \ ⋃ h : I_hit, r2bOpenSq (p_hit_of h) (r_sq_hit h)`:
  let F_out : Set (Euc 2) := parabLens2D \ ⋃ h : I_hit, r2bOpenSq (p_hit_of h) (r_sq_hit h)
  have hFout_cpt : IsCompact F_out :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun h =>
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)).isClosed_compl)
      Set.sdiff_subset
  have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
    rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
  have hBdry2D_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
      hBdry2D_sub
  -- Step 3C: Simultaneous Base Pushouts (`P_base_all`)!
  obtain ⟨U_sep_st, hUsep_st_open, hSt_in_sep, hUsep_st_pw⟩ :=
    sub32Asm_separating_opens_fin (fun a => bdyV2_surfaceStage_thickening_isCompact (st a)) hst_pw
  let K_torSq_all : Set M := ⋃ h : Hit_tor_idx, f_sh '' r2bClosedSq (p_tor h.1.1 h.1.2 h.2) (r_sq_hit (Sum.inr h))
  have hClosedSq_cpt : ∀ (q : Euc 2) (r0 : ℝ), IsCompact (r2bClosedSq q r0) := fun q r0 =>
    (isCompact_closedBall q (2 * |r0| + 1)).of_isClosed_subset
      ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
       (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
      fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖x - q‖ ^ 2 = (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : |x 0 - q 0| ≤ |r0| := hx.1.trans (le_abs_self r0)
        have h1 : |x 1 - q 1| ≤ |r0| := hx.2.trans (le_abs_self r0)
        nlinarith [sq_abs (x 0 - q 0), sq_abs (x 1 - q 1), abs_nonneg (x 0 - q 0), abs_nonneg (x 1 - q 1),
          abs_nonneg r0, norm_nonneg (x - q)]
  have hKtorSq_cl : IsClosed K_torSq_all := isClosed_iUnion_of_finite fun h =>
    ((hClosedSq_cpt _ _).image_of_continuousOn
      (hf_cont.mono ((hrsq_int (Sum.inr h)).trans parabLensInt2D_subset_parabLens2D))).isClosed
  have hKtorSq_disj_base : ∀ a : Fin N_st, Disjoint
      ((st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos))
      K_torSq_all := by
    intro a; rw [Set.disjoint_left]; rintro y hyB hm
    rcases Set.mem_iUnion.mp hm with ⟨⟨⟨b, j₂⟩, i⟩, q, hq, rfl⟩
    let r0 := r_sq_hit (Sum.inr ⟨⟨b, j₂⟩, i⟩)
    let u : Euc 2 := r0⁻¹ • (q - p_tor b j₂ i)
    have hu_sq : u ∈ r2bUnitSq := by
      have hr0p := hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)
      constructor
      · change |r0⁻¹ * (q 0 - p_tor b j₂ i 0)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0p), inv_mul_le_iff₀ hr0p, mul_one]; exact hq.1
      · change |r0⁻¹ * (q 1 - p_tor b j₂ i 1)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0p), inv_mul_le_iff₀ hr0p, mul_one]; exact hq.2
    have hq_eq' : p_tor b j₂ i + r0 • u = q := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)).ne', one_smul, add_sub_cancel]
    have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_t b j₂ i) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)).le]
      have h1 := sub32Asm_r2bUnitSq_norm_le_two hu_sq
      have h2 : r0 ≤ rtay_t b j₂ i := hrsq_le (Sum.inr ⟨⟨b, j₂⟩, i⟩)
      have h3 := hrtt_dom b j₂ i
      nlinarith [hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)]
    have hfq := (hloc_t b j₂ i (r0 • u) hru_ball).2
    rw [hq_eq'] at hfq
    have ha_in := (hTPull b j₂ i).1 u hu_sq
    have hb_in := (hTPull b j₂ i).2.1 u hu_sq
    have hQ := hCBt_Q b j₂ i _ (Metric.ball_subset_closedBall ha_in)
    have hloc_eq : r2bTorusLocalMap (q_hit b j₂ i).1 (q_hit b j₂ i).2
        (euc2ProdToEuc4 (a_t b j₂ i (r0 • u), b_t b j₂ i (r0 • u))) =
        torusThickMap (s32cRotS1 ((a_t b j₂ i (r0 • u)) 0) (q_hit b j₂ i).1).1
          (s32cRotS1 ((a_t b j₂ i (r0 • u)) 1) (q_hit b j₂ i).2).1 (b_t b j₂ i (r0 • u)) := by
      unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [← hfq, hloc_eq] at hyB
    by_cases hab : a = b
    · subst hab
      exact bdyV2_stage_torusPt_not_base (st a) j₂ (by linarith)
        ⟨b_t a j₂ i (r0 • u), mem_closedBall_zero_iff.mpr (by linarith)⟩ hyB
    · exact Set.disjoint_left.mp (hst_pw hab) (by rw [(st a).thickening_eq]; exact Or.inl hyB)
        (by rw [(st b).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
          ⟨((s32cRotS1 _ _, s32cRotS1 _ _), ⟨b_t b j₂ i (r0 • u), mem_closedBall_zero_iff.mpr (by linarith)⟩),
            ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩))
  let K_torCore_st (a : Fin N_st) : Set M :=
    ⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ ''
      ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)
  have hKtorCore_cl : ∀ a, IsClosed (K_torCore_st a) := fun a => isClosed_iUnion_of_finite fun j₂ =>
    ((v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))).image_of_continuousOn
      ((st a).contMDiffOn_torusMap j₂ |>.continuousOn.mono fun _ ⟨q, hq, hqe⟩ =>
        (st a).torus_subset_dom j₂ (hqe ▸ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩))).isClosed
  have hBaseParams : ∀ a : Fin N_st, ∃ (r_lo δ_u ε : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ cmin_b a i) ∧
      0 < δ_u ∧ 0 < ε ∧ ε < 1 / 4 ∧
      let B_box : Set Euc4 :=
        euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_base a) ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := (st a).baseMap '' B_box
      S_box ⊆ U_sep_st a ∧ S_box ⊆ U_sh ∧
      Disjoint S_box K_avoid ∧ Disjoint S_box (f_sh '' parabLensBdry2D ∪ K_torSq_all ∪ K_torCore_st a) ∧
      (∀ x ∉ S_box, P x = x) ∧ (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ u ∈ A_base a, ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P ((st a).baseMap (euc2ProdToEuc4 (u, v))) = (st a).baseMap (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_sh q) ∉ (st a).baseMap ''
        (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)) ∧
      (∀ i : Fin (S_base a).card, ∀ u ∈ Metric.closedBall (x_hit a i) (δx_b a i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ (st a).baseOpenDom ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sep_st a ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sh ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_avoid ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (st a).toThickened.thickening) := fun a =>
    sub32Asm_base_collar_params (st a) (hηr a).1 (hηr a).2
      (hUsep_st_open a) (hSt_in_sep a) hUsh_open (fun y hy => hSt_shell a y hy)
      hKav_cl (((hBdry2D_cpt.image_of_continuousOn (hf_cont.mono hBdry2D_sub)).isClosed.union hKtorSq_cl).union
        (hKtorCore_cl a))
      ((hOpen_disj_pre a).union_right (hOpen_disj_MB a))
      hf_cont (hf_guard a) hFout_cpt Set.sdiff_subset
      (fun q hq u hu1 hu2 hEq =>
        have hmem : q ∈ P_base a := ⟨hq.1, u, ⟨hu1, hu2⟩, hEq⟩
        let i : Fin (S_base a).card := (eB a).symm ⟨q, (hPb_props a).1.mem_toFinset.mpr hmem⟩
        have hpi : p_base a i = q := by simp [p_base, i]
        hq.2 (Set.mem_iUnion.mpr ⟨Sum.inl ⟨a, i⟩, by
          change |q 0 - p_base a i 0| < _ ∧ |q 1 - p_base a i 1| < _
          rw [hpi]; simp [hrsq0 (Sum.inl ⟨a, i⟩)]⟩))
      (fun r₀ hr₀ => by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩ ((hbd | hts) | htc)
        · rcases hbd with ⟨q, hq, hqe⟩
          rw [hf_bdry q hq] at hqe
          have hq4 : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] ∈ parabLensBdry4D := ⟨by simp, by simp, hq.1, hq.2⟩
          have hmem_st : (st a).baseMap (euc2ProdToEuc4 (u, v)) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
              ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩
          rw [← hqe] at hmem_st
          exact Set.disjoint_left.mp (hΦ_disj_st a)
            ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D hq4, rfl⟩ hmem_st
        · exact Set.disjoint_left.mp (hKtorSq_disj_base a)
            ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
              ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩ hts
        · rcases Set.mem_iUnion.mp htc with ⟨j₂, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hpe⟩
          by_cases hgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
          · have hmem_base : (st a).baseMap (euc2ProdToEuc4 (u, v)) ∈
                (st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos) :=
              ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
                ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩
            rw [← hpe] at hmem_base
            exact bdyV2_stage_torusPt_not_base (st a) j₂ hgt ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ hmem_base
          · have heq16 : (θ, φ) ∈ torusPuncturedBdry := le_antisymm (not_lt.mp hgt) hq
            let α := ((st a).seamParam j₂).symm ⟨(θ, φ), heq16⟩
            have hsp : ((st a).seamParam j₂ α).1 = (θ, φ) :=
              congrArg Subtype.val (((st a).seamParam j₂).apply_symm_apply _)
            have hgl := (st a).seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), α.2⟩
            have hgl' : (st a).baseMap (euc2ProdToEuc4
                  (punctureCenter (st a).toThickened.genus j₂ +
                    punctureRadius (st a).toThickened.genus • α.1, 0)) =
                (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) :=
              hgl.trans (congrArg (fun z => (st a).torusMap j₂ (torusThickMap z.1.1 z.2.1 0)) hsp)
            have hd : ‖(punctureCenter (st a).toThickened.genus j₂ +
                  punctureRadius (st a).toThickened.genus • α.1) -
                punctureCenter (st a).toThickened.genus j₂‖ = punctureRadius (st a).toThickened.genus := by
              rw [add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (punctureRadius_pos (st a).genus_pos).le,
                norm_eq_one_of_boundaryS1, mul_one]
            have hze := (st a).injOn_base
              ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩, ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩
              ⟨(⟨_, mem_closedBall_zero_iff.mpr ((punctureBall_norm_lt_quarter (st a).genus_pos j₂ hd.le).le.trans (by norm_num))⟩,
                ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                punctureSeam_subset_puncturedDiscBase (st a).genus_pos j₂ hd, rfl⟩
              (hpe.symm.trans hgl'.symm)
            have hv0 : v = 0 := by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
            rw [hv0, norm_zero] at hv1; linarith)
      (x_hit a) (δx_b a) (cmin_b a) (hδxb0 a) (hcmin_b0 a) (hCBb_A a) (hCBb_disj a)
  choose rlo_b δu_b ε_b P_base hrlo_b0 hrlo_b_half hrlo_b_cmin hδub0 hεb0 hεb_lt
    hSb_sep hSb_sh hSb_av hSb_bad hPb_out hPb_in hPb_rad hPb_clr hPb_hitCol using hBaseParams
  let S_base_box (a : Fin N_st) : Set M := (st a).baseMap ''
    (euc2ProdToEuc4 '' (Metric.cthickening (δu_b a) (A_base a) ×ˢ
      {v : Euc 2 | rlo_b a / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b a}))
  obtain ⟨P_base_all, hPba_out, hPba_in, hPba_U, hPba_Z⟩ := sub32Asm_foldr_pushout_props P_base S_base_box
    (fun a b hab => (hUsep_st_pw hab).mono (hSb_sep a) (hSb_sep b)) hPb_out hPb_in
  let f_mid : Euc 2 → M := fun q => P_base_all (f_sh q)
  have hfm_cont : ContinuousOn f_mid parabLens2D := P_base_all.continuous.comp_continuousOn hf_cont
  have hfm_bdry : ∀ q ∈ parabLensBdry2D, f_mid q = f_sh q := fun q hq =>
    hPba_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hSb_bad a) ha (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hfm_pre : Disjoint (f_mid '' parabLens2D) K_pre := Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hK => by
    rw [← hEq, hPba_Z K_pre (fun a => (hSb_av a).mono_right Set.subset_union_left)] at hK
    exact Set.disjoint_left.mp hf_pre ⟨q, hq, rfl⟩ hK
  have hfm_MB_iff : ∀ q : Euc 2, f_mid q ∈ K_MB ↔ f_sh q ∈ K_MB := fun q =>
    hPba_Z K_MB (fun a => (hSb_av a).mono_right Set.subset_union_right) (f_sh q)
  have hfm_sh : ∀ q ∈ parabLens2D, f_mid q ∈ U_sh := fun q hq => hPba_U U_sh hSb_sh (f_sh q) (hf_sh q hq)
  have hfm_noBase : ∀ a : Fin N_st, Disjoint (f_mid '' F_out)
      ((st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)) := by
    intro a; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hmem
    have hmem_st : f_mid q ∈ (st a).toThickened.thickening := by rw [(st a).thickening_eq]; exact Or.inl hmem
    by_cases hS : f_sh q ∈ S_base_box a
    · exact hPb_clr a q hq (by simpa [f_mid, hPba_in a (f_sh q) hS] using hmem)
    · by_cases hAny : f_sh q ∈ ⋃ b : Fin N_st, S_base_box b
      · rcases Set.mem_iUnion.mp hAny with ⟨b, hb⟩
        have hba : b ≠ a := fun h => hS (h ▸ hb)
        have h1 : f_mid q ∈ S_base_box b := by dsimp only [f_mid]; rw [hPba_in b _ hb]; exact hPb_in b _ hb
        exact Set.disjoint_left.mp (hUsep_st_pw hba) (hSb_sep b h1) (hSt_in_sep a hmem_st)
      · have heq : f_mid q = P_base a (f_sh q) := by
          dsimp only [f_mid]; rw [hPba_out _ hAny, hPb_out a _ hS]
        exact hPb_clr a q hq (heq ▸ hmem)
  have hfm_noTorCore : ∀ a j₂, ∀ q ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_mid q ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) := by
    intro a j₂ q hq θ φ hθφ hEq
    have hdisj_tc : ∀ b : Fin N_st, Disjoint (S_base_box b) (K_torCore_st a) := fun b => by
      by_cases hba : b = a
      · subst hba; exact (hSb_bad b).mono_right Set.subset_union_right
      · refine (hUsep_st_pw hba).mono (hSb_sep b) fun y hy => hSt_in_sep a ?_
        rcases Set.mem_iUnion.mp hy with ⟨j₃, _, ⟨t, ht, rfl⟩, rfl⟩
        rw [(st a).thickening_eq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, _, ⟨(t, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨ht, trivial⟩, rfl⟩, rfl⟩)
    have hmem_tc : f_mid q ∈ K_torCore_st a := by
      rw [hEq]; exact Set.mem_iUnion.mpr ⟨j₂, _, ⟨(θ, φ), hθφ, rfl⟩, rfl⟩
    have hsh_tc : f_sh q ∈ K_torCore_st a := (hPba_Z (K_torCore_st a) hdisj_tc (f_sh q)).mp hmem_tc
    rcases Set.mem_iUnion.mp hsh_tc with ⟨j₃, _, ⟨t, ht, rfl⟩, hpe⟩
    have hmem : q ∈ P_tor a j₃ := ⟨hq.1, t, ht, hpe.symm⟩
    let i : Fin (S_tor a j₃).card := (eT a j₃).symm ⟨q, (hPt_props a j₃).1.mem_toFinset.mpr hmem⟩
    have hpi : p_tor a j₃ i = q := by simp [p_tor, i]
    exact hq.2 (Set.mem_iUnion.mpr ⟨Sum.inr ⟨⟨a, j₃⟩, i⟩, by
      change |q 0 - p_tor a j₃ i 0| < _ ∧ |q 1 - p_tor a j₃ i 1| < _
      rw [hpi]; simp [hrsq0 (Sum.inr ⟨⟨a, j₃⟩, i⟩)]⟩)
  have hfm_on_baseBdry : ∀ a i, ∀ u ∈ r2bUnitSqBdry,
      f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • u) =
        (st a).baseMap (euc2ProdToEuc4
          (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u),
           (1 + ε_b a) • (r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u))).1)) := by
    intro a i u hu
    let r0 := r_sq_hit (Sum.inl ⟨a, i⟩)
    have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_b a i) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inl ⟨a, i⟩)).le]
      have h1 := sub32Asm_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu)
      have h2 : r0 ≤ rtay_b a i := hrsq_le (Sum.inl ⟨a, i⟩)
      have h3 := hrtb_dom a i
      nlinarith [hrsq0 (Sum.inl ⟨a, i⟩)]
    have hfq := (hloc_b a i (r0 • u) hru_ball).2
    have ha_in := hCBb_A a i (Metric.ball_subset_closedBall ((hBPull a i).1 u (r2bUnitSqBdry_subset hu)))
    have hb_hi := (hBPull a i).2.1 u (r2bUnitSqBdry_subset hu)
    have hb_lo : rlo_b a ≤ ‖b_b a i (r0 • u)‖ := (hrlo_b_cmin a i).trans (hcmin_b_le a i u hu)
    have hmem_S : f_sh (p_base a i + r0 • u) ∈ S_base_box a := by
      rw [← hfq]
      exact ⟨_, ⟨(a_b a i (r0 • u), b_b a i (r0 • u)),
        ⟨Metric.self_subset_cthickening (A_base a) ha_in, by linarith [hrlo_b0 a], by linarith [hεb0 a]⟩, rfl⟩, rfl⟩
    dsimp only [f_mid]; rw [hPba_in a _ hmem_S, ← hfq, hPb_rad a _ ha_in _ hb_lo (by linarith [hεb0 a])]
    rw [sub32Asm_rad_smul_eq_projS1 (1 + ε_b a) (norm_pos_iff.mp (lt_of_lt_of_le (hrlo_b0 a) hb_lo))]
  have hfm_on_torSq : ∀ a j₂ i, ∀ q ∈ r2bClosedSq (p_tor a j₂ i) (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)),
      f_mid q = f_sh q := fun a j₂ i q hq =>
    hPba_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨b, hb⟩
      exact Set.disjoint_left.mp (hSb_bad b) hb
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨a, j₂⟩, i⟩, q, hq, rfl⟩)))
  -- Step 3D: Simultaneous Torus Pushouts (`P_tor_all`)!
  let eT_all : Fin (Fintype.card T_idx) ≃ T_idx := (Fintype.equivFin T_idx).symm
  have hTor_pw : Pairwise fun k₁ k₂ : Fin (Fintype.card T_idx) =>
      Disjoint ((st (eT_all k₁).1).torusMap (eT_all k₁).2 '' modelPuncturedTorus4D)
        ((st (eT_all k₂).1).torusMap (eT_all k₂).2 '' modelPuncturedTorus4D) := by
    intro k₁ k₂ hne
    have hne' : eT_all k₁ ≠ eT_all k₂ := fun h => hne (eT_all.injective h)
    suffices ∀ t₁ t₂ : T_idx, t₁ ≠ t₂ →
        Disjoint ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D)
          ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) from this _ _ hne'
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hne''
    by_cases ha : a₁ = a₂
    · subst ha; exact (st a₁).torus_pw_disjoint fun hj => hne'' (by subst hj; rfl)
    · refine (hst_pw ha).mono ?_ ?_
      · rw [(st a₁).thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₁, hy⟩)
      · rw [(st a₂).thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)
  obtain ⟨U_sep_tor, hUsep_tor_open, hTor_in_sep, hUsep_tor_pw⟩ :=
    sub32Asm_separating_opens_fin (fun k =>
      s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((st (eT_all k).1).contMDiffOn_torusMap (eT_all k).2).continuousOn.mono ((st (eT_all k).1).torus_subset_dom (eT_all k).2)))
      hTor_pw
  let K_baseFull_all : Set M := ⋃ a : Fin N_st, (st a).baseMap ''
    (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)
  have hKbf_cl : IsClosed K_baseFull_all := isClosed_iUnion_of_finite fun a => by
    let g := (st a).toThickened.genus; have hgp := (st a).genus_pos
    let A_full : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    have hEq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
      ext x; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩; exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rw [← hEq]
      have hcl : IsClosed A_full := by
        have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
            ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
        rw [this]
        exact (isClosed_le continuous_norm continuous_const).inter <|
          isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h =>
        mem_closedBall_zero_iff.mpr h.1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    exact (hPB_cpt.image_of_continuousOn ((st a).contMDiffOn_baseMap.continuousOn.mono (st a).base_subset_dom)).isClosed
  let K_baseCollar_all : Set M := ⋃ h : Hit_base_idx,
    (st h.1).baseMap '' (euc2ProdToEuc4 ''
      (Metric.closedBall (x_hit h.1 h.2) (δx_b h.1 h.2) ×ˢ Metric.sphere (0 : Euc 2) (1 + ε_b h.1)))
  have hKbc_cl : IsClosed K_baseCollar_all := isClosed_iUnion_of_finite fun ⟨a, i⟩ => by
    refine (((isCompact_closedBall (x_hit a i) (δx_b a i)).prod
      (isCompact_sphere (0 : Euc 2) (1 + ε_b a))).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono ?_) |>.isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hnv : ‖v‖ = 1 + ε_b a := mem_sphere_zero_iff_norm.mp hv
    have hv_eq : v = (1 + ε_b a) • ((1 + ε_b a)⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (by linarith [hεb0 a]), one_smul]
    let w : BoundaryS1 := ⟨(1 + ε_b a)⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hεb0 a])),
        hnv, inv_mul_cancel₀ (by linarith [hεb0 a])]⟩
    rw [hv_eq]
    exact (hPb_hitCol a i u hu (1 + ε_b a) (by linarith [hεb0 a]) le_rfl w).1
  have hTorParams : ∀ k : Fin (Fintype.card T_idx),
      let a := (eT_all k).1; let j₂ := (eT_all k).2
      ∃ (η_Q r_lo ε : ℝ) (P : C(M, M)),
        0 < η_Q ∧ η_Q ≤ η_Q_hit ∧ 0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ cmin_t a j₂ i) ∧
        0 < ε ∧ ε < 1 / 4 ∧
        let B_tor : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
        let S_box : Set M := (st a).torusMap j₂ '' B_tor
        S_box ⊆ U_sep_tor k ∧ S_box ⊆ U_sh ∧
        Disjoint S_box K_avoid ∧
        Disjoint S_box (f_sh '' parabLensBdry2D ∪ K_baseFull_all ∪ K_baseCollar_all) ∧
        (∀ x ∉ S_box, P x = x) ∧ (∀ x ∈ S_box, P x ∈ S_box) ∧
        (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
          ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
          P ((st a).torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
            (st a).torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
        (∀ q ∈ F_out, P (f_mid q) ∉ (st a).torusMap j₂ '' modelPuncturedTorus4D) ∧
        (∀ i : Fin (S_tor a j₂).card, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t a j₂ i),
          ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
            r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1)) ∈ (st a).torusOpenDom j₂ ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep_tor k ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉
              (f_sh '' parabLensBdry2D ∪ K_baseFull_all ∪ K_baseCollar_all) ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉
              (st a).toThickened.thickening) := fun k => by
    let a := (eT_all k).1; let j₂ := (eT_all k).2
    refine sub32Asm_torus_collar_params (st a) j₂ hηQhit0
      (hUsep_tor_open k) (hTor_in_sep k) hUsh_open
      (fun y hy => hSt_shell a y (by rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)))
      hKav_cl (((hBdry2D_cpt.image_of_continuousOn (hf_cont.mono hBdry2D_sub)).isClosed.union hKbf_cl).union hKbc_cl)
      ((hOpen_disj_pre a).union_right (hOpen_disj_MB a))
      (fun η₀ hη₀ => by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩, rfl⟩ ((hbd | hbf) | hbc)
        · rcases hbd with ⟨q, hqb, hqe⟩; rw [hf_bdry q hqb] at hqe
          have hq4 : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] ∈ parabLensBdry4D := ⟨by simp, by simp, hqb.1, hqb.2⟩
          have hq_ge : (1 / 16 : ℝ) + η₀ ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          have htor_in : (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩)
          rw [← hqe] at htor_in
          exact Set.disjoint_left.mp (hΦ_disj_st a)
            ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D hq4, rfl⟩ htor_in
        · rcases Set.mem_iUnion.mp hbf with ⟨b, hb⟩
          have hq_ge : (1 / 16 : ℝ) + η₀ ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          by_cases hab : b = a
          · exact bdyV2_stage_torusPt_not_base (st a) j₂ (by linarith) v (hab ▸ hb)
          · exact Set.disjoint_left.mp (hst_pw hab) (by rw [(st b).thickening_eq]; exact Or.inl hb)
              (by rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
                ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩))
        · rcases Set.mem_iUnion.mp hbc with ⟨⟨b, i⟩, _, ⟨⟨u, wv⟩, ⟨hu, hwv⟩, rfl⟩, hpe⟩
          have hnv : ‖wv‖ = 1 + ε_b b := mem_sphere_zero_iff_norm.mp hwv
          let w : BoundaryS1 := ⟨(1 + ε_b b)⁻¹ • wv, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hεb0 b])),
              hnv, inv_mul_cancel₀ (by linarith [hεb0 b])]⟩
          have hwv_eq : wv = (1 + ε_b b) • w.1 := by
            dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (by linarith [hεb0 b]), one_smul]
          rw [hwv_eq] at hpe
          have hhc := hPb_hitCol b i u hu (1 + ε_b b) (by linarith [hεb0 b]) le_rfl w
          have htor_in : (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith [show 1 / 16 + η₀ ≤ _ from hq], trivial⟩, rfl⟩, rfl⟩)
          by_cases hab : b = a
          · subst hab; exact hhc.2.2.2.2 (hpe ▸ htor_in)
          · exact Set.disjoint_left.mp (hUsep_st_pw hab) hhc.2.1 (hSt_in_sep a (hpe ▸ htor_in)))
      hfm_cont hFout_cpt Set.sdiff_subset (hfm_noBase a) (hfm_noTorCore a j₂)
      (fun i => (q_hit a j₂ i).1) (fun i => (q_hit a j₂ i).2) (δx_t a j₂) (cmin_t a j₂)
      (hδxt0 a j₂) (hcmin_t0 a j₂) (hCBt_Q a j₂)
  choose ηQ_t rlo_t ε_t P_tor hηQt0 hηQt_le hrlo_t0 hrlo_t_half hrlo_t_cmin hεt0 hεt_lt
    hSt_sep hSt_sh hSt_av hSt_bad hPt_out hPt_in hPt_rad hPt_clr hPt_hitCol using hTorParams
  let S_tor_box (k : Fin (Fintype.card T_idx)) : Set M := (st (eT_all k).1).torusMap (eT_all k).2 ''
    ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQ_t k / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
        {v : Euc 2 | rlo_t k / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t k}))
  obtain ⟨P_tor_all, hPta_out, hPta_in, hPta_U, hPta_Z⟩ := sub32Asm_foldr_pushout_props P_tor S_tor_box
    (fun k₁ k₂ hne => (hUsep_tor_pw hne).mono (hSt_sep k₁) (hSt_sep k₂)) hPt_out hPt_in
  let f_pushed : Euc 2 → M := fun q => P_tor_all (f_mid q)
  have hfp_cont : ContinuousOn f_pushed parabLens2D := P_tor_all.continuous.comp_continuousOn hfm_cont
  have hfp_bdry : ∀ q ∈ parabLensBdry2D, f_pushed q = f_sh q := fun q hq => by
    dsimp only [f_pushed]; rw [hfm_bdry q hq]
    exact hPta_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hSt_bad k) hk (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hfp_pre : Disjoint (f_pushed '' parabLens2D) K_pre := Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hK => by
    rw [← hEq, hPta_Z K_pre (fun k => (hSt_av k).mono_right Set.subset_union_left)] at hK
    exact Set.disjoint_left.mp hfm_pre ⟨q, hq, rfl⟩ hK
  have hfp_MB_iff : ∀ q : Euc 2, f_pushed q ∈ K_MB ↔ f_sh q ∈ K_MB := fun q =>
    (hPta_Z K_MB (fun k => (hSt_av k).mono_right Set.subset_union_right) (f_mid q)).trans (hfm_MB_iff q)
  have hfp_sh : ∀ q ∈ parabLens2D, f_pushed q ∈ U_sh := fun q hq => hPta_U U_sh hSt_sh (f_mid q) (hfm_sh q hq)
  have hfp_Fout_clear : Disjoint (f_pushed '' F_out) K_st_all := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hm
    rcases Set.mem_iUnion.mp hm with ⟨a, ha⟩
    rw [(st a).thickening_eq] at ha
    rcases ha with hkb | htu
    · have hbase_mem : f_pushed q ∈ K_baseFull_all := Set.mem_iUnion.mpr ⟨a, hkb⟩
      rw [hPta_Z K_baseFull_all (fun k => (hSt_bad k).mono_right (Set.subset_union_right.trans Set.subset_union_left))] at hbase_mem
      rcases Set.mem_iUnion.mp hbase_mem with ⟨b, hbb⟩
      exact Set.disjoint_left.mp (hfm_noBase b) ⟨q, hq, rfl⟩ hbb
    · rcases Set.mem_iUnion.mp htu with ⟨j₂, hmt⟩
      obtain ⟨k, hEq_t⟩ : ∃ k : Fin (Fintype.card T_idx), eT_all k = ⟨a, j₂⟩ :=
        ⟨eT_all.symm ⟨a, j₂⟩, eT_all.apply_symm_apply ⟨a, j₂⟩⟩
      have hTorImg_eq : ∀ {t₁ t₂ : T_idx}, t₁ = t₂ →
          ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D) =
            ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) := fun h => by subst h; rfl
      have hmt_k : f_pushed q ∈ (st (eT_all k).1).torusMap (eT_all k).2 '' modelPuncturedTorus4D := by
        rw [hTorImg_eq hEq_t]; exact hmt
      by_cases hS : f_mid q ∈ S_tor_box k
      · have hEq_k : f_pushed q = P_tor k (f_mid q) := hPta_in k _ hS
        exact hPt_clr k q hq (hEq_k ▸ hmt_k)
      · by_cases hAny : f_mid q ∈ ⋃ k' : Fin (Fintype.card T_idx), S_tor_box k'
        · rcases Set.mem_iUnion.mp hAny with ⟨k', hk'⟩
          have hne : k' ≠ k := fun h => hS (h ▸ hk')
          have h1 : f_pushed q ∈ S_tor_box k' := by dsimp only [f_pushed]; rw [hPta_in k' _ hk']; exact hPt_in k' _ hk'
          exact Set.disjoint_left.mp (hUsep_tor_pw hne) (hSt_sep k' h1) (hTor_in_sep k hmt_k)
        · have hEq_k : f_pushed q = P_tor k (f_mid q) := by
            dsimp only [f_pushed]; rw [hPta_out _ hAny, hPt_out k _ hS]
          exact hPt_clr k q hq (hEq_k ▸ hmt_k)
  -- Step 4: Construct per-hit vertical-corridor square caps `G : Fin (Fintype.card I_hit) → Euc 2 → M`!
  have hCap_each : ∀ idx : Fin (Fintype.card I_hit),
      ∃ G : Euc 2 → M,
        ContinuousOn G r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G u = f_pushed (p_hit_of (eH idx) + r_sq_hit (eH idx) • u)) ∧
        Disjoint (G '' r2bUnitSq) K_bad_cap ∧
        G '' r2bUnitSq ⊆ U_sh ∧
        (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
    intro idx
    cases h_cur : eH idx with
    | inl bi =>
      rcases bi with ⟨a, i⟩
      have htr_i := hPb_tr a (p_base a i) (hp_base_mem a i).1 (x_hit a i) (hx_inA a i) (hx_eq a i)
      refine sub32Asm_build_base_corridor_cap (st a) (hεb0 a) (hδxb0 a i)
        (fun u hu s hs1 hs2 w => (hPb_hitCol a i u hu s hs1 hs2 w).1)
        (fun u hu s hs1 hs2 w => by
          have hc := hPb_hitCol a i u hu s hs1 hs2 w
          refine ⟨fun hm => hm.elim (fun hkp => hc.2.2.2.1 (Or.inl (Or.inl hkp))) (fun hst => ?_),
            fun hkb => hc.2.2.2.1 (Or.inl (Or.inr hkb)),
            fun hkm => hc.2.2.2.1 (Or.inr hkm), hc.2.2.1⟩
          rcases Set.mem_iUnion.mp hst with ⟨b, hb⟩
          by_cases hab : b = a
          · subst hab; exact hc.2.2.2.2 hb
          · exact Set.disjoint_left.mp (hUsep_st_pw (Ne.symm hab)) hc.2.1 (hSt_in_sep b hb))
        (hBaseCor a (x_hit a i) (by linarith [htr_i.2.1, (hηr a).1]) htr_i.2.2.1)
        (fun u => f_pushed (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • u))
        (sgn_b a i) (PH_b a i) (hPHb_in a i) (fun z => by
          have h1 : f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) =
              (st a).baseMap (euc2ProdToEuc4
                (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z),
                 (1 + ε_b a) • (r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z))).1)) :=
            hfm_on_baseBdry a i (bdyV2SqLift z) (bdyV2SqLift_mem_bdry z)
          have hcol : f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) ∈ K_baseCollar_all := by
            rw [h1]
            refine Set.mem_iUnion.mpr ⟨⟨a, i⟩, _, ⟨(a_b a i _, (1 + ε_b a) • (r2bProjS1 _).1),
              ⟨Metric.ball_subset_closedBall ((hBPull a i).1 _ (r2bUnitSqBdry_subset (bdyV2SqLift_mem_bdry z))),
               by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by linarith [hεb0 a]),
                 norm_eq_one_of_boundaryS1, mul_one]⟩, rfl⟩, rfl⟩
          have hfix : f_pushed (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) =
              f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) :=
            hPta_out _ fun hm => by
              rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
              exact Set.disjoint_left.mp (hSt_bad k) hk (Or.inr hcol)
          rw [hfix, h1, hPHb0 a i z])
        (hPHb1 a i)
    | inr ti =>
      rcases ti with ⟨⟨a, j₂⟩, i⟩
      obtain ⟨k, hk_eq⟩ : ∃ k : Fin (Fintype.card T_idx), eT_all k = ⟨a, j₂⟩ :=
        ⟨eT_all.symm ⟨a, j₂⟩, eT_all.apply_symm_apply ⟨a, j₂⟩⟩
      have hTorAll_at : ∀ t : T_idx, eT_all k = t →
          (∀ i' : Fin (S_tor t.1 t.2).card, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t t.1 t.2 i'),
            ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t k → ∀ w : BoundaryS1,
              r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1)) ∈ (st t.1).torusOpenDom t.2 ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep_tor k ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_baseFull_all ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉
                (st t.1).toThickened.thickening) ∧
          (∀ i' : Fin (S_tor t.1 t.2).card, rlo_t k ≤ cmin_t t.1 t.2 i') ∧
          (∀ θ φ : BoundaryS1, 1 / 16 + ηQ_t k / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
            ∀ v : Euc 2, rlo_t k / 2 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε_t k →
              (st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 v) ∈ S_tor_box k) ∧
          (∀ θ φ : BoundaryS1, 1 / 16 + ηQ_t k ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
            ∀ v : Euc 2, rlo_t k ≤ ‖v‖ → ‖v‖ ≤ 1 + ε_t k →
              P_tor k ((st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 v)) =
                (st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 (((1 + ε_t k) / ‖v‖) • v))) := by
        intro t ht; subst ht
        exact ⟨fun i' u hu s hs1 hs2 w => by
            have h1 := hPt_hitCol k i' u hu s hs1 hs2 w
            exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun hb => h1.2.2.2.2.1 (Or.inl (Or.inr hb)), h1.2.2.2.2.2⟩,
          hrlo_t_cmin k,
          fun θ φ hq v hv1 hv2 => ⟨_, ⟨((θ, φ), v), ⟨hq, hv1, hv2⟩, rfl⟩, rfl⟩,
          hPt_rad k⟩
      obtain ⟨hCol_k_all, hrlo_k_all, hSk_all, hRad_k_all⟩ := hTorAll_at ⟨a, j₂⟩ hk_eq
      have hCol_k := hCol_k_all i
      have hCol_not_st : ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t a j₂ i),
          ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t k → ∀ w : BoundaryS1,
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_st_all := by
        intro u hu s hs1 hs2 w hm
        have hc := hCol_k u hu s hs1 hs2 w
        rcases Set.mem_iUnion.mp hm with ⟨b, hb⟩
        rw [(st b).thickening_eq] at hb
        rcases hb with hbf | htu
        · exact hc.2.2.2.2.1 (Set.mem_iUnion.mpr ⟨b, hbf⟩)
        · rcases Set.mem_iUnion.mp htu with ⟨j₃, hmt⟩
          obtain ⟨k', hk'_eq⟩ : ∃ k' : Fin (Fintype.card T_idx), eT_all k' = ⟨b, j₃⟩ :=
            ⟨eT_all.symm ⟨b, j₃⟩, eT_all.apply_symm_apply ⟨b, j₃⟩⟩
          by_cases hkk : k' = k
          · have hbj : (⟨b, j₃⟩ : T_idx) = ⟨a, j₂⟩ := by
              rw [← hk'_eq, ← hk_eq]; exact congrArg eT_all hkk
            injection hbj with hba hjj; subst hba
            exact hc.2.2.2.2.2 (by rw [(st b).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, hmt⟩))
          · have hTorImg_eq' : ∀ {t₁ t₂ : T_idx}, t₁ = t₂ →
                ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D) =
                  ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) := fun h => by subst h; rfl
            have h2 : (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈
                (st (eT_all k').1).torusMap (eT_all k').2 '' modelPuncturedTorus4D := by
              rw [hTorImg_eq' hk'_eq]; exact hmt
            exact Set.disjoint_left.mp (hUsep_tor_pw (Ne.symm hkk)) hc.2.1 (hTor_in_sep k' h2)
      refine sub32Asm_build_torus_corridor_cap (st a) j₂ (q_hit a j₂ i) (hεt0 k) (hδxt0 a j₂ i)
        (fun u hu s hs1 hs2 w => (hCol_k u hu s hs1 hs2 w).1)
        (fun u hu s hs1 hs2 w => by
          have hc := hCol_k u hu s hs1 hs2 w
          have hns := hCol_not_st u hu s hs1 hs2 w
          exact ⟨fun hm => hm.elim (fun hkp => hc.2.2.2.1 (Or.inl (Or.inl hkp))) hns,
            fun hkb => hc.2.2.2.1 (Or.inl (Or.inr hkb)),
            fun hkm => hc.2.2.2.1 (Or.inr hkm), hc.2.2.1⟩)
        (hTorCor a j₂ (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i))
        (fun u => f_pushed (p_tor a j₂ i + r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u))
        (sgn_t a j₂ i) (PH_t a j₂ i) (hPHt_in a j₂ i) (fun z => by
          let r0 := r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)
          let u := bdyV2SqLift z
          have hu_bdry : u ∈ r2bUnitSqBdry := bdyV2SqLift_mem_bdry z
          have hu_sq : u ∈ r2bUnitSq := r2bUnitSqBdry_subset hu_bdry
          have hq_sq : p_tor a j₂ i + r0 • u ∈ r2bClosedSq (p_tor a j₂ i) r0 := by
            constructor
            · change |p_tor a j₂ i 0 + r0 * u 0 - p_tor a j₂ i 0| ≤ r0
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))]
              nlinarith [hu_sq.1, hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
            · change |p_tor a j₂ i 1 + r0 * u 1 - p_tor a j₂ i 1| ≤ r0
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))]
              nlinarith [hu_sq.2, hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
          have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_t a j₂ i) := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)).le]
            have h1 := sub32Asm_r2bUnitSq_norm_le_two hu_sq
            have h2 : r0 ≤ rtay_t a j₂ i := hrsq_le (Sum.inr ⟨⟨a, j₂⟩, i⟩)
            have h3 := hrtt_dom a j₂ i
            nlinarith [hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
          have hfq := (hloc_t a j₂ i (r0 • u) hru_ball).2
          have hloc_eq : r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2
              (euc2ProdToEuc4 (a_t a j₂ i (r0 • u), b_t a j₂ i (r0 • u))) =
              torusThickMap (s32cRotS1 ((a_t a j₂ i (r0 • u)) 0) (q_hit a j₂ i).1).1
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 1) (q_hit a j₂ i).2).1 (b_t a j₂ i (r0 • u)) := by
            unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          have hQ_ge := hCBt_Q a j₂ i _ (Metric.ball_subset_closedBall ((hTPull a j₂ i).1 u hu_sq))
          have hb_hi := (hTPull a j₂ i).2.1 u hu_sq
          have hb_lo_k : rlo_t k ≤ ‖b_t a j₂ i (r0 • u)‖ :=
            (hrlo_k_all i).trans (hcmin_t_le a j₂ i u hu_bdry)
          have hmem_Sk : f_mid (p_tor a j₂ i + r0 • u) ∈ S_tor_box k := by
            rw [hfm_on_torSq a j₂ i _ hq_sq, ← hfq, hloc_eq]
            exact hSk_all (s32cRotS1 _ _) (s32cRotS1 _ _) (by linarith [hηQt_le k, hηQt0 k])
              (b_t a j₂ i (r0 • u)) (by linarith [hrlo_t0 k]) (by linarith [hεt0 k])
          have hpush_eq : f_pushed (p_tor a j₂ i + r0 • u) =
              (st a).torusMap j₂ (torusThickMap
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 0) (q_hit a j₂ i).1).1
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 1) (q_hit a j₂ i).2).1
                (((1 + ε_t k) / ‖b_t a j₂ i (r0 • u)‖) • b_t a j₂ i (r0 • u))) := by
            dsimp only [f_pushed]; rw [hPta_in k _ hmem_Sk, hfm_on_torSq a j₂ i _ hq_sq, ← hfq, hloc_eq]
            exact hRad_k_all (s32cRotS1 _ _) (s32cRotS1 _ _) (by linarith [hηQt_le k])
              (b_t a j₂ i (r0 • u)) hb_lo_k (by linarith [hεt0 k])
          rw [hpush_eq, sub32Asm_rad_smul_eq_projS1 (1 + ε_t k) (norm_pos_iff.mp (lt_of_lt_of_le (hrlo_t0 k) hb_lo_k)),
            hPHt0 a j₂ i z]
          unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl)
        (hPHt1 a j₂ i)
  choose G hG_cont hG_bdry hG_disj hG_sh hG_vert using hCap_each
  -- Final Step: ONE call to `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor`!
  have hStrip_pw : Pairwise fun idx₁ idx₂ : Fin (Fintype.card I_hit) =>
      Disjoint (Set.Icc ((p_hit_of (eH idx₁)) 0 - r_sq_hit (eH idx₁)) ((p_hit_of (eH idx₁)) 0 + r_sq_hit (eH idx₁)))
        (Set.Icc ((p_hit_of (eH idx₂)) 0 - r_sq_hit (eH idx₂)) ((p_hit_of (eH idx₂)) 0 + r_sq_hit (eH idx₂))) := by
    intro idx₁ idx₂ hne
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hne_p : p_hit_of (eH idx₁) ≠ p_hit_of (eH idx₂) := fun h => hne (eH.injective (hp_hit_inj h))
    have hg1 := hrsq_gap (eH idx₁) (p_hit_of (eH idx₂)) (hp_hit_all (eH idx₂)) hne_p.symm
    have hg2 := hrsq_gap (eH idx₂) (p_hit_of (eH idx₁)) (hp_hit_all (eH idx₁)) hne_p
    have hdiff : |(p_hit_of (eH idx₂)) 0 - (p_hit_of (eH idx₁)) 0| ≤ r_sq_hit (eH idx₁) + r_sq_hit (eH idx₂) := by
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
    rw [abs_sub_comm] at hg2; linarith
  have hfp_noMB_above : ∀ idx : Fin (Fintype.card I_hit), ∀ q ∈ parabLens2D,
      |q 0 - (p_hit_of (eH idx)) 0| ≤ r_sq_hit (eH idx) →
      (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx) ≤ q 1 → f_pushed q ∉ K_MB := by
    intro idx q hq hqx hqy hqMB
    rw [hfp_MB_iff q] at hqMB
    let z_top : Euc 2 := WithLp.toLp 2 ![q 0, (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx)]
    have hz_sq : z_top ∈ r2bClosedSq (p_hit_of (eH idx)) (r_sq_hit (eH idx)) :=
      ⟨by simpa [z_top] using hqx, by simp [z_top, abs_of_pos (hrsq0 (eH idx))]⟩
    have hz_int : z_top ∈ parabLensInt2D := hrsq_int (eH idx) hz_sq
    have hq0_lt : |q 0| < 1 := by simpa [z_top] using hz_int.1
    have hq_lo : q 0 ^ 2 - 1 < q 1 := by
      have h1 : q 0 ^ 2 - 1 < (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx) := by simpa [z_top] using hz_int.2.1
      linarith
    by_cases htop : q 1 = 1 - q 0 ^ 2
    · exact hf_top_noMB q hq hq0_lt htop hqMB
    · have hq_int : q ∈ parabLensInt2D := ⟨hq0_lt, hq_lo, lt_of_le_of_ne hq.2.2 htop⟩
      have hq_ne : q ≠ p_hit_of (eH idx) := fun heq => by rw [heq] at hqy; linarith [hrsq0 (eH idx)]
      have hgap := hrsq_gap (eH idx) q (Or.inr ⟨hq_int, hqMB⟩) hq_ne
      linarith [hrsq0 (eH idx)]
  obtain ⟨f_core, hfc_cont, _, hfc_bdry, hfc_img, hfc_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hfp_cont
      (fun idx => hrsq0 (eH idx)) (fun idx => hrsq_int (eH idx)) hStrip_pw
      (fun q hq _ hkb => Set.disjoint_left.mp hfp_pre ⟨q, hq, rfl⟩ (Or.inr hkb))
      hfp_noMB_above G hG_cont hG_bdry hG_vert
  refine ⟨f_core, hfc_cont, fun q hq => (hfc_bdry q hq).trans ((hfp_bdry q hq).trans (hf_bdry q hq)), ?_, ?_, hfc_vert⟩
  · refine Set.disjoint_left.mpr fun y hy hBad => ?_
    rcases hfc_img hy with ⟨q, ⟨hqL, hqOut⟩, rfl⟩ | hU
    · have hqF : q ∈ F_out := ⟨hqL, fun hm => by
        rcases Set.mem_iUnion.mp hm with ⟨h, hh⟩
        exact hqOut (Set.mem_iUnion.mpr ⟨eH.symm h, by simpa using hh⟩)⟩
      rcases hBad with hkp | hst
      · exact Set.disjoint_left.mp hfp_pre ⟨q, hqL, rfl⟩ (Or.inl hkp)
      · exact Set.disjoint_left.mp hfp_Fout_clear ⟨q, hqF, rfl⟩ hst
    · rcases Set.mem_iUnion.mp hU with ⟨idx, hidx⟩
      exact Set.disjoint_left.mp (hG_disj idx) hidx hBad
  · intro q hq
    rcases hfc_img ⟨q, hq, rfl⟩ with ⟨q', ⟨hq'L, _⟩, hEq⟩ | hU
    · rw [← hEq]; exact hfp_sh q' hq'L
    · rcases Set.mem_iUnion.mp hU with ⟨idx, hidx⟩; exact hG_sh idx hidx

end OnePassGBEngine

#print axioms sub32Asm_base_hit_local_data
#print axioms sub32Asm_torus_hit_local_data
#print axioms sub32Asm_onePass_GB_family_engine

end Poincare4DModern.Core.Sub32Asm
