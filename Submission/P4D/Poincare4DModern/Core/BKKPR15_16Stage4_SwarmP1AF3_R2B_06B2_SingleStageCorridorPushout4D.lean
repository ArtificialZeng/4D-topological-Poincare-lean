import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B1_DisjPushoutsAndPullbacks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_04_StepCPushDownAndAutoChain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Pass 2B — Module R2B_06B2: Single-Stage `SmoothModelSurfaceStage4D` Vertical-Corridor Pushout & Square Caps
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_06B2_SingleStageCorridorPushout4D`)

Implements the exact single-stage base-then-torus pushout engine `r2b_single_stage_corridor_pushout_and_caps`:
for ONE `SmoothModelSurfaceStage4D b` inside an open envelope `W_env ⊆ U_shell` and a smooth map
`f_sh` transverse to all base/torus core hits (with finite hits `p_base`, `p_tor` and rim clearance `η_r`):
1. Builds `P_base : C(M, M)` via `R2B_03B.r2b_chart_radial_pushout_box` supported inside `W_env`,
   disjoint from all torus cores `K_tor_cores` (so `f_mid := P_base ∘ f_sh` leaves every torus hit
   neighborhood untouched and creates zero new torus core hits!), clearing ALL of the base (including
   every puncture seam!) outside the base-hit open squares, and keeping base-hit squares off all tori!
2. Builds `P_tor j₂ : C(M, M)` via `R2B_03B.r2b_torus_radial_pushout_box` inside pairwise-disjoint
   open neighborhoods `W_tor j₂ ⊆ W_env` (avoiding the entire base and all base-hit closed squares!),
   and composes `P_st := P_all_tor ∘ P_base` via `R2B_06B1.r2b_compose_disj_pushouts`.
3. Builds vertical-corridor square caps `(r_b i, G_b i)` and `(r_t j₂ i, G_t j₂ i)` via
   `BdyV2_06A.bdyV2_lift_stage_base/torus_corridor_radius` + `bdyV2_transverse_pullback_corridor_cap_sq`,
   matching `P_st (f_sh (p + r • u))` verbatim on every `r2bUnitSqBdry`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

section StageGeomHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Strictly interior base points (`∀ j₂, punctureRadius g < ‖u - c j₂‖`) avoid every torus thickening. -/
lemma r2b_stage_base_pt_not_torus
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u : Euc 2} (hu1 : ‖u‖ ≤ 1)
    (hstrict : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u - punctureCenter st.toThickened.genus j₂‖)
    (v : ClosedD2) (j₂ : Fin st.toThickened.genus) :
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ st.torusMap j₂ '' modelPuncturedTorus4D := by
  intro hm
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, v)
  have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    fun j => (hstrict j).le
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩, hm⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hEq⟩
  have hz := st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs, rfl⟩
    ⟨p, hp_pb, rfl⟩ hEq
  have hu_eq : q.1.1 = u := by
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz
  have hlt := hstrict j₂
  rw [← hu_eq] at hlt
  linarith [show ‖(q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ =
    punctureRadius st.toThickened.genus from hqs]

/-- Any base point `(u, v)` with `u ∈ A_ret` and `0 < ‖v‖ ≤ 1` avoids every torus core `{v = 0}`. -/
lemma r2b_stage_base_nonzero_not_torus_core
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u v : Euc 2} (hu1 : ‖u‖ ≤ 1)
    (hret : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖)
    (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ ≤ 1) (j₂ : Fin st.toThickened.genus)
    {θ φ : BoundaryS1} (hq : (θ, φ) ∈ torusPunctured2D) :
    st.baseMap (euc2ProdToEuc4 (u, v)) ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 0) := by
  intro hEq
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
  have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hret
  have hmod0 : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩, ⟨_, hmod0, hEq.symm⟩⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
  have hz := st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs, rfl⟩
    ⟨p, hp_pb, rfl⟩ hqe
  have hu_eq : q.1.1 = u := by
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz
  have hv_eq : q.2.1 = v := by
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hz
  have hρ0 : 0 < punctureRadius st.toThickened.genus := punctureRadius_pos st.genus_pos
  have hqd : ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus := by
    rw [← hu_eq]; exact hqs
  let α : BoundaryS1 := ⟨(punctureRadius st.toThickened.genus)⁻¹ •
      (u - punctureCenter st.toThickened.genus j₂), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hqd,
      inv_mul_cancel₀ hρ0.ne']⟩
  have hqu : punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • α.1 = u := by
    dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  have hgl : st.baseMap (euc2ProdToEuc4 (u, v)) =
      st.torusMap j₂ (torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 v) := by
    have h0 := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), α.2⟩
    exact (congrArg (fun w : Euc 2 => st.baseMap (euc2ProdToEuc4 (w, v))) hqu.symm).trans h0
  have hmod_s : torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 v ∈
      modelPuncturedTorus4D :=
    ⟨((st.seamParam j₂ α).1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩),
      ⟨le_of_eq (st.seamParam j₂ α).2.symm, trivial⟩, rfl⟩
  have htor_eq := st.injOn_torus j₂ hmod_s hmod0 (hgl.symm.trans hEq)
  have hv_gt : ∀ i : Fin 2, -4 < v i := fun i => by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv1
    linarith [(abs_le.mp h1).1]
  have hu1_unp := (r2bTorusUnpack_torusThickMap (θ := (st.seamParam j₂ α).1.1)
    (φ := (st.seamParam j₂ α).1.2) (v := v) (hv_gt 0) (hv_gt 1)).2.1
  have hu2_unp := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := 0) (by simp) (by simp)).2.1
  have hv_zero : v = 0 := by
    have := congrArg r2bTorusUnpackV htor_eq
    rwa [hu1_unp, hu2_unp] at this
  rw [hv_zero, norm_zero] at hv0
  exact lt_irrefl 0 hv0

/-- Compactness & nonemptiness of `A_trim := {u | ‖u‖ ≤ 1 - η_r ∧ ∀ j₂, ρ ≤ ‖u - c j₂‖}`. -/
lemma r2b_stage_Atrim_compact_nonempty
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_r : ℝ} (hηr_lt : η_r < 1 / 4) :
    let g := st.toThickened.genus
    let A_trim : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 - η_r ∧
      ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    IsCompact A_trim ∧ A_trim.Nonempty := by
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  have hcl : IsClosed {u : Euc 2 | ‖u‖ ≤ 1 - η_r ∧
      ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by
    have hEq : {u : Euc 2 | ‖u‖ ≤ 1 - η_r ∧
        ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖} =
        {u : Euc 2 | ‖u‖ ≤ 1 - η_r} ∩ ⋂ j₂ : Fin g,
          {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext u; simp
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j₂ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  refine ⟨(isCompact_closedBall (0 : Euc 2) (1 - η_r)).of_isClosed_subset hcl
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.1),
    ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, fun j₂ => ?_⟩⟩
  · have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hn : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
    linarith
  · have hc_lt : ‖punctureCenter g j₂‖ < 1 / 4 :=
      punctureBall_norm_lt_quarter hgp j₂ (by rw [sub_self, norm_zero]; exact (punctureRadius_pos hgp).le)
    have hρ_le : punctureRadius g ≤ 1 / 16 := by
      unfold punctureRadius
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgp
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hn : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
    have htri := norm_sub_norm_le (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2) (punctureCenter g j₂)
    linarith

lemma r2b_euc2Prod_dist_v_proj {u v : Euc 2} {ε : ℝ} (hε0 : 0 ≤ ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v₀ : Euc 2, v₀ ∈ ClosedD2 ∧
      dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v₀)) ≤ 2 * ε := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, mem_closedBall_zero_iff.mpr h1, by simp; linarith⟩
  · push Not at h1
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    refine ⟨v₀, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]), ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (0, v - v₀)‖ ^ 2 = ‖v - v₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hvn : ‖v - v₀‖ = ‖v‖ - 1 := by
      have : v - v₀ = (‖v‖ - 1) • v₀ := by
        dsimp only [v₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v₀)), norm_nonneg (v - v₀)]

lemma r2b_euc2Prod_dist_u {u a v : Euc 2} :
    dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) = dist u a := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (u - a, 0) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u - a, 0)‖ ^ 2 = ‖u - a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u - a, 0)), norm_nonneg (u - a)]

lemma r2b_torusThickMap_dist_v_proj {θ φ : BoundaryS1} {v : Euc 2} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧
      dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) ≤ ε := by
  let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ ≤ 1 := by
    dsimp only [v₀]; split_ifs with h1
    · exact h1
    · push Not at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
  have hdv : ‖v - v₀‖ ≤ 2 * ε := by
    dsimp only [v₀]; split_ifs with h1
    · rw [sub_self, norm_zero]; linarith
    · push Not at h1
      rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
  refine ⟨v₀, hv₀, ?_⟩
  have hsub : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1) := by
    ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
  rw [dist_eq_norm, hsub]
  have h0 : ‖((1 / 4 : ℝ) * (v - v₀) 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
    rw [norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
  have h1 : ‖((1 / 4 : ℝ) * (v - v₀) 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
    rw [norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1)‖ ^ 2 =
      ‖((1 / 4 : ℝ) * (v - v₀) 0) • θ.1‖ ^ 2 + ‖((1 / 4 : ℝ) * (v - v₀) 1) • φ.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1)),
    norm_nonneg (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1), norm_nonneg (((1 / 4 : ℝ) * (v - v₀) 1) • φ.1),
    norm_nonneg (v - v₀)]

end StageGeomHelpers

/-! ## Section 2: Single-Stage Base-Then-Torus Vertical-Corridor Pushout & Square Caps -/

section SingleStageCorridorPushout

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **Single-Stage Base Corridor Pushout (`r2b_single_stage_base_corridor_pushout`)**:
Steps A–C of `r2b_single_stage_corridor_pushout_and_caps`: constructs `P_base : C(M, M)` supported in
a compact box `B_base ⊆ U_shell ∩ W_env` disjoint from `K_forb` and from all torus cores `K_tor_cores`,
plus base hit square caps `(r_b i, G_b i)` matching `P_base ∘ f_sh` on `r2bUnitSqBdry`, clearing all of
the punctured base outside the open base-hit squares and keeping `(P_base ∘ f_sh) '' parabLens2D` off
every torus seam `Q = 1/16`. -/
theorem r2b_single_stage_base_corridor_pushout
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_avoid K_bB K_MB U_shell W_env : Set M}
    (hKavoid_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hUsh_open : IsOpen U_shell) (hWenv_open : IsOpen W_env)
    (hSt_sub : st.toThickened.thickening ⊆ U_shell ∩ W_env)
    (hSt_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hSt_disj_MB : Disjoint st.toThickened.thickening K_MB)
    (hSt_open_nobB : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB)
    {f_sh : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    (hf_bdry_miss : Disjoint (f_sh '' parabLensBdry2D) st.toThickened.thickening)
    {η_r : ℝ} (hηr0 : 0 < η_r) (hηr_lt : η_r < 1 / 4)
    (hf_noRim : Disjoint (f_sh '' parabLens2D) (st.baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        (∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) ∧
        1 - 2 * η_r ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    {N_b : ℕ} (p_base x_base : Fin N_b → Euc 2) (r_max_b : Fin N_b → ℝ)
    (hp_b_int : ∀ i, p_base i ∈ parabLensInt2D)
    (hrmax_b0 : ∀ i, 0 < r_max_b i)
    (hrmax_b_int : ∀ i, r2bClosedSq (p_base i) (r_max_b i) ⊆ parabLensInt2D)
    (hx_b_strict : ∀ i, ‖x_base i‖ < 1 - η_r ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖x_base i - punctureCenter st.toThickened.genus j₂‖)
    (hf_b_hit : ∀ i, f_sh (p_base i) = st.baseMap (euc2ProdToEuc4 (x_base i, 0)))
    (hf_b_tr : ∀ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) f_sh (x_base i) (p_base i))
    (hf_b_cover : ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖x - punctureCenter st.toThickened.genus j₂‖) →
      f_sh p = st.baseMap (euc2ProdToEuc4 (x, 0)) → ∃ i : Fin N_b, p = p_base i)
    (hCor_base : ∀ i : Fin N_b,
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (x_base i, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ (P_base : C(M, M)) (r_b : Fin N_b → ℝ) (G_b : Fin N_b → Euc 2 → M) (B_base : Set M),
      IsCompact B_base ∧
      B_base ⊆ U_shell ∩ W_env ∧
      Disjoint B_base (K_avoid ∪ K_bB ∪ K_MB ∪ f_sh '' parabLensBdry2D) ∧
      Disjoint B_base (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ ''
        ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)) ∧
      (∀ x ∉ B_base, P_base x = x) ∧
      (∀ x : M, P_base x = x ∨ P_base x ∈ B_base) ∧
      (∀ i : Fin N_b, 0 < r_b i ∧ r_b i ≤ r_max_b i ∧
        ContinuousOn (G_b i) r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_b i u = P_base (f_sh (p_base i + r_b i • u))) ∧
        Disjoint (G_b i '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_b i '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_b i u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_b i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
      (∀ q ∈ parabLens2D, (∀ i : Fin N_b, q ∉ r2bOpenSq (p_base i) (r_b i)) →
        P_base (f_sh q) ∉ st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) ∧
      Disjoint ((P_base ∘ f_sh) '' (⋃ i : Fin N_b, r2bClosedSq (p_base i) (r_b i)))
        (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D) ∧
      (∀ j₂ : Fin st.toThickened.genus, ∀ θ φ : BoundaryS1,
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 →
        ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ (P_base ∘ f_sh) '' parabLens2D) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
    ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let A_trim : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 - η_r ∧
    ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  have hAtrim_sub_ret : A_trim ⊆ A_ret := fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  obtain ⟨hAtrim_cpt, hAtrim_ne⟩ := r2b_stage_Atrim_compact_nonempty st hηr_lt
  have hAret_eq : euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
      exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    have hAret_cl : IsClosed A_ret := by
      have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j₂ : Fin g,
          {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext u; simp [A_ret]
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun j₂ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hAret_cpt : IsCompact A_ret :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
    rw [← hAret_eq]
    exact (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
    refine ⟨hq.1, ?_, ?_⟩ <;> rcases hq.2 with h | h <;> linarith
  have hBdry_cpt : IsCompact parabLensBdry2D := swarmW04G_isCompact_parabLensBdry2D
  let K_bdry : Set M := f_sh '' parabLensBdry2D
  have hKbdry_cl : IsClosed K_bdry := (hBdry_cpt.image_of_continuousOn (hf_cont.mono hBdry_sub_lens)).isClosed
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let mkT0 : BoundaryS1 × BoundaryS1 → Euc4 := fun q => torusThickMap q.1.1 q.2.1 0
  have hmkT0_c : Continuous mkT0 := hmkT_c.comp (continuous_id.prodMk continuous_const)
  let K_all_tori : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKallTori_cl : IsClosed K_all_tori := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let K_tor_cores : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' (mkT0 '' torusPunctured2D)
  have hKtorCores_cl : IsClosed K_tor_cores := isClosed_iUnion_of_finite fun j₂ => by
    have hsub : mkT0 '' torusPunctured2D ⊆ st.torusOpenDom j₂ := by
      rintro _ ⟨q, hq, rfl⟩
      exact st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
    exact ((v0_isCompact_torusPunctured2D.image hmkT0_c).image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono hsub)).isClosed
  -- ==============================================================================================
  -- STEP A: Base collar `(δ_u, ε_base)` and per-base-hit seam-free balls `closedBall (x_base i) (δ_x i)`.
  -- ==============================================================================================
  obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_forb : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ K_bdry
  have hKforb_cl : IsClosed K_forb := ((hKavoid_cl.union hKbB_cl).union hKMB_cl).union hKbdry_cl
  let U_col : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_shell ∩ W_env ∩ K_forbᶜ)
  have hUcol_open : IsOpen U_col := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hUsh_open.inter hWenv_open).inter hKforb_cl.isOpen_compl)
  have hATD_cpt : IsCompact (euc2ProdToEuc4 '' (A_trim ×ˢ ClosedD2)) :=
    (hAtrim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_col, hrcol0, hrcol_sub⟩ := hATD_cpt.exists_thickening_subset_open hUcol_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hAtrim_sub_ret hu).1⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := hu.2
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; left; exact ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, hSt_sub hth, ?_⟩
    rintro (((hav | hbB) | hMB) | hbd)
    · exact Set.disjoint_left.mp hSt_disj_av ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [hu.1])⟩ hav
    · exact Set.disjoint_left.mp hSt_open_nobB ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [hu.1])⟩ hbB
    · exact Set.disjoint_left.mp hSt_disj_MB hth hMB
    · exact Set.disjoint_left.mp hf_bdry_miss hbd hth)
  -- Separation of `A_trim × sphere 0 1` from `K_tor_cores`:
  have hATS1_cpt : IsCompact (euc2ProdToEuc4 '' (A_trim ×ˢ Metric.sphere (0 : Euc 2) 1)) :=
    (hAtrim_cpt.prod (isCompact_sphere (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let U_noTC : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' K_tor_coresᶜ
  have hUnoTC_open : IsOpen U_noTC :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtorCores_cl.isOpen_compl
  obtain ⟨r_tc, hrtc0, hrtc_sub⟩ := hATS1_cpt.exists_thickening_subset_open hUnoTC_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    refine ⟨st.base_subset_dom (hAret_eq ▸ ⟨(u, v), ⟨hAtrim_sub_ret hu, mem_closedBall_zero_iff.mpr hv1.le⟩, rfl⟩), ?_⟩
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j₂, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hEq⟩
    exact r2b_stage_base_nonzero_not_torus_core st (hAtrim_sub_ret hu).1 hu.2
      (by linarith) hv1.le j₂ hq hEq.symm)
  -- Per-base-hit interior ball `closedBall (x_base i) (δ_x i)` avoiding all tori `K_all_tori`:
  have hHitBall_each : ∀ i : Fin N_b, ∃ (δ_x r_bt : ℝ), 0 < δ_x ∧ 0 < r_bt ∧
      (∀ u ∈ Metric.closedBall (x_base i) δ_x, ‖u‖ < 1 - η_r ∧
        ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) ∧
      Metric.thickening r_bt (euc2ProdToEuc4 '' (Metric.closedBall (x_base i) δ_x ×ˢ ClosedD2)) ⊆
        st.baseOpenDom ∩ st.baseMap ⁻¹' K_all_toriᶜ := fun i => by
    let O_int : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 - η_r} ∩
      ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g < ‖u - punctureCenter g j₂‖}
    have hO_open : IsOpen O_int := (isOpen_lt continuous_norm continuous_const).inter <|
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    obtain ⟨r₀, hr₀0, hr₀_sub⟩ := Metric.isOpen_iff.mp hO_open (x_base i)
      ⟨(hx_b_strict i).1, Set.mem_iInter.mpr (hx_b_strict i).2⟩
    let δ_x : ℝ := r₀ / 2
    have hδx0 : 0 < δ_x := half_pos hr₀0
    have hcb_in : ∀ u ∈ Metric.closedBall (x_base i) δ_x, ‖u‖ < 1 - η_r ∧
        ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖ := fun u hu => by
      have hm := hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀0) hu)
      exact ⟨hm.1, Set.mem_iInter.mp hm.2⟩
    have hKcb_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.closedBall (x_base i) δ_x ×ˢ ClosedD2)) :=
      ((isCompact_closedBall (x_base i) δ_x).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    let U_noT : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' K_all_toriᶜ
    have hUnoT_open : IsOpen U_noT :=
      st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKallTori_cl.isOpen_compl
    obtain ⟨r_bt, hrbt0, hrbt_sub⟩ := hKcb_cpt.exists_thickening_subset_open hUnoT_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hst := hcb_in u hu
      refine ⟨st.base_subset_dom (hAret_eq ▸ ⟨(u, v), ⟨⟨by linarith [hst.1], fun j₂ => (hst.2 j₂).le⟩, hv⟩, rfl⟩), ?_⟩
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨j₂, hj₂⟩
      exact r2b_stage_base_pt_not_torus st (by linarith [hst.1]) hst.2 ⟨v, hv⟩ j₂ hj₂)
    exact ⟨δ_x, r_bt, hδx0, hrbt0, hcb_in, hrbt_sub⟩
  choose δ_x r_bt hδx0 hrbt0 hcb_in hrbt_sub using hHitBall_each
  let r_bt_min : ℝ :=
    if h : (Finset.univ : Finset (Fin N_b)).Nonempty then
      (Finset.univ.image r_bt).min' (h.image r_bt)
    else 1
  have hrbt_min0 : 0 < r_bt_min := by
    dsimp only [r_bt_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact hrbt0 i
    · exact zero_lt_one
  have hrbt_min_le : ∀ i : Fin N_b, r_bt_min ≤ r_bt i := fun i => by
    have hne : (Finset.univ : Finset (Fin N_b)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_bt_min]; rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem r_bt (Finset.mem_univ i))
  let δ_u0 : ℝ := min (min (r_inj / 4) (r_col / 4)) (η_r / 4)
  let ε_base : ℝ := min (min (r_inj / 8) (r_col / 8)) (min (r_tc / 4) (r_bt_min / 4))
  have hδu0_pos : 0 < δ_u0 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hεb0 : 0 < ε_base := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  -- Key properties of `N_base(δ_u)` for ANY `0 < δ_u ≤ δ_u0`:
  have hBaseBox_props : ∀ {δ_u : ℝ}, 0 < δ_u → δ_u ≤ δ_u0 →
      (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_base)) ⊆ U_col) ∧
      (euc2ProdToEuc4 '' ((A_ret ∪ Metric.cthickening δ_u A_trim) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_base)) ⊆
        Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp)) := fun {δ_u} hδu hδle => by
    have hδ_ri : δ_u ≤ r_inj / 4 := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_rc : δ_u ≤ r_col / 4 := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hε_ri : ε_base ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_rc : ε_base ≤ r_col / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have hcth_d : ∀ u ∈ Metric.cthickening δ_u A_trim, ∃ a ∈ A_trim, dist u a ≤ δ_u := fun u hu => by
      obtain ⟨a, ha, hae⟩ := hAtrim_cpt.exists_infDist_eq_dist hAtrim_ne u
      exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu.le (Metric.mem_cthickening_iff.mp hu)⟩
    constructor
    · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      obtain ⟨a, ha, hua⟩ := hcth_d u hu
      obtain ⟨v₀, hv₀, hvv⟩ := r2b_euc2Prod_dist_v_proj (u := a) hεb0.le (mem_closedBall_zero_iff.mp hv)
      have hdt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v₀)) < r_col := by
        calc dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v₀))
            ≤ dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) +
              dist (euc2ProdToEuc4 (a, v)) (euc2ProdToEuc4 (a, v₀)) := dist_triangle _ _ _
          _ ≤ δ_u + 2 * ε_base := by rw [r2b_euc2Prod_dist_u]; exact add_le_add hua hvv
          _ < r_col := by linarith
      exact hrcol_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v₀), ⟨ha, hv₀⟩, rfl⟩, hdt⟩)
    · rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
      · obtain ⟨v₀, hv₀, hvv⟩ := r2b_euc2Prod_dist_v_proj (u := u) hεb0.le (mem_closedBall_zero_iff.mp hv)
        exact Metric.mem_thickening_iff.mpr ⟨_, hAret_eq ▸ ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩,
          hvv.trans_lt (by linarith)⟩
      · obtain ⟨a, ha, hua⟩ := hcth_d u hu
        obtain ⟨v₀, hv₀, hvv⟩ := r2b_euc2Prod_dist_v_proj (u := a) hεb0.le (mem_closedBall_zero_iff.mp hv)
        have hdt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v₀)) < r_inj := by
          calc dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v₀))
              ≤ dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) +
                dist (euc2ProdToEuc4 (a, v)) (euc2ProdToEuc4 (a, v₀)) := dist_triangle _ _ _
            _ ≤ δ_u + 2 * ε_base := by rw [r2b_euc2Prod_dist_u]; exact add_le_add hua hvv
            _ < r_inj := by linarith
        exact Metric.mem_thickening_iff.mpr ⟨_, hAret_eq ▸ ⟨(a, v₀), ⟨hAtrim_sub_ret ha, hv₀⟩, rfl⟩, hdt⟩
  -- Also: `st.baseMap '' (closedBall (x_base i) (δ_x i) × closedBall 0 (1 + 2 * ε_base))` avoids `K_all_tori`!
  have hHitBox_noTori : ∀ i : Fin N_b, ∀ u ∈ Metric.closedBall (x_base i) (δ_x i), ∀ v : Euc 2,
      ‖v‖ ≤ 1 + 2 * ε_base → st.baseMap (euc2ProdToEuc4 (u, v)) ∉ K_all_tori := fun i u hu v hv => by
    obtain ⟨v₀, hv₀, hvv⟩ := r2b_euc2Prod_dist_v_proj (u := u) hεb0.le hv
    have hε_bt : ε_base ≤ r_bt i / 4 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right (hrbt_min_le i) (by norm_num))
    exact (hrbt_sub i (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩,
      hvv.trans_lt (by linarith [hrbt0 i])⟩)).2
  -- Also: `st.baseMap '' (A_trim × {1 ≤ ‖v‖ ≤ 1 + 2 * ε_base})` avoids `K_tor_cores`!
  have hOuter_noTC : ∀ u ∈ A_trim, ∀ v : Euc 2, 1 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε_base →
      st.baseMap (euc2ProdToEuc4 (u, v)) ∉ K_tor_cores := fun u hu v hv1 hv2 => by
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv₀_s : v₀ ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hdv : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v₀)) ≤ 2 * ε_base := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) := by
        ext k; fin_cases k <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (0, v - v₀)‖ ^ 2 = ‖v - v₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hvn : ‖v - v₀‖ = ‖v‖ - 1 := by
        have : v - v₀ = (‖v‖ - 1) • v₀ := by
          dsimp only [v₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp hv₀_s, mul_one]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v₀)), norm_nonneg (v - v₀)]
    have hε_tc : ε_base ≤ r_tc / 4 := (min_le_right _ _).trans (min_le_left _ _)
    exact (hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v₀), ⟨hu, hv₀_s⟩, rfl⟩,
      hdv.trans_lt (by linarith)⟩)).2
  -- ==============================================================================================
  -- STEP B: Per-base-hit lifted corridor caps & square radii `(r_b i, G_b i, a_b i, b_b i)`.
  -- ==============================================================================================
  have hBaseCap : ∀ i : Fin N_b,
      ∃ (r_b : ℝ) (G_b : Euc 2 → M) (a_b b_b : Euc 2 → Euc 2),
        0 < r_b ∧ r_b ≤ r_max_b i ∧
        ContinuousOn G_b r2bUnitSq ∧
        Disjoint (G_b '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_b '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_b u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_b (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) ∧
        ContinuousOn b_b (Metric.ball (0 : Euc 2) (2 * r_b)) ∧
        (∀ u ∈ r2bUnitSq, a_b (r_b • u) ∈ Metric.ball (x_base i) (δ_x i) ∧ ‖b_b (r_b • u)‖ ≤ 1 ∧
          f_sh (p_base i + r_b • u) = st.baseMap (euc2ProdToEuc4 (a_b (r_b • u), b_b (r_b • u)))) ∧
        (∀ u ∈ r2bUnitSqBdry, b_b (r_b • u) ≠ 0 ∧
          G_b u = st.baseMap (euc2ProdToEuc4 (a_b (r_b • u), (1 + ε_base) • (r2bProjS1 (b_b (r_b • u))).1))) := fun i => by
    have hUcol_b := (hBaseBox_props hδu0_pos le_rfl).1
    have hInj_b := (hBaseBox_props hδu0_pos le_rfl).2
    have hCollar_i : ∀ u ∈ Metric.closedBall (x_base i) (δ_x i), ∀ s : ℝ, 1 < s → s ≤ 1 + ε_base →
        ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (K_avoid ∪ st.toThickened.thickening) ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bB ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_MB ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_shell := fun u hu s hs1 hs2 w => by
      have huA : u ∈ A_trim := ⟨(hcb_in i u hu).1.le, fun j₂ => ((hcb_in i u hu).2 j₂).le⟩
      have hsw_n : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hmem_col : euc2ProdToEuc4 (u, s • w.1) ∈ U_col :=
        hUcol_b ⟨(u, s • w.1), ⟨Metric.self_subset_cthickening _ huA, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      refine ⟨hmem_col.1, ?_, fun hb => hmem_col.2.2 (Or.inl (Or.inl (Or.inr hb))),
        fun hM => hmem_col.2.2 (Or.inl (Or.inr hM)), hmem_col.2.1.1⟩
      rintro (hav | hst)
      · exact hmem_col.2.2 (Or.inl (Or.inl (Or.inl hav)))
      · rw [st.thickening_eq] at hst
        rcases hst with ⟨z_b, hz_b, hEq⟩ | htor
        · rw [← hAret_eq] at hz_b
          rcases hz_b with ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩
          have hz_eq := hrinj
            (hInj_b ⟨(u, s • w.1), ⟨Or.inr (Metric.self_subset_cthickening _ huA),
              mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
            (hInj_b ⟨(u', v'), ⟨Or.inl hu',
              mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv').trans (by linarith))⟩, rfl⟩)
            hEq.symm
          have hv_eq : s • w.1 = v' := by
            simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
          have hle1 : ‖s • w.1‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp hv'
          linarith
        · exact hHitBox_noTori i u hu (s • w.1) (by linarith) htor
    -- Lift corridor cap data to `1 + ε_base`:
    obtain ⟨H_all, D_out, θ₀, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
      bdyV2_lift_stage_base_corridor_radius st hεb0
        (fun s hs1 hs2 w => (hCollar_i (x_base i) (Metric.mem_closedBall_self (hδx0 i).le) s hs1 hs2 w).1)
        (fun s hs1 hs2 w => let hc := hCollar_i (x_base i) (Metric.mem_closedBall_self (hδx0 i).le) s hs1 hs2 w
          ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        (hCor_base i)
    -- Local transverse pullback of `f_sh` at `p_base i`:
    have hz₀_mem : euc2ProdToEuc4 (x_base i, 0) ∈ st.baseOpenDom :=
      st.base_subset_dom (hAret_eq ▸ ⟨(x_base i, 0),
        ⟨⟨by linarith [(hx_b_strict i).1], fun j₂ => ((hx_b_strict i).2 j₂).le⟩, mem_closedBall_self zero_le_one⟩, rfl⟩)
    obtain ⟨a_b, b_b, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
      r2b_transverse_local_pullback st.isOpen_baseOpenDom hz₀_mem st.contMDiffOn_baseMap
        (st.bij_fderiv_baseMap _ hz₀_mem) hUf_open (hLens_Uf (parabLensInt2D_subset_parabLens2D (hp_b_int i)))
        hf_cd (hf_b_hit i) (hf_b_tr i) (hδx0 i) zero_lt_one
    -- Build one-shot corridor square cap via `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`:
    let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z => st.baseMap (euc2ProdToEuc4 (u, (1 + ε_base) • z.1))
    have hΨn_c : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
        (Metric.ball (x_base i) (δ_x i) ×ˢ Set.univ) :=
      st.contMDiffOn_baseMap.continuousOn.comp
        (euc2ProdToEuc4CLM.continuous.comp
          (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_base)))).continuousOn
        (fun p hp => (hCollar_i p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_base) (by linarith) le_rfl p.2).1)
    obtain ⟨r_tay, hrt0, hrt_dom, hCap_sq⟩ := bdyV2_transverse_pullback_corridor_cap_sq
      Ψ_norm (hδx0 i) hΨn_c
      (fun u hu z => let hc := hCollar_i u (Metric.ball_subset_closedBall hu) (1 + ε_base) (by linarith) le_rfl z
        ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
      hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij H_all D_out hδa0 hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
    let r_b : ℝ := min (r_max_b i) (min r_tay (r_dom / 4))
    have hrb0 : 0 < r_b := lt_min (hrmax_b0 i) (lt_min hrt0 (by positivity))
    have hrb_le_tay : r_b ≤ r_tay := (min_le_right _ _).trans (min_le_left _ _)
    have hrb_dom : 2 * r_b < r_dom := by
      have h1 : r_b ≤ r_dom / 4 := (min_le_right (r_max_b i) _).trans (min_le_right r_tay _)
      linarith
    obtain ⟨ha_in, hb_ne, G_b, hGb_c, hGb_bdry, hGb_av, hGb_sh, hGb_vert⟩ := hCap_sq r_b hrb0 hrb_le_tay
    refine ⟨r_b, G_b, a_b, b_b, hrb0, min_le_left _ _, hGb_c, hGb_av, hGb_sh, hGb_vert,
      hb_c.mono (Metric.ball_subset_ball hrb_dom.le), fun u hu => ?_, fun u hu => ?_⟩
    · have hru_dom : r_b • u ∈ Metric.ball (0 : Euc 2) r_dom := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hrb0.le]
        have hu2 : ‖u‖ ≤ 2 := by
          have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
          have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
          nlinarith [norm_nonneg u]
        nlinarith [hrb_dom, hrb0]
      obtain ⟨_, _, _, hb1, hfeq⟩ := hpull (r_b • u) hru_dom
      exact ⟨ha_in u hu, hb1, hfeq⟩
    · have hu_ne0 : u ≠ 0 := by intro h0; subst h0; simp [r2bUnitSqBdry] at hu
      exact ⟨hb_ne u (r2bUnitSqBdry_subset hu) hu_ne0, hGb_bdry u hu⟩
  choose r_b G_b a_b b_b hrb0 hrb_le hGb_c hGb_av hGb_sh hGb_vert hbb_c hbb_sq hbb_bdry using hBaseCap
  -- ==============================================================================================
  -- STEP C: Choose `r_lo_base`, shrink `δ'_u ≤ δ_u0` keeping `B_base` off `K_tor_cores`, build `P_base`!
  -- ==============================================================================================
  have hMin_b_each : ∀ i : Fin N_b, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ r2bUnitSqBdry, m ≤ ‖b_b i (r_b i • u)‖ := fun i => by
    refine r2b_exists_pos_min_unitSqBdry ?_ (fun u hu => (hbb_bdry i u hu).1)
    refine (hbb_c i).comp (continuous_id.const_smul (r_b i)).continuousOn fun u hu => ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrb0 i).le]
    have hsq := r2bUnitSqBdry_subset hu
    have hu2 : ‖u‖ < 2 := by
      have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.1, abs_nonneg (u 0)]
      have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.2, abs_nonneg (u 1)]
      nlinarith [norm_nonneg u]
    nlinarith [hrb0 i]
  choose m_b hmb0 hmb_le using hMin_b_each
  let r_cap_b : ℝ :=
    if h : (Finset.univ : Finset (Fin N_b)).Nonempty then
      min 1 ((Finset.univ.image m_b).min' (h.image m_b))
    else 1
  have hrcapb0 : 0 < r_cap_b := by
    dsimp only [r_cap_b]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact hmb0 i
    · exact zero_lt_one
  have hrcapb_le1 : r_cap_b ≤ 1 := by dsimp only [r_cap_b]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcapb_le_m : ∀ i : Fin N_b, r_cap_b ≤ m_b i := fun i => by
    have hne : (Finset.univ : Finset (Fin N_b)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_cap_b]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem m_b (Finset.mem_univ i)))
  let K_rem_base : Set (Euc 2) := parabLens2D \ ⋃ i : Fin N_b, r2bOpenSq (p_base i) (r_b i)
  have hOpenSq_b : ∀ i : Fin N_b, IsOpen (r2bOpenSq (p_base i) (r_b i)) := fun i =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hKremb_cpt : IsCompact K_rem_base :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion hOpenSq_b).isClosed_compl) sdiff_subset
  have hfKremb_cl : IsClosed (f_sh '' K_rem_base) :=
    (hKremb_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed
  obtain ⟨r_lo_b, hrlob0, hrlob_lt, hrlob_disj⟩ := s32c_exists_normal_clearance_radius
    st.isOpen_baseOpenDom st.contMDiffOn_baseMap.continuousOn hAtrim_cpt hrcapb0
    (fun u hu v hv => (hBaseBox_props hδu0_pos le_rfl).1
      ⟨(u, v), ⟨Metric.self_subset_cthickening _ hu, mem_closedBall_zero_iff.mpr (by linarith [hrcapb_le1])⟩, rfl⟩ |>.1)
    hfKremb_cl (fun u hu hmem => by
      rcases hmem with ⟨q, hqK, hfq⟩
      obtain ⟨i, rfl⟩ := hf_b_cover q hqK.1 u (hAtrim_sub_ret hu).1 hu.2 hfq
      exact hqK.2 (Set.mem_iUnion.mpr ⟨i, by simp [r2bOpenSq, hrb0 i]⟩))
  have hrlob1 : r_lo_b < 1 := lt_of_lt_of_le hrlob_lt hrcapb_le1
  -- Shrink `δ'_u ≤ δ_u0` so `B_base(δ'_u)` avoids `K_tor_cores`!
  let Ann_b : Set (Euc 2) := {v : Euc 2 | r_lo_b / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_base}
  have hAnnb_cpt : IsCompact Ann_b := (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_base)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ hv => mem_closedBall_zero_iff.mpr hv.2
  have hATAnn_cpt : IsCompact (euc2ProdToEuc4 '' (A_trim ×ˢ Ann_b)) :=
    (hAtrim_cpt.prod hAnnb_cpt).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_bann, hrbann0, hrbann_sub⟩ := hATAnn_cpt.exists_thickening_subset_open hUnoTC_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    refine ⟨((hBaseBox_props hδu0_pos le_rfl).1
      ⟨(u, v), ⟨Metric.self_subset_cthickening _ hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩).1, ?_⟩
    by_cases hle1 : ‖v‖ ≤ 1
    · intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨j₂, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hEq⟩
      exact r2b_stage_base_nonzero_not_torus_core st (hAtrim_sub_ret hu).1 hu.2
        (by linarith) hle1 j₂ hq hEq.symm
    · exact hOuter_noTC u hu v (le_of_not_ge hle1) hv2)
  let δ'_u : ℝ := min δ_u0 (r_bann / 2)
  have hδ'u0 : 0 < δ'_u := lt_min hδu0_pos (half_pos hrbann0)
  have hδ'u_le : δ'_u ≤ δ_u0 := min_le_left _ _
  have hUcol_b' := (hBaseBox_props hδ'u0 hδ'u_le).1
  have hInj_b' := (hBaseBox_props hδ'u0 hδ'u_le).2
  let B_base : Set Euc4 := euc2ProdToEuc4 '' (Metric.cthickening δ'_u A_trim ×ˢ Ann_b)
  have hBbase_sub_Ucol : B_base ⊆ U_col := fun z hz => by
    rcases hz with ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩
    exact hUcol_b' ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hBbase_noTC : Disjoint (st.baseMap '' B_base) K_tor_cores := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ htc
    obtain ⟨a, ha, hae⟩ := hAtrim_cpt.exists_infDist_eq_dist hAtrim_ne u
    have hua : dist u a ≤ δ'_u := hae ▸ ENNReal.toReal_le_of_le_ofReal hδ'u0.le (Metric.mem_cthickening_iff.mp hu)
    have hlt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) < r_bann := by
      rw [r2b_euc2Prod_dist_u]; linarith [min_le_right δ_u0 (r_bann / 2)]
    exact (hrbann_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v), ⟨ha, hv⟩, rfl⟩, hlt⟩)).2 htc
  have hBbase_cpt : IsCompact (st.baseMap '' B_base) := by
    have hcth_cpt : IsCompact (Metric.cthickening δ'_u A_trim) := by
      obtain ⟨R, hR⟩ := hAtrim_cpt.isBounded.subset_closedBall (0 : Euc 2)
      refine (isCompact_closedBall (0 : Euc 2) (R + δ'_u + 1)).of_isClosed_subset Metric.isClosed_cthickening fun u hu => ?_
      obtain ⟨a, ha, hae⟩ := hAtrim_cpt.exists_infDist_eq_dist hAtrim_ne u
      have hua : dist u a ≤ δ'_u := hae ▸ ENNReal.toReal_le_of_le_ofReal hδ'u0.le (Metric.mem_cthickening_iff.mp hu)
      rw [Metric.mem_closedBall]
      calc dist u 0 ≤ dist u a + dist a 0 := dist_triangle _ _ _
        _ ≤ δ'_u + R := add_le_add hua (Metric.mem_closedBall.mp (hR ha))
        _ ≤ R + δ'_u + 1 := by linarith
    exact ((hcth_cpt.prod hAnnb_cpt).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (st.contMDiffOn_baseMap.continuousOn.mono fun z hz => (hBbase_sub_Ucol hz).1)
  obtain ⟨P_base, hPb_out, hPb_push, hPb_box, hPb_clear⟩ := r2b_chart_radial_pushout_box
    st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap hAtrim_cpt hAtrim_ne
    hδ'u0 hrlob0 hrlob1 hεb0 (fun z hz => (hUcol_b' hz).1)
    (hrinj.mono fun z hz => hInj_b' (by
      rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩))
  have hPb_img : ∀ x : M, P_base x = x ∨ P_base x ∈ st.baseMap '' B_base := fun x => by
    by_cases hx : x ∈ st.baseMap '' B_base
    · rcases hx with ⟨z, hz, rfl⟩
      obtain ⟨t, _, htz, hEq⟩ := hPb_box z hz
      exact Or.inr ⟨_, htz, hEq.symm⟩
    · exact Or.inl (hPb_out x hx)
  let f_mid : Euc 2 → M := P_base ∘ f_sh
  have hfmid_cont : ContinuousOn f_mid parabLens2D := P_base.continuous.comp_continuousOn hf_cont
  -- Verify `f_mid` clears ALL of `st.baseMap '' (A_ret × ClosedD2)` on `K_rem_base`:
  have hfmid_clear_base : ∀ q ∈ K_rem_base,
      f_mid q ∉ st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) := by
    intro q hq hm
    rw [← hAret_eq] at hm
    rcases hm with ⟨_, ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩, hEq⟩
    have hv₁1 : ‖v₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₁
    by_cases hbox : f_sh q ∈ st.baseMap '' B_base
    · rcases hbox with ⟨_, ⟨⟨u, v⟩, ⟨hu, hv_lo, hv_hi⟩, rfl⟩, hfeq⟩
      obtain ⟨t, ht1, htz, hPeq⟩ := hPb_box (euc2ProdToEuc4 (u, v)) ⟨(u, v), ⟨hu, hv_lo, hv_hi⟩, rfl⟩
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at htz hPeq
      have hmid_eq : f_mid q = st.baseMap (euc2ProdToEuc4 (u, t • v)) := by
        dsimp only [f_mid, Function.comp_apply]; rw [← hfeq, hPeq]
      rcases htz with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, htv_eq⟩
      have htv_norm : ‖t • v‖ ≤ 1 + 2 * ε_base := by
        have hv'e : v' = t • v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) htv_eq
        rwa [← hv'e]
      have hz_eq := hrinj
        (hInj_b' ⟨(u, t • v), ⟨Or.inr hu, mem_closedBall_zero_iff.mpr htv_norm⟩, rfl⟩)
        (hInj_b' ⟨(u₁, v₁), ⟨Or.inl hu₁, mem_closedBall_zero_iff.mpr (hv₁1.trans (by linarith))⟩, rfl⟩)
        (hmid_eq.symm.trans hEq.symm)
      have hu_eq : u = u₁ := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
      have hv_eq : t • v = v₁ := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
      have hv_le1 : ‖v‖ ≤ 1 := by
        have h1 : ‖t • v‖ ≤ 1 := hv_eq ▸ hv₁1
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
        nlinarith [norm_nonneg v]
      by_cases huA : u ∈ A_trim
      · have hnot_lt : f_sh q ∉ st.baseMap '' (euc2ProdToEuc4 '' (A_trim ×ˢ {w : Euc 2 | ‖w‖ < r_lo_b})) := by
          rintro ⟨_, ⟨⟨ua, va⟩, ⟨hua, hva⟩, rfl⟩, hfa⟩
          exact hrlob_disj ua hua va hva ⟨q, hq, hfa.symm⟩
        exact hPb_clear (f_sh q) hnot_lt ⟨_, ⟨(u, v₁), ⟨huA, hv₁⟩, rfl⟩, by rw [hu_eq, hEq]; rfl⟩
      · have hgt : 1 - η_r < ‖u₁‖ := by
          by_contra hle; push Not at hle; exact huA ⟨by rwa [hu_eq], by rw [hu_eq]; exact hu₁.2⟩
        exact Set.disjoint_left.mp hf_noRim ⟨q, hq.1, rfl⟩
          ⟨_, ⟨(u₁, v), ⟨⟨hu₁.1, hu₁.2, by linarith⟩, mem_closedBall_zero_iff.mpr hv_le1⟩, rfl⟩, by rw [← hu_eq, hfeq]⟩
    · have hfeq : f_sh q = st.baseMap (euc2ProdToEuc4 (u₁, v₁)) := by
        have h1 : f_mid q = f_sh q := hPb_out (f_sh q) hbox
        exact h1.symm.trans hEq.symm
      by_cases huA : u₁ ∈ A_trim
      · have hge : r_lo_b ≤ ‖v₁‖ := by
          by_contra hlt; push Not at hlt
          exact hrlob_disj u₁ huA v₁ hlt ⟨q, hq, hfeq⟩
        exact hbox ⟨_, ⟨(u₁, v₁), ⟨Metric.self_subset_cthickening _ huA, by linarith, by linarith⟩, rfl⟩, hfeq.symm⟩
      · have hgt : 1 - η_r < ‖u₁‖ := by
          by_contra hle; push Not at hle; exact huA ⟨hle, hu₁.2⟩
        exact Set.disjoint_left.mp hf_noRim ⟨q, hq.1, rfl⟩
          ⟨_, ⟨(u₁, v₁), ⟨⟨hu₁.1, hu₁.2, by linarith⟩, hv₁⟩, rfl⟩, hfeq.symm⟩
  -- Verify `f_mid '' r2bClosedSq (p_base i) (r_b i)` avoids `K_all_tori`!
  let K_base_sq : Set M := f_mid '' (⋃ i : Fin N_b, r2bClosedSq (p_base i) (r_b i))
  have hClosedSq_b : ∀ i : Fin N_b, IsCompact (r2bClosedSq (p_base i) (r_b i)) := fun i =>
    (isCompact_closedBall (p_base i) (2 * r_b i)).of_isClosed_subset
      ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
      fun q hq => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖q - p_base i‖ ^ 2 = (q 0 - p_base i 0) ^ 2 + (q 1 - p_base i 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0s : (q 0 - p_base i 0) ^ 2 ≤ r_b i ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - p_base i 0)]
        have h1s : (q 1 - p_base i 1) ^ 2 ≤ r_b i ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - p_base i 1)]
        nlinarith [norm_nonneg (q - p_base i), hrb0 i]
  have hSqb_sub_lens : (⋃ i : Fin N_b, r2bClosedSq (p_base i) (r_b i)) ⊆ parabLens2D := by
    rintro q hq; rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
    exact parabLensInt2D_subset_parabLens2D (hrmax_b_int i ⟨hi.1.trans (hrb_le i), hi.2.trans (hrb_le i)⟩)
  have hKbaseSq_cpt : IsCompact K_base_sq :=
    (isCompact_iUnion hClosedSq_b).image_of_continuousOn (hfmid_cont.mono hSqb_sub_lens)
  have hKbaseSq_noTori : Disjoint K_base_sq K_all_tori := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ htor
    rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
    let u : Euc 2 := (r_b i)⁻¹ • (q - p_base i)
    have hu_sq : u ∈ r2bUnitSq := ⟨by
      change |(r_b i)⁻¹ * (q 0 - p_base i 0)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hrb0 i)), inv_mul_le_iff₀ (hrb0 i), mul_one]; exact hi.1, by
      change |(r_b i)⁻¹ * (q 1 - p_base i 1)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hrb0 i)), inv_mul_le_iff₀ (hrb0 i), mul_one]; exact hi.2⟩
    have hq_eq : p_base i + r_b i • u = q := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hrb0 i).ne', one_smul, add_sub_cancel]
    obtain ⟨ha_ball, hb_le1, hfeq⟩ := hbb_sq i u hu_sq
    rw [hq_eq] at hfeq
    have ha_cb : a_b i (r_b i • u) ∈ Metric.closedBall (x_base i) (δ_x i) := Metric.ball_subset_closedBall ha_ball
    have ha_trim : a_b i (r_b i • u) ∈ A_trim :=
      ⟨(hcb_in i _ ha_cb).1.le, fun j₂ => ((hcb_in i _ ha_cb).2 j₂).le⟩
    by_cases hbox : f_sh q ∈ st.baseMap '' B_base
    · rcases hbox with ⟨z, hzB, hzeq⟩
      obtain ⟨t, ht1, htzB, hPeq⟩ := hPb_box z hzB
      rcases htzB with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, htv_eq⟩
      have hz_eq : z = euc2ProdToEuc4 (a_b i (r_b i • u), b_b i (r_b i • u)) := by
        rcases hzB with ⟨⟨uz, vz⟩, ⟨huz, _, hvz2⟩, rfl⟩
        exact hrinj
          (hInj_b' ⟨(uz, vz), ⟨Or.inr huz, mem_closedBall_zero_iff.mpr hvz2⟩, rfl⟩)
          (hInj_b' ⟨(a_b i (r_b i • u), b_b i (r_b i • u)),
            ⟨Or.inr (Metric.self_subset_cthickening _ ha_trim), mem_closedBall_zero_iff.mpr (hb_le1.trans (by linarith))⟩, rfl⟩)
          (hzeq.trans hfeq)
      have hmid_eq : f_mid q = st.baseMap (euc2ProdToEuc4 (a_b i (r_b i • u), t • b_b i (r_b i • u))) := by
        dsimp only [f_mid, Function.comp_apply]
        rw [← hzeq, hPeq, hz_eq]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      have htv_norm : ‖t • b_b i (r_b i • u)‖ ≤ 1 + 2 * ε_base := by
        have hv'e : v' = t • (euc4ToEuc2Prod z).2 := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) htv_eq
        rw [hz_eq, euc4ToEuc2Prod_euc2ProdToEuc4] at hv'e
        rwa [← hv'e]
      rw [hmid_eq] at htor
      exact hHitBox_noTori i _ ha_cb _ htv_norm htor
    · have hmid_eq : f_mid q = f_sh q := hPb_out (f_sh q) hbox
      rw [hmid_eq, hfeq] at htor
      exact hHitBox_noTori i _ ha_cb _ (hb_le1.trans (by linarith)) htor
  -- Base hit square boundary matching for `f_mid`:
  have hfmid_b_bdry : ∀ i : Fin N_b, ∀ u ∈ r2bUnitSqBdry,
      G_b i u = f_mid (p_base i + r_b i • u) := fun i u hu => by
    obtain ⟨ha_ball, hb_le1, hfeq⟩ := hbb_sq i u (r2bUnitSqBdry_subset hu)
    obtain ⟨hb_ne, hGeq⟩ := hbb_bdry i u hu
    have ha_cb : a_b i (r_b i • u) ∈ Metric.closedBall (x_base i) (δ_x i) := Metric.ball_subset_closedBall ha_ball
    have ha_trim : a_b i (r_b i • u) ∈ A_trim :=
      ⟨(hcb_in i _ ha_cb).1.le, fun j₂ => ((hcb_in i _ ha_cb).2 j₂).le⟩
    have hge_rlo : r_lo_b ≤ ‖b_b i (r_b i • u)‖ :=
      hrlob_lt.le.trans ((hrcapb_le_m i).trans (hmb_le i u hu))
    dsimp only [f_mid, Function.comp_apply]
    rw [hfeq, hPb_push _ ha_trim _ hge_rlo (hb_le1.trans (by linarith)), hGeq]
    apply congrArg st.baseMap; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    unfold r2bProjS1; rw [dite_eq_right hb_ne, smul_smul, div_eq_mul_inv]
  -- `f_mid '' parabLens2D` avoids every torus seam `Q = 1/16`:
  have hfmid_noSeam : ∀ j₂ : Fin g, ∀ θ φ : BoundaryS1,
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 →
      ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ f_mid '' parabLens2D := by
    intro j₂ θ φ hq16 v ⟨q, hqL, hfeq⟩
    by_cases hrem : q ∈ K_rem_base
    · let q_b : torusPuncturedBdry := ⟨(θ, φ), hq16⟩
      let e_s : BoundaryS1 := (st.seamParam j₂).symm q_b
      let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, v), e_s.2⟩
      have hgl := st.seam_glue j₂ pat
      have hsp : st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩ = q_b := by
        have h1 : (⟨pat.1.1.1, pat.2⟩ : BoundaryS1) = e_s := Subtype.ext rfl
        rw [h1]; exact (st.seamParam j₂).apply_symm_apply q_b
      rw [hsp] at hgl
      have hpb : punctureSeamMap g hgp j₂ pat ∈ puncturedDiscBase g hgp :=
        punctureSeam_subset_puncturedDiscBase hgp j₂ (by
          change ‖(punctureCenter g j₂ + punctureRadius g • e_s.1) - punctureCenter g j₂‖ = punctureRadius g
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
            norm_eq_one_of_boundaryS1, mul_one])
      exact hfmid_clear_base q hrem ⟨handleToEuc4 (punctureSeamMap g hgp j₂ pat), ⟨_, hpb, rfl⟩,
        hgl.trans hfeq.symm⟩
    · have hex : ∃ i : Fin N_b, q ∈ r2bOpenSq (p_base i) (r_b i) := by
        by_contra hnot; push Not at hnot
        exact hrem ⟨hqL, fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hnot i hi⟩
      rcases hex with ⟨i, hi⟩
      exact Set.disjoint_left.mp hKbaseSq_noTori
        ⟨q, Set.mem_iUnion.mpr ⟨i, hi.1.le, hi.2.le⟩, hfeq⟩
        (Set.mem_iUnion.mpr ⟨j₂, torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨le_of_eq hq16.symm, trivial⟩, rfl⟩, rfl⟩)
  exact ⟨P_base, r_b, G_b, st.baseMap '' B_base, hBbase_cpt,
    fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hBbase_sub_Ucol hz).2.1,
    Set.disjoint_left.mpr (fun _ ⟨z, hz, hEq⟩ hf => (hBbase_sub_Ucol hz).2.2 (hEq ▸ hf)),
    hBbase_noTC, hPb_out, hPb_img,
    fun i => ⟨hrb0 i, hrb_le i, hGb_c i, hfmid_b_bdry i, hGb_av i, hGb_sh i, hGb_vert i⟩,
    fun q hqL hnot => hfmid_clear_base q ⟨hqL, fun hu => by
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩; exact hnot i hi⟩,
    hKbaseSq_noTori, hfmid_noSeam⟩

set_option maxHeartbeats 800000 in
/-- **Single-Torus Corridor Pushout (`r2b_single_stage_one_torus_pushout`)**:
Builds `P_tor : C(M, M)` and torus square caps `(r_t i, G_t i)` for ONE punctured torus `j₂ : Fin g`
inside its open envelope `W_tor j₂`, fixing `K_forb_tor` and clearing `st.torusMap j₂ '' modelPuncturedTorus4D`
outside the open torus hit squares. -/
theorem r2b_single_stage_one_torus_pushout
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus)
    {K_avoid K_bB K_MB K_base_sq U_shell W_env : Set M}
    (hKavoid_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hKbaseSq_cl : IsClosed K_base_sq)
    (hSt_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hSt_disj_MB : Disjoint st.toThickened.thickening K_MB)
    (hSt_open_nobB : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB)
    (hKbaseSq_noTori : Disjoint K_base_sq (⋃ j' : Fin st.toThickened.genus, st.torusMap j' '' modelPuncturedTorus4D))
    {f_sh : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    (hf_bdry_miss : Disjoint (f_sh '' parabLensBdry2D) st.toThickened.thickening)
    {P_base : C(M, M)} {B_base : Set M}
    (hBbase_noTC : Disjoint B_base (⋃ j' : Fin st.toThickened.genus, st.torusMap j' ''
      ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)))
    (hPb_out : ∀ x ∉ B_base, P_base x = x)
    (hPb_img : ∀ x : M, P_base x = x ∨ P_base x ∈ B_base)
    {W_tor : Fin st.toThickened.genus → Set M}
    (hWtor_open : ∀ j', IsOpen (W_tor j'))
    (hWtor_sup : ∀ j', st.torusMap j' '' modelPuncturedTorus4D ⊆ W_tor j')
    (hWtor_sub : ∀ j', W_tor j' ⊆ U_shell ∩ W_env)
    (hWtor_pw : Pairwise fun j' j'' => Disjoint (W_tor j') (W_tor j''))
    {η_Q : ℝ} (hηQ0 : 0 < η_Q)
    (hηQ_seam : ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ (P_base ∘ f_sh) '' parabLens2D)
    {N_t : ℕ} (p_tor : Fin N_t → Euc 2) (θ_tor φ_tor : Fin N_t → BoundaryS1)
    (r_max_t r_tfree : Fin N_t → ℝ)
    (hp_t_int : ∀ i, p_tor i ∈ parabLensInt2D)
    (hrmax_t0 : ∀ i, 0 < r_max_t i)
    (hrtf0 : ∀ i, 0 < r_tfree i)
    (hrtf_out : ∀ i, ∀ q ∈ r2bClosedSq (p_tor i) (r_tfree i), f_sh q ∉ B_base)
    (hq_t_strict : ∀ i, 1 / 16 < ‖(θ_tor i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor i).1 - torusBaseE0‖ ^ 2)
    (hηQ_hit : ∀ i, 1 / 16 + 2 * η_Q < ‖(θ_tor i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor i).1 - torusBaseE0‖ ^ 2)
    (hf_t_hit : ∀ i, f_sh (p_tor i) = st.torusMap j₂ (torusThickMap (θ_tor i).1 (φ_tor i).1 0))
    (hf_t_tr : ∀ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap (θ_tor i) (φ_tor i) (euc2ProdToEuc4 (u, 0))))
      f_sh 0 (p_tor i))
    (hf_t_cover : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) → ∃ i : Fin N_t, p = p_tor i)
    (hCor_tor : ∀ i : Fin N_t,
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            st.torusMap j₂ (torusThickMap (θ_tor i).1 (φ_tor i).1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    let K_forb_tor : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ f_sh '' parabLensBdry2D ∪ K_base_sq ∪
      st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)
    ∃ (P_tor : C(M, M)) (r_t : Fin N_t → ℝ) (G_t : Fin N_t → Euc 2 → M),
      (∀ x ∉ W_tor j₂, P_tor x = x) ∧
      (∀ x ∈ W_tor j₂, P_tor x ∈ W_tor j₂) ∧
      (∀ x : M, P_tor x = x ∨ (P_tor x ∈ W_tor j₂ ∧ P_tor x ∉ K_forb_tor)) ∧
      (∀ x ∈ K_forb_tor, P_tor x = x) ∧
      (∀ i : Fin N_t, 0 < r_t i ∧ r_t i ≤ r_max_t i ∧ r_t i ≤ r_tfree i ∧
        ContinuousOn (G_t i) r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_t i u = P_tor ((P_base ∘ f_sh) (p_tor i + r_t i • u))) ∧
        (∀ u ∈ r2bUnitSqBdry, (P_base ∘ f_sh) (p_tor i + r_t i • u) ∈ W_tor j₂) ∧
        Disjoint (G_t i '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_t i '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_t i u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
      (∀ q ∈ parabLens2D, (∀ i : Fin N_t, q ∉ r2bOpenSq (p_tor i) (r_t i)) →
        P_tor ((P_base ∘ f_sh) q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let f_mid : Euc 2 → M := P_base ∘ f_sh
  have hfmid_cont : ContinuousOn f_mid parabLens2D := P_base.continuous.comp_continuousOn hf_cont
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
    refine ⟨hq.1, ?_, ?_⟩ <;> rcases hq.2 with h | h <;> linarith
  have hKbdry_cl : IsClosed (f_sh '' parabLensBdry2D) :=
    (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn (hf_cont.mono hBdry_sub_lens)).isClosed
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j' : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j'‖}
    have hAret_cl : IsClosed A_ret := by
      have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j' : Fin g,
          {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j'‖} := by ext u; simp [A_ret]
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun j' => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hAret_cpt : IsCompact A_ret :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
    have hEq : euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
        exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
      · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
        exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
    rw [← hEq]
    exact (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKbaseAll_cl : IsClosed (st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)) :=
    (hPB_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)).isClosed
  let K_forb_tor : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ f_sh '' parabLensBdry2D ∪ K_base_sq ∪
    st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)
  have hKforbTor_cl : IsClosed K_forb_tor :=
    ((((hKavoid_cl.union hKbB_cl).union hKMB_cl).union hKbdry_cl).union hKbaseSq_cl).union hKbaseAll_cl
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨r_inj_t, hrinjt0, hrinjt_dom, hrinjt⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
    {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  have hQtr_cpt : IsCompact Q_tr := (isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  let K_tr : Set Euc4 := mkT '' (Q_tr ×ˢ ClosedD2)
  have hKtr_cpt : IsCompact K_tr := (hQtr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c
  let U_tgood : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (W_tor j₂ ∩ K_forb_torᶜ)
  have hUtgood_open : IsOpen U_tgood := (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
    (st.isOpen_torusOpenDom j₂) ((hWtor_open j₂).inter hKforbTor_cl.isOpen_compl)
  obtain ⟨r_tg, hrtg0, hrtg_sub⟩ := hKtr_cpt.exists_thickening_subset_open hUtgood_open (by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    have hq_gt : 1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      change 1 / 16 + η_Q / 2 ≤ _ at hq; linarith
    have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D := ⟨((θ, φ), ⟨v, hv⟩), ⟨hq_gt.le, trivial⟩, rfl⟩
    have hth : st.torusMap j₂ (torusThickMap θ.1 φ.1 v) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, hmod, rfl⟩)
    refine ⟨st.torus_subset_dom j₂ hmod, hWtor_sup j₂ ⟨_, hmod, rfl⟩, ?_⟩
    rintro (((((hav | hbB) | hMB) | hbd) | hbsq) | hba)
    · exact Set.disjoint_left.mp hSt_disj_av ⟨hth, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ hav
    · exact Set.disjoint_left.mp hSt_open_nobB ⟨hth, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ hbB
    · exact Set.disjoint_left.mp hSt_disj_MB hth hMB
    · exact Set.disjoint_left.mp hf_bdry_miss hbd hth
    · exact Set.disjoint_left.mp hKbaseSq_noTori hbsq (Set.mem_iUnion.mpr ⟨j₂, _, hmod, rfl⟩)
    · exact bdyV2_stage_torusPt_not_base st j₂ hq_gt ⟨v, hv⟩ hba)
  let ε_t : ℝ := min (min (r_inj_t / 2) (r_tg / 2)) (1 / 16)
  have hεt0 : 0 < ε_t := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hεt_half : ε_t < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεt_ri : ε_t ≤ r_inj_t / 2 := (min_le_left _ _).trans (min_le_left (r_inj_t / 2) (r_tg / 2))
  have hεt_rg : ε_t ≤ r_tg / 2 := (min_le_left _ _).trans (min_le_right (r_inj_t / 2) (r_tg / 2))
  have hTFull_in_rinj : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆
      Metric.thickening r_inj_t modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    obtain ⟨v₀, hv₀, hd⟩ := r2b_torusThickMap_dist_v_proj (θ := θ) (φ := φ) hεt0.le (mem_closedBall_zero_iff.mp hv)
    exact Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩), ⟨hq, trivial⟩, rfl⟩,
      hd.trans_lt (by linarith)⟩
  have hTTrim_in_good : mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆ U_tgood := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    obtain ⟨v₀, hv₀, hd⟩ := r2b_torusThickMap_dist_v_proj (θ := θ) (φ := φ) hεt0.le (mem_closedBall_zero_iff.mp hv)
    exact hrtg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀⟩, rfl⟩,
      hd.trans_lt (by linarith)⟩)
  -- Collar avoidance for `1 < s ≤ 1 + ε_t` on `Q_tr`:
  have hTCollar : ∀ θ φ : BoundaryS1, (θ, φ) ∈ Q_tr → ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
      torusThickMap θ.1 φ.1 (s • w.1) ∈ st.torusOpenDom j₂ ∧
      st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ (K_avoid ∪ st.toThickened.thickening) ∧
      st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_bB ∧
      st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_MB ∧
      st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_shell := fun θ φ hq s hs1 hs2 w => by
    have hsn : ‖s • w.1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
    have hgood : torusThickMap θ.1 φ.1 (s • w.1) ∈ U_tgood :=
      hTTrim_in_good ⟨((θ, φ), s • w.1), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    refine ⟨hgood.1, ?_, fun hb => hgood.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))),
      fun hM => hgood.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hM)))), (hWtor_sub j₂ hgood.2.1).1⟩
    rintro (hav | hst)
    · exact hgood.2.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hav)))))
    · rw [st.thickening_eq] at hst
      rcases hst with hbase | htor
      · exact hgood.2.2 (Or.inr hbase)
      · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
        by_cases hjj : j' = j₂
        · subst hjj
          rcases hj' with ⟨z', hz', hEq⟩
          have hq2D : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; change 1 / 16 + η_Q / 2 ≤ _ at hq; linarith
          have hz_eq := hrinjt
            (hTFull_in_rinj ⟨((θ, φ), s • w.1), ⟨hq2D, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
            (Metric.self_subset_thickening hrinjt0 _ hz') hEq.symm
          rcases hz' with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨_, _⟩, rfl⟩
          have hv_gt1 : ∀ k : Fin 2, -4 < (s • w.1) k := fun k => by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) k).trans_eq hsn
            linarith [(abs_le.mp this).1, hεt_half]
          have hv_gt2 : ∀ k : Fin 2, -4 < v'.1 k := fun k => by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 k).trans (mem_closedBall_zero_iff.mp v'.2)
            linarith [(abs_le.mp this).1]
          have hu1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := s • w.1) (hv_gt1 0) (hv_gt1 1)).2.1
          have hu2 := (r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := v'.1) (hv_gt2 0) (hv_gt2 1)).2.1
          have hveq : s • w.1 = v'.1 := by have := congrArg r2bTorusUnpackV hz_eq; rwa [hu1, hu2] at this
          have hle1 : ‖s • w.1‖ ≤ 1 := hveq ▸ mem_closedBall_zero_iff.mp v'.2
          linarith
        · exact Set.disjoint_left.mp (hWtor_pw (Ne.symm hjj)) hgood.2.1 (hWtor_sup j' hj')
  -- Per-torus-hit lifted corridor cap + square radius `(r_t i, G_t i, a_t i, b_t i)`:
  have hTorCap : ∀ i : Fin N_t,
      ∃ (r_t : ℝ) (G_t : Euc 2 → M) (a_t b_t : Euc 2 → Euc 2),
        0 < r_t ∧ r_t ≤ r_max_t i ∧ r_t ≤ r_tfree i ∧
        ContinuousOn G_t r2bUnitSq ∧
        Disjoint (G_t '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_t '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_t u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) ∧
        ContinuousOn b_t (Metric.ball (0 : Euc 2) (2 * r_t)) ∧
        (∀ u ∈ r2bUnitSq,
          1 / 16 + η_Q ≤ ‖(s32cRotS1 (a_t (r_t • u) 0) (θ_tor i)).1 - torusBaseE0‖ ^ 2 +
            ‖(s32cRotS1 (a_t (r_t • u) 1) (φ_tor i)).1 - torusBaseE0‖ ^ 2 ∧
          ‖b_t (r_t • u)‖ ≤ 1 ∧
          f_sh (p_tor i + r_t • u) = st.torusMap j₂ (torusThickMap
            (s32cRotS1 (a_t (r_t • u) 0) (θ_tor i)).1 (s32cRotS1 (a_t (r_t • u) 1) (φ_tor i)).1
            (b_t (r_t • u)))) ∧
        (∀ u ∈ r2bUnitSqBdry, b_t (r_t • u) ≠ 0 ∧
          G_t u = st.torusMap j₂ (torusThickMap
            (s32cRotS1 (a_t (r_t • u) 0) (θ_tor i)).1 (s32cRotS1 (a_t (r_t • u) 1) (φ_tor i)).1
            ((1 + ε_t) • (r2bProjS1 (b_t (r_t • u))).1))) := fun i => by
    let θ₀ := θ_tor i
    let φ₀ := φ_tor i
    have hq0_Qtr : (θ₀, φ₀) ∈ Q_tr := by change 1 / 16 + η_Q / 2 ≤ _; linarith [hηQ_hit i]
    obtain ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
      bdyV2_lift_stage_torus_corridor_radius st j₂ hεt0
        (fun s hs1 hs2 w => (hTCollar θ₀ φ₀ hq0_Qtr s hs1 hs2 w).1)
        (fun s hs1 hs2 w => let hc := hTCollar θ₀ φ₀ hq0_Qtr s hs1 hs2 w
          ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        (hCor_tor i)
    have hQrot_c : Continuous (fun u : Euc 2 =>
        ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2) := by
      have hr0 : Continuous (fun u : Euc 2 => (s32cRotS1 (u 0) θ₀).1) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          have hu0 : Continuous (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          fin_cases k
          · exact ((Real.continuous_cos.comp hu0).mul continuous_const).sub ((Real.continuous_sin.comp hu0).mul continuous_const)
          · exact ((Real.continuous_sin.comp hu0).mul continuous_const).add ((Real.continuous_cos.comp hu0).mul continuous_const))
      have hr1 : Continuous (fun u : Euc 2 => (s32cRotS1 (u 1) φ₀).1) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          have hu1 : Continuous (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          fin_cases k
          · exact ((Real.continuous_cos.comp hu1).mul continuous_const).sub ((Real.continuous_sin.comp hu1).mul continuous_const)
          · exact ((Real.continuous_sin.comp hu1).mul continuous_const).add ((Real.continuous_cos.comp hu1).mul continuous_const))
      exact ((hr0.sub continuous_const).norm.pow 2).add ((hr1.sub continuous_const).norm.pow 2)
    obtain ⟨δ_u, hδu0, hδu_Q⟩ := Metric.eventually_nhds_iff.mp
      ((hQrot_c.continuousAt (x := (0 : Euc 2))).preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
        change 1 / 16 + η_Q < _
        have h0 : s32cRotS1 0 θ₀ = θ₀ := Subtype.ext (rotAngle2D_zero θ₀.1)
        have h1 : s32cRotS1 0 φ₀ = φ₀ := Subtype.ext (rotAngle2D_zero φ₀.1)
        simp only [PiLp.zero_apply, h0, h1]
        linarith [hηQ_hit i])))
    have h0_dom : torusThickMap θ₀.1 φ₀.1 0 ∈ st.torusOpenDom j₂ :=
      st.torus_subset_dom j₂ ⟨((θ₀, φ₀), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨(hq_t_strict i).le, trivial⟩, rfl⟩
    obtain ⟨a_t, b_t, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
      r2b_torus_transverse_local_pullback (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂)
        (st.bij_fderiv_torusMap j₂) h0_dom hUf_open
        (hLens_Uf (parabLensInt2D_subset_parabLens2D (hp_t_int i))) hf_cd
        (hf_t_hit i) (hf_t_tr i) hδu0 zero_lt_one
    let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z =>
      st.torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 ((1 + ε_t) • z.1))
    have hΨn_c : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
        (Metric.ball (0 : Euc 2) δ_u ×ˢ Set.univ) := by
      have harg : Continuous (fun p : Euc 2 × BoundaryS1 =>
          r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (p.1, (1 + ε_t) • p.2.1))) :=
        (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp
            (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_t))))
      have hEqf : (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) =
          fun p => st.torusMap j₂ (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (p.1, (1 + ε_t) • p.2.1))) := by
        funext p; dsimp only [Ψ_norm, r2bTorusLocalMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hEqf]
      refine (st.contMDiffOn_torusMap j₂).continuousOn.comp harg.continuousOn fun p hp => ?_
      have hq_gt : 1 / 16 + η_Q < _ := hδu_Q (Metric.mem_ball.mp hp.1)
      have hq_tr : (s32cRotS1 (p.1 0) θ₀, s32cRotS1 (p.1 1) φ₀) ∈ Q_tr := by
        change 1 / 16 + η_Q / 2 ≤ _; linarith
      simpa [r2bTorusLocalMap, s32cRotS1, euc4ToEuc2Prod_euc2ProdToEuc4] using
        (hTCollar _ _ hq_tr (1 + ε_t) (by linarith) le_rfl p.2).1
    have hH0' : ∀ z : BoundaryS1, H_all (0, z) = Ψ_norm 0 z := fun z => by
      rw [hH0 z]; dsimp only [Ψ_norm]
      have h0 : s32cRotS1 ((0 : Euc 2) 0) θ₀ = θ₀ := Subtype.ext (rotAngle2D_zero θ₀.1)
      have h1 : s32cRotS1 ((0 : Euc 2) 1) φ₀ = φ₀ := Subtype.ext (rotAngle2D_zero φ₀.1)
      rw [h0, h1]
    obtain ⟨r_tay, hrt0, hrt_dom, hCap_sq⟩ := bdyV2_transverse_pullback_corridor_cap_sq
      Ψ_norm hδu0 hΨn_c
      (fun u hu z => by
        have hq_gt : 1 / 16 + η_Q < _ := hδu_Q (Metric.mem_ball.mp hu)
        have hq_tr : (s32cRotS1 (u 0) θ₀, s32cRotS1 (u 1) φ₀) ∈ Q_tr := by
          change 1 / 16 + η_Q / 2 ≤ _; linarith
        let hc := hTCollar _ _ hq_tr (1 + ε_t) (by linarith) le_rfl z
        exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
      hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij H_all D_out hδa0 hH0' hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
    let r_t : ℝ := min (min (r_max_t i) (r_tfree i)) (min r_tay (r_dom / 4))
    have hrt0' : 0 < r_t := lt_min (lt_min (hrmax_t0 i) (hrtf0 i)) (lt_min hrt0 (by positivity))
    have hrt_le_tay : r_t ≤ r_tay := (min_le_right _ _).trans (min_le_left _ _)
    have hrt_dom' : 2 * r_t < r_dom := by
      have h1 : r_t ≤ r_dom / 4 := (min_le_right (min (r_max_t i) (r_tfree i)) _).trans (min_le_right r_tay _)
      linarith
    obtain ⟨ha_in, hb_ne, G_t, hGt_c, hGt_bdry, hGt_av, hGt_sh, hGt_vert⟩ := hCap_sq r_t hrt0' hrt_le_tay
    refine ⟨r_t, G_t, a_t, b_t, hrt0', (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), hGt_c, hGt_av, hGt_sh, hGt_vert,
      hb_c.mono (Metric.ball_subset_ball hrt_dom'.le), fun u hu => ?_, fun u hu => ?_⟩
    · have hru_dom : r_t • u ∈ Metric.ball (0 : Euc 2) r_dom := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hrt0'.le]
        have hu2 : ‖u‖ ≤ 2 := by
          have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
          have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
          nlinarith [norm_nonneg u]
        nlinarith [hrt_dom', hrt0']
      obtain ⟨_, _, hb1, hfeq⟩ := hpull (r_t • u) hru_dom
      exact ⟨le_of_lt (hδu_Q (Metric.mem_ball.mp (ha_in u hu))), hb1, hfeq⟩
    · have hu_ne0 : u ≠ 0 := by intro h0; subst h0; simp [r2bUnitSqBdry] at hu
      exact ⟨hb_ne u (r2bUnitSqBdry_subset hu) hu_ne0, hGt_bdry u hu⟩
  choose r_t G_t a_t b_t hrt0 hrt_le hrt_tf hGt_c hGt_av hGt_sh hGt_vert hbt_c hbt_sq hbt_bdry using hTorCap
  -- Minimum of `‖b_t i (r_t i • u)‖` on `r2bUnitSqBdry`:
  have hMin_t_each : ∀ i : Fin N_t, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ r2bUnitSqBdry, m ≤ ‖b_t i (r_t i • u)‖ := fun i => by
    refine r2b_exists_pos_min_unitSqBdry ?_ (fun u hu => (hbt_bdry i u hu).1)
    refine (hbt_c i).comp (continuous_id.const_smul (r_t i)).continuousOn fun u hu => ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrt0 i).le]
    have hsq := r2bUnitSqBdry_subset hu
    have hu2 : ‖u‖ < 2 := by
      have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.1, abs_nonneg (u 0)]
      have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.2, abs_nonneg (u 1)]
      nlinarith [norm_nonneg u]
    nlinarith [hrt0 i]
  choose m_t hmt0 hmt_le using hMin_t_each
  let r_cap_t : ℝ :=
    if h : (Finset.univ : Finset (Fin N_t)).Nonempty then
      min 1 ((Finset.univ.image m_t).min' (h.image m_t))
    else 1
  have hrcapt0 : 0 < r_cap_t := by
    dsimp only [r_cap_t]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact hmt0 i
    · exact zero_lt_one
  have hrcapt_le1 : r_cap_t ≤ 1 := by dsimp only [r_cap_t]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcapt_le_m : ∀ i : Fin N_t, r_cap_t ≤ m_t i := fun i => by
    have hne : (Finset.univ : Finset (Fin N_t)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_cap_t]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem m_t (Finset.mem_univ i)))
  let K_rem_t : Set (Euc 2) := parabLens2D \ ⋃ i : Fin N_t, r2bOpenSq (p_tor i) (r_t i)
  have hOpenSq_t : ∀ i : Fin N_t, IsOpen (r2bOpenSq (p_tor i) (r_t i)) := fun i =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hKremt_cpt : IsCompact K_rem_t :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion hOpenSq_t).isClosed_compl) sdiff_subset
  have hfKremt_cl : IsClosed (f_mid '' K_rem_t) :=
    (hKremt_cpt.image_of_continuousOn (hfmid_cont.mono sdiff_subset)).isClosed
  obtain ⟨r_lo_t, hrlot0, hrlot_lt, hrlot_disj⟩ := s32c_exists_torus_normal_clearance_radius
    (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂).continuousOn hrcapt0
    (fun q hq v hv => hrinjt_dom (hTFull_in_rinj ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith [hrcapt_le1])⟩, rfl⟩))
    hfKremt_cl (fun q hq hmem => by
      rcases hmem with ⟨p, hpK, hfp⟩
      have hnot_b : f_mid p ∉ B_base := fun hb =>
        Set.disjoint_left.mp hBbase_noTC hb (Set.mem_iUnion.mpr ⟨j₂, _, ⟨q, hq, rfl⟩, hfp.symm⟩)
      have hfs_eq : f_sh p = st.torusMap j₂ (torusThickMap q.1.1 q.2.1 0) := by
        rcases hPb_img (f_sh p) with hsame | hB
        · change P_base (f_sh p) = _ at hfp; rw [hsame] at hfp; exact hfp
        · exact (hnot_b hB).elim
      obtain ⟨i, rfl⟩ := hf_t_cover p hpK.1 q.1 q.2 hq hfs_eq
      exact hpK.2 (Set.mem_iUnion.mpr ⟨i, by simp [r2bOpenSq, hrt0 i]⟩))
  have hrlot1 : r_lo_t < 1 := lt_of_lt_of_le hrlot_lt hrcapt_le1
  obtain ⟨P_tor, hPt_out, hPt_push, hPt_box, hPt_clear⟩ := r2b_torus_radial_pushout_box
    (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂)
    hηQ0 hrlot0 hrlot1 hεt0 hεt_half (hTFull_in_rinj.trans hrinjt_dom) (hrinjt.mono hTFull_in_rinj)
  let B_tor : Set Euc4 := mkT '' (Q_tr ×ˢ {v : Euc 2 | r_lo_t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t})
  have hBtor_sub_good : B_tor ⊆ U_tgood := fun z hz => by
    rcases hz with ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩
    exact hTTrim_in_good ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hPt_img : ∀ x : M, P_tor x = x ∨ P_tor x ∈ st.torusMap j₂ '' B_tor := fun x => by
    by_cases hx : x ∈ st.torusMap j₂ '' B_tor
    · rcases hx with ⟨z, hz, rfl⟩
      obtain ⟨_, t, _, htz, hEq⟩ := hPt_box z hz
      exact Or.inr ⟨_, htz, hEq.symm⟩
    · exact Or.inl (hPt_out x hx)
  refine ⟨P_tor, r_t, G_t,
    fun x hx => hPt_out x fun ⟨z, hz, hEq⟩ => hx (hEq ▸ (hBtor_sub_good hz).2.1),
    fun x hx => by
      rcases hPt_img x with hsame | ⟨z, hz, hEq⟩
      · rwa [hsame]
      · exact hEq ▸ (hBtor_sub_good hz).2.1,
    fun x => by
      rcases hPt_img x with hsame | ⟨z, hz, hEq⟩
      · exact Or.inl hsame
      · exact Or.inr (hEq ▸ (hBtor_sub_good hz).2),
    fun x hx => hPt_out x fun ⟨z, hz, hEq⟩ => (hBtor_sub_good hz).2.2 (hEq ▸ hx),
    fun i => ⟨hrt0 i, hrt_le i, hrt_tf i, hGt_c i, fun u hu => ?_, fun u hu => ?_, hGt_av i, hGt_sh i, hGt_vert i⟩,
    fun q hq hnot => ?_⟩
  · have hq_sq : p_tor i + r_t i • u ∈ r2bClosedSq (p_tor i) (r_tfree i) := by
      have hsq := r2bUnitSqBdry_subset hu
      constructor
      · change |(p_tor i 0 + r_t i * u 0) - p_tor i 0| ≤ r_tfree i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrt0 i)]
        nlinarith [hsq.1, hrt_tf i, hrt0 i]
      · change |(p_tor i 1 + r_t i * u 1) - p_tor i 1| ≤ r_tfree i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrt0 i)]
        nlinarith [hsq.2, hrt_tf i, hrt0 i]
    have hmid_eq : f_mid (p_tor i + r_t i • u) = f_sh (p_tor i + r_t i • u) :=
      hPb_out _ (hrtf_out i _ hq_sq)
    obtain ⟨hQ_ge, hb_le1, hfeq⟩ := hbt_sq i u (r2bUnitSqBdry_subset hu)
    obtain ⟨hb_ne, hGeq⟩ := hbt_bdry i u hu
    have hge_rlo : r_lo_t ≤ ‖b_t i (r_t i • u)‖ :=
      hrlot_lt.le.trans ((hrcapt_le_m i).trans (hmt_le i u hu))
    change G_t i u = P_tor (f_mid (p_tor i + r_t i • u))
    rw [hmid_eq, hfeq, hPt_push _ _ hQ_ge _ hge_rlo (hb_le1.trans (by linarith)), hGeq]
    apply congrArg (st.torusMap j₂); apply congrArg (torusThickMap _ _)
    unfold r2bProjS1; rw [dite_eq_right hb_ne, smul_smul, div_eq_mul_inv]
  · have hq_sq : p_tor i + r_t i • u ∈ r2bClosedSq (p_tor i) (r_tfree i) := by
      have hsq := r2bUnitSqBdry_subset hu
      constructor
      · change |(p_tor i 0 + r_t i * u 0) - p_tor i 0| ≤ r_tfree i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrt0 i)]; nlinarith [hsq.1, hrt_tf i, hrt0 i]
      · change |(p_tor i 1 + r_t i * u 1) - p_tor i 1| ≤ r_tfree i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrt0 i)]; nlinarith [hsq.2, hrt_tf i, hrt0 i]
    obtain ⟨hQ_ge, hb_le1, hfeq⟩ := hbt_sq i u (r2bUnitSqBdry_subset hu)
    change f_mid (p_tor i + r_t i • u) ∈ W_tor j₂
    rw [show f_mid (p_tor i + r_t i • u) = f_sh (p_tor i + r_t i • u) from hPb_out _ (hrtf_out i _ hq_sq), hfeq]
    exact hWtor_sup j₂ ⟨_, ⟨((s32cRotS1 (a_t i (r_t i • u) 0) (θ_tor i),
      s32cRotS1 (a_t i (r_t i • u) 1) (φ_tor i)), ⟨b_t i (r_t i • u), mem_closedBall_zero_iff.mpr hb_le1⟩),
      ⟨by show (1 / 16 : ℝ) ≤ _; linarith, trivial⟩, rfl⟩, rfl⟩
  · refine hPt_clear (f_mid q) fun θ φ v hcond hq2D hfeq => ?_
    rcases hcond with hQlt | hvlt
    · exact hηQ_seam θ φ hq2D hQlt v ⟨q, hq, hfeq⟩
    · exact hrlot_disj (θ, φ) hq2D v.1 hvlt ⟨q, ⟨hq, fun hu => by
        rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩; exact hnot i hi⟩, hfeq⟩

set_option maxHeartbeats 800000 in
/-- **Single-Stage Vertical-Corridor Pushout & Square Caps (`r2b_single_stage_corridor_pushout_and_caps`)**:
Given ONE `SmoothModelSurfaceStage4D b` inside an open envelope `W_env ⊆ U_shell`, a smooth map `f_sh`
transverse to all base & torus core hits with rim margin `η_r`, and vertical-corridor cap data at
each base & torus hit, constructs ONE globally continuous `P_st : C(M, M)` supported inside `W_env`
and square caps `(r_b i, G_b i)` and `(r_t j₂ i, G_t j₂ i)` clearing ALL of `st.toThickened.thickening`
outside the open hit squares while matching `P_st ∘ f_sh` verbatim on every `r2bUnitSqBdry`! -/
theorem r2b_single_stage_corridor_pushout_and_caps
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_avoid K_bB K_MB U_shell W_env : Set M}
    (hKavoid_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hUsh_open : IsOpen U_shell) (hWenv_open : IsOpen W_env)
    (hSt_sub : st.toThickened.thickening ⊆ U_shell ∩ W_env)
    (hSt_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hSt_disj_MB : Disjoint st.toThickened.thickening K_MB)
    (hSt_open_nobB : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB)
    {f_sh : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    (hf_bdry_miss : Disjoint (f_sh '' parabLensBdry2D) st.toThickened.thickening)
    {η_r : ℝ} (hηr0 : 0 < η_r) (hηr_lt : η_r < 1 / 4)
    (hf_noRim : Disjoint (f_sh '' parabLens2D) (st.baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        (∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) ∧
        1 - 2 * η_r ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    {N_b : ℕ} (p_base x_base : Fin N_b → Euc 2) (r_max_b : Fin N_b → ℝ)
    (hp_b_int : ∀ i, p_base i ∈ parabLensInt2D)
    (hrmax_b0 : ∀ i, 0 < r_max_b i)
    (hrmax_b_int : ∀ i, r2bClosedSq (p_base i) (r_max_b i) ⊆ parabLensInt2D)
    (hx_b_strict : ∀ i, ‖x_base i‖ < 1 - η_r ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖x_base i - punctureCenter st.toThickened.genus j₂‖)
    (hf_b_hit : ∀ i, f_sh (p_base i) = st.baseMap (euc2ProdToEuc4 (x_base i, 0)))
    (hf_b_tr : ∀ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) f_sh (x_base i) (p_base i))
    (hf_b_cover : ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖x - punctureCenter st.toThickened.genus j₂‖) →
      f_sh p = st.baseMap (euc2ProdToEuc4 (x, 0)) → ∃ i : Fin N_b, p = p_base i)
    (N_t : Fin st.toThickened.genus → ℕ)
    (p_tor : ∀ j₂ : Fin st.toThickened.genus, Fin (N_t j₂) → Euc 2)
    (θ_tor φ_tor : ∀ j₂ : Fin st.toThickened.genus, Fin (N_t j₂) → BoundaryS1)
    (r_max_t : ∀ j₂ : Fin st.toThickened.genus, Fin (N_t j₂) → ℝ)
    (hp_t_int : ∀ j₂ i, p_tor j₂ i ∈ parabLensInt2D)
    (hrmax_t0 : ∀ j₂ i, 0 < r_max_t j₂ i)
    (hrmax_t_int : ∀ j₂ i, r2bClosedSq (p_tor j₂ i) (r_max_t j₂ i) ⊆ parabLensInt2D)
    (hq_t_strict : ∀ j₂ i, 1 / 16 < ‖(θ_tor j₂ i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor j₂ i).1 - torusBaseE0‖ ^ 2)
    (hf_t_hit : ∀ j₂ i, f_sh (p_tor j₂ i) = st.torusMap j₂ (torusThickMap (θ_tor j₂ i).1 (φ_tor j₂ i).1 0))
    (hf_t_tr : ∀ j₂ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap (θ_tor j₂ i) (φ_tor j₂ i) (euc2ProdToEuc4 (u, 0))))
      f_sh 0 (p_tor j₂ i))
    (hf_t_cover : ∀ j₂ (p : Euc 2), p ∈ parabLens2D → ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) → ∃ i : Fin (N_t j₂), p = p_tor j₂ i)
    (hCor_base : ∀ i : Fin N_b,
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (x_base i, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hCor_tor : ∀ (j₂ : Fin st.toThickened.genus) (i : Fin (N_t j₂)),
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            st.torusMap j₂ (torusThickMap (θ_tor j₂ i).1 (φ_tor j₂ i).1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ (P_st : C(M, M))
      (r_b : Fin N_b → ℝ) (G_b : Fin N_b → Euc 2 → M)
      (r_t : ∀ j₂ : Fin st.toThickened.genus, Fin (N_t j₂) → ℝ)
      (G_t : ∀ j₂ : Fin st.toThickened.genus, Fin (N_t j₂) → Euc 2 → M),
      (∀ x ∉ W_env, P_st x = x) ∧
      (∀ x ∈ W_env, P_st x ∈ W_env) ∧
      (∀ x : M, P_st x = x ∨ (P_st x ∈ U_shell ∧ P_st x ∉ K_avoid ∧ P_st x ∉ K_bB ∧ P_st x ∉ K_MB)) ∧
      (∀ x ∈ K_MB, P_st x = x) ∧
      (∀ x ∈ K_bB, P_st x = x) ∧
      (∀ p ∈ parabLensBdry2D, P_st (f_sh p) = f_sh p) ∧
      (∀ i, 0 < r_b i ∧ r_b i ≤ r_max_b i ∧
        ContinuousOn (G_b i) r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_b i u = P_st (f_sh (p_base i + r_b i • u))) ∧
        Disjoint (G_b i '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_b i '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_b i u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_b i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
      (∀ j₂ i, 0 < r_t j₂ i ∧ r_t j₂ i ≤ r_max_t j₂ i ∧
        ContinuousOn (G_t j₂ i) r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_t j₂ i u = P_st (f_sh (p_tor j₂ i + r_t j₂ i • u))) ∧
        Disjoint (G_t j₂ i '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
        G_t j₂ i '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_t j₂ i u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t j₂ i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
      (∀ q ∈ parabLens2D,
        (∀ i : Fin N_b, q ∉ r2bOpenSq (p_base i) (r_b i)) →
        (∀ j₂ (i : Fin (N_t j₂)), q ∉ r2bOpenSq (p_tor j₂ i) (r_t j₂ i)) →
        P_st (f_sh q) ∉ st.toThickened.thickening) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  obtain ⟨P_base, r_b, G_b, B_base, hBbase_cpt, hBbase_sub, hBbase_disj_forb, hBbase_noTC,
    hPb_out, hPb_img, hPb_caps, hfmid_clear_base, hKbaseSq_noTori, hfmid_noSeam⟩ :=
    r2b_single_stage_base_corridor_pushout st hKavoid_cl hKbB_cl hKMB_cl hUsh_open hWenv_open
      hSt_sub hSt_disj_av hSt_disj_MB hSt_open_nobB hUf_open hLens_Uf hf_cd hf_bdry_miss
      hηr0 hηr_lt hf_noRim p_base x_base r_max_b hp_b_int hrmax_b0 hrmax_b_int hx_b_strict
      hf_b_hit hf_b_tr hf_b_cover hCor_base
  let f_mid : Euc 2 → M := P_base ∘ f_sh
  have hfmid_cont : ContinuousOn f_mid parabLens2D := P_base.continuous.comp_continuousOn hf_cont
  have hfmid_cpt : IsCompact (f_mid '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hfmid_cont
  let K_base_sq : Set M := f_mid '' (⋃ i : Fin N_b, r2bClosedSq (p_base i) (r_b i))
  have hKbaseSq_cl : IsClosed K_base_sq := by
    have hClosedSq_b : ∀ i : Fin N_b, IsCompact (r2bClosedSq (p_base i) (r_b i)) := fun i =>
      (isCompact_closedBall (p_base i) (2 * r_b i)).of_isClosed_subset
        ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
          (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
        fun q hq => by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : ‖q - p_base i‖ ^ 2 = (q 0 - p_base i 0) ^ 2 + (q 1 - p_base i 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have h0s : (q 0 - p_base i 0) ^ 2 ≤ r_b i ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - p_base i 0)]
          have h1s : (q 1 - p_base i 1) ^ 2 ≤ r_b i ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - p_base i 1)]
          nlinarith [norm_nonneg (q - p_base i), (hPb_caps i).1]
    have hSqb_sub : (⋃ i : Fin N_b, r2bClosedSq (p_base i) (r_b i)) ⊆ parabLens2D := by
      rintro q hq; rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
      exact parabLensInt2D_subset_parabLens2D (hrmax_b_int i ⟨hi.1.trans (hPb_caps i).2.1, hi.2.trans (hPb_caps i).2.1⟩)
    exact ((isCompact_iUnion hClosedSq_b).image_of_continuousOn (hfmid_cont.mono hSqb_sub)).isClosed
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  -- Seam gap `η_Q > 0`:
  have hSeamGap_each : ∀ j₂ : Fin g, ∃ η_j : ℝ, 0 < η_j ∧
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_j →
        ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ f_mid '' parabLens2D := fun j₂ => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let Qfun : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ :=
      fun p => ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2
    have hQfun_c : Continuous Qfun :=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2)
    let Tmap : (BoundaryS1 × BoundaryS1) × ClosedD2 → M :=
      fun p => st.torusMap j₂ (torusThickMap p.1.1.1 p.1.2.1 p.2.1)
    let D_dom : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) := torusPunctured2D ×ˢ Set.univ
    have hD_cl : IsClosed D_dom := (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).prod isClosed_univ
    have hTmap_c : ContinuousOn Tmap D_dom := (st.contMDiffOn_torusMap j₂).continuousOn.comp
      (hmkT_c.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
      (fun p hp => st.torus_subset_dom j₂ ⟨p, hp, rfl⟩)
    let S_j : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) := D_dom ∩ Tmap ⁻¹' (f_mid '' parabLens2D)
    have hSj_cpt : IsCompact S_j :=
      (hTmap_c.preimage_isClosed_of_isClosed hD_cl hfmid_cpt.isClosed).isCompact
    by_cases hne : S_j.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hSj_cpt.exists_isMinOn hne hQfun_c.continuousOn
      have hgt : 1 / 16 < Qfun p₀ :=
        lt_of_le_of_ne hp₀.1.1 fun heq => hfmid_noSeam j₂ p₀.1.1 p₀.1.2 heq.symm p₀.2 hp₀.2
      refine ⟨Qfun p₀ - 1 / 16, sub_pos.mpr hgt, fun θ φ hq hlt v hmem => ?_⟩
      have hle : Qfun p₀ ≤ Qfun ((θ, φ), v) := hmin (show ((θ, φ), v) ∈ S_j from ⟨⟨hq, trivial⟩, hmem⟩)
      dsimp only [Qfun] at hle hlt; linarith
    · exact ⟨1 / 64, by norm_num, fun θ φ hq _ v hmem => hne ⟨((θ, φ), v), ⟨⟨hq, trivial⟩, hmem⟩⟩⟩
  choose η_seam hηs0 hηs_clear using hSeamGap_each
  let η_Q_seam : ℝ := (Finset.univ.image η_seam).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hgp⟩⟩).image η_seam)
  have hηQs0 : 0 < η_Q_seam := by
    rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j₂, _, rfl⟩; exact hηs0 j₂
  have hηQs_le : ∀ j₂ : Fin g, η_Q_seam ≤ η_seam j₂ := fun j₂ =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem η_seam (Finset.mem_univ j₂))
  let allHits : Finset (Σ j₂ : Fin g, Fin (N_t j₂)) :=
    (Finset.univ : Finset (Fin g)).sigma fun j₂ : Fin g => (Finset.univ : Finset (Fin (N_t j₂)))
  let hitGapFn : (Σ j₂ : Fin g, Fin (N_t j₂)) → ℝ := fun x =>
    (‖(θ_tor x.1 x.2).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor x.1 x.2).1 - torusBaseE0‖ ^ 2 - 1 / 16) / 3
  let hitGaps : Finset ℝ := allHits.image hitGapFn
  let η_Q : ℝ := min (min η_Q_seam (1 / 64)) ((insert 1 hitGaps).min' (Finset.insert_nonempty _ _))
  have hηQ0 : 0 < η_Q := by
    refine lt_min (lt_min hηQs0 (by norm_num)) ?_
    rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨⟨j₂, i⟩, _, rfl⟩
      dsimp only [hitGapFn]; linarith [hq_t_strict j₂ i]
  have hηQ_hit : ∀ j₂ i, 1 / 16 + 2 * η_Q <
      ‖(θ_tor j₂ i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor j₂ i).1 - torusBaseE0‖ ^ 2 := fun j₂ i => by
    let x : Σ j : Fin g, Fin (N_t j) := ⟨j₂, i⟩
    have hx_mem : x ∈ allHits := Finset.mem_sigma.mpr ⟨Finset.mem_univ j₂, Finset.mem_univ i⟩
    have hle : η_Q ≤ hitGapFn x :=
      (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem hitGapFn hx_mem)))
    dsimp only [hitGapFn, x] at hle
    linarith [hq_t_strict j₂ i]
  have hηQ_seam : ∀ j₂ : Fin g, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ f_mid '' parabLens2D := fun j₂ θ φ hq hlt v => by
    have hη_le : η_Q ≤ η_Q_seam := (min_le_left _ _).trans (min_le_left η_Q_seam (1 / 64))
    exact hηs_clear j₂ θ φ hq (hlt.trans_le (by linarith [hηQs_le j₂])) v
  -- Pairwise-disjoint open envelopes `W_tor j₂ ⊆ U_shell ∩ W_env` for the `g` tori:
  obtain ⟨W_tor, hWtor_open, hWtor_sup, hWtor_sub, hWtor_pw⟩ := r2b_exists_disj_open_envelopes
    (fun j₂ : Fin g => st.torusMap j₂ '' modelPuncturedTorus4D)
    (fun _ => U_shell ∩ W_env)
    (fun j₂ => s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂)))
    st.torus_pw_disjoint
    (fun _ => hUsh_open.inter hWenv_open)
    (fun j₂ y hy => hSt_sub (by rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)))
  -- For each torus hit `(j₂, i)`, choose `r_tfree > 0` keeping `f_sh '' r2bClosedSq` off `B_base`:
  have hTorFree : ∀ (j₂ : Fin g) (i : Fin (N_t j₂)), ∃ r_tf : ℝ, 0 < r_tf ∧
      ∀ q ∈ r2bClosedSq (p_tor j₂ i) r_tf, f_sh q ∉ B_base := fun j₂ i => by
    have hcont_at : ContinuousAt f_sh (p_tor j₂ i) :=
      hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds (hLens_Uf (parabLensInt2D_subset_parabLens2D (hp_t_int j₂ i))))
    have hnot_in : f_sh (p_tor j₂ i) ∉ B_base := by
      rw [hf_t_hit j₂ i]
      exact Set.disjoint_right.mp hBbase_noTC (Set.mem_iUnion.mpr ⟨j₂, _,
        ⟨(θ_tor j₂ i, φ_tor j₂ i), (hq_t_strict j₂ i).le, rfl⟩, rfl⟩)
    obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.preimage_mem_nhds (hBbase_cpt.isClosed.isOpen_compl.mem_nhds hnot_in))
    refine ⟨r₀ / 4, by positivity, fun q hq => hr₀ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖q - p_tor j₂ i‖ ^ 2 = (q 0 - p_tor j₂ i 0) ^ 2 + (q 1 - p_tor j₂ i 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0s : (q 0 - p_tor j₂ i 0) ^ 2 ≤ (r₀ / 4) ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - p_tor j₂ i 0)]
    have h1s : (q 1 - p_tor j₂ i 1) ^ 2 ≤ (r₀ / 4) ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - p_tor j₂ i 1)]
    nlinarith [norm_nonneg (q - p_tor j₂ i)]
  choose r_tfree hrtf0 hrtf_out using hTorFree
  -- Invoke `r2b_single_stage_one_torus_pushout` for each `j₂ : Fin g`:
  let K_forb_tor : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ f_sh '' parabLensBdry2D ∪ K_base_sq ∪
    st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)
  have hEachTorus : ∀ j₂ : Fin g,
      ∃ (P_tor : C(M, M)) (r_t : Fin (N_t j₂) → ℝ) (G_t : Fin (N_t j₂) → Euc 2 → M),
        (∀ x ∉ W_tor j₂, P_tor x = x) ∧
        (∀ x ∈ W_tor j₂, P_tor x ∈ W_tor j₂) ∧
        (∀ x : M, P_tor x = x ∨ (P_tor x ∈ W_tor j₂ ∧ P_tor x ∉ K_forb_tor)) ∧
        (∀ x ∈ K_forb_tor, P_tor x = x) ∧
        (∀ i : Fin (N_t j₂), 0 < r_t i ∧ r_t i ≤ r_max_t j₂ i ∧ r_t i ≤ r_tfree j₂ i ∧
          ContinuousOn (G_t i) r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_t i u = P_tor (f_mid (p_tor j₂ i + r_t i • u))) ∧
          (∀ u ∈ r2bUnitSqBdry, f_mid (p_tor j₂ i + r_t i • u) ∈ W_tor j₂) ∧
          Disjoint (G_t i '' r2bUnitSq) (K_avoid ∪ st.toThickened.thickening) ∧
          G_t i '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G_t i u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
        (∀ q ∈ parabLens2D, (∀ i : Fin (N_t j₂), q ∉ r2bOpenSq (p_tor j₂ i) (r_t i)) →
          P_tor (f_mid q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D) := fun j₂ =>
    r2b_single_stage_one_torus_pushout st j₂ hKavoid_cl hKbB_cl hKMB_cl hKbaseSq_cl
      hSt_disj_av hSt_disj_MB hSt_open_nobB hKbaseSq_noTori hUf_open hLens_Uf hf_cd hf_bdry_miss
      hBbase_noTC hPb_out hPb_img hWtor_open hWtor_sup hWtor_sub hWtor_pw hηQ0 (hηQ_seam j₂)
      (p_tor j₂) (θ_tor j₂) (φ_tor j₂) (r_max_t j₂) (r_tfree j₂) (hp_t_int j₂) (hrmax_t0 j₂)
      (hrtf0 j₂) (hrtf_out j₂) (hq_t_strict j₂) (hηQ_hit j₂) (hf_t_hit j₂) (hf_t_tr j₂)
      (hf_t_cover j₂) (hCor_tor j₂)
  choose P_tor r_t G_t hPt_out hPt_in hPt_alt hPt_fix hPt_caps hPt_clear using hEachTorus
  -- Compose `P_all_tor := r2b_compose_disj_pushouts W_tor P_tor` and `P_st := P_all_tor ∘ P_base`:
  obtain ⟨P_all_tor, hPat_out, hPat_in, hPat_self⟩ :=
    r2b_compose_disj_pushouts W_tor hWtor_pw P_tor hPt_out hPt_in
  have hPat_fix_forb : ∀ x ∈ K_forb_tor, P_all_tor x = x := fun x hx => by
    by_cases hW : ∃ j₂ : Fin g, x ∈ W_tor j₂
    · rcases hW with ⟨j₂, hj₂⟩; rw [hPat_in j₂ x hj₂]; exact hPt_fix j₂ x hx
    · push Not at hW; exact hPat_out x hW
  have hPat_alt : ∀ x : M, P_all_tor x = x ∨ (∃ j₂ : Fin g, P_all_tor x ∈ W_tor j₂ ∧ P_all_tor x ∉ K_forb_tor) := fun x => by
    by_cases hW : ∃ j₂ : Fin g, x ∈ W_tor j₂
    · rcases hW with ⟨j₂, hj₂⟩
      rw [hPat_in j₂ x hj₂]
      exact (hPt_alt j₂ x).imp id fun h => ⟨j₂, h⟩
    · push Not at hW; exact Or.inl (hPat_out x hW)
  let P_st : C(M, M) := P_all_tor.comp P_base
  refine ⟨P_st, r_b, G_b, r_t, G_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : P_base x = x := hPb_out x fun hb => hx (hBbase_sub hb).2
    change P_all_tor (P_base x) = x; rw [h1]
    exact hPat_out x fun j₂ hj₂ => hx (hWtor_sub j₂ hj₂).2
  · intro x hx
    have h1 : P_base x ∈ W_env := by
      rcases hPb_img x with hsame | hb
      · rwa [hsame]
      · exact (hBbase_sub hb).2
    change P_all_tor (P_base x) ∈ W_env
    rcases hPat_alt (P_base x) with hsame | ⟨j₂, hj₂, _⟩
    · rwa [hsame]
    · exact (hWtor_sub j₂ hj₂).2
  · intro x
    change P_all_tor (P_base x) = x ∨
      (P_all_tor (P_base x) ∈ U_shell ∧ P_all_tor (P_base x) ∉ K_avoid ∧
        P_all_tor (P_base x) ∉ K_bB ∧ P_all_tor (P_base x) ∉ K_MB)
    rcases hPat_alt (P_base x) with hsame | ⟨j₂, hj₂, hnf⟩
    · rw [hsame]
      rcases hPb_img x with hsame2 | hb
      · exact Or.inl hsame2
      · exact Or.inr ⟨(hBbase_sub hb).1,
          fun ha => Set.disjoint_left.mp hBbase_disj_forb hb (Or.inl (Or.inl (Or.inl ha))),
          fun hbB => Set.disjoint_left.mp hBbase_disj_forb hb (Or.inl (Or.inl (Or.inr hbB))),
          fun hM => Set.disjoint_left.mp hBbase_disj_forb hb (Or.inl (Or.inr hM))⟩
    · exact Or.inr ⟨(hWtor_sub j₂ hj₂).1,
        fun ha => hnf (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))),
        fun hb => hnf (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))),
        fun hM => hnf (Or.inl (Or.inl (Or.inl (Or.inr hM))))⟩
  · intro x hx
    have h1 : P_base x = x := hPb_out x fun hb => Set.disjoint_left.mp hBbase_disj_forb hb (Or.inl (Or.inr hx))
    change P_all_tor (P_base x) = x; rw [h1]
    exact hPat_fix_forb x (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · intro x hx
    have h1 : P_base x = x := hPb_out x fun hb => Set.disjoint_left.mp hBbase_disj_forb hb (Or.inl (Or.inl (Or.inr hx)))
    change P_all_tor (P_base x) = x; rw [h1]
    exact hPat_fix_forb x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  · intro p hp
    have h1 : P_base (f_sh p) = f_sh p := hPb_out _ fun hb =>
      Set.disjoint_left.mp hBbase_disj_forb hb (Or.inr ⟨p, hp, rfl⟩)
    change P_all_tor (P_base (f_sh p)) = f_sh p; rw [h1]
    exact hPat_fix_forb _ (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
  · intro i
    obtain ⟨hrb0, hrb_le, hGb_c, hfmid_b_bdry, hGb_av, hGb_sh, hGb_vert⟩ := hPb_caps i
    refine ⟨hrb0, hrb_le, hGb_c, fun u hu => ?_, hGb_av, hGb_sh, hGb_vert⟩
    have hsq_mem : p_base i + r_b i • u ∈ r2bClosedSq (p_base i) (r_b i) := by
      have hsq := r2bUnitSqBdry_subset hu
      constructor
      · change |(p_base i 0 + r_b i * u 0) - p_base i 0| ≤ r_b i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hrb0]; nlinarith [hsq.1, hrb0]
      · change |(p_base i 1 + r_b i * u 1) - p_base i 1| ≤ r_b i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hrb0]; nlinarith [hsq.2, hrb0]
    have hfix : P_all_tor (f_mid (p_base i + r_b i • u)) = f_mid (p_base i + r_b i • u) :=
      hPat_fix_forb _ (Or.inl (Or.inr ⟨p_base i + r_b i • u, Set.mem_iUnion.mpr ⟨i, hsq_mem⟩, rfl⟩))
    exact (hfmid_b_bdry u hu).trans hfix.symm
  · intro j₂ i
    obtain ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ := hPt_caps j₂ i
    refine ⟨h1, h2, h4, fun u hu => ?_, h7, h8, h9⟩
    exact (h5 u hu).trans (hPat_in j₂ _ (h6 u hu)).symm
  · intro q hqL hnot_b hnot_t hmem
    rw [st.thickening_eq] at hmem
    rcases hmem with hbase | htor
    · rcases hPat_alt (f_mid q) with hsame | ⟨_, _, hnf⟩
      · change P_all_tor (f_mid q) ∈ _ at hbase; rw [hsame] at hbase
        exact hfmid_clear_base q hqL hnot_b hbase
      · exact hnf (Or.inr hbase)
    · rcases Set.mem_iUnion.mp htor with ⟨j₂, hj₂⟩
      by_cases hW : f_mid q ∈ W_tor j₂
      · have hEq : P_st (f_sh q) = P_tor j₂ (f_mid q) := hPat_in j₂ (f_mid q) hW
        rw [hEq] at hj₂
        exact hPt_clear j₂ q hqL (hnot_t j₂) hj₂
      · by_cases hWany : ∃ j' : Fin g, f_mid q ∈ W_tor j'
        · rcases hWany with ⟨j', hj'⟩
          have hne : j' ≠ j₂ := fun h => hW (h ▸ hj')
          exact Set.disjoint_left.mp (hWtor_pw hne) (hPat_self j' (f_mid q) hj') (hWtor_sup j₂ hj₂)
        · push Not at hWany
          have hEq : P_st (f_sh q) = f_mid q := hPat_out (f_mid q) hWany
          rw [hEq] at hj₂
          exact hW (hWtor_sup j₂ hj₂)

end SingleStageCorridorPushout

#print axioms r2b_stage_base_pt_not_torus
#print axioms r2b_stage_base_nonzero_not_torus_core
#print axioms r2b_stage_Atrim_compact_nonempty
#print axioms r2b_single_stage_base_corridor_pushout
#print axioms r2b_single_stage_one_torus_pushout
#print axioms r2b_single_stage_corridor_pushout_and_caps

end Poincare4DModern.Core
