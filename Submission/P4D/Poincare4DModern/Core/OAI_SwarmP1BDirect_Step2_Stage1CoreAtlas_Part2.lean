import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1CoreAtlas_Part1

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 1A-0 (Part 2): Stage-1 Core Uniqueness (`OAI_SwarmP1BDirect_Step2_Stage1CoreAtlas_Part2`)

Completes the specialized Stage-1 intrinsic OAI atlas (`Stage1CoreAtlas_Step2`) with two
explicit Stage-1 base zero-section classification theorems:
1. `zeroSection_base_far_eq`: outside the `(15/8) * (1/8) * r_g` puncture collars,
   `Ψ (C.planeInclusion z, 0) = S.baseMap (ψ (oaiEuc2Iso.symm z), 0)` (`v = 0` literally!).
2. `zeroSection_base_near_puncture`: inside the `(15/8) * (1/8) * r_g` collar of puncture `j`,
   `Ψ (C.planeInclusion z, 0) = S.baseMap (u_w, v_w)` with `‖u_w - c_j‖ ≤ (15/8) * r_g`.
3. `zeroSection_trichotomy` & `zeroSection_contains_far_base`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

section Stage1CoreAtlas

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Stage-1 specialized intrinsic OAI atlas (`scale = 1/8, reflBase = false, G_outer = id`)
packaging `IntrinsicOAIStageEmbedding_A9` together with explicit far (`v = 0`) and near-puncture
zero-section formulas. -/
structure Stage1CoreAtlas_Step2
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (N_norm : ℝ → ℂ → Euc2) (N_in : ℂ → Euc2) where
  toA9 : IntrinsicOAIStageEmbedding_A9 S (1 / 8) (by norm_num) (by norm_num) false id N_norm N_in
  ψ : SmoothEucDiffeo 2
  hψ_unit : ∀ u : Euc2, ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1
  hψ_punc : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
    punctureRadius S.toThickened.genus ≤ ‖ψ.toEquiv u - punctureCenter S.toThickened.genus j‖ ↔
      (1 / 8 : ℝ) * punctureRadius S.toThickened.genus ≤ ‖u - punctureCenter S.toThickened.genus j‖
  hψ_158 : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
    ‖ψ.toEquiv u - punctureCenter S.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * punctureRadius S.toThickened.genus ↔
      ‖u - punctureCenter S.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius S.toThickened.genus)
  zeroSection_base_far_eq : ∀ z ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).puncturedDisk,
    (∀ j : Fin S.toThickened.genus,
      15 / 8 ≤ ‖(oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖) →
    toA9.Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).planeInclusion z, 0) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv (oaiEuc2Iso.symm z), 0))
  zeroSection_base_near_puncture :
    ∀ z ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).puncturedDisk,
    ∀ j : Fin S.toThickened.genus,
      ‖(oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖ < 15 / 8 →
      ∃ u_w v_w : Euc2,
        ‖u_w - punctureCenter S.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * punctureRadius S.toThickened.genus ∧
        ‖v_w‖ ≤ 1 ∧
        euc2ProdToEuc4 (u_w, v_w) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ∧
        toA9.Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).planeInclusion z, 0) =
          S.baseMap (euc2ProdToEuc4 (u_w, v_w))

/-- Every point of `toA9.Ψ '' C.zeroSection` is either a `v = 0` base point, a near-puncture
base point (`≤ (15/8) * r_g`), or a Stage-1 punctured-torus point. -/
theorem Stage1CoreAtlas_Step2.zeroSection_trichotomy
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (A : Stage1CoreAtlas_Step2 S N_norm N_in) :
    let g := S.toThickened.genus
    let C := oaiHandleSites_scaled_A9 g S.genus_pos (1 / 8) (by norm_num) (by norm_num)
    ∀ y ∈ A.toA9.Ψ '' C.zeroSection,
      (∃ u : Euc2, ‖u‖ ≤ 1 ∧ (∀ j : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j‖) ∧
        y = S.baseMap (euc2ProdToEuc4 (u, 0))) ∨
      (∃ (j : Fin g) (u v : Euc2), ‖u‖ ≤ 1 ∧ (∀ l : Fin g, punctureRadius g ≤ ‖u - punctureCenter g l‖) ∧
        ‖u - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * punctureRadius g ∧
        ‖v‖ ≤ 1 ∧ y = S.baseMap (euc2ProdToEuc4 (u, v))) ∨
      (∃ j : Fin g, y ∈ S.torusMap j '' modelPuncturedTorus4D) := by
  intro g C y hy
  rcases hy with ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
  have hbase_case : ∀ z ∈ C.puncturedDisk,
      (∃ u : Euc2, ‖u‖ ≤ 1 ∧ (∀ j : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j‖) ∧
        A.toA9.Ψ (C.planeInclusion z, 0) = S.baseMap (euc2ProdToEuc4 (u, 0))) ∨
      (∃ (j : Fin g) (u v : Euc2), ‖u‖ ≤ 1 ∧ (∀ l : Fin g, punctureRadius g ≤ ‖u - punctureCenter g l‖) ∧
        ‖u - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * punctureRadius g ∧
        ‖v‖ ≤ 1 ∧ A.toA9.Ψ (C.planeInclusion z, 0) = S.baseMap (euc2ProdToEuc4 (u, v))) := by
    intro z hz
    by_cases hnear : ∃ j : Fin g, ‖(oaiHandleSite_scaled_A9 g S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖ < 15 / 8
    · obtain ⟨j, hj⟩ := hnear
      obtain ⟨u_w, v_w, hu, hv, hu_mem, hEq⟩ := A.zeroSection_base_near_puncture z hz j hj
      obtain ⟨p_w, hp_w, hpwEq⟩ := hu_mem
      have hu_eq : u_w = p_w.1.1 := by
        simpa [handleToEuc4] using (congrArg (fun x => (euc4ToEuc2Prod x).1) hpwEq).symm
      exact Or.inr ⟨j, u_w, v_w, hu_eq ▸ mem_closedBall_zero_iff.mp p_w.1.2,
        fun l => hu_eq ▸ hp_w l, hu, hv, hEq⟩
    · have hfar : ∀ j : Fin g, 15 / 8 ≤ ‖(oaiHandleSite_scaled_A9 g S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖ :=
        fun j => not_lt.mp fun h => hnear ⟨j, h⟩
      have hz_u : oaiEuc2Iso (oaiEuc2Iso.symm z) = z := oaiEuc2Iso.apply_symm_apply z
      have hz' := hz
      rw [← hz_u, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff] at hz'
      exact Or.inl ⟨A.ψ.toEquiv (oaiEuc2Iso.symm z), (A.hψ_unit _).mpr hz'.1,
        fun j => (A.hψ_punc j _).mpr (hz'.2 j), A.zeroSection_base_far_eq z hz hfar⟩
  rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
  · rcases hbase_case z hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hp with ⟨j, rfl⟩
    by_cases hc : q ∈ diskInTorus '' unitCircleSet
    · rcases hc with ⟨u, hu, rfl⟩
      rw [← C.circle_identification ⟨j, rfl⟩ hu]
      rcases hbase_case _ (C.circle_mem_puncturedDisk ⟨j, rfl⟩ hu) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨θφ, v, hθφ, _, hv, _, hEq⟩ := A.toA9.zeroSection_torus_or_seam j q hq hc
      exact Or.inr (Or.inr ⟨j, torusThickMap θφ.1.1 θφ.2.1 v,
        ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, hEq.symm⟩)

/-- Every base point `u ∈ ClosedD2` lying strictly outside all `(15/8) * r_g`-balls around the
puncture centers has `S.baseMap (u, 0) ∈ A.toA9.Ψ '' C.zeroSection`. -/
theorem Stage1CoreAtlas_Step2.zeroSection_contains_far_base
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (A : Stage1CoreAtlas_Step2 S N_norm N_in)
    (u : Euc2) (hu1 : ‖u‖ ≤ 1)
    (hfar : ∀ j : Fin S.toThickened.genus, (15 / 8 : ℝ) * punctureRadius S.toThickened.genus < ‖u - punctureCenter S.toThickened.genus j‖) :
    S.baseMap (euc2ProdToEuc4 (u, 0)) ∈
      A.toA9.Ψ '' (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).zeroSection := by
  let g := S.toThickened.genus
  have hg := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  have hsr : 0 < (1 / 8 : ℝ) * punctureRadius g := mul_pos (by norm_num) hr
  let C := oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)
  let x : Euc2 := A.ψ.toEquiv.symm u
  let z : ℂ := oaiEuc2Iso x
  have hψx : A.ψ.toEquiv x = u := A.ψ.toEquiv.apply_symm_apply u
  have hx1 : ‖x‖ ≤ 1 := (A.hψ_unit x).mp (hψx.symm ▸ hu1)
  have hx_far : ∀ j : Fin g, (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius g) < ‖x - punctureCenter g j‖ := by
    intro j; by_contra! hle
    exact (hfar j).not_ge (hψx ▸ (A.hψ_158 j x).mpr hle)
  have hz_pd : z ∈ C.puncturedDisk := by
    rw [oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
    exact ⟨hx1, fun j => by linarith [hx_far j, hsr]⟩
  have hz_far : ∀ j : Fin g,
      15 / 8 ≤ ‖(oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j).inverse.parametrize z‖ := by
    intro j
    rw [oaiHandleSite_scaled_A9_inverse_norm g hg (1 / 8) (by norm_num) j x, le_div_iff₀ hsr]
    exact (hx_far j).le
  refine ⟨(C.planeInclusion z, 0), ⟨C.mem_surface_iff.mpr (Or.inl ⟨z, hz_pd, rfl⟩), rfl⟩, ?_⟩
  rw [A.zeroSection_base_far_eq z hz_pd hz_far, LinearIsometryEquiv.symm_apply_apply, hψx]

set_option maxHeartbeats 2800000 in
/-- Completes Step 8 of the specialized Stage-1 intrinsic atlas construction. -/
theorem exists_stage1CoreAtlas_step2
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (hN_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N_norm p.1 p.2) (Set.univ ×ˢ ball 0 (1 / 2 : ℝ)))
    (hN_zero : ∀ r : ℝ, N_norm r 0 = 0)
    (hN_in : ∀ r : ℝ, r ≤ 1 / 2 → ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), N_norm r w = N_in w)
    (hN_le1 : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), ‖N_norm r w‖ ≤ 1)
    (hN_bij : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), Function.Bijective (fderiv ℝ (N_norm r) w)) :
    Nonempty (Stage1CoreAtlas_Step2 S N_norm N_in) := by
  classical
  obtain ⟨R⟩ := exists_stage1CoreRaw_step2 S hN_cd hN_zero hN_in hN_le1 hN_bij
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  have hsr : 0 < (1 / 8 : ℝ) * punctureRadius g := mul_pos (by norm_num) hr
  let C := oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)
  let p_site : Fin g → ScaledDisk := oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num)
  have hNin_zero : N_in 0 = 0 := by rw [← hN_in 0 (by norm_num) 0 (mem_ball_self (by norm_num))]; exact hN_zero 0
  have hzero_base : ∀ z ∈ C.puncturedDisk, R.Ψ (C.planeInclusion z, 0) ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    intro z hz
    rw [R.hΨ_on_base z (R.hK_Ob hz) 0]
    by_cases hnear : ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8
    · obtain ⟨j, hj⟩ := hnear
      rw [R.hΨbase_near j z 0 hj]
      have hge1 : 1 ≤ ‖(p_site j).inverse.parametrize z‖ := (C.mem_puncturedPlane_iff.mp hz.2) _ ⟨j, rfl⟩
      obtain ⟨w, _, _, _, hu_mem, hwEq⟩ := R.hFj_out_base j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in 0))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj.le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
      exact ⟨_, hu_mem, hwEq.symm⟩
    · rw [R.hΨbase_far z 0 fun j => not_lt.mp fun h => hnear ⟨j, h⟩]
      exact ⟨_, R.hKbase_mem z hz, rfl⟩
  have hzero_tor_strict : ∀ (j : Fin g) (q : twoTorus), q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧ θφ ∉ torusPuncturedBdry ∧ ‖v‖ ≤ 1 ∧
        (v = 0 ∨ ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4) ∧
        R.Ψ (C.torusInclusion (p_site j) q, 0) = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    intro j q hq hq_nc
    rw [R.hΨ_on_tor j q (R.hPtor_Otor hq) 0]
    by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q
    · obtain ⟨y, hy1, hy2, rfl⟩ := hnear
      have hy_gt1 : 1 < ‖y‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy2.le).mp hq)
        fun heq => hq_nc ⟨y, mem_unitCircleSet.mpr heq.symm, rfl⟩
      rw [R.hΨtor_near j y 0 hy1 hy2]
      have hinv_lo : 1 / 2 ≤ ‖sphereInversion y‖ := by
        rw [norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have hinv_lt1 : ‖sphereInversion y‖ < 1 := by
        rw [norm_inversion, inv_lt_one_iff₀]; exact Or.inr hy_gt1
      obtain ⟨w, hw1, hw2, hw3, hwEq⟩ := R.hFj_core j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in 0))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lt1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero])
      let yw : ℂ := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)
      have hyw_gt1 : 1 < ‖yw‖ := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, one_lt_inv₀ (by linarith)]; exact hw2
      have hyw_le2 : ‖yw‖ ≤ 2 := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      let θφ := torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw)
      let x' := if R.oriPos j then yw else star yw
      let q' := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
      have hq'_gt : 1 / 4 < ‖q'‖ := by
        dsimp [q', x']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
        cases R.oriPos j <;> simp <;> linarith
      have hq'_le : ‖q'‖ ≤ 1 / 2 := by
        dsimp [q', x']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
        cases R.oriPos j <;> simp <;> linarith
      have hi (i : Fin 2) : |q' i| ≤ 2 := by
        have h1 := PiLp.norm_apply_le q' i; rw [Real.norm_eq_abs] at h1; linarith
      have hdist_sq : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = ‖q'‖ ^ 2 := by
        dsimp [θφ]; rw [torusBridgeSigned_A9_diskInTorus (R.oriPos j) hyw_le2]
        change ‖chordS1 (q' 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q' 1) - torusBaseE0‖ ^ 2 = _
        rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1), euc2_norm_sq_expand]
      refine ⟨θφ, (euc4ToEuc2Prod w).2, ?_, ?_, hw3, Or.inr (by rw [hdist_sq]; nlinarith [norm_nonneg q']), hwEq⟩
      · exact (torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j) _).mp ((puncturedTorus_diskInTorus hyw_le2).mpr hyw_gt1.le)
      · intro hbdry; have h1 : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        rw [hdist_sq] at h1; nlinarith [norm_nonneg q']
    · have hnot2 : q ∉ diskInTorus '' ball 0 2 := by
        rintro ⟨y, hy2, hyEq⟩
        exact hnear ⟨y, (R.hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ R.hPtor_Otor hq), mem_ball_zero_iff.mp hy2, hyEq⟩
      rw [R.hΨtor_far j q 0 (R.hPtor_Otor hq) hnot2, hNin_zero]
      let θφ := torusBridgeSigned_A9 (R.oriPos j) q
      refine ⟨θφ, 0, (torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j) q).mp hq, ?_, by simp, Or.inl rfl, rfl⟩
      intro hbdry
      have hlt1 : ‖θφ.1.1 - torusBaseE0‖ ≤ 1 / 4 := by
        have h : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        nlinarith [sq_nonneg ‖θφ.2.1 - torusBaseE0‖, norm_nonneg (θφ.1.1 - torusBaseE0)]
      have hlt2 : ‖θφ.2.1 - torusBaseE0‖ ≤ 1 / 4 := by
        have h : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        nlinarith [sq_nonneg ‖θφ.1.1 - torusBaseE0‖, norm_nonneg (θφ.2.1 - torusBaseE0)]
      have ha1 : -1 < θφ.1.1 0 := by
        have := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (θφ.1.1 - torusBaseE0) 0).trans hlt1)).1
        change -(1 / 4 : ℝ) ≤ θφ.1.1 0 - 1 at this; linarith
      have ha2 : -1 < θφ.2.1 0 := by
        have := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (θφ.2.1 - torusBaseE0) 0).trans hlt2)).1
        change -(1 / 4 : ℝ) ≤ θφ.2.1 0 - 1 at this; linarith
      let vq : Euc2 := WithLp.toLp 2 ![chordInv θφ.1.1, chordInv θφ.2.1]
      have hcs (a : BoundaryS1) (ha : -1 < a.1 0) : chordInv a.1 ^ 2 = ‖a.1 - torusBaseE0‖ ^ 2 := by
        have hu := euc2_norm_sq_expand a.1; rw [mem_sphere_zero_iff_norm.mp a.2] at hu
        have hpos : 0 < (1 + a.1 0) / 2 := by linarith
        rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have h1 : a.1 1 ^ 2 = (1 - a.1 0) * (1 + a.1 0) := by nlinarith
        rw [h1]; field_simp [show 1 + a.1 0 ≠ 0 by linarith]; ring
      have hvq_norm : ‖vq‖ = 1 / 4 := by
        have hsq : ‖vq‖ ^ 2 = 1 / 16 := by
          rw [euc2_norm_sq_expand]; simp only [vq, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hcs θφ.1 ha1, hcs θφ.2 ha2]; exact hbdry
        nlinarith [norm_nonneg vq]
      let z' : ℂ := (4 : ℂ) * euc2ToComplex_A9 vq
      let z : ℂ := if R.oriPos j then z' else star z'
      have hz'_norm : ‖z'‖ = 1 := by
        dsimp [z']; rw [norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, LinearIsometryEquiv.norm_map, hvq_norm]; norm_num
      have hz_norm : ‖z‖ = 1 := by dsimp [z]; cases R.oriPos j <;> simp [hz'_norm]
      have hEq_tor : torusBridgeSigned_A9 (R.oriPos j) (diskInTorus z) = θφ := by
        rw [torusBridgeSigned_A9_diskInTorus (R.oriPos j) (by linarith)]
        have hz_rec : (if R.oriPos j then z else star z) = z' := by dsimp [z]; cases R.oriPos j <;> simp
        have hqeq : (1 / 4 : ℝ) • euc2ToComplex_A9.symm (if R.oriPos j then z else star z) = vq := by
          rw [hz_rec, show z' = (4 : ℝ) • euc2ToComplex_A9 vq by simp [z', Complex.real_smul],
            map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; norm_num
        apply Prod.ext <;> apply Subtype.ext
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if R.oriPos j then z else star z)) 0) = θφ.1.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp θφ.1.2) ha1
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if R.oriPos j then z else star z)) 1) = θφ.2.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp θφ.2.2) ha2
      exact hq_nc ⟨z, mem_unitCircleSet.mpr hz_norm, (torusBridgeSigned_A9_bijective (R.oriPos j)).1 hEq_tor⟩
  have hzero_tor_not_base : ∀ (j : Fin g) (q : twoTorus), q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      R.Ψ (C.torusInclusion (p_site j) q, 0) ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    intro j q hq hq_nc hmem_base
    obtain ⟨θφ, v, hθφ, hnot_bdry, hv, _, hEq⟩ := hzero_tor_strict j q hq hq_nc
    have hmem_inter : R.Ψ (C.torusInclusion (p_site j) q, 0) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hmem_base, ⟨torusThickMap θφ.1.1 θφ.2.1 v, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, hEq.symm⟩⟩
    rw [S.base_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hp_seam, rfl⟩, hp_eq⟩
    have hp_att : (p.1 : Euc2) ∈ Metric.sphere (punctureCenter g j) (punctureRadius g) := hp_seam
    let u_p : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
    have hup_norm : ‖u_p‖ = 1 := by
      dsimp [u_p]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      rw [show ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g by simpa [dist_eq_norm] using mem_sphere.mp hp_att,
        inv_mul_cancel₀ hr.ne']
    let p_att : attachingRegion := ⟨(⟨u_p, mem_closedBall_zero_iff.mpr hup_norm.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hup_norm⟩
    have hp_eq_seam : punctureSeamMap g hg j p_att = p := by
      apply Prod.ext <;> apply Subtype.ext
      · change punctureCenter g j + punctureRadius g • u_p = (p.1 : Euc2)
        dsimp [u_p]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      · rfl
    have htor_eq : S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) =
        S.torusMap j (torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
          (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1) := by
      rw [← hEq, ← hp_eq, ← hp_eq_seam]; exact S.seam_glue j p_att
    have hmem_b : torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
        (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2),
       ⟨le_of_eq (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2.symm, mem_univ _⟩, rfl⟩
    have htc := S.injOn_torus j ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩ hmem_b htor_eq
    have hpair_eq := congrArg Prod.fst (torusThickMap_injOn
      (a₁ := (θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩))
      (a₂ := ((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2)) htc)
    dsimp only at hpair_eq
    exact hnot_bdry (hpair_eq ▸ (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2)
  have hinj_base : InjOn (fun z => R.Ψ (C.planeInclusion z, 0)) C.puncturedDisk := by
    have hno_cross : ∀ (z_n z_f : ℂ) (j : Fin g), z_n ∈ C.puncturedDisk → z_f ∈ C.puncturedDisk →
        ‖(p_site j).inverse.parametrize z_n‖ < 15 / 8 →
        (∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z_f‖) →
        R.F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z_n), N_in 0)) ≠
          S.baseMap (euc2ProdToEuc4 (R.ψ.toEquiv (oaiEuc2Iso.symm z_f), N_norm ‖z_f‖ 0)) := by
      intro z_n z_f j hzn hzf hjn hfar hE
      have hge1 : 1 ≤ ‖(p_site j).inverse.parametrize z_n‖ := (C.mem_puncturedPlane_iff.mp hzn.2) _ ⟨j, rfl⟩
      let x_n : Euc4 := euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z_n), N_in 0)
      obtain ⟨w, hw1, hw2, hw3, hu_mem, hwEq⟩ := R.hFj_out_base j x_n
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hjn.le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
      let u_w : Euc4 := euc2ProdToEuc4
        (punctureCenter g j + punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 (R.H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1)),
         (euc4ToEuc2Prod w).2)
      have hu_eq : u_w = euc2ProdToEuc4 (R.ψ.toEquiv (oaiEuc2Iso.symm z_f), N_norm ‖z_f‖ 0) :=
        S.injOn_base hu_mem (R.hKbase_mem z_f hzf) (hwEq.symm.trans hE)
      have hpair := congrArg euc4ToEuc2Prod hu_eq
      simp only [u_w, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq, hN_zero] at hpair
      have hdist_w : ‖R.ψ.toEquiv (oaiEuc2Iso.symm z_f) - punctureCenter g j‖ = punctureRadius g * ‖(euc4ToEuc2Prod w).1‖ := by
        rw [← hpair.1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]
      have hgz_le : ‖oaiEuc2Iso.symm z_f - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius g) :=
        (R.hψ_158 j _).mp (by rw [hdist_w]; nlinarith)
      have hzf_ge : (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius g) ≤ ‖oaiEuc2Iso.symm z_f - punctureCenter g j‖ := by
        have h1 := oaiHandleSite_scaled_A9_inverse_norm g hg (1 / 8) (by norm_num) j (oaiEuc2Iso.symm z_f)
        rw [oaiEuc2Iso.apply_symm_apply] at h1
        have h2 := hfar j; rw [h1, le_div_iff₀ hsr] at h2; exact h2
      have hzf_eq_norm : ‖oaiEuc2Iso.symm z_f - punctureCenter g j‖ = (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius g) :=
        le_antisymm hgz_le hzf_ge
      let v_f : Euc2 := ((1 / 8 : ℝ) * punctureRadius g)⁻¹ • (oaiEuc2Iso.symm z_f - punctureCenter g j)
      have hvf_norm : ‖v_f‖ = 15 / 8 := by
        dsimp [v_f]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsr, hzf_eq_norm]; field_simp [hsr.ne']
      have hzf_repr : oaiEuc2Iso.symm z_f = punctureCenter g j + ((1 / 8 : ℝ) * punctureRadius g) • v_f := by
        dsimp [v_f]; rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, add_sub_cancel]
      have hdist_zf : ‖R.ψ.toEquiv (oaiEuc2Iso.symm z_f) - punctureCenter g j‖ = (15 / 8 : ℝ) * punctureRadius g := by
        rw [hzf_repr, R.hψ_map j v_f hvf_norm.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hvf_norm]; ring
      have hw1_eq : ‖(euc4ToEuc2Prod w).1‖ = 15 / 8 := by nlinarith [hdist_w, hdist_zf, hr]
      have hw_W : w ∈ R.W_j j := R.hK_Wj j ⟨by linarith, by linarith, hw3⟩
      have hxn_W : x_n ∈ R.W_j j := R.hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hjn.le,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
      have hFw : R.F_j j w = S.baseMap u_w := R.hFj_out j w hw_W (by linarith [R.hεhi j, hw1_eq])
      have hnorm_eq : ‖(euc4ToEuc2Prod x_n).1‖ = ‖(euc4ToEuc2Prod w).1‖ := by rw [R.hFj_inj j hxn_W hw_W (hwEq.trans hFw.symm)]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, hw1_eq] at hnorm_eq; linarith
    intro z₁ hz₁ z₂ hz₂ hEq
    dsimp only at hEq
    rw [R.hΨ_on_base z₁ (R.hK_Ob hz₁) 0, R.hΨ_on_base z₂ (R.hK_Ob hz₂) 0] at hEq
    by_cases h1 : ∃ j₁ : Fin g, ‖(p_site j₁).inverse.parametrize z₁‖ < 15 / 8
    · obtain ⟨j₁, hj₁⟩ := h1
      rw [R.hΨbase_near j₁ z₁ 0 hj₁] at hEq
      by_cases h2 : ∃ j₂ : Fin g, ‖(p_site j₂).inverse.parametrize z₂‖ < 15 / 8
      · obtain ⟨j₂, hj₂⟩ := h2
        rw [R.hΨbase_near j₂ z₂ 0 hj₂] at hEq
        by_cases hj : j₁ = j₂
        · subst hj
          have hge1 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₁‖ := (C.mem_puncturedPlane_iff.mp hz₁.2) _ ⟨j₁, rfl⟩
          have hge2 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₂‖ := (C.mem_puncturedPlane_iff.mp hz₂.2) _ ⟨j₁, rfl⟩
          have hW1 : euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₁), N_in 0) ∈ R.W_j j₁ :=
            R.hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₁.le,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
          have hW2 : euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₂), N_in 0) ∈ R.W_j j₁ :=
            R.hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₂.le,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
          have hpair := congrArg euc4ToEuc2Prod (R.hFj_inj j₁ hW1 hW2 hEq)
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
          have hz := congrArg (p_site j₁).parametrize (oaiEuc2Iso.symm.injective hpair.1)
          rwa [ScaledDisk.parametrize_op, ScaledDisk.parametrize_op] at hz
        · have hge1 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₁‖ := (C.mem_puncturedPlane_iff.mp hz₁.2) _ ⟨j₁, rfl⟩
          have hge2 : 1 ≤ ‖(p_site j₂).inverse.parametrize z₂‖ := (C.mem_puncturedPlane_iff.mp hz₂.2) _ ⟨j₂, rfl⟩
          obtain ⟨w₁, _, hw1b, _, hu1_mem, hw1Eq⟩ := R.hFj_out_base j₁
            (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₁), N_in 0))
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₁.le)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
          obtain ⟨w₂, _, hw2b, _, hu2_mem, hw2Eq⟩ := R.hFj_out_base j₂
            (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₂).inverse.parametrize z₂), N_in 0))
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge2)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₂.le)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
          have hpair := congrArg euc4ToEuc2Prod (S.injOn_base hu1_mem hu2_mem (hw1Eq.symm.trans (hEq.trans hw2Eq)))
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
          let u₁' := oaiEuc2Iso.symm (circleCollarIso_A9 (R.H_pos j₁) (oaiEuc2Iso (euc4ToEuc2Prod w₁).1))
          let u₂' := oaiEuc2Iso.symm (circleCollarIso_A9 (R.H_pos j₂) (oaiEuc2Iso (euc4ToEuc2Prod w₂).1))
          have hsub : punctureCenter g j₁ - punctureCenter g j₂ = punctureRadius g • u₂' - punctureRadius g • u₁' := by
            calc punctureCenter g j₁ - punctureCenter g j₂
                = (punctureCenter g j₁ + punctureRadius g • u₁') - punctureRadius g • u₁' - punctureCenter g j₂ := by abel
              _ = (punctureCenter g j₂ + punctureRadius g • u₂') - punctureRadius g • u₁' - punctureCenter g j₂ := by rw [hpair.1]
              _ = punctureRadius g • u₂' - punctureRadius g • u₁' := by abel
          have hsep : 4 * punctureRadius g ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ := punctureCenter_sep hg hj
          have htri : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤ punctureRadius g * ‖u₂'‖ + punctureRadius g * ‖u₁'‖ := by
            rw [hsub]
            calc ‖punctureRadius g • u₂' - punctureRadius g • u₁'‖
                ≤ ‖punctureRadius g • u₂'‖ + ‖punctureRadius g • u₁'‖ := norm_sub_le _ _
              _ = punctureRadius g * ‖u₂'‖ + punctureRadius g * ‖u₁'‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          have hn1 : ‖u₁'‖ ≤ 15 / 8 := by
            dsimp [u₁']; rw [LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]; exact hw1b
          have hn2 : ‖u₂'‖ ≤ 15 / 8 := by
            dsimp [u₂']; rw [LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]; exact hw2b
          exfalso; nlinarith
      · have hfar2 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₂‖ := fun k => not_lt.mp fun h => h2 ⟨k, h⟩
        rw [R.hΨbase_far z₂ 0 hfar2] at hEq
        exact absurd hEq (hno_cross z₁ z₂ j₁ hz₁ hz₂ hj₁ hfar2)
    · have hfar1 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₁‖ := fun k => not_lt.mp fun h => h1 ⟨k, h⟩
      rw [R.hΨbase_far z₁ 0 hfar1] at hEq
      by_cases h2 : ∃ j₂ : Fin g, ‖(p_site j₂).inverse.parametrize z₂‖ < 15 / 8
      · obtain ⟨j₂, hj₂⟩ := h2
        rw [R.hΨbase_near j₂ z₂ 0 hj₂] at hEq
        exact absurd hEq.symm (hno_cross z₂ z₁ j₂ hz₂ hz₁ hj₂ hfar1)
      · have hfar2 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₂‖ := fun k => not_lt.mp fun h => h2 ⟨k, h⟩
        rw [R.hΨbase_far z₂ 0 hfar2] at hEq
        have hpair := congrArg euc4ToEuc2Prod (S.injOn_base (R.hKbase_mem z₁ hz₁) (R.hKbase_mem z₂ hz₂) hEq)
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
        exact oaiEuc2Iso.symm.injective (R.ψ.toEquiv.injective hpair.1)
  have hinj_zero : InjOn R.Ψ C.zeroSection := by
    have hno_tor_cross : ∀ (j : Fin g) (y_n : ℂ) (q_f : twoTorus),
        1 < ‖y_n‖ → ‖y_n‖ < 2 → q_f ∈ puncturedTorus → q_f ∉ diskInTorus '' ball 0 2 →
        R.F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y_n), N_in 0)) ≠
          S.torusMap j (torusThickMap
            (torusBridgeSigned_A9 (R.oriPos j) q_f).1.1 (torusBridgeSigned_A9 (R.oriPos j) q_f).2.1 (N_in 0)) := by
      intro j y_n q_f hyn1 hyn2 hqf hqf_far hE
      have hinv_lo : 1 / 2 ≤ ‖sphereInversion y_n‖ := by
        rw [norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have hinv_lt1 : ‖sphereInversion y_n‖ < 1 := by
        rw [norm_inversion, inv_lt_one_iff₀]; exact Or.inr hyn1
      let x_n : Euc4 := euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y_n), N_in 0)
      obtain ⟨w, hw1, hw2, hw3, hwEq⟩ := R.hFj_core j x_n
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lt1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero])
      let yw : ℂ := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)
      have hyw_gt1 : 1 < ‖yw‖ := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, one_lt_inv₀ (by linarith)]; exact hw2
      have hyw_le2 : ‖yw‖ ≤ 2 := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hmem1 : torusThickMap (torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw)).1.1
          (torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw)).2.1 (euc4ToEuc2Prod w).2 ∈ modelPuncturedTorus4D :=
        ⟨(torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw3⟩),
         ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j) _).mp ((puncturedTorus_diskInTorus hyw_le2).mpr hyw_gt1.le), mem_univ _⟩, rfl⟩
      have hmem2 : torusThickMap (torusBridgeSigned_A9 (R.oriPos j) q_f).1.1
          (torusBridgeSigned_A9 (R.oriPos j) q_f).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
        ⟨(torusBridgeSigned_A9 (R.oriPos j) q_f, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
         ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j) _).mp hqf, mem_univ _⟩, rfl⟩
      have hp := torusThickMap_injOn
        (a₁ := (torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw3⟩))
        (a₂ := (torusBridgeSigned_A9 (R.oriPos j) q_f, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩))
        (S.injOn_torus j hmem1 hmem2 (hwEq.symm.trans hE))
      have hq_eq : diskInTorus yw = q_f := (torusBridgeSigned_A9_bijective (R.oriPos j)).1 (congrArg Prod.fst hp)
      have hyw_ge2 : 2 ≤ ‖yw‖ := by
        by_contra hlt; push Not at hlt; exact hqf_far ⟨yw, mem_ball_zero_iff.mpr hlt, hq_eq⟩
      have hyw_eq2 : ‖yw‖ = 2 := le_antisymm hyw_le2 hyw_ge2
      have hw1_eq : ‖(euc4ToEuc2Prod w).1‖ = 1 / 2 := by
        have h1 : ‖yw‖ = ‖(euc4ToEuc2Prod w).1‖⁻¹ := by dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map]
        rw [h1] at hyw_eq2
        have := congrArg (· * ‖(euc4ToEuc2Prod w).1‖) hyw_eq2
        rw [inv_mul_cancel₀ (by linarith : ‖(euc4ToEuc2Prod w).1‖ ≠ 0)] at this; linarith
      have hw_W : w ∈ R.W_j j := R.hK_Wj j ⟨hw1, by linarith, hw3⟩
      have hxn_W : x_n ∈ R.W_j j := R.hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
      have hFw : R.F_j j w = S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw)).1.1
          (torusBridgeSigned_A9 (R.oriPos j) (diskInTorus yw)).2.1 (euc4ToEuc2Prod w).2) :=
        R.hFj_in j w hw_W hw1 (by linarith [R.hδlo j, hw1_eq])
      have hnorm_eq : ‖(euc4ToEuc2Prod x_n).1‖ = ‖(euc4ToEuc2Prod w).1‖ := by rw [R.hFj_inj j hxn_W hw_W (hwEq.trans hFw.symm)]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, hw1_eq] at hnorm_eq
      have := congrArg (· * ‖y_n‖) hnorm_eq
      rw [inv_mul_cancel₀ (by linarith : ‖y_n‖ ≠ 0)] at this; linarith
    have hsplit (a : C.ambientSurface) (ha : a ∈ C.surface) :
        (∃ z ∈ C.puncturedDisk, C.planeInclusion z = a) ∨
        (∃ j : Fin g, ∃ q ∈ puncturedTorus, q ∉ diskInTorus '' unitCircleSet ∧ C.torusInclusion (p_site j) q = a) := by
      rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · rcases hp with ⟨j, rfl⟩
        by_cases hc : q ∈ diskInTorus '' unitCircleSet
        · rcases hc with ⟨u, hu, rfl⟩
          exact Or.inl ⟨(p_site j).parametrize u, C.circle_mem_puncturedDisk ⟨j, rfl⟩ hu, C.circle_identification ⟨j, rfl⟩ hu⟩
        · exact Or.inr ⟨j, q, hq, hc, rfl⟩
    rintro ⟨a₁, w₁⟩ ⟨ha₁, rfl⟩ ⟨a₂, w₂⟩ ⟨ha₂, rfl⟩ hEq
    refine Prod.ext ?_ rfl
    rcases hsplit a₁ ha₁ with ⟨z₁, hz₁, rfl⟩ | ⟨j₁, q₁, hq₁, hnc₁, rfl⟩
    · rcases hsplit a₂ ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨j₂, q₂, hq₂, hnc₂, rfl⟩
      · exact congrArg C.planeInclusion (hinj_base hz₁ hz₂ hEq)
      · exact absurd (hEq ▸ hzero_base z₁ hz₁) (hzero_tor_not_base j₂ q₂ hq₂ hnc₂)
    · rcases hsplit a₂ ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨j₂, q₂, hq₂, hnc₂, rfl⟩
      · exact absurd (hEq.symm ▸ hzero_base z₂ hz₂) (hzero_tor_not_base j₁ q₁ hq₁ hnc₁)
      · have hj_eq : j₁ = j₂ := by
          by_contra hne
          obtain ⟨θφ₁, v₁, hθ₁, _, hv₁, _, hE₁⟩ := hzero_tor_strict j₁ q₁ hq₁ hnc₁
          obtain ⟨θφ₂, v₂, hθ₂, _, hv₂, _, hE₂⟩ := hzero_tor_strict j₂ q₂ hq₂ hnc₂
          have hm1 : R.Ψ (C.torusInclusion (p_site j₁) q₁, 0) ∈ S.torusMap j₁ '' modelPuncturedTorus4D :=
            ⟨torusThickMap θφ₁.1.1 θφ₁.2.1 v₁, ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθ₁, mem_univ _⟩, rfl⟩, hE₁.symm⟩
          have hm2 : R.Ψ (C.torusInclusion (p_site j₁) q₁, 0) ∈ S.torusMap j₂ '' modelPuncturedTorus4D :=
            ⟨torusThickMap θφ₂.1.1 θφ₂.2.1 v₂, ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂⟩), ⟨hθ₂, mem_univ _⟩, rfl⟩, (hEq.trans hE₂).symm⟩
          exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hm1 hm2
        subst hj_eq
        apply congrArg (C.torusInclusion (p_site j₁))
        rw [R.hΨ_on_tor j₁ q₁ (R.hPtor_Otor hq₁) 0, R.hΨ_on_tor j₁ q₂ (R.hPtor_Otor hq₂) 0] at hEq
        by_cases h1 : ∃ y₁ : ℂ, 8 / 15 < ‖y₁‖ ∧ ‖y₁‖ < 2 ∧ diskInTorus y₁ = q₁
        · obtain ⟨y₁, hy1a, hy1b, rfl⟩ := h1
          have hy1_gt : 1 < ‖y₁‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy1b.le).mp hq₁)
            fun heq => hnc₁ ⟨y₁, mem_unitCircleSet.mpr heq.symm, rfl⟩
          rw [R.hΨtor_near j₁ y₁ 0 hy1a hy1b] at hEq
          by_cases h2 : ∃ y₂ : ℂ, 8 / 15 < ‖y₂‖ ∧ ‖y₂‖ < 2 ∧ diskInTorus y₂ = q₂
          · obtain ⟨y₂, hy2a, hy2b, rfl⟩ := h2
            have hy2_gt : 1 < ‖y₂‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy2b.le).mp hq₂)
              fun heq => hnc₂ ⟨y₂, mem_unitCircleSet.mpr heq.symm, rfl⟩
            rw [R.hΨtor_near j₁ y₂ 0 hy2a hy2b] at hEq
            have hW1 : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y₁), N_in 0) ∈ R.W_j j₁ :=
              R.hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion]; have : ‖y₁‖⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hy1_gt); linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
            have hW2 : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y₂), N_in 0) ∈ R.W_j j₁ :=
              R.hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion]; have : ‖y₂‖⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hy2_gt); linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
            have hpair := congrArg euc4ToEuc2Prod (R.hFj_inj j₁ hW1 hW2 hEq)
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
            have hsi := oaiEuc2Iso.symm.injective hpair.1
            rw [← inversion_inversion y₁, ← inversion_inversion y₂, hsi]
          · have hnot2 : q₂ ∉ diskInTorus '' ball 0 2 := by
              rintro ⟨y, hy2, hyEq⟩
              exact h2 ⟨y, (R.hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ R.hPtor_Otor hq₂), mem_ball_zero_iff.mp hy2, hyEq⟩
            rw [R.hΨtor_far j₁ q₂ 0 (R.hPtor_Otor hq₂) hnot2] at hEq
            exact absurd hEq (hno_tor_cross j₁ y₁ q₂ hy1_gt hy1b hq₂ hnot2)
        · have hnot1 : q₁ ∉ diskInTorus '' ball 0 2 := by
            rintro ⟨y, hy2, hyEq⟩
            exact h1 ⟨y, (R.hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ R.hPtor_Otor hq₁), mem_ball_zero_iff.mp hy2, hyEq⟩
          rw [R.hΨtor_far j₁ q₁ 0 (R.hPtor_Otor hq₁) hnot1] at hEq
          by_cases h2 : ∃ y₂ : ℂ, 8 / 15 < ‖y₂‖ ∧ ‖y₂‖ < 2 ∧ diskInTorus y₂ = q₂
          · obtain ⟨y₂, hy2a, hy2b, rfl⟩ := h2
            have hy2_gt : 1 < ‖y₂‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy2b.le).mp hq₂)
              fun heq => hnc₂ ⟨y₂, mem_unitCircleSet.mpr heq.symm, rfl⟩
            rw [R.hΨtor_near j₁ y₂ 0 hy2a hy2b] at hEq
            exact absurd hEq.symm (hno_tor_cross j₁ y₂ q₁ hy2_gt hy2b hq₁ hnot1)
          · have hnot2 : q₂ ∉ diskInTorus '' ball 0 2 := by
              rintro ⟨y, hy2, hyEq⟩
              exact h2 ⟨y, (R.hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ R.hPtor_Otor hq₂), mem_ball_zero_iff.mp hy2, hyEq⟩
            rw [R.hΨtor_far j₁ q₂ 0 (R.hPtor_Otor hq₂) hnot2] at hEq
            have hmem1 : torusThickMap (torusBridgeSigned_A9 (R.oriPos j₁) q₁).1.1 (torusBridgeSigned_A9 (R.oriPos j₁) q₁).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
              ⟨(torusBridgeSigned_A9 (R.oriPos j₁) q₁, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
               ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j₁) _).mp hq₁, mem_univ _⟩, rfl⟩
            have hmem2 : torusThickMap (torusBridgeSigned_A9 (R.oriPos j₁) q₂).1.1 (torusBridgeSigned_A9 (R.oriPos j₁) q₂).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
              ⟨(torusBridgeSigned_A9 (R.oriPos j₁) q₂, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
               ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (R.oriPos j₁) _).mp hq₂, mem_univ _⟩, rfl⟩
            have hp := torusThickMap_injOn
              (a₁ := (torusBridgeSigned_A9 (R.oriPos j₁) q₁, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩))
              (a₂ := (torusBridgeSigned_A9 (R.oriPos j₁) q₂, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩))
              (S.injOn_torus j₁ hmem1 hmem2 hEq)
            exact (torusBridgeSigned_A9_bijective (R.oriPos j₁)).1 (congrArg Prod.fst hp)
  let A9 : IntrinsicOAIStageEmbedding_A9 S (1 / 8) (by norm_num) (by norm_num) false id N_norm N_in :=
    { Ψ := R.Ψ, oriPos := R.oriPos, δ_seam := R.δ_seam, δ_seam_pos := R.hδ0,
      δ_seam_lt := fun j => by linarith [R.hδlo j],
      O_base := R.O_base, O_tor := R.O_tor, R_dom := R.R_fin, R_dom_pos := R.hRfin_pos,
      open_O_base := R.hOb_open, open_O_tor := R.hOtor_open,
      puncturedDisk_sub_O_base := R.hK_Ob, O_base_sub_chart := R.hOb_sub,
      puncturedTorus_sub_O_tor := R.hPtor_Otor, O_tor_sub_chart := R.hOtor_chart,
      base_smooth := fun q hq => by simpa using (R.hbase_reg (oaiEuc4ToComplex_A9 q) hq).1.contMDiffWithinAt,
      base_bij := fun p hp => (R.hbase_reg p hp).2,
      torus_smooth := fun j q hq => by simpa using (R.htor_reg j (oaiEuc4ToComplex_A9 q) hq).1.contMDiffWithinAt,
      torus_bij := fun j p hp => (R.htor_reg j p hp).2,
      outer_base_eq := fun z hz78 hzO w _ => by
        rw [R.hΨ_on_base z hzO w]
        have hfar : ∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖ := fun j => by
          have hc := punctureCenter_norm_add_radius_lt_quarter hg j
          have htri : ‖oaiEuc2Iso.symm z‖ ≤ ‖oaiEuc2Iso.symm z - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
            have h1 : oaiEuc2Iso.symm z = (oaiEuc2Iso.symm z - punctureCenter g j) + punctureCenter g j := by abel
            calc ‖oaiEuc2Iso.symm z‖ = ‖(oaiEuc2Iso.symm z - punctureCenter g j) + punctureCenter g j‖ := congrArg norm h1
              _ ≤ ‖oaiEuc2Iso.symm z - punctureCenter g j‖ + ‖punctureCenter g j‖ := norm_add_le _ _
          rw [LinearIsometryEquiv.norm_map] at htri
          have hn : ‖(p_site j).inverse.parametrize z‖ = ‖oaiEuc2Iso.symm z - punctureCenter g j‖ / ((1 / 8 : ℝ) * punctureRadius g) := by
            have h1 := oaiHandleSite_scaled_A9_inverse_norm g hg (1 / 8) (by norm_num) j (oaiEuc2Iso.symm z)
            rwa [oaiEuc2Iso.apply_symm_apply] at h1
          rw [hn, le_div_iff₀ hsr]; nlinarith
        rw [R.hΨbase_far z w hfar, R.hψ_fix _ (by rw [LinearIsometryEquiv.norm_map]; exact hz78)]; rfl,
      torus_away_from_seam_eq := fun j q hqO hqNot w hwR => by
        rw [R.hΨ_on_tor j q hqO w]
        by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q
        · obtain ⟨y, hy1, hy2, rfl⟩ := hnear
          have hy_ge : 1 / (1 - 2 * R.δ_seam j) ≤ ‖y‖ := by
            by_contra hlt; push Not at hlt; exact hqNot ⟨y, closedDisk_mem.mpr hlt.le, rfl⟩
          rw [R.hΨtor_near j y w hy1 hy2, R.hΨtor_overlap j y w (Metric.ball_subset_ball R.hRfin_le_half hwR) hy_ge hy2.le]
        · have hnot2 : q ∉ diskInTorus '' ball 0 2 := by
            rintro ⟨y, hy2, hyEq⟩
            exact hnear ⟨y, (R.hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hqO), mem_ball_zero_iff.mp hy2, hyEq⟩
          exact R.hΨtor_far j q w hqO hnot2,
      zeroSection_sub_thickening := by
        rintro _ ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
        rw [S.thickening_eq]
        rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
        · exact Or.inl (hzero_base z hz)
        · rcases hp with ⟨j, rfl⟩
          by_cases hc : q ∈ diskInTorus '' unitCircleSet
          · rcases hc with ⟨u, hu, rfl⟩
            rw [← C.circle_identification ⟨j, rfl⟩ hu]; exact Or.inl (hzero_base _ (C.circle_mem_puncturedDisk ⟨j, rfl⟩ hu))
          · obtain ⟨θφ, v, hθφ, _, hv, _, hEq⟩ := hzero_tor_strict j q hq hc
            exact Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θφ.1.1 θφ.2.1 v,
              ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, hEq.symm⟩),
      zeroSection_torus_or_seam := hzero_tor_strict,
      zeroSection_base_sub := hzero_base,
      injOn_zeroSection := hinj_zero }
  refine ⟨{
    toA9 := A9, ψ := R.ψ, hψ_unit := R.hψ_unit, hψ_punc := R.hψ_punc, hψ_158 := R.hψ_158,
    zeroSection_base_far_eq := fun z hz hfar => by
      change R.Ψ (C.planeInclusion z, 0) = _
      rw [R.hΨ_on_base z (R.hK_Ob hz) 0, R.hΨbase_far z 0 hfar, hN_zero],
    zeroSection_base_near_puncture := fun z hz j hj => by
      change ∃ u_w v_w : Euc2, _ ∧ _ ∧ _ ∧ R.Ψ (C.planeInclusion z, 0) = _
      rw [R.hΨ_on_base z (R.hK_Ob hz) 0, R.hΨbase_near j z 0 hj]
      have hge1 : 1 ≤ ‖(p_site j).inverse.parametrize z‖ := (C.mem_puncturedPlane_iff.mp hz.2) _ ⟨j, rfl⟩
      obtain ⟨w, _, hw2, hw3, hu_mem, hwEq⟩ := R.hFj_out_base j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in 0))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj.le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
      refine ⟨punctureCenter g j + punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 (R.H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1)),
        (euc4ToEuc2Prod w).2, ?_, hw3, hu_mem, hwEq⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]
      nlinarith }⟩

end Stage1CoreAtlas

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_stage1CoreAtlas_step2
#print axioms Poincare4DModern.Core.Stage1CoreAtlas_Step2.zeroSection_trichotomy
#print axioms Poincare4DModern.Core.Stage1CoreAtlas_Step2.zeroSection_contains_far_base
