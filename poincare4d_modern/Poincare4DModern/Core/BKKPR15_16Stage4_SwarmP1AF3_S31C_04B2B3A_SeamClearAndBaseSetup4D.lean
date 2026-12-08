import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01_FramingBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_36_FullExternalBaseAnnulus4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_42_TurnReadyBaseChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module 04B2B3A: Torus-Clear Dual Sphere, Seam-Disc Clearances, Cusp-Clear Base Turn & Forward-Cone Torus Separation
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B3A_SeamClearAndBaseSetup4D`)

Builds the complete base-side & torus-avoidance infrastructure for closing `Sub2.5` `ChildB`
(`S31C_04B2B3B`), importing only compiled `.olean` modules:

1. **Compact Torus-Avoidance Set (`s31cZTorusAvoid`)**:
   packages `K_exit_cl ∪ s31cMerTubeModelPath ∪ K_drop_cl`, proves it is closed in `M`, disjoint
   from every `swarmRound2ExactDualCore Qv m (sep.M_B1 m)` (including own `exactNeckAndSlab Qv k_y`
   at the seam disc `r_v = 1`), and absent from every straightened strict-base patch
   `F_str '' (strictBase × ClosedD2)`.
2. **Torus-Clear Punctured Dual Sphere (`s31c_build_torusClear_sphereV2`)**:
   invokes `cdx25B2_rawSphere_exists` + `cdx25B2_v2_from_raw_and_stereo` + `cdx25B2_stereo_profile_piece`
   on `Z_body ∪ s31cZTorusAvoid`, delivering `Sph : S31CSub25PuncturedDualSphereV2 ... Z_body k_y`
   whose full framing AND arrival cylinder `cdx25B_turnArrival Sph` avoid `s31cZTorusAvoid`.
3. **Seam-Disc Fixed-Obstacle & Own-Neck Clearance (`s31c_seamDisc_clear_allFixed`)**:
   builds `(r_fix, ε_fix)` clearing all fixed closed obstacles, `Spec.U_merᶜ`, `Set.range Sph.D_sph.disc.framing`,
   the closed arrival cylinder `K_arr_cl`, remote `modelPuncturedTorus4D` (`K_away`), remote
   `s31cMerTubeSeamDropClosedSet`, `K_exit_cl ∪ s31cMerTubeModelPath`, and own `exactNeckAndSlab Qv k_y`.
4. **Cusp- & Torus-Clear Turn-Ready Base Chart (`s31c_baseTurnReady_cuspAndTorusClear`)**:
   invokes `cdx25B_exactCore_clear_base_annulus_of_strict_patch` with
   `Zextra := cdx25B_allLocalAndCollar S1 k_y ∪ Z_hi ∪ Z_cusp ∪ s31cZTorusAvoid`, returning `(Sph', A)`
   with `A.Valid`, `A.R < 1 + ε_cap`, `C_cusp * (A.R - A.e_band - 1)^2 < A.t`, and full `s31cZTorusAvoid`
   clearance on `A.Frel '' (turnBand ∪ turnArrival)` and `Sph'.D_sph.disc.framing`.
5. **Open Convex Forward Cone Torus & Retained-Base Separation (`s31c_cone_clear_torus`)**:
   proves that every `(u, v)` in the open convex forward cone `H_out × (1, 1 + ε_fix]` maps under
   `F_base` outside both `S1.B.swarmRetainedBase S1.ρ k_y` and `(S1.t k_y).torusMap j_y '' modelPuncturedTorus4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TorusAvoidAndSphere

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Endpoint domain-membership condition for `s2bShellPinched ... (torusBasisBMap q)` inside `Spec.V_inj t`
(automatic for every concrete `S2B` / `CdxUltra25` shell body; see `Cdx25B_12_LiftedShellExit4D`). -/
def S31CExitBdryInVinj
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body) : Prop :=
  ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) (q : attachingRegion),
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    s2bShellPinched y.2.1.isRight (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
      (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (torusBasisBMap q) ∈ Spec.V_inj t

/-- Closed shell-exit collar (`0 ≤ t ≤ δ_exit`), equal to `s31cShellExitOpenSet ∪ range(s2bShellPinched ∘ torusBasisBMap)`. -/
def s31cShellExitClosedSet (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (δ_exit : ℝ) : Set Euc4 :=
  s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn ''
    {z : Euc4 | ∃ (u y : Euc 2) (t : ℝ), ‖u‖ = 1 ∧ ‖y‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ δ_exit ∧
      z = torusThickMap (rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0) u
        ((1 + t) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0)}

/-- Closed seam-drop collar `{r_lo ≤ r_v ≤ r_hi}` at `(s31cMerTubeSeamAlpha, 0)`. -/
def s31cMerTubeSeamDropClosedSet (isB : Bool) (r_lo r_hi : ℝ) : Set Euc4 :=
  {z : Euc4 | ∃ (r_v : ℝ) (u : Euc 2), ‖u‖ = 1 ∧ r_lo ≤ r_v ∧ r_v ≤ r_hi ∧
    z = torusThickMap
      (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1
      (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2 (r_v • u)}

lemma s31c_torusBasisBMap_mem_model (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, mem_sphere_zero_iff_norm.mpr hθ⟩,
      ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, mem_closedBall_zero_iff.mpr hv.le⟩),
    ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
    ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2
  have hnorm_anti : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 =
      2 + 2 * Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    linarith [show (-Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) - 1) ^ 2 +
      (-Real.sin ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)) ^ 2 =
      (Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 + Real.sin ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2) +
      1 + 2 * Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) by ring]
  have hy0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos_ge : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ 1 / 64 := by
      have hab : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [hy0]
      nlinarith only [sq_abs ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0), hab, abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
    linarith only [h1, hsq]
  nlinarith only [hnorm_anti, hcos_ge, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

lemma s31c_bB_range_subset_bodyEnv
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    Set.range ((Body.branch x).bB j).map ⊆ (Body.branch x).bodyEnv := by
  have haux : ∀ (B : Extra05ESub25BodyBranch G x) (i : Fin B.genus),
      Set.range (B.bB i).map ⊆ B.bodyEnv := by
    intro B i
    cases B with
    | embedded E => exact Fin.elim0 i
    | punctured Q =>
      rintro _ ⟨q, rfl⟩
      right
      exact Set.mem_iUnion.mpr ⟨i, torusBasisBMap q, s31c_torusBasisBMap_mem_model q, (Q.hbB_eq i q).symm⟩
  exact haux (Body.branch x) j

lemma s31c_shellExitClosedSet_eq (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (δ_exit : ℝ)
    (hδ0 : 0 ≤ δ_exit) :
    s31cShellExitClosedSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit =
      s31cShellExitOpenSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit ∪
        Set.range (fun q : attachingRegion =>
          s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisBMap q)) := by
  ext z; constructor
  · rintro ⟨w, ⟨u, y, t, hu, hy, ht0, htle, rfl⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · right
      let q : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩,
        ⟨y, mem_closedBall_zero_iff.mpr hy⟩), mem_sphere_zero_iff_norm.mpr hu⟩
      refine ⟨q, ?_⟩
      simp only [add_zero, one_smul]; rfl
    · left; exact ⟨_, ⟨u, y, t, hu, hy, htpos, htle, rfl⟩, rfl⟩
  · rintro (⟨w, ⟨u, y, t, hu, hy, htpos, htle, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨_, ⟨u, y, t, hu, hy, htpos.le, htle, rfl⟩, rfl⟩
    · refine ⟨torusBasisBMap q, ⟨q.1.1.1, q.1.2.1, 0, mem_sphere_zero_iff_norm.mp q.2,
        mem_closedBall_zero_iff.mp q.1.2.2, le_rfl, hδ0, ?_⟩, rfl⟩
      simp only [add_zero, one_smul]; rfl

lemma s31c_isCompact_shellExitClosedSet (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {δ_exit : ℝ} (hδ16 : δ_exit ≤ 1 / 16) :
    IsCompact (s31cShellExitClosedSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit) := by
  let S : Set ((Euc 2 × Euc 2) × ℝ) :=
    (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) ×ˢ Set.Icc (0 : ℝ) δ_exit
  have hS_cpt : IsCompact S :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).prod isCompact_Icc
  let f : (Euc 2 × Euc 2) × ℝ → Euc4 := fun p =>
    torusThickMap (rotAngle2D ((1 / 8 : ℝ) * p.1.2 0) torusAntiE0) p.1.1
      ((1 + p.2) • rotAngle2D ((1 / 8 : ℝ) * p.1.2 1) torusAntiE0)
  have hf_cont : Continuous f := by
    have hθ : Continuous (fun p : (Euc 2 × Euc 2) × ℝ => rotAngle2D ((1 / 8 : ℝ) * p.1.2 0) torusAntiE0) := by
      have h1 : Continuous (fun t : ℝ => rotAngle2D t torusAntiE0) := by
        have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) = fun t =>
            WithLp.toLp 2 ![-Real.cos t, -Real.sin t] := funext rotAngle2D_torusAntiE0
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.neg
        · exact Real.continuous_sin.neg
      exact h1.comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_snd.comp continuous_fst)))
    have hφ : Continuous (fun p : (Euc 2 × Euc 2) × ℝ => p.1.1) := continuous_fst.comp continuous_fst
    have hv : Continuous (fun p : (Euc 2 × Euc 2) × ℝ =>
        (1 + p.2) • rotAngle2D ((1 / 8 : ℝ) * p.1.2 1) torusAntiE0) := by
      have h1 : Continuous (fun t : ℝ => rotAngle2D t torusAntiE0) := by
        have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) = fun t =>
            WithLp.toLp 2 ![-Real.cos t, -Real.sin t] := funext rotAngle2D_torusAntiE0
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.neg
        · exact Real.continuous_sin.neg
      exact (continuous_const.add continuous_snd).smul
        (h1.comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_fst))))
    have hT : Continuous (fun q : (Euc 2 × Euc 2) × Euc 2 => torusThickMap q.1.1 q.1.2 q.2) := by
      refine euc2ProdToEuc4CLM.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_fst.comp continuous_fst)
      · exact (continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_snd.comp continuous_fst)
    exact hT.comp ((hθ.prodMk hφ).prodMk hv)
  have hf_sub : f '' S ⊆ swarmParTorusOpenDom := by
    rintro _ ⟨⟨⟨u, y⟩, t⟩, ⟨⟨hu, _⟩, ht0, htle⟩, rfl⟩
    have hθ1 : ‖rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    set v := (1 + t) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0
    have hv_norm : ‖v‖ = 1 + t := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith only [ht0]), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hv0 : |v 0| < 5 / 4 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_norm.le) (by linarith only [htle, hδ16])
    have hv1 : |v 1| < 5 / 4 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_norm.le) (by linarith only [htle, hδ16])
    obtain ⟨_, _, h3, hmem⟩ := torusThickInv_leftInverse_open hθ1 hu1 (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
    refine ⟨hmem, ?_⟩
    change |(torusThickInvV (torusThickMap _ _ v)) 0| < 5 / 4 ∧ |(torusThickInvV (torusThickMap _ _ v)) 1| < 5 / 4
    rw [h3]; exact ⟨hv0, hv1⟩
  have hEq : s31cShellExitClosedSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit =
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' (f '' S) := by
    unfold s31cShellExitClosedSet; congr 1; ext z; constructor
    · rintro ⟨u, y, t, hu, hy, ht0, htle, rfl⟩
      exact ⟨((u, y), t), ⟨⟨mem_sphere_zero_iff_norm.mpr hu, mem_closedBall_zero_iff.mpr hy⟩, ht0, htle⟩, rfl⟩
    · rintro ⟨⟨⟨u, y⟩, t⟩, ⟨⟨hu, hy⟩, ht0, htle⟩, rfl⟩
      exact ⟨u, y, t, mem_sphere_zero_iff_norm.mp hu, mem_closedBall_zero_iff.mp hy, ht0, htle, rfl⟩
  rw [hEq]
  exact (hS_cpt.image hf_cont).image_of_continuousOn
    ((contDiffOn_s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn).continuousOn.mono hf_sub)

lemma s31c_isCompact_merTubeModelPath (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ) :
    IsCompact (s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam) := by
  let g : ((ℝ × ℝ) × ℝ) × Euc 2 → Euc4 := fun p =>
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![p.1.1.1, p.1.1.2], p.1.2 • p.2))
  have hg_cont : Continuous g := by
    refine (s31cMerTubeChart4D_contDiff isB).continuous.comp (euc2ProdToEuc4CLM.continuous.comp ?_)
    refine Continuous.prodMk ?_ ((continuous_snd.comp continuous_fst).smul continuous_snd)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
    · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
  let S1s : Set (((ℝ × ℝ) × ℝ) × Euc 2) :=
    ((Set.Icc τ (7 / 64 : ℝ) ×ˢ Set.Icc (min φ 0) (max φ 0)) ×ˢ {r_gap}) ×ˢ Metric.sphere (0 : Euc 2) 1
  let S2s : Set (((ℝ × ℝ) × ℝ) × Euc 2) :=
    (({(7 / 64 : ℝ)} ×ˢ {(0 : ℝ)}) ×ˢ Set.Icc r_cross r_gap) ×ˢ Metric.sphere (0 : Euc 2) 1
  let S3s : Set (((ℝ × ℝ) × ℝ) × Euc 2) :=
    ((Set.Icc (7 / 64 : ℝ) (Real.pi / 2) ×ˢ {(0 : ℝ)}) ×ˢ {r_cross}) ×ˢ Metric.sphere (0 : Euc 2) 1
  let S4s : Set (((ℝ × ℝ) × ℝ) × Euc 2) :=
    (({Real.pi / 2} ×ˢ {(0 : ℝ)}) ×ˢ Set.Icc r_seam r_cross) ×ˢ Metric.sphere (0 : Euc 2) 1
  let S5s : Set (((ℝ × ℝ) × ℝ) × Euc 2) :=
    ((Set.Icc (Real.pi / 2) s31cMerTubeSeamAlpha ×ˢ {(0 : ℝ)}) ×ˢ {r_seam}) ×ˢ Metric.sphere (0 : Euc 2) 1
  have hScpt : IsCompact (S1s ∪ S2s ∪ S3s ∪ S4s ∪ S5s) := by
    have hs := isCompact_sphere (0 : Euc 2) 1
    exact (((((isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton).prod hs).union
      (((isCompact_singleton.prod isCompact_singleton).prod isCompact_Icc).prod hs)).union
      (((isCompact_Icc.prod isCompact_singleton).prod isCompact_singleton).prod hs)).union
      (((isCompact_singleton.prod isCompact_singleton).prod isCompact_Icc).prod hs) |>.union
      (((isCompact_Icc.prod isCompact_singleton).prod isCompact_singleton).prod hs)
  have hEq : s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam = g '' (S1s ∪ S2s ∪ S3s ∪ S4s ∪ S5s) := by
    ext z; constructor
    · rintro ⟨α, ψ, r_v, u, hu, rfl, hcase⟩
      refine ⟨(((α, ψ), r_v), u), ?_, by simp [g, s31cMerTubeChart4D_apply]⟩
      have hu' : u ∈ Metric.sphere (0 : Euc 2) 1 := mem_sphere_zero_iff_norm.mpr hu
      rcases hcase with ⟨hα, hψ, rfl⟩ | ⟨rfl, rfl, hr⟩ | ⟨hα, rfl, rfl⟩ | ⟨rfl, rfl, hr⟩ | ⟨hα, rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨hα, hψ⟩, rfl⟩, hu'⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨rfl, rfl⟩, hr⟩, hu'⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hα, rfl⟩, rfl⟩, hu'⟩))
      · exact Or.inl (Or.inr ⟨⟨⟨rfl, rfl⟩, hr⟩, hu'⟩)
      · exact Or.inr ⟨⟨⟨hα, rfl⟩, rfl⟩, hu'⟩
    · rintro ⟨⟨⟨⟨α, ψ⟩, r_v⟩, u⟩, hmem, rfl⟩
      rcases hmem with ((((⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩ | ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩) | ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩) |
        ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩) | ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩)
      · exact ⟨α, ψ, r_v, u, mem_sphere_zero_iff_norm.mp hu, by simp [g, s31cMerTubeChart4D_apply], Or.inl ⟨hα, hψ, hr⟩⟩
      · exact ⟨α, ψ, r_v, u, mem_sphere_zero_iff_norm.mp hu, by simp [g, s31cMerTubeChart4D_apply], Or.inr (Or.inl ⟨hα, hψ, hr⟩)⟩
      · exact ⟨α, ψ, r_v, u, mem_sphere_zero_iff_norm.mp hu, by simp [g, s31cMerTubeChart4D_apply], Or.inr (Or.inr (Or.inl ⟨hα, hψ, hr⟩))⟩
      · exact ⟨α, ψ, r_v, u, mem_sphere_zero_iff_norm.mp hu, by simp [g, s31cMerTubeChart4D_apply], Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, hψ, hr⟩)))⟩
      · exact ⟨α, ψ, r_v, u, mem_sphere_zero_iff_norm.mp hu, by simp [g, s31cMerTubeChart4D_apply], Or.inr (Or.inr (Or.inr (Or.inr ⟨hα, hψ, hr⟩)))⟩
  rw [hEq]
  exact hScpt.image hg_cont

lemma s31c_isCompact_seamDropClosedSet (isB : Bool) (r_lo r_hi : ℝ) :
    IsCompact (s31cMerTubeSeamDropClosedSet isB r_lo r_hi) := by
  let g : ℝ × Euc 2 → Euc4 := fun p =>
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], p.1 • p.2))
  have hg_cont : Continuous g :=
    (s31cMerTubeChart4D_contDiff isB).continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (continuous_fst.smul continuous_snd)))
  have hEq : s31cMerTubeSeamDropClosedSet isB r_lo r_hi =
      g '' (Set.Icc r_lo r_hi ×ˢ Metric.sphere (0 : Euc 2) 1) := by
    ext z; constructor
    · rintro ⟨r_v, u, hu, hlo, hhi, rfl⟩
      exact ⟨(r_v, u), ⟨⟨hlo, hhi⟩, mem_sphere_zero_iff_norm.mpr hu⟩, by simp [g, s31cMerTubeChart4D_apply]⟩
    · rintro ⟨⟨r_v, u⟩, ⟨⟨hlo, hhi⟩, hu⟩, rfl⟩
      exact ⟨r_v, u, mem_sphere_zero_iff_norm.mp hu, hlo, hhi, by simp [g, s31cMerTubeChart4D_apply]⟩
  rw [hEq]
  exact (isCompact_Icc.prod (isCompact_sphere (0 : Euc 2) 1)).image hg_cont

/-- Exact seam-disc image identity: `torusMap j (s31cMerTubeChart4D isB (α_seam, 0, v)) = F_base (u_seam, v)` for `‖v‖ ≤ 1`. -/
lemma s31c_seam_glue_at_alpha (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    (v : Euc 2) (hv : ‖v‖ ≤ 1) :
    let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    (S1.t k).torusMap j (s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))) =
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u_seam, v)) := by
  intro z_seam u_seam
  let q : attachingRegion :=
    ⟨(⟨z_seam.1, mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 z_seam).le⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_boundaryS1 z_seam)⟩
  have hgl := (S1.t k).hseam_glue j q
  have hsp : (S1.t k).seamParam j ⟨q.1.1.1, q.2⟩ = s31cMerTubeSeamPt isB := by
    change (S1.t k).seamParam j z_seam = s31cMerTubeSeamPt isB
    exact ((S1.t k).seamParam j).apply_symm_apply _
  rw [hsp] at hgl
  rw [s31cMerTubeChart4D_apply]
  exact hgl.symm

/-- The compact seam disc `F_base '' ({u_seam} × ClosedD2)` avoids own `exactNeckAndSlab Qv k`. -/
lemma s31c_seamDisc_disj_ownNeckSlab
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (z_seam : BoundaryS1) :
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)))
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  intro u_seam
  obtain ⟨Φ_own, e_own, heown0, _, _, hΦown_out, hΦown_neck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hu_dj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le,
      norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have hu_lt1 : ‖u_seam‖ ≤ 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ ≤ 1 := ((S1.C k).size_in (S1.δ k) j).le
  have hu_not_own : u_seam ∉ Metric.ball (own.x₀ k).1 (3 * own.δ₀ k) := fun h => by
    have h1 : ‖u_seam - (own.x₀ k).1‖ < 3 * own.δ₀ k := by simpa [Metric.mem_ball, dist_eq_norm] using h
    have htri := norm_add_le ((own.x₀ k).1 - u_seam) (u_seam - (S1.C k).u j)
    rw [sub_add_sub_cancel, norm_sub_rev ((own.x₀ k).1) u_seam, hu_dj] at htri
    linarith [own.hx₀_punc k j, ((S1.δ k).2 j).2, own.hδ₀_pos k]
  have hne_x0 : u_seam ≠ (own.x₀ k).1 := fun hEq =>
    hu_not_own (hEq ▸ Metric.mem_ball_self (by linarith [own.hδ₀_pos k]))
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ hneck
  have hΦ_id : Φ_own.toEquiv (euc2ProdToEuc4 (u_seam, v)) = euc2ProdToEuc4 (u_seam, v) :=
    hΦown_out u_seam v fun h => hu_not_own h.1
  rw [← hΦ_id] at hneck
  have hv_le : ‖v‖ ≤ 1 + 2 * e_own := (mem_closedBall_zero_iff.mp hv).trans (by linarith)
  exact hne_x0 ((hΦown_neck u_seam v hu_lt1 hv_le).mp hneck)

/-- Combined compact torus-avoidance set `Z_torus_avoid` for puncture `(x, j)` targeting `(k_y, j_y)`. -/
def s31cZTorusAvoid
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) : Set M :=
  let y := (Body.branch x).target j
  let t := s2bParBranchTorusIdx y
  (S1.t t.1).torusMap t.2.1 ''
    (s31cShellExitClosedSet y.2.1.isRight (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
      (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (Spec.δ_exit x j) ∪
     s31cMerTubeModelPath y.2.1.isRight (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j) ∪
     s31cMerTubeSeamDropClosedSet y.2.1.isRight 1 (Spec.r_seam x j))

set_option maxHeartbeats 800000 in
lemma s31c_zTorusAvoid_props
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (hBdry : S31CExitBdryInVinj Body Spec.toS31CSub25ConcreteShellBodySpec)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    IsClosed (s31cZTorusAvoid Body Spec x j) ∧
    (∀ m : Qv.Q.S.κ, Disjoint (s31cZTorusAvoid Body Spec x j)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ {Z : Set M} (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z t.1) (u v : Euc 2),
      u ∈ cdx25B_strictBase S1 t.1 → ‖v‖ ≤ 1 →
      ((S1.B.base t.1).F (S1.ρ t.1) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) ∉
        s31cZTorusAvoid Body Spec x j) := by
  intro t
  set y := (Body.branch x).target j
  set isB := y.2.1.isRight
  set k_y := t.1
  set j_y := t.2.1
  set z_seam : BoundaryS1 := ((S1.t k_y).seamParam j_y).symm (s31cMerTubeSeamPt isB)
  set u_seam : Euc 2 := (S1.C k_y).u j_y + (S1.δ k_y).1 j_y • z_seam.1
  have hR := Spec.hRadii x j
  have hDrop_cl_eq : s31cMerTubeSeamDropClosedSet isB 1 (Spec.r_seam x j) =
      s31cMerTubeSeamDropSet isB (Spec.r_seam x j) ∪
      {z : Euc4 | ∃ u : Euc 2, ‖u‖ = 1 ∧
        z = s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], u))} := by
    ext z; constructor
    · rintro ⟨r_v, u, hu, hlo, hhi, rfl⟩
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · right; exact ⟨u, hu, by rw [s31cMerTubeChart4D_apply, one_smul]⟩
      · left; exact ⟨r_v, u, hu, hgt, hhi, rfl⟩
    · rintro (⟨r_v, u, hu, hgt, hhi, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨r_v, u, hu, hgt.le, hhi, rfl⟩
      · exact ⟨1, u, hu, le_rfl, hR.2.2.1.le, by rw [s31cMerTubeChart4D_apply, one_smul]⟩
  have hDrop1_mem_mod : ∀ u : Euc 2, ‖u‖ = 1 →
      s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], u)) ∈
        modelPuncturedTorus4D := fun u hu => by
    rw [s31cMerTubeChart4D_apply]
    exact ⟨((s31cMerTubeSeamPt isB).1, ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩),
      ⟨le_of_eq (s31cMerTubeSeamPt isB).2.symm, trivial⟩, rfl⟩
  -- Containment in `(S1.t k_y).torusOpenDom j_y`:
  have hDom : (s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
      (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (Spec.δ_exit x j) ∪
     s31cMerTubeModelPath isB (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j) ∪
     s31cMerTubeSeamDropClosedSet isB 1 (Spec.r_seam x j)) ⊆ (S1.t k_y).torusOpenDom j_y := by
    rintro z ((hz | hz) | hz)
    · rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le] at hz
      rcases hz with hz | ⟨q, rfl⟩
      · exact Spec.hVinj_dom t (Spec.hExit_sub_Vinj x j hz)
      · exact Spec.hVinj_dom t (hBdry x j q)
    · exact Spec.hVinj_dom t (Spec.hPath_sub_Vinj x j hz)
    · rw [hDrop_cl_eq] at hz
      rcases hz with hz | ⟨u, hu, rfl⟩
      · exact Spec.hVinj_dom t (Spec.hSeamDrop_sub_Vinj x j hz)
      · exact (S1.t k_y).htor_dom j_y (hDrop1_mem_mod u hu)
  have hCpt : IsCompact (s31cShellExitClosedSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
      (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (Spec.δ_exit x j) ∪
     s31cMerTubeModelPath isB (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.r_gap x j) (Spec.r_cross x j) (Spec.r_seam x j) ∪
     s31cMerTubeSeamDropClosedSet isB 1 (Spec.r_seam x j)) :=
    ((s31c_isCompact_shellExitClosedSet _ _ _ _ _ _ _ _ hR.2.1).union
      (s31c_isCompact_merTubeModelPath _ _ _ _ _ _)).union
      (s31c_isCompact_seamDropClosedSet _ _ _)
  have hClosed : IsClosed (s31cZTorusAvoid Body Spec x j) :=
    (hCpt.image_of_continuousOn (((S1.t k_y).htor_cd j_y).continuousOn.mono hDom)).isClosed
  -- Seam disc inclusion in retained base:
  have hδj0 : 0 < (S1.δ k_y).1 j_y := (S1.C k_y).size_pos (S1.δ k_y) j_y
  have hu_dj : ‖u_seam - (S1.C k_y).u j_y‖ = (S1.δ k_y).1 j_y := by
    dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le,
      norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have hu_lt1 : ‖u_seam‖ < 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k_y).u j_y‖ + ‖(S1.δ k_y).1 j_y • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k_y).u j_y‖ + (S1.δ k_y).1 j_y := by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ < 1 := (S1.C k_y).size_in (S1.δ k_y) j_y
  have hu_ret : ∀ m : Fin (S1.C k_y).g, (S1.δ k_y).1 m ≤ ‖u_seam - (S1.C k_y).u m‖ := fun m => by
    by_cases hmj : m = j_y
    · rw [hmj, hu_dj]
    · have hg := (S1.C k_y).size_gap (S1.δ k_y) (Ne.symm hmj)
      have htri := norm_add_le ((S1.C k_y).u j_y - u_seam) (u_seam - (S1.C k_y).u m)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k_y).u j_y) u_seam, hu_dj] at htri; linarith
  have hSeamDisc_ret : (S1.B.base k_y).F (S1.ρ k_y) '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)) ⊆
      S1.B.swarmRetainedBase S1.ρ k_y := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let p_s : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p_s, ⟨p_s, hu_ret, rfl⟩, rfl⟩
  refine ⟨hClosed, ?_, ?_⟩
  · intro m
    rw [Set.disjoint_left]
    rintro pt ⟨z, ((hz | hz) | hz), rfl⟩ hcore
    · rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le] at hz
      rcases hz with hz | ⟨q, rfl⟩
      · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inl hz, rfl⟩
          (Or.inr (Set.mem_iUnion.mpr ⟨m, hcore⟩))
      · have hbB_mem : (S1.t k_y).torusMap j_y (s2bShellPinched isB (Spec.τ_star x j) (Spec.φ_star x j)
            (Spec.s_star x j) (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (torusBasisBMap q)) ∈
            ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv := by
          rw [← Spec.hbB_shell x j q]
          exact Set.mem_iUnion.mpr ⟨x, s31c_bB_range_subset_bodyEnv Body x j ⟨q, rfl⟩⟩
        exact Set.disjoint_left.mp (Spec.hBody_clear_exact m) hbB_mem hcore
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, rfl⟩
        (Or.inr (Set.mem_iUnion.mpr ⟨m, hcore⟩))
    · rw [hDrop_cl_eq] at hz
      rcases hz with hz | ⟨u, hu, rfl⟩
      · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, rfl⟩
          (Or.inr (Set.mem_iUnion.mpr ⟨m, hcore⟩))
      · rw [s31c_seam_glue_at_alpha k_y j_y isB u hu.le] at hcore
        have hmem_disc : (S1.B.base k_y).F (S1.ρ k_y) (euc2ProdToEuc4 (u_seam, u)) ∈
            (S1.B.base k_y).F (S1.ρ k_y) '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)) :=
          ⟨_, ⟨(u_seam, u), ⟨rfl, mem_closedBall_zero_iff.mpr hu.le⟩, rfl⟩, rfl⟩
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hcore
        rcases hcore with hNS | ⟨w, _, hw⟩
        · by_cases hmk : m = k_y
          · subst hmk
            exact Set.disjoint_left.mp (s31c_seamDisc_disj_ownNeckSlab own hOwn k_y j_y z_seam) hmem_disc hNS
          · exact Set.disjoint_left.mp (hRetNS m k_y hmk) (hSeamDisc_ret hmem_disc) hNS
        · exact Set.disjoint_left.mp (sep.hM1_clear_retBase m k_y) (hSeamDisc_ret hmem_disc) (Or.inr ⟨w, hw⟩)
  · intro Z Sph u v hu hv hmem
    have hu' := cdx25B_straightening_strict Sph hu.1 hu.2 (v := v)
    change (S1.B.base k_y).F (S1.ρ k_y) (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _ at hmem
    rw [cdx25B_normal_preserving_apply Sph.Φ_str Sph.hΦ_snd] at hmem
    set u' := euc4FstCLM (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))
    let p_ret : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'.1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hRet : (S1.B.base k_y).F (S1.ρ k_y) (euc2ProdToEuc4 (u', v)) ∈ S1.B.swarmRetainedBase S1.ρ k_y :=
      ⟨handleToEuc4 p_ret, ⟨p_ret, fun m => (hu'.2 m).le, rfl⟩, rfl⟩
    have hT : (S1.B.base k_y).F (S1.ρ k_y) (euc2ProdToEuc4 (u', v)) ∈ (S1.T k_y).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inl hRet
    rcases hmem with ⟨z, ((hz | hz) | hz), hEq⟩
    · rw [s31c_shellExitClosedSet_eq _ _ _ _ _ _ _ _ _ hR.1.le] at hz
      rcases hz with hz | ⟨q, rfl⟩
      · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inl hz, hEq⟩
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
      · have hbB_mem : (S1.B.base k_y).F (S1.ρ k_y) (euc2ProdToEuc4 (u', v)) ∈
            ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv := by
          rw [← hEq, ← Spec.hbB_shell x j q]
          exact Set.mem_iUnion.mpr ⟨x, s31c_bB_range_subset_bodyEnv Body x j ⟨q, rfl⟩⟩
        exact Set.disjoint_left.mp (Spec.hBody_disj_retBase k_y) hbB_mem hRet
    · exact Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨z, Or.inr hz, hEq⟩
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
    · rw [hDrop_cl_eq] at hz
      rcases hz with hz | ⟨u₁, hu₁, rfl⟩
      · exact Set.disjoint_left.mp (Spec.hSeamDrop_disj_obs x j) ⟨z, hz, hEq⟩
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k_y, hT⟩))))
      · rw [s31c_seam_glue_at_alpha k_y j_y isB u₁ hu₁.le] at hEq
        let p_s : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩,
          ⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩)
        have hp_eq := ((S1.B.base k_y).chartOK (S1.ρ k_y)).2.2.2.2.1
          ⟨p_s, hu_ret, rfl⟩ ⟨p_ret, fun m => (hu'.2 m).le, rfl⟩ hEq
        have hu_eq : u_seam = u' := by
          simpa only [handleToEuc4, s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM hp_eq
        have hu'_j : (S1.δ k_y).1 j_y < ‖u' - (S1.C k_y).u j_y‖ := hu'.2 j_y
        rw [← hu_eq, hu_dj] at hu'_j
        exact lt_irrefl _ hu'_j

/-- **Torus-Clear Punctured Dual Sphere (`s31c_build_torusClear_sphereV2`)**:
Builds `Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k_y` via
`cdx25B2_rawSphere_exists` + `cdx25B2_v2_from_raw_and_stereo` on `Z_body ∪ s31cZTorusAvoid`,
simultaneously clearing `s31cZTorusAvoid` from BOTH `Set.range Sph.D_sph.disc.framing` AND
`F_str '' cdx25B_turnArrival Sph`! -/
theorem s31c_build_torusClear_sphereV2
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body)
    (hBdry : S31CExitBdryInVinj Body Spec.toS31CSub25ConcreteShellBodySpec)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body t.1,
      Disjoint (Set.range Sph.D_sph.disc.framing) (s31cZTorusAvoid Body Spec x j) ∧
      Disjoint (((S1.B.base t.1).F (S1.ρ t.1) ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph)
        (s31cZTorusAvoid Body Spec x j) ∧
      Disjoint (((S1.B.base t.1).F (S1.ρ t.1) ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph)
        (s31sLocalFillClosedBalls S1) := by
  intro t Z_body
  obtain ⟨hZtor_cl, hZtor_exact, _⟩ := s31c_zTorusAvoid_props Body Spec hBdry own hOwn hRetNS x j
  let Z_avoid : Set M := Z_body ∪ (s31cZTorusAvoid Body Spec x j ∪ s31sLocalFillClosedBalls S1)
  have hZavoid_cl : IsClosed Z_avoid :=
    Spec.hBody_union_cl.union (hZtor_cl.union (s31sLocalFillClosedBalls_isClosed S1))
  have hZavoid_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_avoid (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    fun m => (Spec.hBody_clear_exact m).union_left ((hZtor_exact m).union_left
      (disjoint_iUnion_left.mpr fun l => disjoint_iUnion_left.mpr fun j' =>
        disjoint_iUnion_left.mpr fun hnot =>
          (sep.hM1_clear_localFill_closed m l j' hnot).mono_right Set.subset_union_right))
  obtain ⟨L⟩ := cdx25B2_rawSphere_exists η_fill Qv hLift hFull outCaps own S1 hOwn hRetNS sep
    Z_avoid hZavoid_cl hZavoid_exact t.1
  obtain ⟨S_prof⟩ := cdx25B2_stereo_profile_piece L.hε_pos L.hε_lt L.hr₀_pos L.hr₀_lt L.γ_punc
    L.hγ_cd L.hγ_sphere L.hγ_0 L.hγ_neck L.hγ_inj L.hγ_imm
  obtain ⟨T⟩ := cdx25B2_stereo_charts_of_profile L.hε_pos L.hγ_cd S_prof
  obtain ⟨Sph0⟩ := cdx25B2_v2_from_raw_and_stereo hZavoid_cl L T
  let Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body t.1 := {
    toS31CSub25PuncturedDualSphere := {
      x_hit := Sph0.x_hit, hx_inner := Sph0.hx_inner, hx_ret := Sph0.hx_ret,
      Φ_str := Sph0.Φ_str, hΦ_snd := Sph0.hΦ_snd, r_str_box := Sph0.r_str_box,
      hr_str_pos := Sph0.hr_str_pos, hΦ_fix_out := Sph0.hΦ_fix_out, hBox_ret := Sph0.hBox_ret,
      ρ_punc := Sph0.ρ_punc, ε_punc := Sph0.ε_punc, hρ_pos := Sph0.hρ_pos,
      hρ_lt_box := Sph0.hρ_lt_box, hε_pos := Sph0.hε_pos, hε_lt := Sph0.hε_lt,
      hFstr_open_dom := Sph0.hFstr_open_dom, b_punc := Sph0.b_punc, hb_punc_eq := Sph0.hb_punc_eq,
      D_sph := Sph0.D_sph, hOpen_disj_innerShell := Sph0.hOpen_disj_innerShell, hFin := Sph0.hFin,
      hFraming_sub := Sph0.hFraming_sub, hFraming_disj_stage1 := Sph0.hFraming_disj_stage1,
      hFraming_disj_body := Sph0.hFraming_disj_body.mono_right subset_union_left,
      hFraming_disj_localFill := Sph0.hFraming_disj_localFill,
      hFraming_disj_collar := Sph0.hFraming_disj_collar,
      hCore_clear_capBdy := Sph0.hCore_clear_capBdy,
      hCore_clear_neckSlab := Sph0.hCore_clear_neckSlab,
      hHit_inner := Sph0.hHit_inner, hHit_transv := Sph0.hHit_transv, hPair := Sph0.hPair },
    hCollar_inj := Sph0.hCollar_inj, hCore_half_disj := Sph0.hCore_half_disj,
    hArr_sub_cball := Sph0.hArr_sub_cball,
    hArr_disj_obs := Sph0.hArr_disj_obs.mono_right (by
      rintro q (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h6),
    hNeck_avoid_x_hit := Sph0.hNeck_avoid_x_hit }
  refine ⟨Sph, Sph0.hFraming_disj_body.mono_right (subset_union_left.trans subset_union_right),
    Sph0.hArr_disj_obs.mono_right (fun q hq =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hq))))))),
    Sph0.hArr_disj_obs.mono_right (fun q hq =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hq)))))))⟩

end TorusAvoidAndSphere

section SeamClearBaseTurnAndCone

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

private lemma s31c_euc2ProdToEuc4_norm_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq := v0_euc4_norm_sq_split (euc2ProdToEuc4 (u, v))
  simp only [s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod] at hsq
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

set_option maxHeartbeats 1500000 in
/-- **Seam-Disc Fixed-Obstacle & Own-Neck Clearance (`s31c_seamDisc_clear_allFixed`)**:
Produces `(r_fix, ε_fix)` so that `F_base '' (closedBall u_seam r_fix × closedBall 0 (1 + ε_fix))`
lies inside `V_F ∩ W` and avoids all fixed closed obstacles, `cdx25B_allLocalAndCollar S1 k`,
foreign Stage-1 thickenings, other own tori `m ≠ j`, any closed `Z_extra_seam` disjoint from the
seam disc, `closedBall Sph.x_hit.1 Sph.r_str_box`, and own `exactNeckAndSlab Qv k` (on `‖u‖ ≤ 1`). -/
theorem s31c_seamDisc_clear_allFixed
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (j : Fin (S1.C k).g) (hPar : S1.isParTorus k j) (z_seam : BoundaryS1)
    {V_F : Set Euc4} (hVF_open : IsOpen V_F)
    (hVF_ret : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ
      Metric.closedBall (0 : Euc 2) 1) ⊆ V_F)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    {Z_extra_seam : Set M} (hZext_cl : IsClosed Z_extra_seam)
    (hZext_disj : Disjoint ((S1.B.base k).F (S1.ρ k) ''
      (euc2ProdToEuc4 '' ({(S1.C k).u j + (S1.δ k).1 j • z_seam.1} ×ˢ ClosedD2))) Z_extra_seam) :
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    ∃ (r_fix ε_fix : ℝ), 0 < r_fix ∧ 0 < ε_fix ∧ ε_fix ≤ Sph.ε_punc ∧
      Disjoint (Metric.closedBall u_seam r_fix) (Metric.closedBall Sph.x_hit.1 Sph.r_str_box) ∧
      (∀ u ∈ Metric.closedBall u_seam r_fix, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_fix),
        let pt := F_base (euc2ProdToEuc4 (u, v))
        euc2ProdToEuc4 (u, v) ∈ V_F ∧
        pt ∈ W ∧
        pt ∉ cdx25B_baseAnnulusFixedObs Body k ∧
        pt ∉ cdx25B_allLocalAndCollar S1 k ∧
        (∀ l : Qv.Q.S.κ, l ≠ k → pt ∉ (S1.T l).stage.toThickened.thickening) ∧
        (∀ m : Fin (S1.C k).g, m ≠ j → pt ∉ (S1.t k).torusMap m '' modelPuncturedTorus4D) ∧
        pt ∉ Z_extra_seam ∧
        (‖u‖ ≤ 1 → pt ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) := by
  classical
  intro u_seam F_base
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hu_dj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp only [u_seam]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have hu_lt1 : ‖u_seam‖ < 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ < 1 := (S1.C k).size_in (S1.δ k) j
  have hu_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u_seam - (S1.C k).u m‖ := fun m => by
    by_cases hmj : m = j
    · rw [hmj, hu_dj]
    · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hmj)
      have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam, hu_dj] at htri; linarith
  have hu_gt_ne : ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u_seam - (S1.C k).u m‖ := fun m hmj => by
    have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hmj)
    have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
    rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam, hu_dj] at htri; linarith
  let K_seam : Set Euc4 := euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)
  have hKseam_ret : F_base '' K_seam ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let p_s : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p_s, ⟨p_s, hu_ret, rfl⟩, rfl⟩
  have hKseam_tor : F_base '' K_seam ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let q : attachingRegion := ⟨(⟨z_seam.1, mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 z_seam).le⟩, ⟨v, hv⟩),
      mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_boundaryS1 z_seam)⟩
    have hglue := (S1.t k).hseam_glue j q
    refine ⟨torusThickMap ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1.1.1
      ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1,
      ⟨(((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1, q.1.2),
        ⟨le_of_eq ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).2.symm, trivial⟩, rfl⟩, hglue.symm⟩
  let Z_forT : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C k).g // m ≠ j}, (S1.t k).torusMap m.1 '' modelPuncturedTorus4D
  have hZforT_cl : IsClosed Z_forT := by
    have hlf : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ≠ k} => (S1.T l.1).stage.toThickened.thickening) :=
      (extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective
    exact hlf.isClosed_iUnion fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have hZothTor_cl : IsClosed Z_othTor :=
    isClosed_iUnion_of_finite fun m =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd m.1).continuousOn.mono ((S1.t k).htor_dom m.1))).isClosed
  let Z_all : Set M := cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ ∪ cdx25B_allLocalAndCollar S1 k ∪
    Z_forT ∪ Z_othTor ∪ Z_extra_seam
  have hZall_cl : IsClosed Z_all :=
    (((((cdx25B_baseAnnulusFixedObs_closed Body k hFull).union hW.isClosed_compl).union
      (cdx25B_allLocalAndCollar_closed S1 k)).union hZforT_cl).union hZothTor_cl).union hZext_cl
  have hKseam_disj_Zall : Disjoint (F_base '' K_seam) Z_all := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ((cdx25B_baseAnnulusFixedObs_clear Body k hRetNS).mono_left hKseam_ret)
      (Set.disjoint_left.mpr fun _ hx hy => hy (hRoom (hKseam_ret hx)))) ?_) ?_) ?_) hZext_disj
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ hmem
      let p : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
      have hRet : F_base (euc2ProdToEuc4 (u_seam, v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
        ⟨handleToEuc4 p, ⟨p, hu_ret, rfl⟩, rfl⟩
      have hT : F_base (euc2ProdToEuc4 (u_seam, v)) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inl hRet
      rcases hmem with hloc | hcol
      · obtain ⟨l, hl'⟩ := mem_iUnion.mp hloc
        obtain ⟨⟨m, hlm⟩, hz⟩ := mem_iUnion.mp hl'
        by_cases hlk : l = k
        · subst l
          have hmj : m ≠ j := fun hEq => hlm (hEq ▸ hPar)
          rcases hz with ⟨_, ⟨q, hq, rfl⟩, he⟩
          by_cases ht : ‖(q.1 : Euc 2) - (S1.C k).u m‖ < (S1.δ k).1 m
          · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret k m hlm) ⟨handleToEuc4 q, ⟨q, ht, rfl⟩, he⟩ hRet
          · have heq : ‖(q.1 : Euc 2) - (S1.C k).u m‖ = (S1.δ k).1 m := le_antisymm hq (not_lt.mp ht)
            have hqret : ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(q.1 : Euc 2) - (S1.C k).u i‖ := fun i => by
              by_cases him : i = m
              · rw [him, heq]
              · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm him)
                have htri := norm_add_le ((S1.C k).u m - q.1.1) (q.1.1 - (S1.C k).u i)
                rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u m) q.1.1, heq] at htri; linarith
            have hpq := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1 ⟨q, hqret, rfl⟩ ⟨p, hu_ret, rfl⟩ he
            have hq_u : (q.1 : Euc 2) = u_seam := by simpa only [handleToEuc4, s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM hpq
            rw [hq_u] at heq; exact (ne_of_gt (hu_gt_ne m hmj)) heq
        · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 l m k hlm (Ne.symm hlk)) hz hT
      · rcases hcol with hOwnC | hForC
        · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p hu_lt1) hOwnC
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hForC
          exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 l.1 (Ne.symm l.2) p) hl
    · exact disjoint_iUnion_right.mpr fun l =>
        (S1.stage1_pw l.2.symm).mono_left (hKseam_ret.trans (by dsimp only; rw [S1.stage1_thickening_eq]; exact subset_union_left))
    · exact disjoint_iUnion_right.mpr fun m => ((S1.t k).htor_pw m.2.symm).mono_left hKseam_tor
  have hOK := (S1.B.base k).chartOK (S1.ρ k)
  let Ω_Z : Set Euc4 := V_F ∩ ((S1.B.base k).UF (S1.ρ k) ∩ F_base ⁻¹' Z_allᶜ)
  have hΩZ_open : IsOpen Ω_Z :=
    hVF_open.inter (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hZall_cl.isOpen_compl)
  have hKseam_sub_Ω : K_seam ⊆ Ω_Z := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    let p : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨hVF_ret ⟨(u_seam, v), ⟨⟨hu_lt1.le, hu_ret⟩, hv⟩, rfl⟩,
      hOK.2.2.2.1 ⟨p, hu_ret, rfl⟩,
      fun hz => Set.disjoint_left.mp hKseam_disj_Zall ⟨_, ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩, rfl⟩ hz⟩
  have hKseam_cpt : IsCompact K_seam :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ_Z, hρZ0, hρZ_sub⟩ := hKseam_cpt.exists_thickening_subset_open hΩZ_open hKseam_sub_Ω
  obtain ⟨Φ_own, e_own, heown0, _, _, hΦown_out, hΦown_neck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hu_not_box : u_seam ∉ Metric.closedBall Sph.x_hit.1 Sph.r_str_box := fun h =>
    ne_of_gt ((Sph.hBox_ret u_seam h).2 j) hu_dj
  obtain ⟨r_box, hrbox0, hrbox_disj⟩ := Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl u_seam hu_not_box
  have hu_not_own : u_seam ∉ Metric.closedBall (own.x₀ k).1 (3 * own.δ₀ k) := fun h => by
    have h1 : ‖u_seam - (own.x₀ k).1‖ ≤ 3 * own.δ₀ k := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have htri := norm_add_le ((own.x₀ k).1 - u_seam) (u_seam - (S1.C k).u j)
    rw [sub_add_sub_cancel, norm_sub_rev ((own.x₀ k).1) u_seam, hu_dj] at htri
    linarith [own.hx₀_punc k j, ((S1.δ k).2 j).2, own.hδ₀_pos k]
  obtain ⟨r_own, hrown0, hrown_disj⟩ := Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl u_seam hu_not_own
  let r_fix : ℝ := min (ρ_Z / 4) (min (r_box / 2) (r_own / 2))
  let ε_fix : ℝ := min (ρ_Z / 4) (min Sph.ε_punc e_own)
  have hrfix0 : 0 < r_fix := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεfix0 : 0 < ε_fix := lt_min (by positivity) (lt_min Sph.hε_pos heown0)
  refine ⟨r_fix, ε_fix, hrfix0, hεfix0, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · rw [Set.disjoint_left]; intro u hu
    exact hrbox_disj (Metric.closedBall_subset_ball (by have : r_fix ≤ r_box / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith) hu)
  · intro u hu v hv
    let v_p : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hvp : v_p ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_p]; split_ifs with hle
      · exact hle
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp hle]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv : ‖v - v_p‖ ≤ ε_fix := by
      dsimp only [v_p]; split_ifs with hle
      · rw [sub_self, norm_zero]; exact hεfix0.le
      · have hgt : 1 < ‖v‖ := not_le.mp hle
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)), sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith)]
        linarith [mem_closedBall_zero_iff.mp hv]
    have hmem_Ω : euc2ProdToEuc4 (u, v) ∈ Ω_Z := by
      refine hρZ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_seam, v_p), ⟨(u_seam, v_p), ⟨rfl, hvp⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v_p) = euc2ProdToEuc4 (u - u_seam, v - v_p) by
        change euc2ProdToEuc4CLM (u, v) - euc2ProdToEuc4CLM (u_seam, v_p) = euc2ProdToEuc4CLM (u - u_seam, v - v_p)
        rw [← map_sub]; rfl]
      have h1 : r_fix ≤ ρ_Z / 4 := min_le_left _ _
      have h2 : ε_fix ≤ ρ_Z / 4 := min_le_left _ _
      calc ‖euc2ProdToEuc4 (u - u_seam, v - v_p)‖ ≤ ‖u - u_seam‖ + ‖v - v_p‖ := s31c_euc2ProdToEuc4_norm_le _ _
        _ ≤ r_fix + ε_fix := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hdv
        _ < ρ_Z := by linarith
    have hnotZ : F_base (euc2ProdToEuc4 (u, v)) ∉ Z_all := hmem_Ω.2.2
    refine ⟨hmem_Ω.1,
      by by_contra h; exact hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
      fun h => hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      fun h => hnotZ (Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun l hl h => hnotZ (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩)))),
      fun m hm h => hnotZ (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hm⟩, h⟩))),
      fun h => hnotZ (Or.inr h), fun hu1 => ?_⟩
    have hu_out_own : u ∉ Metric.closedBall (own.x₀ k).1 (3 * own.δ₀ k) :=
      hrown_disj (Metric.closedBall_subset_ball (by have : r_fix ≤ r_own / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith) hu)
    have hΦ_id : Φ_own.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) :=
      hΦown_out u v fun h => hu_out_own (Metric.ball_subset_closedBall h.1)
    have hne_x0 : u ≠ (own.x₀ k).1 := fun hEq =>
      hu_out_own (hEq ▸ mem_closedBall_self (by linarith [own.hδ₀_pos k]))
    rw [← hΦ_id]
    intro hneck
    have hv_e : ‖v‖ ≤ 1 + 2 * e_own := by
      have hε_own : ε_fix ≤ e_own := (min_le_right _ _).trans (min_le_right _ _)
      exact (mem_closedBall_zero_iff.mp hv).trans (by linarith)
    exact hne_x0 ((hΦown_neck u v hu1 hv_e).mp hneck)

set_option maxHeartbeats 1800000 in
/-- **Cusp- & Torus-Clear Turn-Ready Base Chart (`s31c_baseTurnReady_cuspAndTorusClear`)**:
Invokes `cdx25B_exactCore_clear_base_annulus_of_strict_patch` with
`Zextra := cdx25B_allLocalAndCollar S1 k ∪ Z_hi ∪ Z_cusp ∪ Z_tor_extra`, delivering `(Sph', A)`
with `A.Valid`, `A.R < 1 + ε_cap`, `C_cusp * (A.R - A.e_band - 1)^2 < A.t`, `A.Frel '' turnBand`
disjoint from `Z_tor_extra`, AND `A.Frel '' turnArrival Sph' ⊆ F_str '' turnArrival Sph`! -/
theorem s31c_baseTurnReady_cuspAndTorusClear
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (j : Fin (S1.C k).g) (z_seam : BoundaryS1)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W)
    {Z_tor_extra : Set M} (hZtor_cl : IsClosed Z_tor_extra)
    (hZtor_strict : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1 →
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) ∉ Z_tor_extra)
    {T_base ε_cap r_cusp C_cusp : ℝ}
    (hTbase0 : 0 < T_base) (hTbase_le : T_base ≤ r_cusp)
    (hεcap0 : 0 < ε_cap) (hεcap_lt : ε_cap < Sph.ε_punc)
    (_hrcusp0 : 0 < r_cusp) (hCcusp0 : 0 < C_cusp)
    (hBox_disj : Disjoint (Metric.closedBall ((S1.C k).u j + (S1.δ k).1 j • z_seam.1) r_cusp)
      (Metric.closedBall Sph.x_hit.1 Sph.r_str_box)) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k,
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      ∃ A : Cdx25BTurnReadyChart M,
        A.Valid Body k Sph' j z_seam T_base W ∧
        A.R < 1 + ε_cap ∧
        C_cusp * (A.R - A.e_band - 1) ^ 2 < A.t ∧
        (∀ q : Euc4, euc4SndCLM (A.H.toEquiv q) = euc4SndCLM q) ∧
        (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k → A.H.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
        (∀ p : Euc 2, |p 0| ≤ 1 / 4 + A.d → |p 1 - A.y| ≤ A.d → A.Ψ.toEquiv p ∈ cdx25B_strictBase S1 k) ∧
        Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) Z_tor_extra ∧
        A.Frel '' cdx25B_turnArrival Sph' ⊆
          ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph := by
  classical
  let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
  let F_str : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
  obtain ⟨U_ret, _, hUret_sub, hFstr_cd, _, hFstr_inj⟩ := Sph.hFstr_open_dom
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖}
  have hAret_cl : IsClosed A_ret := by
    rw [show A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} by ext u; simp [A_ret]]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_hi : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ {v : Euc 2 | 1 + ε_cap ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * Sph.ε_punc})
  let K_cusp_2 : Set (Euc 2 × Euc 2) :=
    (A_ret ∩ Metric.closedBall u_seam r_cusp) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc) ∩
      {p : Euc 2 × Euc 2 | 1 ≤ ‖p.2‖ ∧ ‖p.1 - u_seam‖ ≤ C_cusp * (‖p.2‖ - 1) ^ 2}
  let K_cusp : Set Euc4 := euc2ProdToEuc4 '' K_cusp_2
  have hKhi_sub : K_hi ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact hUret_sub ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hKcusp_sub : K_cusp ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨⟨hu, _⟩, hv⟩, _⟩, rfl⟩; exact hUret_sub ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have hZhi_cl : IsClosed (F_str '' K_hi) := by
    have hV_cpt : IsCompact {v : Euc 2 | 1 + ε_cap ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * Sph.ε_punc} :=
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ hv => mem_closedBall_zero_iff.mpr hv.2
    exact ((hAret_cpt.prod hV_cpt).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono hKhi_sub) |>.isClosed
  have hZcusp_cl : IsClosed (F_str '' K_cusp) := by
    have hC_cpt : IsCompact K_cusp_2 :=
      ((hAret_cpt.inter_right isClosed_closedBall).prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc))).of_isClosed_subset
        (((hAret_cl.inter isClosed_closedBall).prod isClosed_closedBall).inter
          ((isClosed_le continuous_const continuous_snd.norm).inter
            (isClosed_le (continuous_fst.sub continuous_const).norm
              (continuous_const.mul ((continuous_snd.norm.sub continuous_const).pow 2)))))
        inter_subset_left
    exact ((hC_cpt.image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono hKcusp_sub)).isClosed
  let Zextra : Set M := cdx25B_allLocalAndCollar S1 k ∪ ((F_str '' K_hi ∪ F_str '' K_cusp) ∪ Z_tor_extra)
  have hZextra_cl : IsClosed Zextra :=
    (cdx25B_allLocalAndCollar_closed S1 k).union ((hZhi_cl.union hZcusp_cl).union hZtor_cl)
  have hZextra_clear : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1 → F_str (euc2ProdToEuc4 (u, v)) ∉ Zextra := fun u v hu hv => by
    have huv_U : euc2ProdToEuc4 (u, v) ∈ U_ret :=
      hUret_sub ⟨(u, v), ⟨⟨hu.1.le, fun m => (hu.2 m).le⟩, mem_closedBall_zero_iff.mpr (by linarith [Sph.hε_pos])⟩, rfl⟩
    rintro (hloc | ((⟨_, ⟨⟨u', v'⟩, ⟨hu', hv1, hv2⟩, rfl⟩, hEq⟩ | ⟨_, ⟨⟨u', v'⟩, ⟨⟨⟨hu', _⟩, hv'⟩, hv1, hcusp⟩, rfl⟩, hEq⟩) | htor))
    · exact cdx25B_straightened_strict_clear_localAndCollar hCL Sph.toS31CSub25PuncturedDualSphere u v hu hv hloc
    · have heq := hFstr_inj (hUret_sub ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩) huv_U hEq
      have hv_eq : v' = v := by simpa only [s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM heq
      rw [hv_eq] at hv1; linarith
    · have heq := hFstr_inj (hUret_sub ⟨(u', v'), ⟨hu', hv'⟩, rfl⟩) huv_U hEq
      have hu_eq : u' = u := by simpa only [s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM heq
      have hv_eq : v' = v := by simpa only [s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM heq
      rw [hu_eq, hv_eq] at hv1 hcusp
      have hv_one : ‖v‖ = 1 := le_antisymm hv hv1
      rw [hv_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hcusp
      have hu_s : u = u_seam := sub_eq_zero.mp (norm_le_zero_iff.mp hcusp)
      have hdj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
        dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
          norm_eq_one_of_boundaryS1 z_seam, mul_one]
      have hu_j := hu.2 j
      rw [hu_s, hdj] at hu_j; exact lt_irrefl _ hu_j
    · exact hZtor_strict u v hu hv htor
  obtain ⟨H, t, R, U, F, ht0, htT, hR1, _, _, _, _, _, _, hHsnd, hHfix,
    ⟨δB, hδB, hGermB⟩, hGermA, hIn, _, _, _, _, hDisjExtra, _,
    ⟨Ψ, y, d, _, hd, _, hΨa, hΨb, _, ⟨e_band, he_band, hRlo, hRhi_b, hBand⟩⟩⟩ :=
    cdx25B_exactCore_clear_base_annulus_of_strict_patch Body k Sph hFull own hOwn hRetNS j z_seam hTbase0
      hZextra_cl hZextra_clear hW hRoom hSmall
  obtain ⟨Sph', hx, hΦ, hε, hρ, hcore, hmap, hRange, hOpen⟩ :=
    cdx25B_sphere_puncture_in_germ Sph (lt_min hδB Sph.hρ_pos)
  have hρ_lt_δB : Sph'.ρ_punc < δB := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ_le_Sph : Sph'.ρ_punc ≤ Sph.ρ_punc := (lt_of_lt_of_le hρ (min_le_right _ _)).le
  have hArrEq (u v : Euc 2) (hu : u ∈ Metric.closedBall Sph'.x_hit.1 Sph'.ρ_punc) :
      H.toEquiv (euc2ProdToEuc4 (u, v)) = Sph'.Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) := by
    rw [hΦ]; apply hGermB; rw [← hx]; exact Metric.closedBall_subset_ball hρ_lt_δB hu
  obtain ⟨V, hV, hVdom, hVcd, hVbij, hVinj⟩ :=
    cdx25B_relative_chart_regular Sph'.toS31CSub25PuncturedDualSphere H hHsnd hHfix
  have hBandDom : cdx25B_turnBand Ψ y d R e_band ⊆ V := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩
    refine hVdom ⟨(Ψ.toEquiv p, v), ⟨(hBand p hp hq v hv.1 hv.2).1, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    rw [hε]; linarith [Sph.hε_pos, hv.2]
  have hArrDom : cdx25B_turnArrival Sph' ⊆ V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hVdom ⟨(u, v), ⟨Sph'.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu),
      mem_closedBall_zero_iff.mpr (by linarith [Sph'.hε_pos, hv.2])⟩, rfl⟩
  have hArrImg : ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) '' cdx25B_turnArrival Sph' ⊆
      ((S1.B.base k).F (S1.ρ k) ∘ Sph'.Φ_str.toEquiv) '' cdx25B_turnArrival Sph' := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, congrArg ((S1.B.base k).F (S1.ρ k)) (hArrEq u v hu).symm⟩
  have hArrImg0 : ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) '' cdx25B_turnArrival Sph' ⊆
      F_str '' cdx25B_turnArrival Sph := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩ := hArrImg ⟨q, hq, rfl⟩
    refine ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [hx] at hu; exact Metric.closedBall_subset_closedBall hρ_le_Sph hu
    · rw [hε] at hv; exact hv
    · simpa only [F_str, Function.comp_apply, hΦ] using hEq
  let A : Cdx25BTurnReadyChart M :=
    { H := H, Frel := (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv, Ψ := Ψ, t := t, y := y, d := d, R := R, e_band := e_band, U := V }
  have hA : A.Valid Body k Sph' j z_seam T_base W := by
    refine ⟨rfl, ht0, htT, hd, he_band, hRlo, hε.symm ▸ hRhi_b, hΨa, hx.symm ▸ hΨb,
      hGermA, hArrEq, hV, union_subset hBandDom hArrDom, hVcd, hVbij, hVinj, ?_, ?_, ?_,
      Sph'.hArr_disj_obs.mono_left hArrImg⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩, rfl⟩ hb
      exact (hBand p hp hq v hv.1 hv.2).2.1 (by rcases hb with (((h1 | h2) | h3) | h4)
                                                · exact Or.inl (Or.inl (Or.inl h1))
                                                · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
                                                · exact Or.inl (Or.inr h3)
                                                · exact Or.inr h4)
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩, rfl⟩ hb
      exact (hBand p hp hq v hv.1 hv.2).2.2 (hOpen hb)
    · apply Sph'.hOpen_disj_innerShell.symm.mono_left
      exact hArrImg.trans (Set.image_mono (Set.image_mono (Set.prod_mono
        (fun u hu => ⟨(Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu)).1.le,
          fun m => ((Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu)).2 m).le⟩)
        Subset.rfl)))
  -- Evaluate `hDisjExtra` at `a_seam := u_seam + t • z_seam.1` and `v := R • e0`:
  let a_seam := (S1.C k).u j + ((S1.δ k).1 j + t) • z_seam.1
  have ha_eq : a_seam = u_seam + t • z_seam.1 := by dsimp only [a_seam, u_seam]; rw [add_smul]; abel
  have ha_dist : ‖a_seam - u_seam‖ = t := by
    rw [ha_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have ha_rcusp : a_seam ∈ Metric.closedBall u_seam r_cusp := by
    rw [Metric.mem_closedBall, dist_eq_norm, ha_dist]; linarith
  have ha_out_box : a_seam ∉ Metric.ball Sph.x_hit.1 Sph.r_str_box := fun h =>
    Set.disjoint_left.mp hBox_disj ha_rcusp (Metric.ball_subset_closedBall h)
  have hΦstr_a : ∀ v : Euc 2, Sph.Φ_str.toEquiv (euc2ProdToEuc4 (a_seam, v)) = euc2ProdToEuc4 (a_seam, v) :=
    fun v => Sph.hΦ_fix_out a_seam v ha_out_box
  let e0 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], mem_sphere_zero_iff_norm.mpr (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp)⟩
  have hF_in_ann : F (euc2ProdToEuc4 (e0.1, 0)) ∈ F '' cdx25B_annulus :=
    ⟨euc2ProdToEuc4 (e0.1, 0), ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 e0],
      by simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 e0]; norm_num,
      by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩
  have ha_in_Aret : a_seam ∈ A_ret := by
    have hstr := (hBand (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) (by simp; linarith) (by simp; linarith)
      (R • e0.1) (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 e0, mul_one]; linarith)
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 e0, mul_one]; linarith)).1
    rw [hΨa] at hstr
    exact ⟨hstr.1.le, fun m => (hstr.2 m).le⟩
  have hRe0_norm : ‖R • e0.1‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 e0, mul_one]
  have hF_eq_Fstr : F (euc2ProdToEuc4 (e0.1, 0)) = F_str (euc2ProdToEuc4 (a_seam, R • e0.1)) := by
    rw [hIn e0]; change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (a_seam, R • e0.1)) =
      (S1.B.base k).F (S1.ρ k) (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (a_seam, R • e0.1)))
    rw [hΦstr_a]
  have hR_lt_cap : R < 1 + ε_cap := by
    by_contra hge; push Not at hge
    have hmem : F_str (euc2ProdToEuc4 (a_seam, R • e0.1)) ∈ Zextra :=
      Or.inr (Or.inl (Or.inl ⟨euc2ProdToEuc4 (a_seam, R • e0.1),
        ⟨(a_seam, R • e0.1), ⟨ha_in_Aret, by rw [hRe0_norm]; exact hge, by rw [hRe0_norm]; linarith [Sph.hε_pos]⟩, rfl⟩, rfl⟩))
    exact Set.disjoint_left.mp hDisjExtra hF_in_ann (hF_eq_Fstr ▸ hmem)
  have hCusp_lt : C_cusp * (R - e_band - 1) ^ 2 < t := by
    have hR_cusp : C_cusp * (R - 1) ^ 2 < t := by
      by_contra hge; push Not at hge
      have hmem : F_str (euc2ProdToEuc4 (a_seam, R • e0.1)) ∈ Zextra :=
        Or.inr (Or.inl (Or.inr ⟨euc2ProdToEuc4 (a_seam, R • e0.1),
          ⟨(a_seam, R • e0.1), ⟨⟨⟨ha_in_Aret, ha_rcusp⟩, mem_closedBall_zero_iff.mpr (by rw [hRe0_norm]; linarith [Sph.hε_pos])⟩,
            by rw [hRe0_norm]; exact hR1.le, by rw [ha_dist, hRe0_norm]; exact hge⟩, rfl⟩, rfl⟩))
      exact Set.disjoint_left.mp hDisjExtra hF_in_ann (hF_eq_Fstr ▸ hmem)
    have hsq_lt : (R - e_band - 1) ^ 2 < (R - 1) ^ 2 := by nlinarith only [hRlo, he_band]
    nlinarith only [hR_cusp, hsq_lt, hCcusp0]
  have hBand_disj_Ztor : Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) Z_tor_extra := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩, rfl⟩ hz
    exact (hBand p hp hq v hv.1 hv.2).2.1 (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hz)))))
  have hΨ_strict : ∀ p : Euc 2, |p 0| ≤ 1 / 4 + A.d → |p 1 - A.y| ≤ A.d → A.Ψ.toEquiv p ∈ cdx25B_strictBase S1 k := by
    intro p hp hq
    exact (hBand p hp hq (R • e0.1) (by rw [hRe0_norm]; linarith) (by rw [hRe0_norm]; linarith)).1
  exact ⟨Sph', hcore, hmap, hRange, A, hA, hR_lt_cap, hCusp_lt, hHsnd, hHfix, hΨ_strict, hBand_disj_Ztor, hArrImg0⟩

/-- Elementary lower bound `x / 2 ≤ sin x` on `[0, 1]`. -/
lemma s31c_half_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - t / 2
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
      (fun t _ => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have hd : HasDerivAt g (Real.cos t - 1 / 2) t :=
      ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)).congr_deriv (by ring)
    rw [hd.deriv]
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith only [hcos, htI.1, htI.2]
  have hle := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  dsimp only [g] at hle; rw [Real.sin_zero, zero_div, sub_self] at hle; linarith only [hle]

/-- Seam angle lower bound `1 / 4 ≤ s31cMerTubeSeamAngle`. -/
lemma s31cMerTubeSeamAngle_ge_quarter : (1 / 4 : ℝ) ≤ s31cMerTubeSeamAngle := by
  have hcos : Real.cos s31cMerTubeSeamAngle = 31 / 32 := by
    unfold s31cMerTubeSeamAngle; exact Real.cos_arccos (by norm_num) (by norm_num)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s31cMerTubeSeamAngle)
  rw [hcos] at h1
  nlinarith only [h1, s31cMerTubeSeamAngle_bounds.1]

/-- Quadratic seam-curve bound: on `modelPuncturedTorus4D`, points near `(α_seam, 0)` satisfy
`q 0 - α_seam ≤ 8 * (q 1)^2`. -/
lemma s31c_puncturedTorus_alpha_le_quad {isB : Bool} {q : Euc 2}
    (hq_dist : ‖q - s31cSeamP0‖ ≤ 1 / 8)
    (hmem : (1 / 16 : ℝ) ≤
      ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).2 - torusBaseE0‖ ^ 2) :
    q 0 - s31cMerTubeSeamAlpha ≤ 8 * (q 1) ^ 2 := by
  by_cases hle : q 0 ≤ s31cMerTubeSeamAlpha
  · nlinarith only [hle, sq_nonneg (q 1)]
  push Not at hle
  have hq0_le : q 0 - s31cMerTubeSeamAlpha ≤ 1 / 8 := by
    have h1 : |q 0 - s31cMerTubeSeamAlpha| ≤ ‖q - s31cSeamP0‖ := by
      have := PiLp.norm_apply_le (q - s31cSeamP0) (0 : Fin 2)
      simpa [s31cSeamP0, Real.norm_eq_abs] using this
    linarith only [(abs_le.mp h1).2, hq_dist]
  have hnorm_anti (α : ℝ) : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq α
    linarith [show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
      (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
  have hnorm_base (ψ : ℝ) : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos ψ := by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq ψ
    linarith [show (Real.cos ψ - 1) ^ 2 + Real.sin ψ ^ 2 =
      (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) + 1 - 2 * Real.cos ψ by ring]
  have hsum : ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).2 - torusBaseE0‖ ^ 2 =
      4 + 2 * Real.cos (q 0) - 2 * Real.cos (q 1) := by
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true, hnorm_anti, hnorm_base] <;> ring
  rw [hsum] at hmem
  have hcos_seam : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hcos_psi := Real.one_sub_sq_div_two_le_cos (x := q 1)
  have hcos_diff_hi : Real.cos s31cMerTubeSeamAlpha - Real.cos (q 0) ≤ (q 1) ^ 2 / 2 := by
    linarith only [hmem, hcos_seam, hcos_psi]
  -- On `[α_seam, α_seam + 1/8]`, `sin t = sin (π - t) ≥ (π - t)/2 ≥ 1/16`, so `cos α_seam - cos (q 0) ≥ (1/16)*(q 0 - α_seam)`!
  let hfn : ℝ → ℝ := fun t => -Real.cos t - (1 / 16 : ℝ) * t
  have hh_mono : MonotoneOn hfn (Set.Icc s31cMerTubeSeamAlpha (s31cMerTubeSeamAlpha + 1 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (Real.continuous_cos.neg.sub (continuous_const.mul continuous_id)).continuousOn
      (fun t _ => ((Real.hasDerivAt_cos t).neg.sub ((hasDerivAt_id t).const_mul (1 / 16))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have hd : HasDerivAt hfn (Real.sin t - 1 / 16) t :=
      (((Real.hasDerivAt_cos t).neg.sub ((hasDerivAt_id t).const_mul (1 / 16))).congr_deriv (by ring))
    rw [hd.deriv]
    have htI : t ∈ Set.Icc s31cMerTubeSeamAlpha (s31cMerTubeSeamAlpha + 1 / 8) := interior_subset ht
    have hθ_lo : (1 / 8 : ℝ) ≤ Real.pi - t := by
      unfold s31cMerTubeSeamAlpha at htI; linarith only [htI.2, s31cMerTubeSeamAngle_ge_quarter]
    have hθ_hi : Real.pi - t ≤ 1 := by
      unfold s31cMerTubeSeamAlpha at htI; linarith only [htI.1, s31cMerTubeSeamAngle_bounds.2, Real.pi_lt_four]
    have hsin_eq : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
    rw [hsin_eq]
    linarith only [s31c_half_le_sin (by linarith only [hθ_lo]) hθ_hi, hθ_lo]
  have hle_h := hh_mono ⟨le_rfl, by norm_num⟩ ⟨hle.le, by linarith only [hq0_le]⟩ hle.le
  dsimp only [hfn] at hle_h
  linarith only [hle_h, hcos_diff_hi]

set_option maxHeartbeats 1200000 in
/-- **Open Convex Forward Cone Torus & Retained-Base Separation (`s31c_cone_clear_torus`)**:
Given the seam transition chart `(V_F, W_tr, Φ_tr)` and its uniform bounds `(δ₀, ε₀, c_A, c_out, M_T)`,
constructs a compact away-part `K_away ⊆ modelPuncturedTorus4D` disjoint from `s31cMerTubeChart4D isB '' s31cSeamDisc4D`
and a cone radius `r_cone_tor > 0` such that:
1. `(S1.t k).torusMap j '' K_away` is closed and disjoint from `F_base '' ({u_seam} × ClosedD2)`.
2. For EVERY `(u, v)` with `euc2ProdToEuc4 (u, v) ∈ V_F`, `1 < ‖v‖`, `‖u - u_seam‖ < r_cone_tor`,
   `c_cone * ‖u - u_seam‖ < inner ℝ (u - u_seam) z_seam.1`, and `F_base (u, v) ∉ (S1.t k).torusMap j '' K_away`,
   we have `F_base (u, v) ∉ S1.B.swarmRetainedBase S1.ρ k` AND
   `F_base (u, v) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D`! -/
theorem s31c_cone_clear_torus
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {V_F W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    (hVF_ret : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ
      Metric.closedBall (0 : Euc 2) 1) ⊆ V_F)
    (hVF_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) V_F)
    (hW_open : IsOpen W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hW_eq : ∀ q ∈ W_tr, Φ_tr q ∈ V_F ∧
      (S1.B.base k).F (S1.ρ k) (Φ_tr q) = (S1.t k).torusMap j (s31cMerTubeChart4D isB q))
    (hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) =
        euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)).1, v))
    {δ₀ ε₀ c_A M_T c_cone : ℝ}
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 2) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T) (hccone : 0 < c_cone)
    (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ‖fderiv ℝ Φ_tr z‖ ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hAT_low : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖s31cSeamAT Φ_tr z h‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1]))
        (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)).1 = 0)
    (hOut : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      0 ≤ inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0]))
        (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)).1) :
    let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    ∃ (Z_tor_away : Set M) (r_cone_tor : ℝ),
      IsClosed Z_tor_away ∧
      Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) Z_tor_away ∧
      0 < r_cone_tor ∧
      (∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ V_F → 1 < ‖v‖ →
        ‖u - u_seam‖ < r_cone_tor →
        c_cone * ‖u - u_seam‖ < inner ℝ (u - u_seam) z_seam.1 →
        F_base (euc2ProdToEuc4 (u, v)) ∉ Z_tor_away →
        F_base (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
        F_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D) := by
  classical
  intro z_seam u_seam F_base
  have hMT0 : 0 < M_T := by linarith
  let δ_sm : ℝ := min δ₀ (min (1 / 8) (c_A / (2 * M_T)))
  have hδsm0 : 0 < δ_sm := lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  -- Build open neighborhood `O_near` of `s31cMerTubeChart4D isB '' s31cSeamDisc4D` inside `s31cMerTubeChart4D isB '' openBox`:
  let B_open : Set Euc4 := {y : Euc4 | ‖euc4FstCLM y - s31cSeamP0‖ < δ_sm ∧ ‖euc4SndCLM y‖ < 1 + ε₀}
  have hBopen_open : IsOpen B_open :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBopen_sub : B_open ⊆ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := fun y hy =>
    ⟨hy.1.le.trans (min_le_left _ _), hy.2.le⟩
  have hloc_open : ∀ y₀ ∈ s31cSeamDisc4D,
      ∃ O : Set Euc4, IsOpen O ∧ s31cMerTubeChart4D isB y₀ ∈ O ∧ O ⊆ s31cMerTubeChart4D isB '' B_open := by
    intro y₀ hy₀
    rcases hy₀ with ⟨⟨_, v₀⟩, ⟨rfl, hv₀⟩, rfl⟩
    have hy₀_B : euc2ProdToEuc4 (s31cSeamP0, v₀) ∈ B_open :=
      ⟨by simp [s31c_euc4Fst_euc2Prod, hδsm0], by simp [s31c_euc4Snd_euc2Prod]; linarith [mem_closedBall_zero_iff.mp hv₀]⟩
    have hcd : ContDiffAt ℝ ∞ (s31cMerTubeChart4D isB) (euc2ProdToEuc4 (s31cSeamP0, v₀)) :=
      (s31cMerTubeChart4D_contDiff isB).contDiffAt
    have hbij : Function.Bijective (fderiv ℝ (s31cMerTubeChart4D isB) (euc2ProdToEuc4 (s31cSeamP0, v₀))) :=
      s31cMerTubeChart4D_bij_fderiv isB (by simp [s31c_euc4Snd_euc2Prod]; linarith [mem_closedBall_zero_iff.mp hv₀])
    let L0 : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (s31cMerTubeChart4D isB) (euc2ProdToEuc4 (s31cSeamP0, v₀))).toLinearMap hbij).toContinuousLinearEquiv
    have hst : HasStrictFDerivAt (s31cMerTubeChart4D isB) (L0 : Euc4 →L[ℝ] Euc4) (euc2ProdToEuc4 (s31cSeamP0, v₀)) := by
      have : (L0 : Euc4 →L[ℝ] Euc4) = fderiv ℝ (s31cMerTubeChart4D isB) (euc2ProdToEuc4 (s31cSeamP0, v₀)) := by ext z; rfl
      rw [this]; exact hcd.hasStrictFDerivAt (by simp)
    let ph := hcd.toOpenPartialHomeomorph (s31cMerTubeChart4D isB) hst.hasFDerivAt (by simp)
    have hsrc : euc2ProdToEuc4 (s31cSeamP0, v₀) ∈ ph.source :=
      hcd.mem_toOpenPartialHomeomorph_source hst.hasFDerivAt (by simp)
    let O := ph.target ∩ ph.symm ⁻¹' B_open
    have hO_open : IsOpen O := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hBopen_open
    refine ⟨O, hO_open, ⟨ph.map_source hsrc, ?_⟩, ?_⟩
    · change ph.symm (ph (euc2ProdToEuc4 (s31cSeamP0, v₀))) ∈ B_open
      rw [ph.left_inv hsrc]; exact hy₀_B
    intro z hz
    exact ⟨ph.symm z, hz.2, ph.right_inv hz.1⟩
  choose O_of hO_open hO_mem hO_sub using hloc_open
  let O_near : Set Euc4 := ⋃ (y₀ : Euc4) (hy₀ : y₀ ∈ s31cSeamDisc4D), O_of y₀ hy₀
  have hOnear_open : IsOpen O_near := isOpen_iUnion fun y₀ => isOpen_iUnion fun hy₀ => hO_open y₀ hy₀
  let K_away : Set Euc4 := modelPuncturedTorus4D \ O_near
  have hKaway_cpt : IsCompact K_away := s32c_isCompact_modelPuncturedTorus4D.diff hOnear_open
  let Z_tor_away : Set M := (S1.t k).torusMap j '' K_away
  have hZaway_cl : IsClosed Z_tor_away :=
    (hKaway_cpt.image_of_continuousOn (((S1.t k).htor_cd j).continuousOn.mono
      (sdiff_subset.trans ((S1.t k).htor_dom j)))).isClosed
  have hZaway_disj : Disjoint (F_base '' (euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2))) Z_tor_away := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ ⟨w, ⟨hw_mod, hw_notO⟩, hEq⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hglue := s31c_seam_glue_at_alpha k j isB v hv1
    have hsc_mod : s31cMerTubeChart4D isB (euc2ProdToEuc4 (s31cSeamP0, v)) ∈ modelPuncturedTorus4D := by
      dsimp only [s31cSeamP0]; rw [s31cMerTubeChart4D_apply]
      exact ⟨((s31cMerTubeSeamPt isB).1, ⟨v, hv⟩), ⟨le_of_eq (s31cMerTubeSeamPt isB).2.symm, trivial⟩, rfl⟩
    have hw_eq : w = s31cMerTubeChart4D isB (euc2ProdToEuc4 (s31cSeamP0, v)) :=
      (S1.t k).htor_inj j hw_mod hsc_mod (hEq.trans hglue.symm)
    have hy₀_mem : euc2ProdToEuc4 (s31cSeamP0, v) ∈ s31cSeamDisc4D := ⟨(s31cSeamP0, v), ⟨rfl, hv⟩, rfl⟩
    exact hw_notO (hw_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hy₀_mem, hO_mem _ hy₀_mem⟩)
  let r_cone_tor : ℝ := c_cone * c_A ^ 2 / (36 * M_T)
  have hrcone0 : 0 < r_cone_tor := by positivity
  refine ⟨Z_tor_away, r_cone_tor, hZaway_cl, hZaway_disj, hrcone0, ?_⟩
  intro u v huv_VF hv_gt hu_lt hcone hnot_away
  constructor
  · -- `F_base (u, v) ∉ S1.B.swarmRetainedBase S1.ρ k`: since `‖v‖ > 1` and `F_base` is injective on `V_F`!
    rintro ⟨_, ⟨p, hp_ret, rfl⟩, hEq⟩
    have hp_VF : handleToEuc4 p ∈ V_F :=
      hVF_ret ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp_ret⟩, p.2.2⟩, rfl⟩
    have harg := hVF_inj hp_VF huv_VF hEq
    have hv_eq : p.2.1 = v := by simpa only [handleToEuc4, s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM harg
    linarith [mem_closedBall_zero_iff.mp p.2.2, hv_eq ▸ hv_gt]
  · -- `F_base (u, v) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D`:
    rintro ⟨w, hw_mod, hEq⟩
    have hw_O : w ∈ O_near := by
      by_contra hnot; exact hnot_away ⟨w, ⟨hw_mod, hnot⟩, hEq⟩
    obtain ⟨y₀, hy₀, hw_Oy⟩ := Set.mem_iUnion₂.mp hw_O
    obtain ⟨y, hy_B, rfl⟩ := hO_sub y₀ hy₀ hw_Oy
    set q := euc4FstCLM y
    set v_y := euc4SndCLM y
    have hy_box : y ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := hBopen_sub hy_B
    have hvy_lt2 : ‖v_y‖ < 2 := lt_trans hy_B.2 (by linarith)
    -- Match `s31cMerTubeChart4D isB y ∈ modelPuncturedTorus4D` via `torusThickInv_leftInverse_open`:
    rcases hw_mod with ⟨⟨⟨θ_m, φ_m⟩, v_m⟩, ⟨hm_punc, _⟩, hm_eq⟩
    have hθ_p : ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).1‖ = 1 := by
      cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
    have hφ_p : ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).2‖ = 1 := by
      cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
    have hvy0 : |v_y 0| < 2 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_y 0) hvy_lt2
    have hvy1 : |v_y 1| < 2 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_y 1) hvy_lt2
    obtain ⟨hinv1, hinv2, hinv3, _⟩ := torusThickInv_leftInverse_open hθ_p hφ_p hvy0 hvy1
    have hinv_m := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ_m.2)
      (mem_sphere_zero_iff_norm.mp φ_m.2) (mem_closedBall_zero_iff.mp v_m.2)
    have hchart_eq : s31cMerTubeChart4D isB y =
        torusThickMap (s31cMerTubeTorusPt isB (q 0) (q 1)).1 (s31cMerTubeTorusPt isB (q 0) (q 1)).2 v_y := by
      have hq_eta : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
      have hy_eq : y = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], v_y) := by
        rw [← hq_eta]; exact (euc2ProdToEuc4_euc4ToEuc2Prod y).symm
      rw [hy_eq, s31cMerTubeChart4D_apply]
    dsimp only at hm_eq
    rw [hchart_eq] at hm_eq
    have hθ_eq : θ_m.1 = (s31cMerTubeTorusPt isB (q 0) (q 1)).1 := by rw [← hinv_m.1, hm_eq, hinv1]
    have hφ_eq : φ_m.1 = (s31cMerTubeTorusPt isB (q 0) (q 1)).2 := by rw [← hinv_m.2.1, hm_eq, hinv2]
    have hv_eq : v_m.1 = v_y := by rw [← hinv_m.2.2, hm_eq, hinv3]
    have hvy_le1 : ‖v_y‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp v_m.2
    have hpunc_q : (1 / 16 : ℝ) ≤
        ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).1 - torusBaseE0‖ ^ 2 +
        ‖(s31cMerTubeTorusPt isB (q 0) (q 1)).2 - torusBaseE0‖ ^ 2 := by
      have hm_punc' : (1 / 16 : ℝ) ≤ ‖(θ_m : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_m : Euc 2) - torusBaseE0‖ ^ 2 := hm_punc
      rwa [hθ_eq, hφ_eq] at hm_punc'
    -- From `hW_eq` + `hVF_inj`, `Φ_tr y = (u, v)`, so `euc4FstCLM (Φ_tr y) = u`!
    obtain ⟨hΦy_VF, hΦy_eq⟩ := hW_eq y (hBox_sub hy_box)
    have hΦy_arg : Φ_tr y = euc2ProdToEuc4 (u, v) := hVF_inj hΦy_VF huv_VF (hΦy_eq.trans hEq)
    have hu_eq : euc4FstCLM (Φ_tr y) = u := by simpa only [s31c_euc4Fst_euc2Prod] using congrArg euc4FstCLM hΦy_arg
    -- Apply `s31c_seamTrans_T1_approx` at `(q, v_y)` (`‖v_y‖ ≤ 1`, so `max 0 (‖v_y‖ - 1) = 0`!):
    have hq_sm : ‖q - s31cSeamP0‖ < δ_sm := hy_B.1
    have hT1_app := s31c_seamTrans_T1_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hLip hD0
      hy_box.1 hy_box.2
    have hρ0 : max (0 : ℝ) (‖v_y‖ - 1) = 0 := max_eq_left (by linarith only [hvy_le1])
    have hvp_eq : s31cRadProj2 v_y = v_y := by
      unfold s31cRadProj2; exact ite_eq_left_iff.mpr fun h => absurd hvy_le1 h
    have hy_eta : euc2ProdToEuc4 (q, v_y) = y := euc2ProdToEuc4_euc4ToEuc2Prod y
    dsimp only at hT1_app
    rw [hy_eta, hu_eq, hρ0, hvp_eq] at hT1_app
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at hT1_app
    set A0 := s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_y))
    -- Lower bound `‖u - u_seam‖ ≥ (c_A / 2) * ‖q - s31cSeamP0‖`:
    have hp0_box : euc2ProdToEuc4 (s31cSeamP0, v_y) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
      ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [s31c_euc4Snd_euc2Prod]; linarith only [hvy_le1, hε₀]⟩
    have hA0_low := hAT_low _ hp0_box (q - s31cSeamP0)
    have hq_cA : M_T * ‖q - s31cSeamP0‖ ≤ c_A / 2 := by
      have h1 : ‖q - s31cSeamP0‖ ≤ c_A / (2 * M_T) := hq_sm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_T)).mp h1
      linarith only [h2]
    have hrev := norm_sub_norm_le (u - u_seam) (A0 (q - s31cSeamP0))
    have hnorm_low : (c_A / 2) * ‖q - s31cSeamP0‖ ≤ ‖u - u_seam‖ := by
      have h1 : M_T * ‖q - s31cSeamP0‖ ^ 2 ≤ (c_A / 2) * ‖q - s31cSeamP0‖ := by
        nlinarith only [hq_cA, norm_nonneg (q - s31cSeamP0)]
      have h2 : ‖A0 (q - s31cSeamP0)‖ - ‖u - u_seam‖ ≤ ‖u - u_seam - A0 (q - s31cSeamP0)‖ := by
        have := norm_sub_norm_le (A0 (q - s31cSeamP0)) (u - u_seam)
        rwa [norm_sub_rev (A0 (q - s31cSeamP0)) (u - u_seam)] at this
      linarith only [h2, hT1_app, hA0_low, h1]
    -- Upper bound `inner ℝ (u - u_seam) z_seam.1 ≤ 9 * M_T * ‖q - s31cSeamP0‖^2`:
    have hq_quad : q 0 - s31cMerTubeSeamAlpha ≤ 8 * (q 1) ^ 2 :=
      s31c_puncturedTorus_alpha_le_quad (hq_sm.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hpunc_q
    have hq1_sq : (q 1) ^ 2 ≤ ‖q - s31cSeamP0‖ ^ 2 := by
      have h1 : |q 1| ≤ ‖q - s31cSeamP0‖ := by
        have := PiLp.norm_apply_le (q - s31cSeamP0) (1 : Fin 2)
        simpa [s31cSeamP0, Real.norm_eq_abs] using this
      nlinarith only [sq_abs (q 1), h1, abs_nonneg (q 1), norm_nonneg (q - s31cSeamP0)]
    have hq_decomp : q - s31cSeamP0 =
        (q 0 - s31cMerTubeSeamAlpha) • (WithLp.toLp 2 ![(1 : ℝ), 0]) + (q 1) • (WithLp.toLp 2 ![(0 : ℝ), 1]) := by
      ext i; fin_cases i <;> simp [s31cSeamP0]
    have hlin_in : inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 =
        (q 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 := by
      rw [hq_decomp, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
        hOrth v_y hvy_le1, mul_zero, add_zero]; simp
    have hA0_e0_le : |inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1| ≤ M_T := by
      calc |inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1|
          ≤ ‖A0 (WithLp.toLp 2 ![1, 0])‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
        _ = ‖A0 (WithLp.toLp 2 ![1, 0])‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
        _ ≤ ‖A0‖ * ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ := ContinuousLinearMap.le_opNorm A0 _
        _ = ‖A0‖ := by
            have : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
            rw [this, mul_one]
        _ ≤ M_T := (s31cSeam_block_norm_le (hBd _ hp0_box)).1
    have hlin_up : inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 ≤ 8 * M_T * ‖q - s31cSeamP0‖ ^ 2 := by
      rw [hlin_in]
      by_cases hpos : 0 ≤ q 0 - s31cMerTubeSeamAlpha
      · nlinarith only [hpos, hq_quad, hq1_sq, (abs_le.mp hA0_e0_le).2, hMT0]
      · have h1 : (q 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (hOut v_y hvy_le1)
        nlinarith only [h1, hMT0, sq_nonneg ‖q - s31cSeamP0‖]
    have hrem_up : inner ℝ (u - u_seam - A0 (q - s31cSeamP0)) z_seam.1 ≤ M_T * ‖q - s31cSeamP0‖ ^ 2 := by
      have h1 : |inner ℝ (u - u_seam - A0 (q - s31cSeamP0)) z_seam.1| ≤ ‖u - u_seam - A0 (q - s31cSeamP0)‖ := by
        calc |inner ℝ _ z_seam.1| ≤ ‖u - u_seam - A0 (q - s31cSeamP0)‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
          _ = ‖u - u_seam - A0 (q - s31cSeamP0)‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
      exact (le_abs_self _).trans (h1.trans hT1_app)
    have hinner_up : inner ℝ (u - u_seam) z_seam.1 ≤ 9 * M_T * ‖q - s31cSeamP0‖ ^ 2 := by
      have hadd : inner ℝ (u - u_seam) z_seam.1 =
          inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 + inner ℝ (u - u_seam - A0 (q - s31cSeamP0)) z_seam.1 := by
        rw [← inner_add_left, add_sub_cancel]
      linarith only [hadd, hlin_up, hrem_up]
    -- Combine `hinner_up`, `hnorm_low`, `hu_lt`, and `hcone`:
    have hsq_u : (c_A / 2) ^ 2 * ‖q - s31cSeamP0‖ ^ 2 ≤ ‖u - u_seam‖ ^ 2 := by
      have h0 : 0 ≤ (c_A / 2) * ‖q - s31cSeamP0‖ := by positivity
      have := mul_le_mul hnorm_low hnorm_low h0 (norm_nonneg _)
      linarith only [this]
    have hquad_u : c_A ^ 2 * inner ℝ (u - u_seam) z_seam.1 ≤ 36 * M_T * ‖u - u_seam‖ ^ 2 := by
      have h1 : c_A ^ 2 * inner ℝ (u - u_seam) z_seam.1 ≤ 9 * M_T * (c_A ^ 2 * ‖q - s31cSeamP0‖ ^ 2) := by
        nlinarith only [hinner_up, sq_nonneg c_A]
      nlinarith only [h1, hsq_u, hMT0]
    have hmul_r : 36 * M_T * ‖u - u_seam‖ < c_cone * c_A ^ 2 := by
      have h1 : 36 * M_T * r_cone_tor = c_cone * c_A ^ 2 := by dsimp only [r_cone_tor]; field_simp [hMT0.ne']
      nlinarith only [hu_lt, h1, hMT0]
    have hu_pos : 0 < ‖u - u_seam‖ := by
      by_contra h0; push Not at h0
      have hz : u - u_seam = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
      rw [hz, norm_zero, mul_zero, inner_zero_left] at hcone; exact lt_irrefl _ hcone
    have hcontra : 36 * M_T * ‖u - u_seam‖ ^ 2 < c_cone * c_A ^ 2 * ‖u - u_seam‖ := by
      nlinarith only [hmul_r, hu_pos]
    have hcontra2 : c_cone * c_A ^ 2 * ‖u - u_seam‖ < c_A ^ 2 * inner ℝ (u - u_seam) z_seam.1 := by
      have hcA2 : 0 < c_A ^ 2 := sq_pos_of_pos hcA
      nlinarith only [hcone, hcA2]
    linarith only [hquad_u, hcontra, hcontra2]

end SeamClearBaseTurnAndCone

#print axioms s31c_zTorusAvoid_props
#print axioms s31c_build_torusClear_sphereV2
#print axioms s31c_seamDisc_clear_allFixed
#print axioms s31c_baseTurnReady_cuspAndTorusClear
#print axioms s31c_cone_clear_torus

end Poincare4DModern.Core
