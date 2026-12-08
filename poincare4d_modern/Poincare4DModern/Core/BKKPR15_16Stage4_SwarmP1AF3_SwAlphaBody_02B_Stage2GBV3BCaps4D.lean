import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_02A_Stage2GAV3BCaps4D

/-!
# Path Alpha V3B Stage-2 `GB` (Vertical-Corridor) Anchor & Full Meridian Caps (`SwAlphaBody_02B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_02B_Stage2GBV3BCaps4D`)

Compact `<35 KB` module upgrading `BdyV2_05B`/`05C`/`06A` Stage-2 `GB` vertical-corridor caps from
frozen `V3` to bare `V0Round1WitnessV2Gen` + `SwAlphaBodyV3BStageClear` (with `3/4 ≤ ‖u‖ < 1`):
- `swAlphaBody_stage2_GB_anchor_corridor_data_of_orthoCap_v3b`,
- `swAlphaBody_stage2_GB_all_corridor_data_of_orthoCap_v3b`,
- `swAlphaBody_stage2_GB_all_corridor_data_str_v3b`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

section Stage2V3BGB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **`V3B` Stage-2 `GB` Anchor Vertical-Corridor Data (bare `V0Round1WitnessV2Gen`, ZERO `W3`!)**. -/
theorem swAlphaBody_stage2_GB_anchor_corridor_data_of_orthoCap_v3b
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hV3B : SwAlphaBodyV3BStageClear
      (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_seam_rad : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
          (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_seam_rad (0, z) =
            (S2_r1.GB l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_seam_rad (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_seam_rad ∪ Set.range D_outer)
            (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range H_seam_rad ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_seam_rad) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_seam_rad (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv) := by
  intro j' K_s2
  let GB := S2_r1.GB l j'
  obtain ⟨_, hS2_other_cl_all⟩ := bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  have hKother_cl : IsClosed K_other := hS2_other_cl_all ⟨l, Sum.inr j'⟩
  have hKMB_cl : IsClosed (v6StepDKMB Qv W.M_B) := bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall
  obtain ⟨δ_seam, ε_star, hδs0, hδs_le, hεs0, _, _, hExit⟩ :=
    bdyV2_stage2_attach_slice_exit_4d true true
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GB.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GB.stage.genus_pos hp).trans
        GB.stage.base_subset_dom)
      GB.stage.contMDiffOn_baseMap GB.stage.bij_fderiv_baseMap
      (fun p => (GB.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.2 j p))
      (swAlphaBody_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j true)
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    true true hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
  obtain ⟨ε_mb, hεmb0, _, hCol_mb⟩ := v0_torus_collar_clear_obs_and_KMB Qv hLift S1 S2_r1 W l j
    hK_cl hU_open hTor_avoid hTor_shell
  have hCor_bB : ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 8 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_b → ∀ (x y : ℝ), (|x| ≤ 2 / 5 ∨ x = Real.pi) →
        (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
          ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) ∉ v6StepDKbB Qv := by
    have hQ : ∀ θ : BoundaryS1, (7 / 16 : ℝ) ^ 2 <
        ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 := fun θ => by
      have : ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s32cOrthoS1, torusBaseE0]; norm_num
      nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
    cases hk : S1.kind l j with
    | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ := v0_stage1_localFill_collar_clear_capBdy
        Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun ε hε0 hεle x y _ => ?_⟩
      obtain ⟨_, _, hdisj⟩ := hlf ε hε0 hεle
      let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hmemT : torusThickMap θ.1 s32cOrthoS1.1 ((1 + ε) • (-(r2bUnitCircle x : Euc 2))) ∈
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
        ⟨((θ, s32cOrthoS1), (1 + ε) • (-(r2bUnitCircle x : Euc 2))),
          ⟨bdyV2Ortho_eq_s32cOrthoS1 ▸ bdyV2Ortho_mem_torusPunctured2D_right true θ,
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg,
                norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
      exact fun hb => Set.disjoint_left.mp hdisj ⟨_, hmemT, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      obtain ⟨ε_ext, hεext0, hwide⟩ := r2b_stage2_parTorus_wide_corridor_of_extClear
        Qv hLift hCorner_pw S1 hExt l j m sgn α ρ hα hρ0 hρ hA hB hk
      refine ⟨min (ε_ext / 2) (1 / 16 : ℝ), lt_min (half_pos hεext0) (by norm_num),
        (min_le_right _ _).trans (by norm_num), fun ε hε0 hεle x y hx => ?_⟩
      let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hlt : ε < min ε_ext (1 / 8 : ℝ) := lt_min
        (by linarith [hεle.trans (min_le_left _ _)]) (by linarith [hεle.trans (min_le_right _ _)])
      exact fun hb => hwide ε hε0 hlt θ s32cOrthoS1 (hQ θ) true x hx
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)
  obtain ⟨ε_b, hεb0, _, hCor_bB_at⟩ := hCor_bB
  let ε₁ : ℝ := min (min (min ε_star ε_c) ε_μ) (min ε_mb ε_b)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (lt_min hεs0 hεc0) hεμ0) (lt_min hεmb0 hεb0)
  have hε₁_star : ε₁ ≤ ε_star := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₁_c : ε₁ ≤ ε_c := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₁_μ : ε₁ ≤ ε_μ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_mb : ε₁ ≤ ε_mb := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_b : ε₁ ≤ ε_b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hTcol_dom, _, _, hTcol_noMB, _⟩ := hCol_mb ε₁ hε₁0 hε₁_mb
  obtain ⟨D_tor, hDtor_bdry, hDtor_avoid, hDtor_shell⟩ := hDμ_fam ε₁ hε₁0 hε₁_μ
  let D_μ : C(ClosedD2, M) :=
    ⟨fun u => D_tor ⟨-u.1, by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp u.2⟩,
     D_tor.continuous.comp (Continuous.subtype_mk continuous_subtype_val.neg fun u => by
       change -u.1 ∈ ClosedD2; rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp u.2)⟩
  have hDμ_sub : Set.range D_μ ⊆ Set.range D_tor := by rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  have hCyl_mem_Tcol : ∀ (w : BoundaryS1) (y : ℝ),
      torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1 ((1 + ε₁) • (-w.1)) ∈
        (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁)) := fun w y => by
    let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    exact ⟨((θ, s32cOrthoS1), (1 + ε₁) • (-w.1)),
      ⟨bdyV2Ortho_eq_s32cOrthoS1 ▸ bdyV2Ortho_mem_torusPunctured2D_right true θ,
        mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg,
            norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε₁) • (-q.1.1))),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg.prodMk continuous_const).prodMk
           ((continuous_subtype_val.comp continuous_fst).neg.const_smul (1 + ε₁))))
       fun q => hTcol_dom (hCyl_mem_Tcol q.1 q.2)⟩
  have hF_tau : ∀ x y : ℝ,
      F_cyl (r2bUnitCircle x, y) = (S1.t l).torusMap j (bdyV2_tau true true (WithLp.toLp 2 ![0, y, x, ε₁])) := by
    intro x y; apply congrArg ((S1.t l).torusMap j)
    unfold bdyV2_tau; simp only [bdyV2Ortho_eq_s32cOrthoS1, bdyV2NormSgn, rotAngle2D_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
    congr 1; rw [smul_neg, ← neg_smul]; congr 1; ring
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, _, _, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  let K_seam_av : Set M :=
    K_ext ∪ v6StepDKMB Qv W.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    ((hK_cl.union hKMB_cl).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (GB.bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j').map) K_seam_av := by
    rw [Set.disjoint_left]; rintro y ⟨hyG, hynB⟩ hm
    rcases hm with ((hKe | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := swAlphaBody_stage2_seam_collar_clear_v3b GB true htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl (bdyV2_v6StepDKbB_isClosed Qv) hU_open hGB_shell hOpen_av hV3B
  refine ⟨t_anc, min r_pos r_col, by linarith, by linarith, lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, θ₀, H_seam, hp_bd, _, hθ₀_z, _, hRay, hBack, hH0, hH1, hHbox⟩ :=
    hExit_r r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
  obtain ⟨H_rad, D_outer, hR0, hR1, hR_ray, hDout_sub⟩ :=
    bdyV2_stage2_outer_commutator_cap_of_pIn F_cyl D_μ
      (fun z => by
        let nz : BoundaryS1 := ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        change (S1.t l).torusMap j _ = D_tor (boundaryS1ToD2 nz)
        rw [bdyV2_neg_r2bUnitCircle_pi.1, hDtor_bdry nz])
      (fun z => by
        let nz : BoundaryS1 := ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        change (S1.t l).torusMap j _ = D_tor (boundaryS1ToD2 nz)
        rw [bdyV2_neg_r2bUnitCircle_pi.2, hDtor_bdry nz])
      p_in
      (fun z hz => by have := (hp_bd z).1; rw [hz, norm_zero] at this; norm_num at this)
      (fun z => ⟨by linarith [(hp_bd z).2.1, Real.pi_gt_three], by linarith [(hp_bd z).2.2, Real.pi_gt_three]⟩)
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(p_in z) 0| |(p_in z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : (p_in z) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : (p_in z) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    have hnz : p_in z = 0 := by ext i; fin_cases i <;> assumption
    have := (hp_bd z).1; rw [hnz, norm_zero] at this; norm_num at this
  let g_cor : ℝ → ℝ := fun θ =>
    (Real.pi / max |(p_in (r2bUnitCircle θ)) 0| |(p_in (r2bUnitCircle θ)) 1|) *
      |(p_in (r2bUnitCircle θ)) 0|
  have hg_cont : Continuous g_cor :=
    (continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (p_in.continuous.comp r2bUnitCircle_continuous)).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (p_in.continuous.comp r2bUnitCircle_continuous)).abs))
      fun θ => (hmax_pos (r2bUnitCircle θ)).ne').mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (p_in.continuous.comp r2bUnitCircle_continuous)).abs
  have hg_zero : g_cor θ₀ = 0 := by dsimp only [g_cor]; rw [hθ₀_z, abs_zero, mul_zero]
  obtain ⟨δ_raw, hδr0, hδr⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (2 / 5 : ℝ) (by norm_num)
  let δ_arc : ℝ := δ_raw / 2
  have hδa0 : 0 < δ_arc := half_pos hδr0
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by rw [hH1 z, hR0 z, hF_tau]
  let H_sr := bdyV2ConcatHomotopy H_seam H_rad hGlue
  obtain ⟨hA0, hA1, hA_mem⟩ := bdyV2ConcatHomotopy_props H_seam H_rad hGlue
  have hCyl_pt_ok : ∀ x y : ℝ,
      (∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
        (S1.t l).torusMap j (bdyV2_tau true true (WithLp.toLp 2 ![0, y, x, ε₁])) ≠
          GB.stage.baseMap (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho true).1, v))) →
      F_cyl (r2bUnitCircle x, y) ∈ U_shell ∧
      F_cyl (r2bUnitCircle x, y) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2 := fun x y hns => by
    obtain ⟨_, hsh, hne, hns1, hnfar, hnoth⟩ := hCyl_far y x ε₁ hε₁0 hε₁_c
    rw [hF_tau]
    refine ⟨hsh, fun hm => ?_⟩
    rcases hm with (hKe | hS1) | hKs2
    · exact hne hKe
    · exact hns1 hS1
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · exact (hnoth m j'').2.1 rfl hGA
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; refine hnfar ⟨hGB, ?_⟩
          rintro ⟨_, ⟨α, t, v, hα, ht0, htl, hv, rfl⟩, hEq⟩
          exact hns α t v hα ht0 htl hv hEq.symm
        · exact (hnoth m j'').2.2.1 rfl he hGB
  refine ⟨H_sr, D_outer, θ₀, δ_arc, hδa0,
    fun z => by rw [hA0 z, hH0 z, bdyV2Ortho_eq_s32cOrthoS1],
    fun z => (hA1 z).trans (hR1 z), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro pt hpt hbad
    rcases hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq] at hbad
        obtain ⟨_, _, hnav, hnb⟩ := hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2
        rcases hbad with (hKe | hS1) | hKs2
        · exact hnav (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
        · exact hnav (Or.inl (Or.inl (Or.inr hS1)))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · exact hnav (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩)))
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGB
            · exact hnav (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩)))
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq] at hbad; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).2 hbad
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hbad
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).2 hbad
      · exact Set.disjoint_left.mp hDtor_avoid (hDμ_sub hDμm) (by
          rcases hbad with (hKe | hS1) | hKs2
          · exact Or.inl (Or.inl (Or.inl hKe))
          · exact Or.inr hS1
          · exact Or.inl (Or.inl (Or.inr hKs2)))
  · rintro pt (⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩)
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ]; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq]; exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.1
      · dsimp only at hτ; rw [← hτ]; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq]; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).1
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq]
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).1
      · exact hDtor_shell (hDμ_sub hDμm)
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hmb
    rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
      rw [hEq] at hmb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.2.1
        (Or.inl (Or.inl (Or.inl (Or.inr hmb))))
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨lam, _, _, _, _, hEq⟩ := hR_ray τ z
      rw [hEq] at hmb
      exact Set.disjoint_left.mp hTcol_noMB ⟨_, hCyl_mem_Tcol _ _, rfl⟩ hmb
  · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hb
    rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, _⟩, hEq⟩ | hDμm
    · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hb
      exact hCor_bB_at ε₁ hε₁0 hε₁_b Real.pi y (Or.inr rfl) hb
    · exact Set.disjoint_left.mp hDtor_avoid (hDμ_sub hDμm) (Or.inl (Or.inr hb))
  · intro θ hθ s hb
    rcases hA_mem s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ (r2bUnitCircle θ)
      rw [hEq] at hb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t (r2bUnitCircle θ) hα ht1 ht2).2.2.1
        (Or.inr hb)
    · dsimp only at hτ; rw [← hτ] at hb; obtain ⟨lam, hl1, _, _, hlmax, hEq⟩ := hR_ray τ (r2bUnitCircle θ)
      rw [hEq] at hb
      have hg_lt : g_cor θ < 2 / 5 := by
        have := hδr (show dist θ θ₀ < δ_raw by
          rw [Real.dist_eq]; linarith [show δ_arc = δ_raw / 2 from rfl, hθ, hδr0])
        rw [hg_zero, Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hx_le : |lam * (p_in (r2bUnitCircle θ)) 0| ≤ 2 / 5 := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_right hlmax (abs_nonneg _)).trans hg_lt.le
      exact hCor_bB_at ε₁ hε₁0 hε₁_b _ _ (Or.inl hx_le) hb

/-- **`V3B` Stage-2 `GB` Full Vertical-Corridor Data from Any Stage-1 Ortho Cap (`BdyV2_05C` upgraded)**. -/
theorem swAlphaBody_stage2_GB_all_corridor_data_of_orthoCap_v3b
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hV3B : SwAlphaBodyV3BStageClear
      (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  intro j' st K_bad HasCorData
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ :=
    swAlphaBody_stage2_GB_anchor_corridor_data_of_orthoCap_v3b Qv hLift hCorner_pw S1 hKind hExt
      S2_r1 W hS2_lf l j hV3B hK_cl hU_open hTor_avoid hTor_shell hGB_avoid hGB_shell hOrthoCap
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inr j'⟩
  have hKMB_cl := bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M :=
    K_ext ∪ v6StepDKMB Qv W.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKav_cl : IsClosed K_av :=
    ((hK_cl.union hKMB_cl).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (st.toThickened.thickening \ Set.range ((S1.T l).stage.toThickened.basisB j').map) K_av := by
    rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j'), Set.disjoint_left]
    rintro y ⟨hyG, hynB⟩ hm
    rcases hm with ((hKe | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  have hBad_sub : K_bad ⊆ K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening := by
    rintro y ((hKe | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hS1)))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩)))
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩)))
  have hbB_sub : v6StepDKbB Qv ⊆ K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening :=
    fun _ hy => Or.inl (Or.inr hy)
  have hMB_sub : v6StepDKMB Qv W.M_B ⊆ K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening :=
    fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy))))
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j')]
  obtain ⟨hanc_lt, hanc_34, hanc_out⟩ := swAlphaBody_anchor_open_in_disc st.genus_pos ht0 ht1 s32cOrthoS1
  have hanc_nobB : st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, 0)) ∉ v6StepDKbB Qv :=
    hV3B.hOuter_clear _ ⟨0, mem_closedBall_self zero_le_one⟩ hanc_34 hanc_lt
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      HasCorData bd := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H_sl, hS0, hS1, hS_av, hS_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨H_sr, D_out, θ₀, δ_arc, hδa0, hSR0, hSR1, hAD_av, hAD_sh, hSR_noMB, hD_nobB, hArc⟩ :=
      hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let H_all := bdyV2ConcatHomotopy H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    obtain ⟨hA0, hA1, hA_m⟩ := bdyV2ConcatHomotopy_props H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    have hHall_sub : Set.range H_all ⊆ Set.range H_sl ∪ Set.range H_sr := by
      rintro _ ⟨⟨s, z⟩, rfl⟩
      rcases hA_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
      · dsimp only at hτ; exact Or.inr ⟨(τ, z), hτ⟩
    refine ⟨H_all, D_out, θ₀, δ_arc, hδa0,
      fun z => (hA0 z).trans (hS0 z),
      fun z => (hA1 z).trans (hSR1 z),
      ((hS_av.mono_right hBad_sub).union_left hAD_av).mono_left
        (Set.union_subset (hHall_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
          (Set.subset_union_right.trans Set.subset_union_right)),
      Set.union_subset (hHall_sub.trans (Set.union_subset hS_sh (Set.subset_union_left.trans hAD_sh)))
        (Set.subset_union_right.trans hAD_sh),
      ((hS_av.mono_right hMB_sub).union_left hSR_noMB).mono_left hHall_sub,
      hD_nobB, fun θ hθ s hb => ?_⟩
    rcases hA_m s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb
      exact Set.disjoint_left.mp (hS_av.mono_right hbB_sub) ⟨(τ, r2bUnitCircle θ), rfl⟩ hb
    · dsimp only at hτ; rw [← hτ] at hb
      exact hArc θ hθ τ hb
  refine ⟨fun u₀ h1 h2 h3 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨r_sl, hrsl0, hSl⟩ := swAlphaBody_surfaceStage_base_slide_v3b st
      hKav_cl (bdyV2_v6StepDKbB_isClosed Qv) hU_open hSt_sh hOpen_av hV3B h1 hanc_lt h2 hanc_out h3 hanc_nobB
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := swAlphaBody_surfaceStage_seam_base_slide_v3b st j₂ e_rad
      hKav_cl (bdyV2_v6StepDKbB_isClosed Qv) hU_open hSt_sh hOpen_av hV3B hanc_lt hanc_out hanc_nobB
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := swAlphaBody_surfaceStage_torus_slide_v3b st j₂ θ₀ φ₀ hm
      hKav_cl (bdyV2_v6StepDKbB_isClosed Qv) hU_open hSt_sh hOpen_av hV3B hanc_lt hanc_out hanc_nobB
    exact finish hrsl0 hSl

/-- **100% Obstruction-14-Free `V3B` Stage-2 `GB` Full Vertical-Corridor Data (`BdyV2_06A` upgraded)**. -/
theorem swAlphaBody_stage2_GB_all_corridor_data_str_v3b
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hV3B : SwAlphaBodyV3BStageClear
      (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine swAlphaBody_stage2_GB_all_corridor_data_of_orthoCap_v3b Qv hLift hCorner_pw S1 hKind hExt
    S2_r1 W hS2_lf l j hV3B hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGB_avoid hGB_shell ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_B Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
    S2_r1 W S' hS'_cap l j
    (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
    (hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j''))
    hSph_shell
    (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn u hu hret v) fun hs2 =>
      (Set.disjoint_left.mp (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)
        ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩ hs2).elim)
    hS1_shell
    (fun s v hm => hm.elim
      (Set.disjoint_left.mp hTor_avoid
        ⟨_, ⟨(r2bOrthoPathB s, v), ⟨r2bOrthoPathB_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (swAlphaBody_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j true s v))

end Stage2V3BGB

#print axioms swAlphaBody_stage2_GB_anchor_corridor_data_of_orthoCap_v3b
#print axioms swAlphaBody_stage2_GB_all_corridor_data_of_orthoCap_v3b
#print axioms swAlphaBody_stage2_GB_all_corridor_data_str_v3b

end Poincare4DModern.Core
