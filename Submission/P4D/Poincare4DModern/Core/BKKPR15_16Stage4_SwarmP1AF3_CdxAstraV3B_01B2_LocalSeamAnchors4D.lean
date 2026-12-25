import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B1_BoundedAttachSlice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local anchor caps at an arbitrarily small clean outer collar

The signed attaching exit is taken inside the given collar before either anchor is
constructed. In the compact collar argument, clearance of the B attaching regions
is used only on this collar. The A and B anchor caps use their original Stage-1
orthogonal torus caps.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

open private bdyV2_stage2_baseInt_disj_torus bdyV2_orthoPath_disj_s2
  bdyV2_stage2_seam_collar_clear from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05B_Stage2GAGBAnchorCaps4D
open private bdyV2_euc2Prod_normal_dist from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma cdxAstraV3B_seam_collar_clear
    {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1)
    (ancPos : Bool) {t_lo t_hi α_hi : ℝ}
    (htlo0 : 0 < t_lo) (hthi_le : t_hi ≤ 1 / 4) (hαhi0 : 0 < α_hi)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hG_shell : G.bodyCarrier ⊆ U_shell)
    (hLocal : ∀ (u : Euc 2) (v : ClosedD2), 1 - t_hi ≤ ‖u‖ → ‖u‖ ≤ 1 - t_lo →
      G.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_avoid) :
    ∃ r_col : ℝ, 0 < r_col ∧
      ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ r_col →
        ∀ (α t : ℝ) (z : BoundaryS1),
          |α| ≤ α_hi → t_lo ≤ t → t ≤ t_hi →
          let x := euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, (1 + r₀) • z.1)
          x ∈ G.stage.baseOpenDom ∧
          G.stage.baseMap x ∈ U_shell ∧
          G.stage.baseMap x ∉ K_avoid ∧
          G.stage.baseMap x ∉ G.bodyCarrier := by
  obtain ⟨r₁, hr₁, h₁⟩ := bdyV2_stage2_seam_collar_clear G ancPos htlo0 hthi_le hαhi0
    isClosed_empty hU_open hG_shell (Set.disjoint_empty _)
  let A : Set (Euc 2) := {u | 1 - t_hi ≤ ‖u‖ ∧ ‖u‖ ≤ 1 - t_lo}
  have hA : IsCompact A := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr (by linarith [hu.2]))
  let B := euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hB : IsCompact B := (hA.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hpre : B ⊆ G.stage.baseOpenDom ∩ G.stage.baseMap ⁻¹' K_avoidᶜ := by
    rintro _ ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.2])⟩, ⟨v, hv⟩)
    have hp : q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (p := q) (by
        change (1 / 2 : ℝ) ≤ ‖u‖; linarith [hu.1])
    exact ⟨G.stage.base_subset_dom ⟨q, hp, rfl⟩, hLocal u ⟨v, hv⟩ hu.1 hu.2⟩
  obtain ⟨r₂, hr₂, h₂⟩ := hB.exists_thickening_subset_open
    (G.stage.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.stage.isOpen_baseOpenDom
      hK_cl.isOpen_compl) hpre
  refine ⟨min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂), ?_⟩
  intro r hr hle α t z hα htl hth
  obtain ⟨hdom, hsh, _, hbody⟩ := h₁ r hr (hle.trans (min_le_left _ _)) α t z hα htl hth
  let u := (1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1
  have hn : ‖u‖ = 1 - t := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by linarith),
      norm_rotAngle2D, norm_eq_one_of_boundaryS1, mul_one]
  have hbase : euc2ProdToEuc4 (u, z.1) ∈ B :=
    ⟨(u,z.1), ⟨⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, Metric.sphere_subset_closedBall z.2⟩, rfl⟩
  refine ⟨hdom, hsh, ?_, hbody⟩
  exact (h₂ (Metric.mem_thickening_iff.mpr ⟨_, hbase, by
    rw [bdyV2_euc2Prod_normal_dist _ _ hr]; linarith [hle.trans (min_le_right _ _)]⟩)).2

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}

theorem cdxAstraV3B_GA_anchor_cap_nobB_of_orthoCap
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {width : ℝ} (hwidth : 0 < width)
    (hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - width ≤ ‖u‖ → ‖u‖ < 1 →
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage.baseMap
        (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < min width (1 / 4) ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D_GA : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_GA (boundaryS1ToD2 z) =
            (S2_r1.GA l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D_GA)
            (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range D_GA ⊆ U_shell := by
  intro j' K_s2
  let GA := S2_r1.GA l j'
  obtain ⟨_, hS2_other_cl_all⟩ := bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  have hKother_cl : IsClosed K_other := hS2_other_cl_all ⟨l, Sum.inl j'⟩
  -- 1. Signed Stage-2 attaching-slice exit at `isB = false, ancPos = false` (`r2bNegOrthoS1`):
  obtain ⟨δ_seam, ε_star, hδs0, hδs_width, hδs_le, hεs0, _, _, hExit⟩ :=
    cdxAstraV3B_attach_slice_exit_bounded false false hwidth
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GA.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GA.stage.genus_pos hp).trans
        GA.stage.base_subset_dom)
      GA.stage.contMDiffOn_baseMap GA.stage.bij_fderiv_baseMap
      (fun p => (GA.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.1 j p))
      (bdyV2_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j false)
  -- 2. Far Stage-2 body & other branches avoid the orthogonal cylinder `C_{ε₁}`:
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    false false hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  -- 3. `b_B`-free Stage-1 ortho meridian cap at `(r2bNegOrthoS1, torusBaseE0)`:
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
  -- 4. Full cylinder `(θ = r2bNegOrthoS1)` avoids `v6StepDKbB Qv` & lies in `torusOpenDom j`:
  have hCyl_bB : ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 8 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_b → ∀ (w : BoundaryS1) (y : ℝ),
        let z := torusThickMap r2bNegOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • w.1)
        z ∈ (S1.t l).torusOpenDom j ∧ (S1.t l).torusMap j z ∉ v6StepDKbB Qv := by
    have hQ : (7 / 16 : ℝ) ^ 2 < ‖(r2bNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 := by
      have : ‖(r2bNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [r2bNegOrthoS1_coords.1, r2bNegOrthoS1_coords.2, torusBaseE0]; norm_num
      linarith
    cases hk : S1.kind l j with
    | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ := v0_stage1_localFill_collar_clear_capBdy
        Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun ε hε0 hεle w y => ?_⟩
      obtain ⟨hdom, _, hdisj⟩ := hlf ε hε0 hεle
      let φ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hmemT : torusThickMap r2bNegOrthoS1.1 φ.1 ((1 + ε) • w.1) ∈
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
        ⟨((r2bNegOrthoS1, φ), (1 + ε) • w.1), ⟨bdyV2Ortho_eq_r2bNegOrthoS1 ▸
          bdyV2Ortho_mem_torusPunctured2D_left false φ, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
      exact ⟨hdom hmemT, fun hb => Set.disjoint_left.mp hdisj ⟨_, hmemT, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)⟩
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      have hkk := hKind l j; have hke := hExt l j; rw [hk] at hkk hke
      obtain ⟨hα0, hα200, hρ8, _, _⟩ := hkk
      obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hke
      refine ⟨min (ε_ext / 2) (1 / 8 : ℝ), lt_min (half_pos hεext0) (by norm_num), min_le_right _ _,
        fun ε hε0 hεle w y => ?_⟩
      let φ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hvn : ‖(1 + ε) • w.1‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hhe := hExt_eq r2bNegOrthoS1 φ ((1 + ε) • w.1)
        (by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖])
        (by rw [hvn]; linarith [hεle.trans (min_le_left _ _)])
      refine ⟨hhe.1, fun hb => ?_⟩
      rw [hhe.2] at hb
      have h54 : ∀ i : Fin 2, |((1 + ε) • w.1) i| < 5 / 4 := fun i => by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + ε) • w.1) i).trans_eq hvn
        linarith [hεle.trans (min_le_right _ _)]
      exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        (by linarith : -Real.pi / 2 ≤ -(Real.pi / 2)) (by linarith [Real.pi_pos]) φ (h54 0) (h54 1) hb
  obtain ⟨ε_b, hεb0, _, hCyl_bB_at⟩ := hCyl_bB
  -- 5. Fix ONE `ε₁`, obtain `(t_lo, t_hi, α_hi, t_anc, r_pos)`, and obtain `D_μ`:
  let ε₁ : ℝ := min (min ε_star ε_c) (min ε_μ ε_b)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hεs0 hεc0) (lt_min hεμ0 hεb0)
  have hε₁_star : ε₁ ≤ ε_star := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_c : ε₁ ≤ ε_c := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_μ : ε₁ ≤ ε_μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_b : ε₁ ≤ ε_b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D_μ, hDμ_bdry, hDμ_avoid, hDμ_shell⟩ := hDμ_fam ε₁ hε₁0 hε₁_μ
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  -- 6. Shrink `r₀ ≤ r_col` so `H_seam` collar avoids `K_ext ∪ v6StepDKbB ∪ S1.T l ∪ K_other ∪ GA`:
  let K_seam_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    ((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hLocal_av : ∀ (u : Euc 2) (v : ClosedD2), 1 - t_hi ≤ ‖u‖ → ‖u‖ ≤ 1 - t_lo →
      GA.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_seam_av := by
    intro u v hu hv hm
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, v)
    have hq : q ∈ puncturedDiscBase GA.stage.toThickened.genus GA.stage.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase GA.stage.genus_pos (p := q) (by
        change (1 / 2 : ℝ) ≤ ‖u‖; linarith)
    have hyG : GA.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ GA.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, GA.stage.thickening_eq]
      exact Or.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hynB := bdyV2_stage_basePt_not_bdry' GA.stage hq (by change ‖u‖ < 1; linarith)
    rcases hm with ((hKe | hKb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact hCollar u v (by linarith) (by linarith) hKb
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := cdxAstraV3B_seam_collar_clear GA false htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl hU_open hGA_shell hLocal_av
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε₁) • q.1.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg).prodMk
           ((continuous_subtype_val.comp continuous_fst).const_smul (1 + ε₁))))
       fun q => (hCyl_bB_at ε₁ hε₁0 hε₁_b q.1 q.2).1⟩
  have hF_tau : ∀ x y : ℝ,
      F_cyl (r2bUnitCircle x, y) = (S1.t l).torusMap j (bdyV2_tau false false (WithLp.toLp 2 ![0, y, x, ε₁])) := by
    intro x y; apply congrArg ((S1.t l).torusMap j)
    unfold bdyV2_tau; simp [bdyV2Ortho_eq_r2bNegOrthoS1, bdyV2NormSgn, rotAngle2D_zero]
  refine ⟨t_anc, min r_pos r_col, by linarith, lt_min (by linarith) (by linarith), lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, θ₀, H_seam, hp_bd, _, _, _, hRay, hBack, hH0, hH1, hHbox⟩ :=
    hExit_r r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
  obtain ⟨H_rad, D_outer, hR0, hR1, hR_ray, hDout_sub⟩ :=
    bdyV2_stage2_outer_commutator_cap_of_pIn F_cyl D_μ
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.1, hDμ_bdry z])
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.2, hDμ_bdry z])
      p_in
      (fun z hz => by have := (hp_bd z).1; rw [hz, norm_zero] at this; norm_num at this)
      (fun z => ⟨by linarith [(hp_bd z).2.1, Real.pi_gt_three], by linarith [(hp_bd z).2.2, Real.pi_gt_three]⟩)
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by
    rw [hH1 z, hR0 z, hF_tau]
  let H_all := bdyV2ConcatHomotopy H_seam H_rad hGlue
  obtain ⟨hA0, hA1, hA_mem⟩ := bdyV2ConcatHomotopy_props H_seam H_rad hGlue
  let D_GA := bdyV2GlueHomotopyToDisk H_all D_outer (fun z => (hA1 z).trans (hR1 z))
  obtain ⟨hDG0, hDG_sub⟩ := bdyV2GlueHomotopyToDisk_props H_all D_outer (fun z => (hA1 z).trans (hR1 z))
  -- Common cylinder-point clearance (outside `K_seam`):
  have hCyl_pt_ok : ∀ x y : ℝ,
      (∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
        (S1.t l).torusMap j (bdyV2_tau false false (WithLp.toLp 2 ![0, y, x, ε₁])) ≠
          GA.stage.baseMap (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho false).1, v))) →
      F_cyl (r2bUnitCircle x, y) ∈ U_shell ∧
      F_cyl (r2bUnitCircle x, y) ∉
        K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2 := fun x y hns => by
    obtain ⟨_, hsh, hne, hns1, hnfar, hnoth⟩ := hCyl_far y x ε₁ hε₁0 hε₁_c
    rw [hF_tau]
    refine ⟨hsh, fun hm => ?_⟩
    rcases hm with ((hKe | hKb) | hS1) | hKs2
    · exact hne hKe
    · exact (hCyl_bB_at ε₁ hε₁0 hε₁_b (r2bUnitCircle x) y).2 (by rw [← hF_tau] at hKb; exact hKb)
    · exact hns1 hS1
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; refine hnfar ⟨hGA, ?_⟩
          rintro ⟨_, ⟨α, t, v, hα, ht0, htl, hv, rfl⟩, hEq⟩
          exact hns α t v hα ht0 htl hv hEq.symm
        · exact (hnoth m j'').1 (by simp) he hGA
      · exact (hnoth m j'').2.2.2 (by simp) hGB
  refine ⟨D_GA, fun z => by rw [hDG0 z, hA0 z, hH0 z, bdyV2Ortho_eq_r2bNegOrthoS1], ?_, ?_⟩
  · rw [Set.disjoint_left]; intro pt hpt hbad
    rcases hDG_sub hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq] at hbad
        obtain ⟨_, _, hnav, hnb⟩ := hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2
        rcases hbad with ((hKe | hKb) | hS1) | hKs2
        · exact hnav (Or.inl (Or.inl (Or.inl hKe)))
        · exact hnav (Or.inl (Or.inl (Or.inr hKb)))
        · exact hnav (Or.inl (Or.inr hS1))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGA
            · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩))
          · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩))
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq] at hbad
        exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).2 hbad
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hbad
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).2 hbad
      · exact Set.disjoint_left.mp hDμ_avoid hDμm (by
          rcases hbad with ((hKe | hKb) | hS1) | hKs2
          · exact Or.inl (Or.inl (Or.inl hKe))
          · exact Or.inl (Or.inr hKb)
          · exact Or.inr hS1
          · exact Or.inl (Or.inl (Or.inr hKs2)))
  · rintro pt hpt
    rcases hDG_sub hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ]; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq]; exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.1
      · dsimp only at hτ; rw [← hτ]; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq]; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).1
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq]
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).1
      · exact hDμ_shell hDμm

theorem cdxAstraV3B_GA_anchor_cap_nobB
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
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {width : ℝ} (hwidth : 0 < width)
    (hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - width ≤ ‖u‖ → ‖u‖ < 1 →
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage.baseMap
        (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < min width (1 / 4) ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D_GA : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_GA (boundaryS1ToD2 z) =
            (S2_r1.GA l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D_GA)
            (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range D_GA ⊆ U_shell := by
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hTor_sub_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  exact cdxAstraV3B_GA_anchor_cap_nobB_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 
    hS2_lf l j hwidth hCollar hK_cl hU_open (hS1_avoid.mono_left hTor_sub_S1) (hTor_sub_S1.trans hS1_shell)
    hGA_avoid hGA_shell
    (r2b_stage1_ortho_meridian_cap_nobB_A Qv hLift hCorner_pw S1 hKind hExt S2_r1 S' l j
      (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
      ((hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
        Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j'')).union_right
        (Set.disjoint_iUnion_right.mpr fun k => hS'_cap l k))
      hSph_shell
      (((hS1_avoid.mono_left hRet_sub_S1).union_right
        (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)).union_right
        (Set.disjoint_iUnion_right.mpr fun k => W.hRetBase_clear_capBdy k l))
      (hRet_sub_S1.trans hS1_shell)
      (fun s v => by
        have hmS1 : (S1.t l).torusMap j (torusThickMap (r2bOrthoPathA s).1.1 (r2bOrthoPathA s).2.1 v.1) ∈
            (S1.T l).stage.toThickened.thickening :=
          hTor_sub_S1 ⟨_, ⟨(r2bOrthoPathA s, v), ⟨r2bOrthoPathA_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩
        exact ⟨fun hm => hm.elim (Set.disjoint_left.mp hS1_avoid hmS1)
          (bdyV2_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j false s v), hS1_shell hmS1⟩))

theorem cdxAstraV3B_GB_anchor_corridor_data_of_orthoCap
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
    {width : ℝ} (hwidth : 0 < width)
    (hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - width ≤ ‖u‖ → ‖u‖ < 1 →
      (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage.baseMap
        (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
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
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < min width (1 / 4) ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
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
  have hKMB_cl : IsClosed (v6StepDKMB Qv W.M_B) := by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let p₀ : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W.M_B k).disc.framing) := by
      refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf fun R => ?_
      obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
      refine ⟨R + L, fun k x hx hxr => ?_⟩
      let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
      have hy_MB : y ∈ Set.range (W.M_B k).disc.framing :=
        ⟨p₀.1, (W.M_B k).disc.agrees_boundary p₀⟩
      have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
        Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
      have hd : |(r x).1 - (r y).1| ≤ L := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (W.validMB.hSmall k x hx y hy_MB).le.trans (hL _ hxr)
      exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
    exact (hMB_lf.subset fun k => (W.M_B k).disc.range_core_subset).isClosed_iUnion fun k =>
      (isCompact_range (W.M_B k).disc.core.continuous).isClosed
  -- 1. Signed Stage-2 attaching-slice exit at `isB = true, ancPos = true` (`s32cOrthoS1`):
  obtain ⟨δ_seam, ε_star, hδs0, hδs_width, hδs_le, hεs0, _, _, hExit⟩ :=
    cdxAstraV3B_attach_slice_exit_bounded true true hwidth
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GB.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GB.stage.genus_pos hp).trans
        GB.stage.base_subset_dom)
      GB.stage.contMDiffOn_baseMap GB.stage.bij_fderiv_baseMap
      (fun p => (GB.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.2 j p))
      (bdyV2_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j true)
  -- 2. Far Stage-2 body & other branches avoid `C_{ε₁}`:
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    true true hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  -- 3. `b_B`-free Stage-1 ortho meridian cap at `(torusBaseE0, s32cOrthoS1)`:
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
  -- 4. Stage-1 torus collar avoids `v6StepDKMB Qv W.M_B` & lies in `torusOpenDom j`:
  obtain ⟨ε_mb, hεmb0, _, hCol_mb⟩ := v0_torus_collar_clear_obs_and_KMB Qv hLift S1 S2_r1 W l j
    hK_cl hU_open hTor_avoid hTor_shell
  -- 5. Wide corridor `|x| ≤ 2 / 5 ∨ x = π` avoids `v6StepDKbB Qv`:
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
  -- 6. Fix ONE `ε₁`, construct `F_cyl`, `D_μ`, and get `(t_lo, t_hi, α_hi, t_anc, r_pos)`:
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
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  -- 7. Shrink `r₀ ≤ r_col` so `H_seam` collar avoids `K_ext ∪ v6StepDKbB ∪ v6StepDKMB ∪ S1.T l ∪ K_other ∪ GB`:
  let K_seam_av : Set M :=
    K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    (((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union hKMB_cl).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hLocal_av : ∀ (u : Euc 2) (v : ClosedD2), 1 - t_hi ≤ ‖u‖ → ‖u‖ ≤ 1 - t_lo →
      GB.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_seam_av := by
    intro u v hu hv hm
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, v)
    have hq : q ∈ puncturedDiscBase GB.stage.toThickened.genus GB.stage.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase GB.stage.genus_pos (p := q) (by
        change (1 / 2 : ℝ) ≤ ‖u‖; linarith)
    have hyG : GB.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ GB.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, GB.stage.thickening_eq]
      exact Or.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hynB := bdyV2_stage_basePt_not_bdry' GB.stage hq (by change ‖u‖ < 1; linarith)
    rcases hm with (((hKe | hKb) | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · exact hCollar u v (by linarith) (by linarith) hKb
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := cdxAstraV3B_seam_collar_clear GB true htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl hU_open hGB_shell hLocal_av
  refine ⟨t_anc, min r_pos r_col, by linarith, lt_min (by linarith) (by linarith), lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, θ₀, H_seam, hp_bd, _, hθ₀_z, hθ₀_pos, hRay, hBack, hH0, hH1, hHbox⟩ :=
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
  -- Corridor half-width `δ_arc > 0` around exact IVT zero `θ₀`:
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
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by
    rw [hH1 z, hR0 z, hF_tau]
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
  · -- Disjoint from `K_ext ∪ S1.T l ∪ K_s2`:
    rw [Set.disjoint_left]; intro pt hpt hbad
    rcases hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq] at hbad
        obtain ⟨_, _, hnav, hnb⟩ := hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2
        rcases hbad with (hKe | hS1) | hKs2
        · exact hnav (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
        · exact hnav (Or.inl (Or.inr hS1))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩))
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGB
            · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩))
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
  · -- Subset of `U_shell`:
    rintro pt (⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩)
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ]; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq]; exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.1
      · dsimp only at hτ; rw [← hτ]; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq]; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).1
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq]
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).1
      · exact hDtor_shell (hDμ_sub hDμm)
  · -- `H_seam_rad` avoids `v6StepDKMB Qv W.M_B`:
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hmb
    rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
      rw [hEq] at hmb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.2.1
        (Or.inl (Or.inl (Or.inr hmb)))
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨lam, _, _, _, _, hEq⟩ := hR_ray τ z
      rw [hEq] at hmb
      exact Set.disjoint_left.mp hTcol_noMB ⟨_, hCyl_mem_Tcol _ _, rfl⟩ hmb
  · -- `D_outer` avoids `v6StepDKbB Qv`:
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hb
    rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, _⟩, hEq⟩ | hDμm
    · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hb
      exact hCor_bB_at ε₁ hε₁0 hε₁_b Real.pi y (Or.inr rfl) hb
    · exact Set.disjoint_left.mp hDtor_avoid (hDμ_sub hDμm) (Or.inl (Or.inr hb))
  · -- `H_seam_rad` avoids `v6StepDKbB Qv` along the corridor arc `|θ - θ₀| ≤ δ_arc`:
    intro θ hθ s hb
    rcases hA_mem s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ (r2bUnitCircle θ)
      rw [hEq] at hb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t (r2bUnitCircle θ) hα ht1 ht2).2.2.1
        (Or.inl (Or.inl (Or.inl (Or.inr hb))))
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

theorem cdxAstraV3B_GB_anchor_corridor_data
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
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {width : ℝ} (hwidth : 0 < width)
    (hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - width ≤ ‖u‖ → ‖u‖ < 1 →
      (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage.baseMap
        (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < min width (1 / 4) ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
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
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hTor_sub_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  exact cdxAstraV3B_GB_anchor_corridor_data_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 W 
    hS2_lf l j hwidth hCollar hK_cl hU_open (hS1_avoid.mono_left hTor_sub_S1) (hTor_sub_S1.trans hS1_shell)
    hGB_avoid hGB_shell
    (r2b_stage1_ortho_meridian_cap_nobB_B Qv hLift hCorner_pw S1 hKind hExt S2_r1 S' l j
      (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
      ((hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
        Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j'')).union_right
        (Set.disjoint_iUnion_right.mpr fun k => hS'_cap l k))
      hSph_shell
      (((hS1_avoid.mono_left hRet_sub_S1).union_right
        (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)).union_right
        (Set.disjoint_iUnion_right.mpr fun k => W.hRetBase_clear_capBdy k l))
      (hRet_sub_S1.trans hS1_shell)
      (fun s v => by
        have hmS1 : (S1.t l).torusMap j (torusThickMap (r2bOrthoPathB s).1.1 (r2bOrthoPathB s).2.1 v.1) ∈
            (S1.T l).stage.toThickened.thickening :=
          hTor_sub_S1 ⟨_, ⟨(r2bOrthoPathB s, v), ⟨r2bOrthoPathB_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩
        exact ⟨fun hm => hm.elim (Set.disjoint_left.mp hS1_avoid hmS1)
          (bdyV2_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j true s v), hS1_shell hmS1⟩))

#print axioms cdxAstraV3B_GA_anchor_cap_nobB_of_orthoCap
#print axioms cdxAstraV3B_GA_anchor_cap_nobB
#print axioms cdxAstraV3B_GB_anchor_corridor_data_of_orthoCap
#print axioms cdxAstraV3B_GB_anchor_corridor_data

end Poincare4DModern.Core
