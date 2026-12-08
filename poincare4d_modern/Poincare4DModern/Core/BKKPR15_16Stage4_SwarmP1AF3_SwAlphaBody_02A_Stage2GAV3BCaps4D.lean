import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_01_PuncturedSurfaceSlide4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D

/-!
# Path Alpha V3B Stage-2 `GA` (`b_B`-Free) Anchor & Full Meridian Caps (`SwAlphaBody_02A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_02A_Stage2GAV3BCaps4D`)

Compact `<35 KB` module upgrading `BdyV2_05B`/`05C`/`06A` Stage-2 `GA` caps from frozen `V3` to
bare `V0Round1WitnessV2Gen` + `SwAlphaBodyV3BStageClear` (with `3/4 ≤ ‖u‖ < 1` outer collar):
- `swAlphaBody_stage2_seam_collar_clear_v3b` (shared by `GA` and `GB`),
- `swAlphaBody_stage2_baseInt_disj_torus` & `swAlphaBody_str_orthoPath_disj_s2` & `swAlphaBody_anchor_open_in_disc`,
- `swAlphaBody_stage2_GA_anchor_cap_nobB_of_orthoCap_v3b`,
- `swAlphaBody_stage2_GA_all_caps_nobB_of_orthoCap_v3b`,
- `swAlphaBody_stage2_GA_all_caps_str_nobB_v3b`.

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

section Stage2V3BSharedAndGA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- **`V3B` Stage-2 Seam-Collar Clearance**:
Upgrades `BdyV2_05B.bdyV2_stage2_seam_collar_clear` using ONLY `hV3B.hOuter_clear` on `3/4 ≤ 1 - t < 1`! -/
theorem swAlphaBody_stage2_seam_collar_clear_v3b
    {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1)
    (ancPos : Bool) {t_lo t_hi α_hi : ℝ}
    (htlo0 : 0 < t_lo) (hthi_le : t_hi ≤ 1 / 4) (_hαhi0 : 0 < α_hi)
    {K_avoid K_bB U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hU_open : IsOpen U_shell)
    (hG_shell : G.bodyCarrier ⊆ U_shell)
    (hOpen_avoid : Disjoint (G.bodyCarrier \ Set.range b.map) K_avoid)
    (hV3B : SwAlphaBodyV3BStageClear G.stage K_bB) :
    ∃ r_col : ℝ, 0 < r_col ∧
      ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ r_col →
        ∀ (α t : ℝ) (z : BoundaryS1),
          |α| ≤ α_hi → t_lo ≤ t → t ≤ t_hi →
          let x := euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, (1 + r₀) • z.1)
          x ∈ G.stage.baseOpenDom ∧
          G.stage.baseMap x ∈ U_shell ∧
          G.stage.baseMap x ∉ K_avoid ∪ K_bB ∧
          G.stage.baseMap x ∉ G.bodyCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    G.stage.isOpen_baseOpenDom hPB_cpt G.stage.base_subset_dom
    G.stage.contMDiffOn_baseMap G.stage.bij_fderiv_baseMap G.stage.injOn_base
  let K_tor : Set M := ⋃ j₂ : Fin G.stage.toThickened.genus, G.stage.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((G.stage.contMDiffOn_torusMap j₂).continuousOn.mono (G.stage.torus_subset_dom j₂))).isClosed
  let U_M : Set M := U_shell ∩ (K_avoid ∪ K_bB)ᶜ ∩ K_torᶜ
  have hUM_open : IsOpen U_M := (hU_open.inter (hK_cl.union hKbB_cl).isOpen_compl).inter hKtor_cl.isOpen_compl
  let U_E : Set Euc4 := G.stage.baseOpenDom ∩ G.stage.baseMap ⁻¹' U_M
  have hUE_open : IsOpen U_E :=
    G.stage.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.stage.isOpen_baseOpenDom hUM_open
  let S_box : Set ((ℝ × ℝ) × ClosedD2) := (Set.Icc (-α_hi) α_hi ×ˢ Set.Icc t_lo t_hi) ×ˢ Set.univ
  have hSbox_cpt : IsCompact S_box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  let φ_box : (ℝ × ℝ) × ClosedD2 → Euc4 := fun q =>
    euc2ProdToEuc4 ((1 - q.1.2) • rotAngle2D q.1.1 (bdyV2Ortho ancPos).1, q.2.1)
  have hφ_c : Continuous φ_box := by
    have hrot : Continuous (fun α : ℝ => rotAngle2D α (bdyV2Ortho ancPos).1) := by
      have hEq : (fun α : ℝ => rotAngle2D α (bdyV2Ortho ancPos).1) = fun α =>
          WithLp.toLp 2 ![-(bdyV2AncSgn ancPos * Real.sin α), bdyV2AncSgn ancPos * Real.cos α] :=
        funext fun α => bdyV2_rotAngle2D_ortho ancPos α
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
        fin_cases i
        · exact (continuous_const.mul Real.continuous_sin).neg
        · exact continuous_const.mul Real.continuous_cos
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.sub (continuous_snd.comp continuous_fst)).smul
        (hrot.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hBox_sub : φ_box '' S_box ⊆ U_E := by
    rintro _ ⟨⟨⟨α, t⟩, v⟩, ⟨⟨_, ht⟩, _⟩, rfl⟩
    have hu_norm : ‖(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1‖ = 1 - t := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), norm_rotAngle2D,
        norm_eq_one_of_boundaryS1, mul_one]
    let p : StandardHandle :=
      (⟨(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1,
        mem_closedBall_zero_iff.mpr (by rw [hu_norm]; linarith [ht.1])⟩, v)
    have hp_pb : p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (by rw [hu_norm]; linarith [ht.2])
    have hp_dom : handleToEuc4 p ∈ G.stage.baseOpenDom := G.stage.base_subset_dom ⟨p, hp_pb, rfl⟩
    have hp_body : G.stage.baseMap (handleToEuc4 p) ∈ G.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    have hp_not_b : G.stage.baseMap (handleToEuc4 p) ∉ Set.range b.map :=
      swAlphaBody_stage_basePt_not_bdry G.stage hp_pb (by change ‖_‖ < 1; rw [hu_norm]; linarith [ht.1])
    have hp_not_tor : G.stage.baseMap (handleToEuc4 p) ∉ K_tor := by
      intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
      refine swAlphaBody_stage_basePt_not_torus G.stage hp_pb j₂ ?_ hj₂
      by_contra hle; push Not at hle
      have hlt := punctureBall_norm_lt_quarter G.stage.genus_pos j₂ hle
      change ‖(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1‖ < 1 / 4 at hlt
      rw [hu_norm] at hlt; linarith [ht.2]
    refine ⟨hp_dom, ⟨⟨hG_shell hp_body, fun hm => hm.elim
      (Set.disjoint_left.mp hOpen_avoid ⟨hp_body, hp_not_b⟩)
      (hV3B.hOuter_clear _ v (by rw [hu_norm]; linarith [ht.2]) (by rw [hu_norm]; linarith [ht.1]))⟩, hp_not_tor⟩⟩
  obtain ⟨r_u, hru0, hru_sub⟩ := (hSbox_cpt.image hφ_c).exists_thickening_subset_open hUE_open hBox_sub
  refine ⟨min (r_u / 2) (r_inj / 2), lt_min (half_pos hru0) (half_pos hrinj0), fun r₀ hr₀0 hr₀le α t z hα ht1 ht2 => ?_⟩
  let u : Euc 2 := (1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1
  let x₀ : Euc4 := euc2ProdToEuc4 (u, z.1)
  let x : Euc4 := euc2ProdToEuc4 (u, (1 + r₀) • z.1)
  have hdist : dist x x₀ = r₀ := swAlphaBody_euc2Prod_normal_dist u z hr₀0
  have hx₀_box : x₀ ∈ φ_box '' S_box :=
    ⟨((α, t), boundaryS1ToD2 z), ⟨⟨abs_le.mp hα, ⟨ht1, ht2⟩⟩, trivial⟩, rfl⟩
  have hx_UE : x ∈ U_E := hru_sub (Metric.mem_thickening_iff.mpr
    ⟨x₀, hx₀_box, by rw [hdist]; linarith [hr₀le.trans (min_le_left _ _)]⟩)
  have hu_norm : ‖u‖ = 1 - t := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by linarith [ht2]), norm_rotAngle2D,
      norm_eq_one_of_boundaryS1, mul_one]
  let p₀ : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by rw [hu_norm]; linarith [ht1])⟩, boundaryS1ToD2 z)
  have hx₀_pb : x₀ ∈ handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
    ⟨p₀, bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos
      (by change (1 / 2 : ℝ) ≤ ‖u‖; rw [hu_norm]; linarith [ht2]), rfl⟩
  have hx_not_body : G.stage.baseMap x ∉ G.bodyCarrier := by
    intro hb; rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq] at hb
    rcases hb with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
    · have hEq := hrinj
        (Metric.mem_thickening_iff.mpr ⟨x₀, hx₀_pb, by rw [hdist]; linarith [hr₀le.trans (min_le_right _ _)]⟩)
        (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
      have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
      simp only [x, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    · exact hx_UE.2.2 htor
  exact ⟨hx_UE.1, hx_UE.2.1.1, hx_UE.2.1.2, hx_not_body⟩

lemma swAlphaBody_stage2_baseInt_disj_torus
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let G_base : Euc4 → M := if isB then (S2_r1.GB l j').stage.baseMap else (S2_r1.GA l j').stage.baseMap
    ∀ (u v : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      G_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro j' G_base u v hu1 hu2 hv hmem
  have mk : ∀ {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1),
      G.bodyCarrier ∩ (S1.T l).stage.toThickened.thickening = Set.range b.map →
      G.stage.baseMap (euc2ProdToEuc4 (u, v)) ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D → False := by
    intro K' b G hseam hm
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hp_pb := bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (p := p) hu1
    have hp_body : G.stage.baseMap (handleToEuc4 p) ∈ G.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    have hp_s1 : G.stage.baseMap (handleToEuc4 p) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hm⟩)
    rcases (hseam ▸ ⟨hp_body, hp_s1⟩ : G.stage.baseMap (handleToEuc4 p) ∈ Set.range b.map) with ⟨q, hq⟩
    have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (p := q.1)
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
    have hEq := G.stage.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
      (hq.symm.trans (G.stage.agrees_b q).symm)
    have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p] at h1
    rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
  cases isB
  · exact mk (S2_r1.GA l j') (S2_r1.seamA l j') hmem
  · exact mk (S2_r1.GB l j') (S2_r1.seamB l j') hmem

lemma swAlphaBody_str_orthoPath_disj_s2
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool)
    (s : unitInterval) (v : ClosedD2) :
    let γ := if isB then r2bOrthoPathB else r2bOrthoPathA
    (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  cases isB <;> dsimp only
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathA_props.2.2.1 s) ?_ ?_ v
    · let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩
    · change (1 : ℝ) ≥ 0; norm_num
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathB_props.2.2.1 s) ?_ ?_ v
    · change (1 : ℝ) ≥ 0; norm_num
    · let t : ℝ := (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩

lemma swAlphaBody_anchor_open_in_disc {g : ℕ} (hg : 1 ≤ g) {t_anc : ℝ}
    (ht0 : 0 < t_anc) (ht1 : t_anc < 1 / 4) (w : BoundaryS1) :
    ‖(1 - t_anc) • w.1‖ < 1 ∧
    (3 / 4 : ℝ) ≤ ‖(1 - t_anc) • w.1‖ ∧
    ∀ j : Fin g, punctureRadius g < ‖(1 - t_anc) • w.1 - punctureCenter g j‖ := by
  have hn : ‖(1 - t_anc) • w.1‖ = 1 - t_anc := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  refine ⟨by linarith, by linarith, fun j => ?_⟩
  by_contra hle; push Not at hle
  have := punctureBall_norm_lt_quarter hg j hle; linarith

/-- **`V3B` Stage-2 `GA` Anchor Meridian Cap (100% `b_B`-FREE, ZERO `W3`!)**. -/
theorem swAlphaBody_stage2_GA_anchor_cap_nobB_of_orthoCap_v3b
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
    (hV3B : SwAlphaBodyV3BStageClear
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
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
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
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
  obtain ⟨δ_seam, ε_star, hδs0, hδs_le, hεs0, _, _, hExit⟩ :=
    bdyV2_stage2_attach_slice_exit_4d false false
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GA.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GA.stage.genus_pos hp).trans
        GA.stage.base_subset_dom)
      GA.stage.contMDiffOn_baseMap GA.stage.bij_fderiv_baseMap
      (fun p => (GA.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.1 j p))
      (swAlphaBody_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j false)
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    false false hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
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
  let ε₁ : ℝ := min (min ε_star ε_c) (min ε_μ ε_b)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hεs0 hεc0) (lt_min hεμ0 hεb0)
  have hε₁_star : ε₁ ≤ ε_star := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_c : ε₁ ≤ ε_c := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_μ : ε₁ ≤ ε_μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_b : ε₁ ≤ ε_b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D_μ, hDμ_bdry, hDμ_avoid, hDμ_shell⟩ := hDμ_fam ε₁ hε₁0 hε₁_μ
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, _, _, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  let K_seam_av : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    (hK_cl.union (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (GA.bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j').map) K_seam_av := by
    rw [Set.disjoint_left]; rintro y ⟨hyG, hynB⟩ hm
    rcases hm with (hKe | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := swAlphaBody_stage2_seam_collar_clear_v3b GA false htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl (bdyV2_v6StepDKbB_isClosed Qv) hU_open hGA_shell hOpen_av hV3B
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
  refine ⟨t_anc, min r_pos r_col, by linarith, by linarith, lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, _, H_seam, hp_bd, _, _, _, hRay, hBack, hH0, hH1, hHbox⟩ :=
    hExit_r r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
  obtain ⟨H_rad, D_outer, hR0, hR1, hR_ray, hDout_sub⟩ :=
    bdyV2_stage2_outer_commutator_cap_of_pIn F_cyl D_μ
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.1, hDμ_bdry z])
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.2, hDμ_bdry z])
      p_in
      (fun z hz => by have := (hp_bd z).1; rw [hz, norm_zero] at this; norm_num at this)
      (fun z => ⟨by linarith [(hp_bd z).2.1, Real.pi_gt_three], by linarith [(hp_bd z).2.2, Real.pi_gt_three]⟩)
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by rw [hH1 z, hR0 z, hF_tau]
  let H_all := bdyV2ConcatHomotopy H_seam H_rad hGlue
  obtain ⟨hA0, hA1, hA_mem⟩ := bdyV2ConcatHomotopy_props H_seam H_rad hGlue
  let D_GA := bdyV2GlueHomotopyToDisk H_all D_outer (fun z => (hA1 z).trans (hR1 z))
  obtain ⟨hDG0, hDG_sub⟩ := bdyV2GlueHomotopyToDisk_props H_all D_outer (fun z => (hA1 z).trans (hR1 z))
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
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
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
        · exact hnav (Or.inr hKb)
        · exact hnav (Or.inl (Or.inl (Or.inr hS1)))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGA
            · exact hnav (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩)))
          · exact hnav (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩)))
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq] at hbad; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).2 hbad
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

/-- **`V3B` Stage-2 `GA` Full Meridian Caps from Any Stage-1 Ortho Cap (`BdyV2_05C` upgraded, ZERO `W3`!)**. -/
theorem swAlphaBody_stage2_GA_all_caps_nobB_of_orthoCap_v3b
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
    (hV3B : SwAlphaBodyV3BStageClear
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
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
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  intro j' st K_bad
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ :=
    swAlphaBody_stage2_GA_anchor_cap_nobB_of_orthoCap_v3b Qv hLift hCorner_pw S1 hKind hExt S2_r1
      hS2_lf l j hV3B hK_cl hU_open hTor_avoid hTor_shell hGA_avoid hGA_shell hOrthoCap
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inl j'⟩
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKav_cl : IsClosed K_av :=
    (hK_cl.union (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (st.toThickened.thickening \ Set.range ((S1.T l).stage.toThickened.basisA j').map) K_av := by
    rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j'), Set.disjoint_left]
    rintro y ⟨hyG, hynB⟩ hm
    rcases hm with (hKe | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  have hBad_sub : K_bad ⊆ K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening := by
    rintro y (((hKe | hKb) | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hKe)))
    · exact Or.inl (Or.inr hKb)
    · exact Or.inl (Or.inl (Or.inl (Or.inr hS1)))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩)))
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩)))
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')]
  obtain ⟨hanc_lt, hanc_34, hanc_out⟩ := swAlphaBody_anchor_open_in_disc st.genus_pos ht0 ht1 r2bNegOrthoS1
  have hanc_nobB : st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, 0)) ∉ v6StepDKbB Qv :=
    hV3B.hOuter_clear _ ⟨0, mem_closedBall_self zero_le_one⟩ hanc_34 hanc_lt
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ v6StepDKbB Qv ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      ∃ r_max > 0, ∀ r₀, 0 < r₀ → r₀ ≤ r_max → ∃ D : C(ClosedD2, M),
        (∀ z, D (boundaryS1ToD2 z) = bd r₀ z) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H, hH0, hH1, hH_av, hH_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨D_a, hDa0, hDa_av, hDa_sh⟩ := hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let D := bdyV2GlueHomotopyToDisk H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    obtain ⟨hD0, hD_sub⟩ := bdyV2GlueHomotopyToDisk_props H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    exact ⟨D, fun z => (hD0 z).trans (hH0 z),
      ((hH_av.mono_right hBad_sub).union_left hDa_av).mono_left hD_sub,
      hD_sub.trans (Set.union_subset hH_sh hDa_sh)⟩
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

/-- **100% Obstruction-14-Free `V3B` Stage-2 `GA` Full Meridian Caps (`BdyV2_06A` upgraded, bare `V0Round1WitnessV2Gen`!)**. -/
theorem swAlphaBody_stage2_GA_all_caps_str_nobB_v3b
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
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine swAlphaBody_stage2_GA_all_caps_nobB_of_orthoCap_v3b Qv hLift hCorner_pw S1 hKind hExt S2_r1
    hS2_lf l j hV3B hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGA_avoid hGA_shell ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_A Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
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
        ⟨_, ⟨(r2bOrthoPathA s, v), ⟨r2bOrthoPathA_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (swAlphaBody_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j false s v))

end Stage2V3BSharedAndGA

#print axioms swAlphaBody_stage2_seam_collar_clear_v3b
#print axioms swAlphaBody_stage2_GA_anchor_cap_nobB_of_orthoCap_v3b
#print axioms swAlphaBody_stage2_GA_all_caps_nobB_of_orthoCap_v3b
#print axioms swAlphaBody_stage2_GA_all_caps_str_nobB_v3b

end Poincare4DModern.Core
