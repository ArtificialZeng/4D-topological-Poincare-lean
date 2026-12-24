/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamB2B_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6_NativeCollarAndDockClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam B2: Full `Z_extra` Obstacle Builder for `Step1PreRouteB_4D` -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamB2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev B2Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Full per-crossing closed obstacle `Z_extra p` builder for `Step1PreRouteB_4D`. -/
theorem s1pssB2_Zextra_closed_and_clear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, B2Cap R false i} {CB_ext : ∀ i, B2Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_flank Z_ramp : Set M}
    (hZout_cl : IsClosed Z_out_env)
    (hZout_cores : ∀ z, Disjoint Z_out_env (Set.range (G.C z).disc.core))
    (hZf_cl : IsClosed Z_flank) (hZf_cores : ∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank)
    (hZr_cl : IsClosed Z_ramp) (hZr_cores : ∀ z, Disjoint Z_ramp (Set.range (G.C z).disc.core))
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlf_sub : LocallyFinite (fun q : S2BPuncIdx Sel => Φ_sub q '' swFinalGroupA4Usub))
    {Z_bad : S2BPuncIdx Sel → Set M}
    (hZbad_cl : ∀ p, IsClosed (Z_bad p))
    {r_turn : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε_t s_ring α_ring t_p : S2BPuncIdx Sel → ℝ}
    {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    (hε0 : ∀ p, 0 < ε_t p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
    (hthird : ∀ p i (q : ClosedD2),
      (G.C i).disc.core q ∈ ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε_t p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} →
      i = p.1 ∨ i = (Sel.partner p.1 p.2).1)
    (hs_ring : ∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
      ‖(Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1‖ = G.r_col (Sel.partner p.1 p.2).1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p),
        ‖(Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1‖ < G.r_col (Sel.partner p.1 p.2).1))
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
      ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hRay : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub)) ((G.C (Sel.partner p.1 p.2).1).disc.core ''
        {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0}))
    (hZbad_inner : ∀ p i, Disjoint (Z_bad p) ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hZbad_ray : ∀ p, Disjoint (Z_bad p) ((G.C (Sel.partner p.1 p.2).1).disc.core ''
      {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0}))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_ch_clear : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      a x i / 2 ≤ ‖u'.1 - p.2.1.1‖ → ((Sel.partner p.1 p.2).1 = p.1 → ‖u'.1 - p.2.1.1‖ ≤ a x i) →
      ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        (G.C x.1).disc.core u' ≠ (G.C (Sel.partner p.1 p.2).1).disc.extMap
          (euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let xOf : S2BPuncIdx Sel → SwFinalGroupFPosIdx Sel := fun p => ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let iOf : ∀ p : S2BPuncIdx Sel, Fin (swFinalGroupF_n Sel (xOf p)) := fun p => (swFinalGroupF_puncEquiv Sel (xOf p)).symm p.2
    let Z_zero_other (p : S2BPuncIdx Sel) : Set M :=
      ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅ ∧ z ≠ y p}, Set.range (G.C z.1).disc.core
    let Z_otherCore (p : S2BPuncIdx Sel) : Set M :=
      ⋃ x₂ : {x₂ : SwFinalGroupFPosIdx Sel // x₂ ≠ xOf p ∧ x₂.1 ≠ y p},
        (Set.range (G.C x₂.1.1).disc.core ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1.1).map)
    let Z_otherCh (p : S2BPuncIdx Sel) : Set M :=
      ⋃ q : {q : S2BPuncIdx Sel // q ≠ p}, closure (Φ_sub q.1 '' swFinalGroupA4Usub)
    let obs_ann (p : S2BPuncIdx Sel) : Set M :=
      (G.C p.1).disc.core '' {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖ ∧
        (y p = p.1 → ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p))}
    let Z_extra (p : S2BPuncIdx Sel) : Set M :=
      ((Z_out_env ∪ Z_flank) ∪ (Z_ramp ∪ swFinalTopAll CA_ext CB_ext)) ∪
      ((swFinalE1ThinDonorUnion R ∪ swBBPush06ParBranchP1Obs sep p.1) ∪ ((swFinalRoom01_N_br Sel R (xOf p))ᶜ ∪ Z_zero_other p)) ∪
      ((Z_otherCore p ∪ Z_otherCh p) ∪ (obs_ann p ∪ Z_bad p))
    (∀ p, IsClosed (Z_extra p)) ∧
    (∀ p, ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∉ Z_extra p) ∧
    (∀ p, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (G.C (y p)).disc.extMap (euc2ProdToEuc4
        ((G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) • rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0, 0)) ∉ Z_extra p) ∧
    (∀ p, ∀ r' ∈ Set.Ico (r_turn (y p)) 1,
      (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0)) ∉ Z_extra p) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  intro y v₀ xOf iOf Z_zero_other Z_otherCore Z_otherCh obs_ann Z_extra
  have hcl_Z : ∀ p, IsClosed (Z_extra p) := fun p => by
    have hZ0_cl : IsClosed (Z_zero_other p) :=
      ((G.lf.subset fun z => (G.C z).disc.range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
        fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed
    have hZoc_cl : IsClosed (Z_otherCore p) := by
      have hlf_cb : LocallyFinite (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
          Set.range (G.C z).disc.core ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map) :=
        G.lf.subset fun z => Set.union_subset (G.C z).disc.range_core_subset (by
          rintro _ ⟨q, rfl⟩; rw [← (G.C z).disc.agrees_boundary q]; exact ⟨q.1, rfl⟩)
      exact (hlf_cb.comp_injective fun a b h => Subtype.ext (Subtype.ext h)).isClosed_iUnion fun x₂ =>
        (isCompact_range (G.C x₂.1.1).disc.core.continuous).isClosed.union
          (isCompact_range (((G.C x₂.1.1).disc.framing.continuous.comp continuous_subtype_val).congr
            fun q => (G.C x₂.1.1).disc.agrees_boundary q)).isClosed
    have hZch_cl : IsClosed (Z_otherCh p) :=
      (hlf_sub.closure.comp_injective Subtype.val_injective).isClosed_iUnion fun _ => isClosed_closure
    have hann_cl : IsClosed (obs_ann p) := by
      have h1 : IsClosed {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖} :=
        isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have h2 : IsClosed {u' : ClosedD2 | ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p)} :=
        isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
      have hcl : IsClosed {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖ ∧
          (y p = p.1 → ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p))} := by
        by_cases hS : y p = p.1
        · have heq : {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖ ∧
              (y p = p.1 → ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p))} =
              {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖} ∩
              {u' : ClosedD2 | ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p)} := by ext u'; simp [hS]
          rw [heq]; exact h1.inter h2
        · have heq : {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖ ∧
              (y p = p.1 → ‖u'.1 - p.2.1.1‖ ≤ a (xOf p) (iOf p))} =
              {u' : ClosedD2 | a (xOf p) (iOf p) / 2 ≤ ‖u'.1 - p.2.1.1‖} := by ext u'; simp [hS]
          rw [heq]; exact h1
      exact (hcl.isCompact.image (G.C p.1).disc.core.continuous).isClosed
    exact (((hZout_cl.union hZf_cl).union (hZr_cl.union (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1)).union
      (((swFinalE1_donorUnions_closed_and_clear h04A).2.1.union (swBBPush06_actualParBranch_P1Obs_isClosed hFull sep p.1)).union
        (((swFinalRoom01_N_br_props Sel R).1 (xOf p)).isClosed_compl.union hZ0_cl))).union
      ((hZoc_cl.union hZch_cl).union (hann_cl.union (hZbad_cl p)))
  have hcore_not_base (p : S2BPuncIdx Sel) (u : ClosedD2) (hu_lt1 : ‖u.1‖ < 1) :
      (G.C (y p)).disc.core u ∉
        ((Z_out_env ∪ Z_flank) ∪ (Z_ramp ∪ swFinalTopAll CA_ext CB_ext)) ∪
        ((swFinalE1ThinDonorUnion R ∪ swBBPush06ParBranchP1Obs sep p.1) ∪ (swFinalRoom01_N_br Sel R (xOf p))ᶜ) := by
    rintro (((hO | hF) | (hR' | hTop)) | ((hDon | hP1) | hN))
    · exact Set.disjoint_left.mp (hZout_cores (y p)) hO ⟨u, rfl⟩
    · exact Set.disjoint_left.mp (hZf_cores (y p)) ⟨u, rfl⟩ hF
    · exact Set.disjoint_left.mp (hZr_cores (y p)) hR' ⟨u, rfl⟩
    · exact Set.disjoint_left.mp (swV3BSub32_04B_topAll_isClosed_and_clear h04A).2 hTop (Or.inr (mem_iUnion.mpr ⟨y p, u, rfl⟩))
    · rcases mem_iUnion.mp hDon with ⟨i, z, hz, hzEq⟩
      exact Set.disjoint_left.mp (h04A.hDon i).2.2.2.2.2.2.1
        ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), hzEq⟩
        (mem_iUnion.mpr ⟨y p, u, rfl⟩)
    · rcases hP1 with (((((hForT | hLoc) | hOwnCol) | hForCol) | hDual) | hCresc)
      · rcases mem_iUnion.mp hForT with ⟨⟨l, _⟩, hl⟩
        exact G.open_disj (y p) u (mem_ball_zero_iff.mpr hu_lt1) (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hl⟩)))
      · exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩
          (Or.inl (Or.inl (Or.inr (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1 hLoc))))
      · have hNotCol (l : Qv.Q.S.κ) (hm : (G.C (y p)).disc.core u ∈ Set.range (Qv.Q.S.outerCollar l).collarMap) : False := by
          by_cases hl : l = (y p).1
          · subst hl
            rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 (y p).1 hm with hhalf | hret
            · exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inl hhalf)))
            · exact G.open_disj (y p) u (mem_ball_zero_iff.mpr hu_lt1)
                (Or.inl (Or.inl (mem_iUnion.mpr ⟨(y p).1, by rw [S1.stage1_thickening_eq]; exact Or.inl hret⟩)))
          · exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hm⟩))))
        exact hNotCol p.1.1 (Set.image_subset_range _ _ hOwnCol)
      · rcases mem_iUnion.mp hForCol with ⟨⟨l, _⟩, hl⟩
        by_cases hly : l = (y p).1
        · subst hly
          rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 (y p).1 hl with hhalf | hret
          · exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inl hhalf)))
          · exact G.open_disj (y p) u (mem_ball_zero_iff.mpr hu_lt1)
              (Or.inl (Or.inl (mem_iUnion.mpr ⟨(y p).1, by rw [S1.stage1_thickening_eq]; exact Or.inl hret⟩)))
        · exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hly⟩, hl⟩))))
      · rcases mem_iUnion.mp hDual with ⟨m_d, hm_d⟩
        exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨u, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨m_d, Or.inr hm_d⟩))
      · exact G.open_disj (y p) u (mem_ball_zero_iff.mpr hu_lt1) (Or.inr hCresc)
    · exact hN ((swFinalRoom01_N_br_props Sel R).2.2.2.2.1 (xOf p) p.2 ((G.C (y p)).disc.range_core_subset ⟨u, rfl⟩))
  have hcol_not_other (p : S2BPuncIdx Sel) (u : ClosedD2) (hu_ge : G.r_col (y p) ≤ ‖u.1‖) (hu_lt1 : ‖u.1‖ < 1) :
      (G.C (y p)).disc.core u ∉ Z_zero_other p ∪ (Z_otherCore p ∪ obs_ann p) := by
    rintro (hZ0 | (hZoc | hAnn))
    · rcases mem_iUnion.mp hZ0 with ⟨⟨z, _, hzy⟩, v, hvEq⟩
      linarith [(G.hit_lt_rcol_pair (y p) z hzy.symm u v hvEq.symm).1]
    · rcases mem_iUnion.mp hZoc with ⟨⟨x₂, _, hx₂y⟩, ⟨v, hvEq⟩ | ⟨q, hqEq⟩⟩
      · linarith [(G.hit_lt_rcol_pair (y p) x₂.1 hx₂y.symm u v hvEq.symm).1]
      · exact G.open_disj (y p) u (mem_ball_zero_iff.mpr hu_lt1) (hqEq ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1.1, by
          have hm := swFinalA0C6_parBdry_mem_torus sep x₂.1 q
          rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, hm⟩)⟩)))
    · rcases hAnn with ⟨u', ⟨_, hu'_le⟩, hu'Eq⟩
      by_cases hyp : y p = p.1
      · have hlt_r : ‖u'.1‖ < G.r_col p.1 := by
          have htri := norm_add_le (u'.1 - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
          have hp_eq : (swFinalGroupF_puncEquiv Sel (xOf p) (iOf p)).1.1 = p.2.1.1 := by simp [iOf]
          have h1 := ha_R (xOf p) (iOf p); rw [hp_eq] at h1; linarith [(hR (xOf p)).2.1, hu'_le hyp]
        have hne : u ≠ u' := fun h => by subst h; rw [hyp] at hu_ge; linarith
        have := (G.hit_lt_rcol_self (y p) u u' hne (by rw [← hyp] at hu'Eq; exact hu'Eq.symm)).1; linarith
      · linarith [(G.hit_lt_rcol_pair (y p) p.1 hyp u u' hu'Eq.symm).1]
  refine ⟨hcl_Z, ?_, ?_, ?_⟩
  · intro p s hs hmem
    have hle : ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ ≤ G.r_col (y p) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt; exact (hs_ring p).2.2.1.le; exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
    let pt : ClosedD2 := ⟨(v₀ p).1 + (s * t_max p) • d (y p), mem_closedBall_zero_iff.mpr (hle.trans (G.hr_col (y p)).2.le)⟩
    have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) = (G.C (y p)).disc.core pt :=
      (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hc] at hmem
    have hlt1 : ‖pt.1‖ < 1 := hle.trans_lt (G.hr_col (y p)).2
    have hle_rt : ‖pt.1‖ ≤ r_turn (y p) := hle.trans (hr_turn (y p)).1.le
    have htube : (G.C (y p)).disc.core pt ∈ ((G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε_t p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
      ⟨WithLp.toLp 2 ![s, 0, 0, 0], Metric.self_subset_thickening (hε0 p) _
        ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, by change (G.C (y p)).disc.extMap ((Ψ_aff p).toEquiv _) = _; rw [haxis p s, hc]⟩
    rcases hmem with (hB | (hB2 | (hN | hZ0))) | ((hZoc | hZch) | (hAnn | hZb))
    · exact hcore_not_base p pt hlt1 (Or.inl hB)
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inl hB2))
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inr hN))
    · rcases mem_iUnion.mp hZ0 with ⟨⟨z, hzP, hzy⟩, v, hvEq⟩
      rcases hthird p z v (hvEq.symm ▸ htube) with rfl | rfl
      · exact (Finset.ne_empty_of_mem p.2.2) hzP
      · exact hzy rfl
    · rcases mem_iUnion.mp hZoc with ⟨⟨x₂, hx₂p, hx₂y⟩, ⟨v, hvEq⟩ | ⟨q, hqEq⟩⟩
      · rcases hthird p x₂.1 v (hvEq.symm ▸ htube) with hEq | hEq
        · exact hx₂p (Subtype.ext hEq)
        · exact hx₂y hEq
      · exact G.open_disj (y p) pt (mem_ball_zero_iff.mpr hlt1) (hqEq ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1.1, by
          have hm := swFinalA0C6_parBdry_mem_torus sep x₂.1 q; rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, hm⟩)⟩)))
    · rcases mem_iUnion.mp hZch with ⟨⟨q, _⟩, hq⟩
      exact Set.disjoint_left.mp (hInner q (y p)) hq ⟨pt, hle_rt, rfl⟩
    · rcases hAnn with ⟨u', ⟨hlo, hhi⟩, hu'Eq⟩
      have hp2 : swFinalGroupF_puncEquiv Sel (xOf p) (iOf p) = p.2 := Equiv.apply_symm_apply _ _
      have hne := ha_ch_clear (xOf p) (iOf p) u'
      dsimp only at hne; rw [hp2] at hne
      exact hne hlo hhi s hs (hu'Eq.trans hc.symm)
    · exact Set.disjoint_left.mp (hZbad_inner p (y p)) hZb ⟨pt, hle_rt, rfl⟩
  · intro p s hs hmem
    have hr0 : 0 < G.r_col (y p) := by linarith [(G.hr_col (y p)).1]
    have hnorm : ‖(G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) • rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0‖ =
        G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p)) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith only [hr0, (hr_turn (y p)).1, hs.1]), s1pr_rotBase_norm, mul_one]
    have hge : G.r_col (y p) ≤ G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p)) := by nlinarith only [(hr_turn (y p)).1, hs.1]
    have hle_rt : G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p)) ≤ r_turn (y p) := by nlinarith only [(hr_turn (y p)).1, hs.2]
    let pt : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by rw [hnorm]; linarith [(hr_turn (y p)).2])⟩
    have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (pt.1, 0)) = (G.C (y p)).disc.core pt :=
      (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hc] at hmem
    have hlt1 : ‖pt.1‖ < 1 := by rw [hnorm]; linarith [(hr_turn (y p)).2]
    rcases hmem with (hB | (hB2 | (hN | hZ0))) | ((hZoc | hZch) | (hAnn | hZb))
    · exact hcore_not_base p pt hlt1 (Or.inl hB)
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inl hB2))
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inr hN))
    · exact hcol_not_other p pt (by rw [hnorm]; exact hge) hlt1 (Or.inl hZ0)
    · exact hcol_not_other p pt (by rw [hnorm]; exact hge) hlt1 (Or.inr (Or.inl hZoc))
    · rcases mem_iUnion.mp hZch with ⟨⟨q, _⟩, hq⟩
      exact Set.disjoint_left.mp (hInner q (y p)) hq ⟨pt, by change ‖_‖ ≤ r_turn (y p); rw [hnorm]; exact hle_rt, rfl⟩
    · exact hcol_not_other p pt (by rw [hnorm]; exact hge) hlt1 (Or.inr (Or.inr hAnn))
    · exact Set.disjoint_left.mp (hZbad_inner p (y p)) hZb ⟨pt, by change ‖_‖ ≤ r_turn (y p); rw [hnorm]; exact hle_rt, rfl⟩
  · intro p r' hr' hmem
    have hpos : 0 < r' := by linarith [(G.hr_col (y p)).1, (hr_turn (y p)).1, hr'.1]
    have hnorm : ‖r' • rotAngle2D (t_p p) torusBaseE0‖ = r' := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, s1pr_rotBase_norm, mul_one]
    let pt : ClosedD2 := ⟨r' • rotAngle2D (t_p p) torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hr'.2.le)⟩
    have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (pt.1, 0)) = (G.C (y p)).disc.core pt :=
      (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hc] at hmem
    have hlt1 : ‖pt.1‖ < 1 := by rw [hnorm]; exact hr'.2
    have hge : G.r_col (y p) ≤ ‖pt.1‖ := by rw [hnorm]; linarith [(hr_turn (y p)).1, hr'.1]
    rcases hmem with (hB | (hB2 | (hN | hZ0))) | ((hZoc | hZch) | (hAnn | hZb))
    · exact hcore_not_base p pt hlt1 (Or.inl hB)
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inl hB2))
    · exact hcore_not_base p pt hlt1 (Or.inr (Or.inr hN))
    · exact hcol_not_other p pt hge hlt1 (Or.inl hZ0)
    · exact hcol_not_other p pt hge hlt1 (Or.inr (Or.inl hZoc))
    · rcases mem_iUnion.mp hZch with ⟨⟨q, hqp⟩, hq⟩
      exact Set.disjoint_left.mp (hRay p q hqp.symm) hq ⟨pt, ⟨r', hr', rfl⟩, rfl⟩
    · exact hcol_not_other p pt hge hlt1 (Or.inr (Or.inr hAnn))
    · exact Set.disjoint_left.mp (hZbad_ray p) hZb ⟨pt, ⟨r', hr', rfl⟩, rfl⟩

end PreSlideSeamB2

#print axioms Poincare4DModern.Core.s1pssB2_Zextra_closed_and_clear

end Poincare4DModern.Core
