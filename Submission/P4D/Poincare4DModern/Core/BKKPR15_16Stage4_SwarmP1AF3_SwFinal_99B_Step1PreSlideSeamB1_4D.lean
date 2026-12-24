/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlat4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice B1: Isolated Puncture Balls & Transversality Pushforward
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamB1_4D`)

Zero-`SwFinal_99B`-dependency independent lemmas for `Step1PreSlideSeam4D` (`#718`):
1. **`s1pssB1_choose_Rsrc_a0`**: produces `(R_src, a₀)` satisfying `hR, ha0, ha_R, ha_sep` AND
   complete crossing isolation on `0 < ‖u'.1 - p.2.1.1‖ ≤ a₀ x i`.
2. **`s1pssB1_hTransv_of_partner_transv`**: lifts `Sel.partner_transv p.1 p.2` through any
   `Φ_pre : SmoothDiffeo4D M` sending the partner core sheet locally into `F '' {z ∈ U | z 0 = 0 ∧ z 1 = 0}`,
   delivering the exact `hTransv` hypothesis of `Step1PreFlat4D.s1pf_sigmaPreserving_flat_germ`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamB1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Lemma 1 (`s1pssB1_choose_Rsrc_a0`)**:
Produces `(R_src, a₀)` satisfying `hR, ha0, ha_R, ha_sep` AND strict crossing isolation on
`0 < ‖u'.1 - u_i.1‖ ≤ a₀ x i` (every core hit in the punctured `a₀`-disk is unique to `(x.1, u')`). -/
theorem s1pssB1_choose_Rsrc_a0 (Sel : Extra05EPunctureSelection G) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a₀ : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ),
      (∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1) ∧
      (∀ x i, 0 < a₀ x i) ∧
      (∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a₀ x i < R_src x) ∧
      (∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
        Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a₀ x i))
          (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a₀ x j))) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a₀ x i →
        ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
          (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u') := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hR_ex (x : SwFinalGroupFPosIdx Sel) :
      ∃ R : ℝ, 0 < R ∧ R < G.r_col x.1 ∧ R < 1 ∧
        ∀ i : Fin (swFinalGroupF_n Sel x), ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ < R := by
    have hne : (Sel.P x.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr x.2
    let M_x : ℝ := (Sel.P x.1).sup' hne fun u => ‖u.1‖
    have hM_lt : M_x < G.r_col x.1 := by
      rw [Finset.sup'_lt_iff]; intro u hu; exact Sel.P_lt_rcol x.1 u hu
    have hM_nn : 0 ≤ M_x := by
      rcases hne with ⟨u₀, hu₀⟩
      exact (norm_nonneg u₀.1).trans (Finset.le_sup' (fun u : ClosedD2 => ‖u.1‖) hu₀)
    refine ⟨(M_x + G.r_col x.1) / 2, by linarith [(G.hr_col x.1).1], by linarith,
      by linarith [(G.hr_col x.1).2], fun i => ?_⟩
    have hle : ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ M_x :=
      Finset.le_sup' (fun u : ClosedD2 => ‖u.1‖) (swFinalGroupF_puncEquiv Sel x i).2
    linarith
  choose R_src hR_pos hR_rcol hR_lt1 hR_gt using hR_ex
  have ha_ex (x : SwFinalGroupFPosIdx Sel) :
      ∃ a : Fin (swFinalGroupF_n Sel x) → ℝ,
        (∀ i, 0 < a i) ∧
        (∀ i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a i < R_src x) ∧
        Pairwise (fun i j : Fin (swFinalGroupF_n Sel x) =>
          Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a i))
            (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a j))) ∧
        (∀ (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
          0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
          ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a i →
          ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
            (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u') := by
    let C_x : Set M := Set.range (G.C x.1).disc.core
    have hCx_cpt : IsCompact C_x := isCompact_range (G.C x.1).disc.core.continuous
    let Z_hit : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
      {z | z ≠ x.1 ∧ (Set.range (G.C z).disc.framing ∩ C_x).Nonempty}
    have hZhit_fin : Z_hit.Finite :=
      (G.lf.finite_nonempty_inter_compact hCx_cpt).subset fun _ h => h.2
    let S_self : Set ClosedD2 :=
      Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C x.1).disc.core p.1 = (G.C x.1).disc.core p.2}
    have hSself_fin : S_self.Finite := (G.self_fin x.1).image Prod.fst
    let S_pair : Set ClosedD2 :=
      ⋃ z ∈ Z_hit, Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C x.1).disc.core p.1 = (G.C z).disc.core p.2}
    have hSpair_fin : S_pair.Finite := hZhit_fin.biUnion fun z hz => (G.pair_fin x.1 z hz.1.symm).image Prod.fst
    let S_all : Set ClosedD2 := S_self ∪ S_pair ∪ (Sel.P x.1 : Set ClosedD2)
    have hSall_fin : S_all.Finite := (hSself_fin.union hSpair_fin).union (Sel.P x.1).finite_toSet
    have hδ_i (i : Fin (swFinalGroupF_n Sel x)) :
        ∃ δ : ℝ, 0 < δ ∧ ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * δ < R_src x ∧
          ∀ v ∈ S_all, v ≠ (swFinalGroupF_puncEquiv Sel x i).1 → 4 * δ < ‖v.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ := by
      let u_i : ClosedD2 := (swFinalGroupF_puncEquiv Sel x i).1
      have hFi_fin : (S_all \ {u_i}).Finite := hSall_fin.subset Set.sdiff_subset
      let F_i : Finset ClosedD2 := hFi_fin.toFinset
      by_cases hne : F_i.Nonempty
      · let d_min : ℝ := F_i.inf' hne fun v => ‖v.1 - u_i.1‖
        have hd_pos : 0 < d_min := by
          rw [Finset.lt_inf'_iff]; intro v hv
          have hv' : v ∈ S_all \ {u_i} := hFi_fin.mem_toFinset.mp hv
          exact norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => hv'.2 (Subtype.ext hEq))
        let δ : ℝ := min ((R_src x - ‖u_i.1‖) / 4) (d_min / 8)
        refine ⟨δ, lt_min (by linarith [hR_gt x i]) (by linarith),
          by linarith [min_le_left ((R_src x - ‖u_i.1‖) / 4) (d_min / 8), hR_gt x i], fun v hv hne_v => ?_⟩
        have hvF : v ∈ F_i := hFi_fin.mem_toFinset.mpr ⟨hv, hne_v⟩
        have hle : d_min ≤ ‖v.1 - u_i.1‖ := Finset.inf'_le (fun w : ClosedD2 => ‖w.1 - u_i.1‖) hvF
        linarith [min_le_right ((R_src x - ‖u_i.1‖) / 4) (d_min / 8)]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨(R_src x - ‖u_i.1‖) / 4, by linarith [hR_gt x i], by linarith [hR_gt x i], fun v hv hne_v => ?_⟩
        exfalso
        have hvF : v ∈ F_i := hFi_fin.mem_toFinset.mpr ⟨hv, hne_v⟩
        rw [hne] at hvF; exact Finset.notMem_empty _ hvF
    choose a_raw ha0_raw haR_raw hasep_raw using hδ_i
    have hne_fin : (Finset.univ : Finset (Fin (swFinalGroupF_n Sel x))).Nonempty := by
      rcases Finset.nonempty_iff_ne_empty.mpr x.2 with ⟨u₀, hu₀⟩
      exact ⟨(swFinalGroupF_puncEquiv Sel x).symm ⟨u₀, hu₀⟩, Finset.mem_univ _⟩
    let a_min : ℝ := (Finset.univ : Finset (Fin (swFinalGroupF_n Sel x))).inf' hne_fin a_raw
    have hamin_pos : 0 < a_min := by dsimp only [a_min]; rw [Finset.lt_inf'_iff]; intro i _; exact ha0_raw i
    have hamin_le (i : Fin (swFinalGroupF_n Sel x)) : a_min ≤ a_raw i := Finset.inf'_le a_raw (Finset.mem_univ i)
    refine ⟨fun _ => a_min, fun _ => hamin_pos, fun i => by linarith [haR_raw i, hamin_le i], ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]; intro w hwi hwj
      rw [Metric.mem_ball, dist_eq_norm] at hwi hwj
      have hne_u : (swFinalGroupF_puncEquiv Sel x j).1 ≠ (swFinalGroupF_puncEquiv Sel x i).1 := fun h =>
        hij ((swFinalGroupF_puncEquiv Sel x).injective (Subtype.ext h)).symm
      have hmem : (swFinalGroupF_puncEquiv Sel x j).1 ∈ S_all := Or.inr (swFinalGroupF_puncEquiv Sel x j).2
      have hgt := hasep_raw i _ hmem hne_u
      have htri := norm_sub_le_norm_sub_add_norm_sub (swFinalGroupF_puncEquiv Sel x j).1.1 w (swFinalGroupF_puncEquiv Sel x i).1.1
      rw [norm_sub_rev (swFinalGroupF_puncEquiv Sel x j).1.1 w] at htri
      linarith [hamin_le i]
    · intro i u' hpos hle z q hEq
      have hu_ne : u' ≠ (swFinalGroupF_puncEquiv Sel x i).1 := fun h => by
        rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
      by_cases hz : z = x.1
      · subst hz; refine ⟨rfl, ?_⟩
        by_contra hq
        have hu_mem : u' ∈ S_all := Or.inl (Or.inl ⟨(u', q), ⟨Ne.symm hq, hEq⟩, rfl⟩)
        linarith [hasep_raw i u' hu_mem hu_ne, hamin_le i]
      · exfalso
        have hz_hit : z ∈ Z_hit := ⟨hz, (G.C x.1).disc.core u',
          (G.C z).disc.range_core_subset ⟨q, hEq.symm⟩, ⟨u', rfl⟩⟩
        have hu_mem : u' ∈ S_all := Or.inl (Or.inr (Set.mem_biUnion hz_hit ⟨(u', q), hEq, rfl⟩))
        linarith [hasep_raw i u' hu_mem hu_ne, hamin_le i]
  choose a₀ ha0 haR hasep haiso using ha_ex
  exact ⟨R_src, a₀, fun x => ⟨hR_pos x, hR_rcol x, hR_lt1 x⟩, ha0, haR, hasep, haiso⟩

omit [SecondCountableTopology M] in
/-- **Lemma 2 (`s1pssB1_hTransv_of_partner_transv`)**:
Pushes forward `manifoldTransverseSign4D orient (discCoreMap4D C₀.disc) (discCoreMap4D C₁.disc) u₀.1 v₀.1 ≠ 0`
along any `Φ_pre : SmoothDiffeo4D M` sending `discCoreMap4D C₁.disc` locally into
`F '' {z ∈ U | z 0 = 0 ∧ z 1 = 0}`, yielding the exact `hTransv` hypothesis of
`Step1PreFlat4D.s1pf_sigmaPreserving_flat_germ`. -/
theorem s1pssB1_hTransv_of_partner_transv
    {L₀ L₁ : Set M} {b₀ : FramedDiskBoundary M L₀} {b₁ : FramedDiskBoundary M L₁}
    (orient : SmoothOrientation4D M)
    (C₀ : SmoothCap4D b₀) (C₁ : SmoothCap4D b₁) (u₀ v₀ : ClosedD2)
    (hHit0 : C₀.disc.core u₀ = C₁.disc.core v₀)
    (hTr0 : manifoldTransverseSign4D orient (discCoreMap4D C₀.disc) (discCoreMap4D C₁.disc) u₀.1 v₀.1 ≠ 0)
    (Φ_pre : SmoothDiffeo4D M)
    {U : Set Euc4} {F : Euc4 → M} (hU_open : IsOpen U) (h0U : (0 : Euc4) ∈ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F U)
    (hHitF : Φ_pre (C₀.disc.core u₀) = F 0)
    (hSheet : ∀ᶠ y in nhds v₀.1, ∃ z ∈ U, z 0 = 0 ∧ z 1 = 0 ∧ Φ_pre (discCoreMap4D C₁.disc y) = F z) :
    ∀ (u w : Euc 2),
      fderiv ℝ (chartAt Euc4 (F 0) ∘ (Φ_pre ∘ C₀.disc.extMap)) (euc2ProdToEuc4 (u₀.1, 0)) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0 (euc2ProdToEuc4 (0, w)) → u = 0 := by
  classical
  let p₀ : M := C₀.disc.core u₀
  let e₀ := chartAt Euc4 p₀
  let ch := chartAt Euc4 (F 0)
  have hCoreEq : discCoreMap4D C₀.disc u₀.1 = discCoreMap4D C₁.disc v₀.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHit0
  have hCore0 : discCoreMap4D C₀.disc u₀.1 = p₀ := discCoreMap4D_eq_core C₀.disc u₀
  have hTr_mfd : LinearMap.range (fderiv ℝ (e₀ ∘ discCoreMap4D C₀.disc) u₀.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₀ ∘ discCoreMap4D C₁.disc) v₀.1).toLinearMap = ⊤ := by
    have h := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hCoreEq).mp hTr0 hCoreEq
    simpa [e₀, p₀, hCore0] using h
  -- Push transversality forward through `Φ_pre` via `T := ch ∘ Φ_pre ∘ e₀.symm`
  let T : Euc4 → Euc4 := ch ∘ Φ_pre ∘ e₀.symm
  let T_inv : Euc4 → Euc4 := e₀ ∘ Φ_pre.symm ∘ ch.symm
  have hT_cd : ContDiffAt ℝ ∞ T (e₀ p₀) := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (ch.open_source.mem_nhds (by
        change Φ_pre (e₀.symm (e₀ p₀)) ∈ ch.source
        rw [e₀.left_inv (mem_chart_source Euc4 p₀), hHitF]; exact mem_chart_source Euc4 _))).comp (e₀ p₀)
      (Φ_pre.contMDiff_fwd.contMDiffAt.comp (e₀ p₀)
        ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₀.open_target.mem_nhds (mem_chart_target Euc4 p₀))))
  have hTinv_cd : ContDiffAt ℝ ∞ T_inv (ch (F 0)) := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e₀.open_source.mem_nhds (by
        change Φ_pre.toHomeomorph.symm (ch.symm (ch (F 0))) ∈ e₀.source
        rw [ch.left_inv (mem_chart_source Euc4 _), ← hHitF, Φ_pre.toHomeomorph.symm_apply_apply]; exact mem_chart_source Euc4 _))).comp (ch (F 0))
      (Φ_pre.contMDiff_bwd.contMDiffAt.comp (ch (F 0))
        ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_target.mem_nhds (mem_chart_target Euc4 _))))
  have hTev : T_inv ∘ T =ᶠ[nhds (e₀ p₀)] id := by
    let O_t : Set Euc4 := e₀.target ∩ (Φ_pre ∘ e₀.symm) ⁻¹' ch.source
    have hOt_open : IsOpen O_t :=
      (Φ_pre.contMDiff_fwd.continuous.comp_continuousOn e₀.continuousOn_symm).isOpen_inter_preimage e₀.open_target ch.open_source
    have hmem_Ot : e₀ p₀ ∈ O_t := ⟨mem_chart_target Euc4 p₀, by
      change Φ_pre (e₀.symm (e₀ p₀)) ∈ ch.source
      rw [e₀.left_inv (mem_chart_source Euc4 p₀), hHitF]; exact mem_chart_source Euc4 _⟩
    filter_upwards [hOt_open.mem_nhds hmem_Ot] with x ⟨hxt, hxch⟩
    change e₀ (Φ_pre.toHomeomorph.symm (ch.symm (ch (Φ_pre.toHomeomorph (e₀.symm x))))) = x
    rw [ch.left_inv (show Φ_pre.toHomeomorph (e₀.symm x) ∈ ch.source from hxch),
      Φ_pre.toHomeomorph.symm_apply_apply, e₀.right_inv hxt]
  have hT_bij : Function.Bijective (fderiv ℝ T (e₀ p₀)) := by
    have hT0 : T (e₀ p₀) = ch (F 0) := by
      change ch (Φ_pre (e₀.symm (e₀ p₀))) = _; rw [e₀.left_inv (mem_chart_source Euc4 p₀), hHitF]
    have hcomp := fderiv_comp (e₀ p₀) (hT0 ▸ hTinv_cd.differentiableAt (by simp)) (hT_cd.differentiableAt (by simp))
    rw [hTev.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ T (e₀ p₀)) := Function.LeftInverse.injective fun v => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this.symm
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hCore_cd (L : Set M) (b : FramedDiskBoundary M L) (C : SmoothCap4D b) (x : ClosedD2) (hx : C.disc.core x = p₀) :
      DifferentiableAt ℝ (e₀ ∘ discCoreMap4D C.disc) x.1 ∧
      (ch ∘ (Φ_pre ∘ discCoreMap4D C.disc)) =ᶠ[nhds x.1] T ∘ (e₀ ∘ discCoreMap4D C.disc) := by
    have hc_md : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hx_e0 : discCoreMap4D C.disc x.1 ∈ e₀.source := by
      rw [discCoreMap4D_eq_core, hx]; exact mem_chart_source Euc4 p₀
    refine ⟨(contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₀.open_source.mem_nhds hx_e0)).comp x.1 hc_md.contMDiffAt).differentiableAt (by simp), ?_⟩
    filter_upwards [hc_md.continuous.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx_e0)] with y hy
    change ch (Φ_pre (discCoreMap4D C.disc y)) = ch (Φ_pre (e₀.symm (e₀ (discCoreMap4D C.disc y))))
    rw [e₀.left_inv hy]
  obtain ⟨hD0_e0, hev0⟩ := hCore_cd L₀ b₀ C₀ u₀ rfl
  obtain ⟨hD1_e0, hev1⟩ := hCore_cd L₁ b₁ C₁ v₀ hHit0.symm
  have hfd0 : fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc)) u₀.1 =
      (fderiv ℝ T (e₀ p₀)).comp (fderiv ℝ (e₀ ∘ discCoreMap4D C₀.disc) u₀.1) := by
    rw [hev0.fderiv_eq]
    have h0 : (e₀ ∘ discCoreMap4D C₀.disc) u₀.1 = e₀ p₀ := by change e₀ (discCoreMap4D C₀.disc u₀.1) = _; rw [hCore0]
    rw [← h0]; exact fderiv_comp u₀.1 (h0 ▸ hT_cd.differentiableAt (by simp)) hD0_e0
  have hfd1 : fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1 =
      (fderiv ℝ T (e₀ p₀)).comp (fderiv ℝ (e₀ ∘ discCoreMap4D C₁.disc) v₀.1) := by
    rw [hev1.fderiv_eq]
    have h1 : (e₀ ∘ discCoreMap4D C₁.disc) v₀.1 = e₀ p₀ := by
      change e₀ (discCoreMap4D C₁.disc v₀.1) = _; rw [← hCoreEq, hCore0]
    rw [← h1]; exact fderiv_comp v₀.1 (h1 ▸ hT_cd.differentiableAt (by simp)) hD1_e0
  have hTr_ch : LinearMap.range (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc)) u₀.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1).toLinearMap = ⊤ := by
    rw [hfd0, hfd1]
    change LinearMap.range ((fderiv ℝ T (e₀ p₀)).toLinearMap.comp (fderiv ℝ (e₀ ∘ discCoreMap4D C₀.disc) u₀.1).toLinearMap) ⊔
      LinearMap.range ((fderiv ℝ T (e₀ p₀)).toLinearMap.comp (fderiv ℝ (e₀ ∘ discCoreMap4D C₁.disc) v₀.1).toLinearMap) = ⊤
    rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, hTr_mfd, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hT_bij.2
  -- Local inverse of `ch ∘ F` at `0` shows `range (d(ch ∘ Φ_pre ∘ discCoreMap4D C₁)) ≤ range (d(ch ∘ F) ∘ inr)`
  let W_f : Set Euc4 := U ∩ F ⁻¹' ch.source
  have hWf_open : IsOpen W_f := hF_cd.continuousOn.isOpen_inter_preimage hU_open ch.open_source
  have hF_ch_cd : ContDiffAt ℝ ∞ (ch ∘ F) 0 :=
    (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
        (hF_cd.mono Set.inter_subset_left) fun _ hz => hz.2)).contDiffAt
      (hWf_open.mem_nhds ⟨h0U, mem_chart_source Euc4 _⟩)
  let L_f : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) 0).toLinearMap (hF_bij 0 h0U)).toContinuousLinearEquiv
  have hfd_f : HasFDerivAt (ch ∘ F) (L_f : Euc4 →L[ℝ] Euc4) 0 := by
    have hL : (L_f : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hF_ch_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_ch_cd.toOpenPartialHomeomorph (ch ∘ F) hfd_f (by simp)
  have h0_ph : (0 : Euc4) ∈ ph.source := hF_ch_cd.mem_toOpenPartialHomeomorph_source hfd_f (by simp)
  have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm (ch (F 0)) := hF_ch_cd.to_localInverse hfd_f (by simp)
  have hph_toFun : ∀ z ∈ ph.source, ph z = ch (F z) := fun _ _ => rfl
  let inr4 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let inl4 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  have hRange_sub : LinearMap.range (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1).toLinearMap ≤
      LinearMap.range ((fderiv ℝ (ch ∘ F) 0).comp inr4).toLinearMap := by
    let ψ : Euc 2 → Euc4 := fun y => ph.symm (ch (Φ_pre (discCoreMap4D C₁.disc y)))
    have hg1_cd : DifferentiableAt ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1 := by
      have h1 : (e₀ ∘ discCoreMap4D C₁.disc) v₀.1 = e₀ p₀ := by
        change e₀ (discCoreMap4D C₁.disc v₀.1) = _; rw [← hCoreEq, hCore0]
      exact (hev1.differentiableAt_iff.mpr ((h1 ▸ hT_cd.differentiableAt (by simp)).comp v₀.1 hD1_e0))
    have hg1_0 : (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1 = ch (F 0) := by
      change ch (Φ_pre (discCoreMap4D C₁.disc v₀.1)) = _; rw [← hCoreEq, hCore0, hHitF]
    have hψ_diff : DifferentiableAt ℝ ψ v₀.1 :=
      (hg1_0 ▸ hph_inv_cd.differentiableAt (by simp)).comp v₀.1 hg1_cd
    have hψ_0 : ψ v₀.1 = 0 := by
      change ph.symm ((ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1) = 0
      rw [hg1_0, ← hph_toFun 0 h0_ph, ph.left_inv h0_ph]
    have hc1_cont : Continuous (Φ_pre ∘ discCoreMap4D C₁.disc) :=
      Φ_pre.contMDiff_fwd.continuous.comp
        (C₁.disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
    have hc1_ch : ∀ᶠ y in nhds v₀.1, Φ_pre (discCoreMap4D C₁.disc y) ∈ ch.source :=
      hc1_cont.continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds (by change Φ_pre (discCoreMap4D C₁.disc v₀.1) ∈ _; rw [← hCoreEq, hCore0, hHitF]; exact mem_chart_source Euc4 _))
    have hOdom_open : IsOpen (ph.source ∩ W_f) := ph.open_source.inter hWf_open
    have hψ_mem : ∀ᶠ y in nhds v₀.1,
        (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) y ∈ ph.target ∧ ψ y ∈ ph.source ∩ W_f := by
      have htg : ∀ᶠ y in nhds v₀.1, (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) y ∈ ph.target :=
        hg1_cd.continuousAt.preimage_mem_nhds
          (ph.open_target.mem_nhds (by rw [hg1_0, ← hph_toFun 0 h0_ph]; exact ph.map_source h0_ph))
      have hdom : ∀ᶠ y in nhds v₀.1, ψ y ∈ ph.source ∩ W_f :=
        hψ_diff.continuousAt.preimage_mem_nhds
          (hOdom_open.mem_nhds (by rw [hψ_0]; exact ⟨h0_ph, h0U, mem_chart_source Euc4 _⟩))
      exact htg.and hdom
    have hψ_zero01 : ∀ᶠ y in nhds v₀.1,
        (ψ y) 0 = 0 ∧ (ψ y) 1 = 0 ∧
        (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) y = (ch ∘ F) (ψ y) := by
      filter_upwards [hc1_ch, hψ_mem, hSheet] with y hych ⟨hytg, hyph, hyU, hyFch⟩ ⟨z, hzU, hz0, hz1, hyEq⟩
      have hchEq : ch (F (ψ y)) = ch (F z) := by
        calc ch (F (ψ y)) = ph (ψ y) := (hph_toFun (ψ y) hyph).symm
          _ = (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) y := ph.right_inv hytg
          _ = ch (F z) := by change ch (Φ_pre (discCoreMap4D C₁.disc y)) = _; rw [hyEq]
      have hFz_ch : F z ∈ ch.source := hyEq ▸ hych
      have hψ_eq_z : ψ y = z := hF_inj hyU hzU (ch.injOn hyFch hFz_ch hchEq)
      exact ⟨by rw [hψ_eq_z]; exact hz0, by rw [hψ_eq_z]; exact hz1,
        by change ch (Φ_pre (discCoreMap4D C₁.disc y)) = ch (F (ψ y)); rw [hyEq, hψ_eq_z]⟩
    have hfd_ψ0 : ∀ v : Euc 2, (fderiv ℝ ψ v₀.1 v) 0 = 0 := by
      let e0 : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
      have hev : e0 ∘ ψ =ᶠ[nhds v₀.1] fun _ => (0 : ℝ) := hψ_zero01.mono fun _ h => h.1
      have hcomp := fderiv_comp v₀.1 e0.differentiableAt hψ_diff
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) v₀.1).fderiv, e0.fderiv] at hcomp
      intro v; exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) hcomp).symm
    have hfd_ψ1 : ∀ v : Euc 2, (fderiv ℝ ψ v₀.1 v) 1 = 0 := by
      let e1 : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
      have hev : e1 ∘ ψ =ᶠ[nhds v₀.1] fun _ => (0 : ℝ) := hψ_zero01.mono fun _ h => h.2.1
      have hcomp := fderiv_comp v₀.1 e1.differentiableAt hψ_diff
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) v₀.1).fderiv, e1.fderiv] at hcomp
      intro v; exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) hcomp).symm
    have hg1_ev : (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) =ᶠ[nhds v₀.1] (ch ∘ F) ∘ ψ :=
      hψ_zero01.mono fun _ h => h.2.2
    have hfd_g1 : fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1 =
        (fderiv ℝ (ch ∘ F) 0).comp (fderiv ℝ ψ v₀.1) := by
      rw [hg1_ev.fderiv_eq, ← hψ_0]
      exact fderiv_comp v₀.1 (hψ_0 ▸ hF_ch_cd.differentiableAt (by simp)) hψ_diff
    rintro _ ⟨v, rfl⟩
    refine ⟨euc4SndCLM (fderiv ℝ ψ v₀.1 v), ?_⟩
    change (fderiv ℝ (ch ∘ F) 0) (inr4 (euc4SndCLM (fderiv ℝ ψ v₀.1 v))) =
      (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₁.disc)) v₀.1) v
    rw [hfd_g1]; dsimp only [ContinuousLinearMap.comp_apply]
    congr 1; ext k; fin_cases k
    · exact (hfd_ψ0 v).symm
    · exact (hfd_ψ1 v).symm
    · rfl
    · rfl
  -- Dimensional argument in 4D: `range A ⊔ range B = ⊤` with `finrank ≤ 2` each forces `ker A = ⊥` & `range A ⊓ range B = ⊥`
  let A : Euc 2 →ₗ[ℝ] Euc4 := (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc)) u₀.1).toLinearMap
  let B : Euc 2 →ₗ[ℝ] Euc4 := ((fderiv ℝ (ch ∘ F) 0).comp inr4).toLinearMap
  have hSup : LinearMap.range A ⊔ LinearMap.range B = ⊤ :=
    top_unique (hTr_ch ▸ sup_le_sup_left hRange_sub (LinearMap.range A))
  have hfrE2 : Module.finrank ℝ (Euc 2) = 2 := by simp [Euc]
  have hfrE4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have hfrA : Module.finrank ℝ (LinearMap.range A) ≤ 2 := (LinearMap.finrank_range_le A).trans hfrE2.le
  have hfrB : Module.finrank ℝ (LinearMap.range B) ≤ 2 := (LinearMap.finrank_range_le B).trans hfrE2.le
  have hEq_dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  have hfrSup : Module.finrank ℝ (LinearMap.range A ⊔ LinearMap.range B : Submodule ℝ Euc4) = 4 := by
    rw [hSup, finrank_top, hfrE4]
  have hfrInf0 : Module.finrank ℝ (LinearMap.range A ⊓ LinearMap.range B : Submodule ℝ Euc4) = 0 := by omega
  have hfrA2 : Module.finrank ℝ (LinearMap.range A) = 2 := by omega
  have hInfBot : LinearMap.range A ⊓ LinearMap.range B = ⊥ := Submodule.finrank_eq_zero.mp hfrInf0
  have hKerBot : LinearMap.ker A = ⊥ := by
    have hkr := LinearMap.finrank_range_add_finrank_ker A
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hA_inj : Function.Injective A := LinearMap.ker_eq_bot.mp hKerBot
  -- Relate `A u` to `fderiv ℝ (ch ∘ Φ_pre ∘ C₀.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0)) (euc2ProdToEuc4 (u, 0))`
  have hExt_diff : DifferentiableAt ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) (inl4 u₀.1) := by
    have hmd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_pre ∘ C₀.disc.extMap) :=
      Φ_pre.contMDiff_fwd.comp C₀.disc.contMDiff_extMap
    have hmem : (Φ_pre ∘ C₀.disc.extMap) (inl4 u₀.1) ∈ ch.source := by
      change Φ_pre (discCoreMap4D C₀.disc u₀.1) ∈ ch.source
      rw [discCoreMap4D_eq_core, hHitF]; exact mem_chart_source Euc4 _
    exact (contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds hmem)).comp (inl4 u₀.1) hmd.contMDiffAt).differentiableAt (by simp)
  have hComp_inl : ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc) = (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) ∘ inl4 := rfl
  have hfd_inl : fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc)) u₀.1 =
      (fderiv ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) (inl4 u₀.1)).comp inl4 := by
    rw [hComp_inl]
    have hc := fderiv_comp u₀.1 hExt_diff inl4.differentiableAt
    rwa [inl4.fderiv] at hc
  intro u w hEq
  have hAu_eq_Bw : A u = B w := by
    change (fderiv ℝ (ch ∘ (Φ_pre ∘ discCoreMap4D C₀.disc)) u₀.1) u =
      fderiv ℝ (ch ∘ F) 0 (euc2ProdToEuc4 (0, w))
    rw [hfd_inl]; exact hEq
  have hAu_mem : A u ∈ LinearMap.range A ⊓ LinearMap.range B := ⟨⟨u, rfl⟩, ⟨w, hAu_eq_Bw.symm⟩⟩
  rw [hInfBot, Submodule.mem_bot] at hAu_mem
  exact hA_inj (hAu_mem.trans (map_zero A).symm)

end PreSlideSeamB1

#print axioms Poincare4DModern.Core.s1pssB1_choose_Rsrc_a0
#print axioms Poincare4DModern.Core.s1pssB1_hTransv_of_partner_transv

end Poincare4DModern.Core
