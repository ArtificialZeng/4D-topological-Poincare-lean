/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02B_ArbitraryReflHandleSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_03_FramedTwoBankDonorClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Two-Bank Link-B Simultaneous Handle & Top-Cap Closure (`SwRSplice_02`)
Compact (`<22 KB`) global Link-B closure on compiled `SwRSplice_02A/02B` + `SwPosGenus_03`:
1. `swRSplice_pairwise_disjoint_open_nhds`: locally finite pairwise-disjoint closed sets in a metric
   space have pairwise-disjoint open neighborhoods (no `[Finite]` hypothesis).
2. `swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps`: arbitrary `(b_q, b_w)` handle +
   reframed top-cap closure across ALL `Bool × S2BPuncIdx Sel` simultaneously.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- In any metric space `M`, any locally finite pairwise-disjoint family of closed sets admits
pairwise-disjoint open neighborhoods. -/
theorem swRSplice_pairwise_disjoint_open_nhds {M : Type*} [MetricSpace M] {ι : Type*}
    {K : ι → Set M} (hCl : ∀ i, IsClosed (K i))
    (hPW : Pairwise (Disjoint on K)) (hLF : LocallyFinite K) :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  classical
  have hRad : ∀ (i : ι) (x : K i), ∃ r : ℝ, 0 < r ∧
      ∀ j : ι, j ≠ i → Disjoint (Metric.ball x.1 (2 * r)) (K j) := fun i x => by
    have hCl_oth : IsClosed (⋃ j : {j : ι // j ≠ i}, K j.1) :=
      (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hCl j.1
    have hx_not : x.1 ∉ (⋃ j : {j : ι // j ≠ i}, K j.1) := by
      rintro ⟨_, ⟨j, rfl⟩, hxj⟩; exact Set.disjoint_left.mp (hPW j.2.symm) x.2 hxj
    obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hCl_oth.isOpen_compl x.1 hx_not
    refine ⟨ε / 2, half_pos hε0, fun j hji => Set.disjoint_left.mpr fun y hyB hyK => ?_⟩
    have hy' : y ∈ Metric.ball x.1 ε := by rwa [show 2 * (ε / 2) = ε by ring] at hyB
    exact hball hy' (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hyK⟩)
  choose rad hrad0 hradD using hRad
  refine ⟨fun i => ⋃ x : K i, Metric.ball x.1 (rad i x),
    fun i => isOpen_iUnion fun x => Metric.isOpen_ball,
    fun i x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad0 i ⟨x, hx⟩)⟩,
    fun i j hij => Set.disjoint_left.mpr fun y hyi hyj => ?_⟩
  rcases Set.mem_iUnion.mp hyi with ⟨x, hxy⟩
  rcases Set.mem_iUnion.mp hyj with ⟨z, hzy⟩
  rw [Metric.mem_ball] at hxy hzy
  by_cases hle : rad j z ≤ rad i x
  · have hxz : dist z.1 x.1 < 2 * rad i x :=
      (dist_triangle z.1 y x.1).trans_lt (by rw [dist_comm z.1 y]; linarith)
    exact Set.disjoint_left.mp (hradD i x j hij.symm) (Metric.mem_ball.mpr hxz) z.2
  · have hzx : dist x.1 z.1 < 2 * rad j z :=
      (dist_triangle x.1 y z.1).trans_lt (by rw [dist_comm x.1 y]; linarith)
    exact Set.disjoint_left.mp (hradD j z i hij) (Metric.mem_ball.mpr hzx) x.2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Two-bank Link-B closure: arbitrary `(b_q, b_w)` handles + reframed top caps across ALL `Bool × S2BPuncIdx Sel`. -/
theorem swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hCA_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CA_ext i))
    (hCB_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CB_ext i))
    (hCA_fin : ∀ i, (CA_ext i).disc.doublePoints.Finite)
    (hCB_fin : ∀ i, (CB_ext i).disc.doublePoints.Finite)
    (hCA_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CA_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hCB_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CB_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_full : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hA_pw : Pairwise (Disjoint on fun i => (A_full i).F '' cdx25B_annulus))
    (hA_lf : LocallyFinite (fun i => (A_full i).F '' cdx25B_annulus))
    (hA_out : ∀ i (q : attachingRegion),
      (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1, tgReflX2D (b_w i) q.1.2.1)))
    (hA_disj_ownD : ∀ i, Disjoint ((A_full i).F '' cdx25B_openAnnulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hA_disj_otherD : ∀ i j, j ≠ i → Disjoint ((A_full i).F '' cdx25B_annulus)
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hTop_disj_A : ∀ i j, Disjoint
      ((CA_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∪
       (CB_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((A_full j).F '' cdx25B_annulus))
    (N_room : Bool × S2BPuncIdx Sel → Set M)
    (hN_open : ∀ i, IsOpen (N_room i))
    (hN_small : ∀ i, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_room i))
    (hA_N : ∀ i, (A_full i).F '' cdx25B_annulus ⊆ N_room i)
    (hD_N : ∀ i, (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_room i)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hA_Z : ∀ i, Disjoint ((A_full i).F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z_obs))
    (hD_Z : ∀ i : Bool × S2BPuncIdx Sel, Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs) :
    let J := Bool × S2BPuncIdx Sel
    ∃ (torMap : J → Euc4 → M) (torDom : J → Set Euc4),
      Pairwise (Disjoint on fun i : J => torMap i '' modelPuncturedTorus4D) ∧
      ∀ i : J,
        let T := (R i.1).torus i.2
        let CA_bw := swRSpliceReflCap (CA_ext i) (b_w i)
        let CB_bw := swRSpliceReflCap (CB_ext i) (b_w i)
        IsOpen (torDom i) ∧
        modelPuncturedTorus4D ⊆ torDom i ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torMap i) (torDom i) ∧
        (∀ z ∈ torDom i, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap i z) ∘ torMap i) z)) ∧
        Set.InjOn (torMap i) modelPuncturedTorus4D ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            torMap i (torusThickMap
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.1.1
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1)) ∧
        (∃ ε_in : ℝ, 0 < ε_in ∧ ε_in ≤ 1 / 64 ∧
          ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
            euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q i) q, v) ∈ (A_full i).U →
            torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torDom i ∧
            torMap i (torusChordMap (euc2ProdToEuc4 (q, v))) =
              (A_full i).F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q i) q, v))) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w i)).map q = torMap i (torusBasisAMap q)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w i)).map q = torMap i (torusBasisBMap q)) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) (v6StepDKbB Qv) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) Z_obs ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torMap i '' modelPuncturedTorus4D) ∧
        CdxUltra25TopCapGood (sep := sep) CA_bw ∧
        CdxUltra25TopCapGood (sep := sep) CB_bw ∧
        CA_bw.disc.doublePoints.Finite ∧
        CB_bw.disc.doublePoints.Finite ∧
        (∀ j : J,
          Disjoint (CA_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D) ∧
          Disjoint (CB_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D)) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let D_thin (i : J) : Set M := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let K_slot (i : J) : Set M := (A_full i).F '' cdx25B_annulus ∪ D_thin i
  have hD_sub_full (i : J) : D_thin i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hAnn_cpt : IsCompact cdx25B_annulus := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; have hs := v0_euc4_norm_sq_split z
      have h1 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1; have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)])
  have hK_cl (i : J) : IsClosed (K_slot i) :=
    ((hAnn_cpt.image_of_continuousOn ((A_full i).hcd.continuousOn.mono (A_full i).hSub)).isClosed).union
      ((s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((R i.1).torus i.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          (fun _ hz => ((R i.1).torus i.2).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed)
  have hK_pw : Pairwise (Disjoint on K_slot) := fun i j hij =>
    ((hA_pw hij).union_right (hA_disj_otherD i j hij.symm)).union_left
      ((hA_disj_otherD j i hij).symm.union_right ((hR_pw hij).mono (hD_sub_full i) (hD_sub_full j)))
  have hK_lf : LocallyFinite K_slot := fun x => by
    obtain ⟨t₁, ht₁, hf₁⟩ := hA_lf x
    obtain ⟨t₂, ht₂, hf₂⟩ := (hR_lf.subset fun i => hD_sub_full i) x
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun i hi => ?_⟩
    rcases hi with ⟨y, (hA | hD), hy₁, hy₂⟩
    · exact Or.inl ⟨y, hA, hy₁⟩
    · exact Or.inr ⟨y, hD, hy₂⟩
  obtain ⟨U_sep, hUsep_open, hK_sub_Usep, hUsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hK_cl hK_pw hK_lf
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let TopAll : Set M := ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
  have hTopAll_cl : IsClosed TopAll := hTop_lf.isClosed_iUnion fun j =>
    (isCompact_range (CA_ext j).disc.framing.continuous).isClosed.union
      (isCompact_range (CB_ext j).disc.framing.continuous).isClosed
  have hSlot : ∀ i : J,
      let T := (R i.1).torus i.2
      ∃ (torMap : Euc4 → M) (torDom : Set Euc4),
        IsOpen torDom ∧ modelPuncturedTorus4D ⊆ torDom ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torMap torDom ∧
        (∀ z ∈ torDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap z) ∘ torMap) z)) ∧
        Set.InjOn torMap modelPuncturedTorus4D ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            torMap (torusThickMap
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.1.1
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1)) ∧
        (∃ ε_in : ℝ, 0 < ε_in ∧ ε_in ≤ 1 / 64 ∧
          ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
            euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q i) q, v) ∈ (A_full i).U →
            torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torDom ∧
            torMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
              (A_full i).F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q i) q, v))) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w i)).map q = torMap (torusBasisAMap q)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w i)).map q = torMap (torusBasisBMap q)) ∧
        torMap '' modelPuncturedTorus4D ⊆
          (A_full i).F '' cdx25B_annulus ∪ (U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ) ∪ D_thin i := by
    intro i T
    let F_don := T.torusMap ∘ torusNormalScale (1 / 2)
    let V_seam := U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ
    have hV_open : IsOpen V_seam :=
      ((hUsep_open i |>.inter (hN_open i)).inter ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter
        hTopAll_cl.isOpen_compl
    have hFdon_inj : Set.InjOn F_don modelPuncturedTorus4D := fun x hx y hy hEq =>
      torusNormalScale_injOn (by norm_num) (by norm_num) (modelPuncturedTorus4D_subset_openDom hx)
        (modelPuncturedTorus4D_subset_openDom hy)
        (T.htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx))
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hy)) hEq)
    have hRim : ∀ q : attachingRegion,
        (F_don ∘ torusChordMap) (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam := fun q => by
      have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
        swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
      have hD_mem : F_don (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ D_thin i :=
        ⟨_, hch_mod, rfl⟩
      have hcd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
      have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
      rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
      refine ⟨⟨⟨hK_sub_Usep i (Or.inr hD_mem), hD_N i hD_mem⟩, ?_⟩, ?_⟩
      · rintro (hw | hz)
        · exact Set.disjoint_left.mp ((R i.1).properties.2.2.2.2.1 i.2) hD_mem hw
        · exact Set.disjoint_left.mp (hD_Z i) hD_mem hz
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩
        rcases hj with ⟨p', hp'⟩ | ⟨p', hp'⟩
        · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
          · exact Set.disjoint_left.mp (hCA_disj_allD j i) ⟨p', ho, hp'⟩ hD_mem
          · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
              (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
            let qa : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
            by_cases hji : j = i
            · subst hji
              have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.1 qa).1 hch_mod
                (((CA_ext j).disc.agrees_boundary qa).symm.trans hp')
              have hgt := (SwarmV5.torusBasisA_dist_sq_gt_half qa).2
              rw [hEq] at hgt; linarith
            · have hDj : F_don (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ D_thin j :=
                ⟨torusBasisAMap qa, (torusBasis_mem_and_not_bdry.1 qa).1,
                  ((CA_ext j).disc.agrees_boundary qa).symm.trans hp'⟩
              exact Set.disjoint_left.mp (hR_pw hji) (hD_sub_full j hDj) (hD_sub_full i hD_mem)
        · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
          · exact Set.disjoint_left.mp (hCB_disj_allD j i) ⟨p', ho, hp'⟩ hD_mem
          · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
              (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
            let qb : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
            by_cases hji : j = i
            · subst hji
              have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.2 qb).1 hch_mod
                (((CB_ext j).disc.agrees_boundary qb).symm.trans hp')
              have hgt := (SwarmV5.torusBasisB_dist_sq_gt_half qb).2
              rw [hEq] at hgt; linarith
            · have hDj : F_don (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ D_thin j :=
                ⟨torusBasisBMap qb, (torusBasis_mem_and_not_bdry.2 qb).1,
                  ((CB_ext j).disc.agrees_boundary qb).symm.trans hp'⟩
              exact Set.disjoint_left.mp (hR_pw hji) (hD_sub_full j hDj) (hD_sub_full i hD_mem)
    obtain ⟨torMap, torDom, hO, hM, hCD, hBij, hInj, hSm, hInw, hBA, hBB, hImg, _⟩ :=
      swRSplice_glue_annulus_onto_thinDonor_torusMap_bw T (by norm_num) (by norm_num)
        (b_q i) (b_w i) (A_full i) (hA_out i) (hA_disj_ownD i) hV_open hRim
    exact ⟨torMap, torDom, hO, hM, hCD, hBij, hInj, hSm, hInw,
      fun q => (hBA q).symm, fun q => (hBB q).symm, hImg⟩
  choose torMap torDom hDomO hModSub hCD hBij hInj hSm hInw hBA hBB hImg using hSlot
  have hTor_sub_Usep (i : J) : torMap i '' modelPuncturedTorus4D ⊆ U_sep i :=
    (hImg i).trans (union_subset (union_subset (fun _ h => hK_sub_Usep i (Or.inl h)) (fun _ h => h.1.1.1))
      (fun _ h => hK_sub_Usep i (Or.inr h)))
  refine ⟨torMap, torDom, fun i j hij => (hUsep_pw hij).mono (hTor_sub_Usep i) (hTor_sub_Usep j), fun i => ?_⟩
  have hSubN : torMap i '' modelPuncturedTorus4D ⊆ N_room i :=
    (hImg i).trans (union_subset (union_subset (hA_N i) (fun _ h => h.1.1.2)) (hD_N i))
  have hInvA := swRSpliceReflCap_invariants (CA_ext i) (b_w i)
  have hInvB := swRSpliceReflCap_invariants (CB_ext i) (b_w i)
  refine ⟨hDomO i, hModSub i, hCD i, hBij i, hInj i, hSm i, hInw i, hBA i, hBB i, ?_, ?_, (hN_small i).mono hSubN,
    swRSpliceReflCap_topCapGood (b_w i) (hCA_good i), swRSpliceReflCap_topCapGood (b_w i) (hCB_good i),
    by rw [hInvA.2.2.2.2]; exact hCA_fin i, by rw [hInvB.2.2.2.2]; exact hCB_fin i, fun j => ⟨?_, ?_⟩⟩
  · exact (((((hA_Z i).mono_right subset_union_left).union_left
      (Set.disjoint_left.mpr fun _ (hV : _ ∈ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ) hw =>
        hV.1.2 (Or.inl hw))).union_left
      ((R i.1).properties.2.2.2.2.1 i.2)).mono (hImg i) swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy)
  · exact (((((hA_Z i).mono_right subset_union_right).union_left
      (Set.disjoint_left.mpr fun _ (hV : _ ∈ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ) hz =>
        hV.1.2 (Or.inr hz))).union_left (hD_Z i)).mono_left (hImg i))
  · rw [hInvA.2.2.2.1]
    exact (((((hTop_disj_A i j).mono_left subset_union_left).union_right
      (Set.disjoint_left.mpr fun _ ⟨q, _, hq⟩ (hV : _ ∈ U_sep j ∩ N_room j ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ) =>
        hV.2 (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨q, hq⟩⟩))).union_right
      (hCA_disj_allD i j)).mono_right (hImg j))
  · rw [hInvB.2.2.2.1]
    exact (((((hTop_disj_A i j).mono_left subset_union_right).union_right
      (Set.disjoint_left.mpr fun _ ⟨q, _, hq⟩ (hV : _ ∈ U_sep j ∩ N_room j ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ) =>
        hV.2 (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨q, hq⟩⟩))).union_right
      (hCB_disj_allD i j)).mono_right (hImg j))

#print axioms swRSplice_pairwise_disjoint_open_nhds
#print axioms swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps

end Poincare4DModern.Core
