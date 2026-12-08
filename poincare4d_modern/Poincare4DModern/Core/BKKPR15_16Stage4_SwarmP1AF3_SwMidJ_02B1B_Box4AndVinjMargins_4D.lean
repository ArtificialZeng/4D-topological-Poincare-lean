import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02A2_BaseAndShellExit_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B1A_SeamBridgeAndObsRed_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_RadialTaperMeridian4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02B1B: `Box4` & Wide-Exit `V_inj` Margins
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B1B_Box4AndVinjMargins_4D`)

Exports `swMidJ_box4_margin`, `swMidJ_box4_clear_retainedBase_near_seam`, and
`swMidJ_wideExit_Vinj_margin`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 3: `Box4` Clearance Margin, Near-Seam Retained-Base Avoidance & Wide-Exit `V_inj` Margin -/

section Box4AndWideExitMargins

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
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private lemma swMidJ_sin_seamAngle_gt_eighth : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAngle := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hcos : Real.cos s31cMerTubeSeamAngle = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin s31cMerTubeSeamAngle :=
    Real.sin_pos_of_pos_of_lt_pi hbd.1 (by linarith [hbd.2, Real.pi_gt_three])
  have hsq : Real.sin s31cMerTubeSeamAngle ^ 2 = 63 / 1024 := by
    have := Real.sin_sq_add_cos_sq s31cMerTubeSeamAngle
    rw [hcos] at this; linarith
  nlinarith only [hsin_pos, hsq]

/-- Compact `Box4` envelope margin `e_box4 ∈ (0, 1/8]` around the foot
`K_foot4 = {s31cMerTubeChart4D false (![α, 0], v) | 2 ≤ α ≤ α_seam, ‖v‖ ≤ 1}`:
clears `cdx25B2_seamFixedObs J.D.B t.1 Sph`, other own tori `m ≠ t.2.1`, and `A.F '' cdx25B_annulus`,
stays inside `J.D.V.V_inj t` and `J.Room t`, and sends the `α ≤ α_seam - δ_in` slice into
`U_far4 \ S1.B.swarmRetainedBase S1.ρ t.1`. -/
theorem swMidJ_box4_margin
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra0 : Set M}
    (hClear : V0Stage1ClearV3 ε Z_extra0 S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)
    (A : Cdx25B2RegularAnnulus M)
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x))
    {δ_in : ℝ} (hδin0 : 0 < δ_in) (hδin8 : δ_in ≤ 1 / 8)
    {U_far4 : Set M} (hUfar4_open : IsOpen U_far4)
    (hFar4_sub : ∀ α : ℝ, (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v))) ∈ U_far4) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ e_box4 : ℝ, 0 < e_box4 ∧ e_box4 ≤ 1 / 8 ∧
      let K_env : Set Euc4 :=
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)
      K_env ⊆ J.D.V.V_inj t ∧
      IsCompact ((S1.t t.1).torusMap t.2.1 '' K_env) ∧
      (S1.t t.1).torusMap t.2.1 '' K_env ⊆ J.Room t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env) (cdx25B2_seamFixedObs J.D.B t.1 Sph) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env)
        (⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env) (A.F '' cdx25B_annulus) ∧
      (∀ α ψ : ℝ, ∀ v : Euc 2,
        (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → |ψ| ≤ e_box4 / 2 →
        1 ≤ ‖v‖ → ‖v‖ ≤ 1 + e_box4 →
        let pt := (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
        pt ∈ U_far4 ∧ pt ∉ S1.B.swarmRetainedBase S1.ρ t.1) := by
  intro p t
  let g : Euc4 → Euc4 := s31cMerTubeChart4D false
  have hg_cont : Continuous g := s31cMerTubeChart4D_contDiff false |>.continuous
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1},
    (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D
  have hZoth_cl : IsClosed Z_othTor := isClosed_iUnion_of_finite fun m =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd m.1).continuousOn.mono ((S1.t t.1).htor_dom m.1))).isClosed
  let Z_all : Set M := (cdx25B2_seamFixedObs J.D.B t.1 Sph ∪ Z_othTor) ∪ A.F '' cdx25B_annulus
  have hZall_cl : IsClosed Z_all :=
    ((cdx25B2_seamFixedObs_closed J.D.B t.1 Sph hFull).union hZoth_cl).union
      (cdx25B_regular_annulus_compact A).isClosed
  -- 1. Open set `U_foot` in `g`-domain: `g q ∈ V_inj t`, `torusMap (g q) ∈ Room t \ Z_all`:
  let U_M : Set M := J.Room t ∩ Z_allᶜ
  have hUM_open : IsOpen U_M := (J.hRoom_open t).inter hZall_cl.isOpen_compl
  let U_tor4 : Set Euc4 := J.D.V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' U_M
  have hUtor4_open : IsOpen U_tor4 :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (J.D.V.hVinj_dom t)).isOpen_inter_preimage
      (J.D.V.hVinj_open t) hUM_open
  let U_dom : Set Euc4 := g ⁻¹' U_tor4
  have hUdom_open : IsOpen U_dom := hUtor4_open.preimage hg_cont
  -- Compact foot `K0 = {![α, 0], v | 2 ≤ α ≤ α_seam, ‖v‖ ≤ 1}` in `Euc4`:
  let K0 : Set Euc4 := {q : Euc4 | (2 : ℝ) ≤ q 0 ∧ q 0 ≤ s31cMerTubeSeamAlpha ∧ q 1 = 0 ∧ ‖euc4SndCLM q‖ ≤ 1}
  have hK0_cpt : IsCompact K0 := by
    let mk : ℝ × Euc 2 → Euc4 := fun x => euc2ProdToEuc4 (WithLp.toLp 2 ![x.1, 0], x.2)
    have hmk : Continuous mk :=
      euc2ProdToEuc4CLM.continuous.comp ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_const])).prodMk continuous_snd))
    have hEq : K0 = mk '' (Set.Icc (2 : ℝ) s31cMerTubeSeamAlpha ×ˢ ClosedD2) := by
      ext q; constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(q 0, euc4SndCLM q), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.mpr h4⟩, ?_⟩
        ext i; fin_cases i
        · rfl
        · exact h3.symm
        · rfl
        · rfl
      · rintro ⟨⟨α, v⟩, ⟨⟨h1, h2⟩, hv⟩, rfl⟩
        exact ⟨h1, h2, rfl, by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]
    exact (isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmk
  have hK0_foot : ∀ q ∈ K0, g q ∈ cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle := fun q hq => by
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, 0], euc4SndCLM q) := by
      ext i; fin_cases i <;> [rfl; exact hq.2.2.1; rfl; rfl]
    have hmem_mod : g q ∈ modelPuncturedTorus4D := by
      rw [hq_eq]; exact swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hq.1 hq.2.1 hq.2.2.2
    refine ⟨hmem_mod, ?_, ?_⟩
    · have hI := torusThickInv_leftInverse
        (θ := rotAngle2D (q 0) torusAntiE0) (φ := rotAngle2D 0 torusBaseE0) (v := euc4SndCLM q)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hq.2.2.2
      have hgq : g q = torusThickMap (rotAngle2D (q 0) torusAntiE0) (rotAngle2D 0 torusBaseE0) (euc4SndCLM q) := by
        rw [hq_eq]; dsimp only [g]; rw [s31cMerTubeChart4D_apply]; rfl
      rw [hgq, hI.1]
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_one, neg_le_neg_iff]
      have hbd := s31cMerTubeSeamAngle_bounds
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rw [← Real.sin_pi_sub (q 0)]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · linarith [hbd.1, Real.pi_pos]
      · linarith [hq.1]
      · unfold s31cMerTubeSeamAlpha at hq; linarith [hq.2.1]
    · have hI := torusThickInv_leftInverse
        (θ := rotAngle2D (q 0) torusAntiE0) (φ := rotAngle2D 0 torusBaseE0) (v := euc4SndCLM q)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hq.2.2.2
      have hgq : g q = torusThickMap (rotAngle2D (q 0) torusAntiE0) (rotAngle2D 0 torusBaseE0) (euc4SndCLM q) := by
        rw [hq_eq]; dsimp only [g]; rw [s31cMerTubeChart4D_apply]; rfl
      rw [hgq, hI.2.1]; simp [rotAngle2D_torusBaseE0]
  have hK0_sub : K0 ⊆ U_dom := fun q hq => by
    have hft := hK0_foot q hq
    have hmod := hft.1
    have hT_mem : (S1.t t.1).torusMap t.2.1 (g q) ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
      ⟨g q, hmod, rfl⟩
    have hSt_mem : (S1.t t.1).torusMap t.2.1 (g q) ∈ (S1.T t.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hT_mem⟩)
    refine ⟨J.D.V.hMod_Vinj t hmod, J.hRoom_sub t hSt_mem, ?_⟩
    rintro ((hSeam | hOth) | hA)
    · rcases hSeam with ((((hCar | hOwnNS) | hLocCol) | hForSt) | hSph)
      · rcases hCar with (((hK | hBody) | hM1) | hForNS)
        · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hT_mem hK
        · exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body J.D.B t.1 t.2.1
            swMidJ_sin_seamAngle_gt_eighth) ⟨g q, hft, rfl⟩ hBody
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hM1
          have hm' : (S1.t t.1).torusMap t.2.1 (g q) ∈
              Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
            hm.elim Or.inl fun hb => Or.inr (by rw [cdx25B2_exactDualCore_eq (sep := sep)]; exact Or.inr hb)
          exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) hT_mem hm'
        · obtain ⟨⟨m, _⟩, hm⟩ := mem_iUnion.mp hForNS
          exact Set.disjoint_left.mp (hClear.1.2.1 m t.1 t.2.1) hT_mem hm
      · exact Set.disjoint_left.mp (hClear.1.2.1 t.1 t.1 t.2.1) hT_mem hOwnNS
      · rcases hLocCol with hLoc | (hOwnC | hForC)
        · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) hT_mem hLoc
        · exact Set.disjoint_left.mp (S1.torus_own_collar t.1 t.2.1) hT_mem hOwnC
        · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp hForC
          exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hl.symm t.2.1) hT_mem hL
      · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp hForSt
        exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) hSt_mem hL
      · exact Set.disjoint_left.mp (Sph.hFraming_disj_stage1 t.1) hSph hSt_mem
    · obtain ⟨⟨m, hm⟩, hM⟩ := mem_iUnion.mp hOth
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hm.symm) hT_mem hM
    · exact Set.disjoint_left.mp hACar hA
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hSt_mem⟩)))))
  obtain ⟨e₁, he₁, hThick1⟩ := hK0_cpt.exists_thickening_subset_open hUdom_open hK0_sub
  -- 2. Open set `U_far_dom` for the `α ≤ α_seam - δ_in` slice: `U_far4 \ swarmRetainedBase t.1`:
  let U_far_M : Set M := U_far4 ∩ (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ
  have hUfarM_open : IsOpen U_far_M := hUfar4_open.inter (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl
  let U_far_dom : Set Euc4 := g ⁻¹' (J.D.V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' U_far_M)
  have hUfar_open : IsOpen U_far_dom :=
    ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (J.D.V.hVinj_dom t)).isOpen_inter_preimage
      (J.D.V.hVinj_open t) hUfarM_open).preimage hg_cont
  let K_far0 : Set Euc4 := {q : Euc4 | (2 : ℝ) ≤ q 0 ∧ q 0 ≤ s31cMerTubeSeamAlpha - δ_in ∧ q 1 = 0 ∧ ‖euc4SndCLM q‖ ≤ 1}
  have hKfar0_cpt : IsCompact K_far0 := by
    refine hK0_cpt.of_isClosed_subset ?_ (fun q hq => ⟨hq.1, by linarith [hq.2.1, hδin0], hq.2.2⟩)
    exact ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous) continuous_const)).inter
      ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous) continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKfar0_sub : K_far0 ⊆ U_far_dom := fun q hq => by
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, 0], euc4SndCLM q) := by
      ext i; fin_cases i <;> [rfl; exact hq.2.2.1; rfl; rfl]
    have hmod : g q ∈ modelPuncturedTorus4D := by
      rw [hq_eq]; exact swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hq.1 (by linarith [hq.2.1, hδin0]) hq.2.2.2
    refine ⟨J.D.V.hMod_Vinj t hmod, ?_, ?_⟩
    · rw [hq_eq]; exact hFar4_sub (q 0) hq.1 hq.2.1 (euc4SndCLM q) hq.2.2.2
    · rw [hq_eq]; dsimp only [g]; rw [s31cMerTubeChart4D_apply]
      let Θ : BoundaryS1 := ⟨rotAngle2D (q 0) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
      let Φ : BoundaryS1 := ⟨rotAngle2D 0 torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
      have hgt : (1 / 16 : ℝ) < ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2 := by
        have hbd := s31cMerTubeSeamAngle_bounds
        have hcos_θ₀ : Real.cos s31cMerTubeSeamAngle = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
        have hcos_lt : Real.cos (Real.pi - q 0) < Real.cos s31cMerTubeSeamAngle :=
          Real.strictAntiOn_cos ⟨hbd.1.le, by linarith [hbd.2, Real.pi_gt_three]⟩
            ⟨by unfold s31cMerTubeSeamAlpha at hq; linarith [hq.2.1, hδin0, hbd.1], by linarith [hq.1, Real.pi_lt_four]⟩
            (by unfold s31cMerTubeSeamAlpha at hq; linarith [hq.2.1, hδin0])
        have hnorm_th : ‖Θ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (Real.pi - q 0) := by
          dsimp only [Θ]
          rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, sub_zero, Real.cos_pi_sub]
          linarith [Real.cos_sq_add_sin_sq (q 0),
            show (-Real.cos (q 0) - 1) ^ 2 + (-Real.sin (q 0)) ^ 2 =
              (Real.cos (q 0) ^ 2 + Real.sin (q 0) ^ 2) + 1 + 2 * Real.cos (q 0) by ring]
        nlinarith only [hnorm_th, hcos_lt, hcos_θ₀, sq_nonneg ‖Φ.1 - torusBaseE0‖]
      exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 t.1 t.2.1 hgt
        ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq.2.2.2⟩
  obtain ⟨e₂, he₂, hThick2⟩ := hKfar0_cpt.exists_thickening_subset_open hUfar_open hKfar0_sub
  let e_box4 : ℝ := min (1 / 8 : ℝ) (min (e₁ / 4) (e₂ / 4))
  have he4_pos : 0 < e_box4 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have he4_8 : e_box4 ≤ 1 / 8 := min_le_left _ _
  have he4_1 : e_box4 ≤ e₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he4_2 : e_box4 ≤ e₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hProj_v : ∀ v : Euc 2, 1 ≤ ‖v‖ → ‖v‖ ≤ 1 + e_box4 → ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧ ‖v - v₀‖ ≤ e_box4 := fun v hv1 hv2 => by
    have hvpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    · have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1)),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
  have hDist_euc4 : ∀ a₁ a₂ b₁ b₂ : ℝ, ∀ v₁ v₂ : Euc 2,
      dist (euc2ProdToEuc4 (WithLp.toLp 2 ![a₁, b₁], v₁)) (euc2ProdToEuc4 (WithLp.toLp 2 ![a₂, b₂], v₂)) ≤
        |a₁ - a₂| + |b₁ - b₂| + ‖v₁ - v₂‖ := fun a₁ a₂ b₁ b₂ v₁ v₂ => by
    rw [dist_eq_norm, ← map_sub euc2ProdToEuc4CLM]
    have hsq : ‖euc2ProdToEuc4CLM (WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂], v₁ - v₂)‖ ^ 2 =
        (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4CLM, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith only [hsq, sq_abs (a₁ - a₂), sq_abs (b₁ - b₂), abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂),
      norm_nonneg (v₁ - v₂), norm_nonneg (euc2ProdToEuc4CLM (WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂], v₁ - v₂))]
  have hKenv_Udom : ∀ q : Euc4, (2 : ℝ) ≤ q 0 → q 0 ≤ s31cMerTubeSeamAlpha + e_box4 / 2 →
      |q 1| ≤ e_box4 / 2 → 1 ≤ ‖euc4SndCLM q‖ → ‖euc4SndCLM q‖ ≤ 1 + e_box4 → q ∈ U_dom := fun q h1 h2 h3 h4 h5 => by
    obtain ⟨v₀, hv₀, hdv⟩ := hProj_v (euc4SndCLM q) h4 h5
    let α₀ : ℝ := min (q 0) s31cMerTubeSeamAlpha
    have hα₀_ge : (2 : ℝ) ≤ α₀ := le_min h1 (by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2])
    have hα₀_le : α₀ ≤ s31cMerTubeSeamAlpha := min_le_right _ _
    have hdα : |q 0 - α₀| ≤ e_box4 / 2 := by
      dsimp only [α₀]
      by_cases hle : q 0 ≤ s31cMerTubeSeamAlpha
      · rw [min_eq_left hle, sub_self, abs_zero]; linarith
      · rw [min_eq_right (le_of_not_ge hle), abs_of_nonneg (by linarith)]; linarith
    let q₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![α₀, 0], v₀)
    have hq₀_K0 : q₀ ∈ K0 := ⟨hα₀_ge, hα₀_le, rfl, by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv₀⟩
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], euc4SndCLM q) := by ext i; fin_cases i <;> rfl
    have hdist : dist q q₀ < e₁ := by
      rw [hq_eq]
      have hd := hDist_euc4 (q 0) α₀ (q 1) 0 (euc4SndCLM q) v₀
      rw [sub_zero] at hd; linarith
    exact hThick1 (Metric.mem_thickening_iff.mpr ⟨q₀, hq₀_K0, hdist⟩)
  refine ⟨e_box4, he4_pos, he4_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact (hKenv_Udom q h1 h2 h3 h4 h5).1
  · refine (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono ?_)
    rintro _ ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact J.D.V.hVinj_dom t (hKenv_Udom q h1 h2 h3 h4 h5).1
  · rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.1
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.2 (Or.inl (Or.inl hmem))
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.2 (Or.inl (Or.inr hmem))
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.2 (Or.inr hmem)
  · intro α ψ v hα1 hα2 hψ hv1 hv2
    obtain ⟨v₀, hv₀, hdv⟩ := hProj_v v hv1 hv2
    let q₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v₀)
    have hq₀_mem : q₀ ∈ K_far0 := ⟨hα1, hα2, rfl, by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv₀⟩
    have hdist : dist (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) q₀ < e₂ := by
      have hd := hDist_euc4 α α ψ 0 v v₀
      rw [sub_self, abs_zero, zero_add, sub_zero] at hd; linarith
    exact (hThick2 (Metric.mem_thickening_iff.mpr ⟨q₀, hq₀_mem, hdist⟩)).2

/-- Near-seam `Box4` slice (`α_seam - δ_in ≤ α ≤ α_seam + (5/4)*L_push + δ_w`, `|ψ| ≤ δ_w`,
`1 + e_seam/2 ≤ ‖v‖ ≤ 1 + 2*e_seam`) avoids `S1.B.swarmRetainedBase S1.ρ t.1` via `U_nat` injectivity
plus the 2-subcase radial (`‖T₂‖ > 1`) / inward-disk (`‖T₁ - u_j‖ < δ_j`) dichotomy. -/
lemma swMidJ_box4_clear_retainedBase_near_seam
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {U_nat W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    {δ_0 ε_0 M_T κ_sec δ_in e_seam L_push δ_w : ℝ}
    (hRet_Unat : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat)
    (hUnat_inj : Set.InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U_nat)
    (hWtr_open : IsOpen W_tr) (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_compat : ∀ q ∈ W_tr, Φ_tr q ∈ U_nat ∧
      (S1.B.base t.1).F (S1.ρ t.1) (Φ_tr q) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q))
    (hΦ_seam : ∀ v ∈ ClosedD2,
      Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) =
        euc2ProdToEuc4 ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 •
          (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1, v))
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T) (hκ0 : 0 < κ_sec)
    (hBox_Wtr : childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr)
    (hHess : ∀ q ∈ childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0 (1 + ε_0),
      ‖fderiv ℝ (fderiv ℝ Φ_tr) q‖ ≤ M_T)
    (hDeriv_est : ∀ q_1 ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) -
          ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1)‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hκ_bd : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1 ∧
      inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1 = 0)
    (hδin0 : 0 < δ_in) (hδin_δ0 : δ_in ≤ δ_0 / 2)
    (hδin_κ : δ_in ≤ κ_sec / (4 * M_T))
    (hδin_inw : δ_in ≤ ((S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2))
    (he0 : 0 < e_seam) (hLp0 : 0 < L_push) (hδw0 : 0 < δ_w)
    (h2e_ε0 : 2 * e_seam ≤ ε_0)
    (hPush_e : (5 / 4 : ℝ) * L_push + δ_w ≤ e_seam / (16 * M_T))
    (hPush_δ0 : (5 / 4 : ℝ) * L_push + δ_w ≤ δ_0 / 2)
    (hδw_e : δ_w ≤ e_seam / (32 * M_T))
    (hδw_δ0 : δ_w ≤ δ_0 / 2)
    (he_MT : e_seam ≤ 1 / (128 * M_T))
    (he_κ : e_seam ≤ κ_sec / (512 * M_T ^ 2))
    (he_κ1 : e_seam ≤ κ_sec)
    {α ψ : ℝ} {v : Euc 2}
    (hα_lo : s31cMerTubeSeamAlpha - δ_in ≤ α)
    (hα_hi : α ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
    (hψ : |ψ| ≤ δ_w) (hv_lo : 1 + e_seam / 2 ≤ ‖v‖) (hv_hi : ‖v‖ ≤ 1 + 2 * e_seam) :
    (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉
      S1.B.swarmRetainedBase S1.ρ t.1 := by
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
  have hq_norm_sq : ‖q - p_0‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [q, p_0, Real.norm_eq_abs, sq_abs]
  have hq_norm_le : ‖q - p_0‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
    nlinarith only [hq_norm_sq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
      abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ, norm_nonneg (q - p_0)]
  have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ δ_0 / 2 :=
    abs_le.mpr ⟨by linarith [hα_lo, hδin_δ0], by linarith [hα_hi, hPush_δ0]⟩
  have hq_ball : q ∈ Metric.closedBall p_0 δ_0 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hq_norm_le, hα_abs, hψ, hδw_δ0]
  have hv_ball : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hqv_Wtr : euc2ProdToEuc4 (q, v) ∈ W_tr := hBox_Wtr ⟨(q, v),
    ⟨Metric.closedBall_subset_closedBall (by linarith) hq_ball,
     Metric.closedBall_subset_closedBall (by linarith) hv_ball⟩, rfl⟩
  intro hRet
  rcases hRet with ⟨_, ⟨ps, hps, rfl⟩, hEq⟩
  have hps_Unat : handleToEuc4 ps ∈ U_nat := hRet_Unat ⟨(ps.1.1, ps.2.1),
    ⟨⟨mem_closedBall_zero_iff.mp ps.1.2, hps⟩, ps.2.2⟩, rfl⟩
  have hΦ_Unat : Φ_tr (euc2ProdToEuc4 (q, v)) ∈ U_nat := (hΦ_compat _ hqv_Wtr).1
  have hF_eq : (S1.B.base t.1).F (S1.ρ t.1) (Φ_tr (euc2ProdToEuc4 (q, v))) =
      (S1.B.base t.1).F (S1.ρ t.1) (handleToEuc4 ps) :=
    (hΦ_compat _ hqv_Wtr).2.trans hEq.symm
  have hpt_eq : Φ_tr (euc2ProdToEuc4 (q, v)) = handleToEuc4 ps := hUnat_inj hΦ_Unat hps_Unat hF_eq
  have hT1_eq : euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) = ps.1.1 := by
    rw [hpt_eq]; exact childBAnn_euc4Fst_mk _ _
  have hT2_eq : euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))) = ps.2.1 := by
    rw [hpt_eq]; exact childBAnn_euc4Snd_mk _ _
  have hmax_v : max (0 : ℝ) (‖v‖ - 1) = ‖v‖ - 1 := max_eq_right (by linarith)
  have hMT_pos : 0 < M_T := by linarith
  by_cases hnear : s31cMerTubeSeamAlpha - α ≤ e_seam / (16 * M_T)
  · -- Subcase 1: `‖T₂(q, v)‖ > 1`, contradicting `‖ps.2.1‖ ≤ 1`:
    have hα_sm : |α - s31cMerTubeSeamAlpha| ≤ e_seam / (16 * M_T) :=
      abs_le.mpr ⟨by linarith, by linarith [hα_hi, hPush_e]⟩
    have hq_sm : ‖q - p_0‖ ≤ (3 / 32 : ℝ) * (e_seam / M_T) := by
      have : e_seam / (16 * M_T) + e_seam / (32 * M_T) = (3 / 32 : ℝ) * (e_seam / M_T) := by
        field_simp [hMT_pos.ne']; ring
      linarith [hq_norm_le, hα_sm, hψ, hδw_e]
    have hv_sq : (‖v‖ - 1) ^ 2 ≤ (1 / 32 : ℝ) * (e_seam / M_T) := by
      have h1 : (‖v‖ - 1) ^ 2 ≤ 4 * e_seam ^ 2 := by nlinarith only [hv_lo, hv_hi, he0]
      have h2 : 4 * e_seam ≤ 1 / (32 * M_T) := by linarith [he_MT, show (4 : ℝ) * (1 / (128 * M_T)) = 1 / (32 * M_T) by field_simp [hMT_pos.ne']; ring]
      have h3 : 4 * e_seam ^ 2 ≤ (1 / (32 * M_T)) * e_seam := by nlinarith only [h2, he0]
      have h4 : (1 / (32 * M_T)) * e_seam = (1 / 32 : ℝ) * (e_seam / M_T) := by field_simp [hMT_pos.ne']
      linarith
    have hT2_err := (hDeriv_est q hq_ball v hv_ball).2.2
    rw [hmax_v] at hT2_err
    have hT2_small : ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - v‖ ≤ e_seam / 4 := by
      have h1 : 2 * M_T * (‖q - p_0‖ + (‖v‖ - 1) ^ 2) ≤ 2 * M_T * ((4 / 32 : ℝ) * (e_seam / M_T)) := by
        gcongr; linarith
      have h2 : 2 * M_T * ((4 / 32 : ℝ) * (e_seam / M_T)) = e_seam / 4 := by field_simp [hMT_pos.ne']; ring
      linarith
    have htri := norm_sub_norm_le v (euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))))
    rw [norm_sub_rev, hT2_eq] at htri
    have hps2 : ‖ps.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp ps.2.2
    linarith [htri, hT2_small, hv_lo, hps2]
  · -- Subcase 2: `e_seam / (16 * M_T) < α_seam - α ≤ δ_in` ⇒ `‖T₁(q, v) - u_j‖ < δ_j`:
    push Not at hnear
    let Δ : ℝ := s31cMerTubeSeamAlpha - α
    have hΔ_gt : e_seam / (16 * M_T) < Δ := hnear
    have hΔ_pos : 0 < Δ := lt_trans (by positivity) hΔ_gt
    have hΔ_le : Δ ≤ δ_in := by dsimp only [Δ]; linarith [hα_lo]
    have he_lt_Δ : e_seam < 16 * M_T * Δ := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * M_T)).mp hΔ_gt
      linarith
    have hψ_le_Δ : |ψ| ≤ Δ / 2 := by
      have h1 : e_seam / (32 * M_T) = (1 / 2 : ℝ) * (e_seam / (16 * M_T)) := by field_simp [hMT_pos.ne']; ring
      linarith [hψ, hδw_e, h1, hΔ_gt]
    have hq_le_32Δ : ‖q - p_0‖ ≤ (3 / 2 : ℝ) * Δ := by
      have habs : |α - s31cMerTubeSeamAlpha| = Δ := by rw [abs_of_nonpos (by dsimp only [Δ]; linarith)]; dsimp only [Δ]; ring
      linarith [hq_norm_le, habs, hψ_le_Δ]
    have hv_sq_lt : (‖v‖ - 1) ^ 2 ≤ Δ / 2 := by
      have h1 : (‖v‖ - 1) ^ 2 ≤ 4 * e_seam ^ 2 := by nlinarith only [hv_lo, hv_hi, he0]
      have h2 : 4 * e_seam ≤ 1 / (32 * M_T) := by linarith [he_MT, show (4 : ℝ) * (1 / (128 * M_T)) = 1 / (32 * M_T) by field_simp [hMT_pos.ne']; ring]
      have h3 : 4 * e_seam ^ 2 ≤ (1 / (32 * M_T)) * e_seam := by nlinarith only [h2, he0]
      have h4 : (1 / (32 * M_T)) * e_seam = (1 / 2 : ℝ) * (e_seam / (16 * M_T)) := by field_simp [hMT_pos.ne']; ring
      linarith [h1, h3, h4, hΔ_gt]
    let w : Euc 2 := euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - a
    have hw_norm : ‖w‖ ≤ 4 * M_T * Δ := by
      have h1 := (hDeriv_est q hq_ball v hv_ball).2.1
      rw [hmax_v] at h1
      have h2 : ‖q - p_0‖ + (‖v‖ - 1) ^ 2 ≤ 2 * Δ := by linarith
      exact h1.trans (by nlinarith only [hMT1, h2])
    have hInw := (swMidJ_seam_T1_inner_bounds hWtr_open hΦ_cd hδ0 hε0 hMT1 hBox_Wtr hΦ_seam
      hHess (fun q₁ hq₁ v₁ hv₁ => (hDeriv_est q₁ hq₁ v₁ hv₁).1) hκ_bd hq_ball (by linarith)
      (mem_closedBall_zero_iff.mp hv_ball)).2 (by dsimp only [Δ] at hΔ_pos; linarith)
    -- Bound each of the 4 error terms in `err ≤ (5/8) * κ_sec * Δ`:
    have hE1 : M_T * (α - s31cMerTubeSeamAlpha) ^ 2 ≤ (κ_sec / 4) * Δ := by
      have h1 : M_T * δ_in ≤ κ_sec / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_T)).mp hδin_κ; linarith
      have h2 : (α - s31cMerTubeSeamAlpha) ^ 2 = Δ ^ 2 := by dsimp only [Δ]; ring
      rw [h2]; nlinarith only [h1, hΔ_le, hΔ_pos, hMT_pos]
    have hE2 : M_T * ψ ^ 2 ≤ (κ_sec / 8) * Δ := by
      have h1 : ψ ^ 2 ≤ (e_seam / (32 * M_T)) ^ 2 := by
        have h' := hψ.trans hδw_e
        nlinarith only [sq_abs ψ, abs_nonneg ψ, h', show (0 : ℝ) ≤ e_seam / (32 * M_T) by positivity]
      have h2 : M_T * (e_seam / (32 * M_T)) ^ 2 = (e_seam / (1024 * M_T)) * e_seam := by field_simp [hMT_pos.ne']; ring
      have h3 : (e_seam / (1024 * M_T)) * e_seam ≤ (e_seam / (1024 * M_T)) * (16 * M_T * Δ) :=
        mul_le_mul_of_nonneg_left he_lt_Δ.le (by positivity)
      have h4 : (e_seam / (1024 * M_T)) * (16 * M_T * Δ) = (e_seam / 64) * Δ := by field_simp [hMT_pos.ne']; ring
      have h5 : (e_seam / 64) * Δ ≤ (κ_sec / 8) * Δ := by nlinarith only [he_κ1, he0, hΔ_pos]
      have h6 : M_T * ψ ^ 2 ≤ M_T * (e_seam / (32 * M_T)) ^ 2 := mul_le_mul_of_nonneg_left h1 hMT_pos.le
      linarith
    have hE3 : M_T * ‖q - p_0‖ * (‖v‖ - 1) ≤ (κ_sec / 8) * Δ := by
      have h1 : M_T * ‖q - p_0‖ * (‖v‖ - 1) ≤ M_T * ((3 / 2 : ℝ) * Δ) * (2 * e_seam) := by
        have hnn1 : 0 ≤ ‖q - p_0‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖v‖ - 1 := by linarith
        have hmul := mul_le_mul hq_le_32Δ (show ‖v‖ - 1 ≤ 2 * e_seam by linarith) hnn2 (by positivity)
        have := mul_le_mul_of_nonneg_left hmul hMT_pos.le
        linarith
      have h2 : 3 * M_T * e_seam ≤ κ_sec / 8 := by
        have h3 : 512 * M_T ^ 2 * e_seam ≤ κ_sec := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T ^ 2)).mp he_κ; linarith
        nlinarith only [h3, hMT1, he0]
      nlinarith only [h1, h2, hΔ_pos]
    have hE4 : M_T * (‖v‖ - 1) ^ 2 ≤ (κ_sec / 8) * Δ := by
      have h1 : M_T * (‖v‖ - 1) ^ 2 ≤ 4 * M_T * e_seam ^ 2 := by nlinarith only [hv_lo, hv_hi, he0, hMT_pos]
      have h2 : 4 * M_T * e_seam ^ 2 ≤ (4 * M_T * e_seam) * (16 * M_T * Δ) :=
        by nlinarith only [he_lt_Δ, he0, hMT_pos]
      have h3 : 64 * M_T ^ 2 * e_seam ≤ κ_sec / 8 := by
        have h4 : 512 * M_T ^ 2 * e_seam ≤ κ_sec := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T ^ 2)).mp he_κ; linarith
        linarith
      nlinarith only [h1, h2, h3, hΔ_pos]
    have hInw_bd : inner ℝ z_s.1 w ≤ -(3 / 8 : ℝ) * κ_sec * Δ := by
      have h1 : M_T * ‖q - p_0‖ ^ 2 + M_T * (‖q - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1) =
          M_T * (α - s31cMerTubeSeamAlpha) ^ 2 + M_T * ψ ^ 2 +
            M_T * ‖q - p_0‖ * (‖v‖ - 1) + M_T * (‖v‖ - 1) ^ 2 := by
        rw [hq_norm_sq]; ring
      change inner ℝ z_s.1 w ≤ -(κ_sec * Δ) + _ at hInw
      linarith [hInw, h1, hE1, hE2, hE3, hE4]
    let δ_j : ℝ := (S1.δ t.1).1 t.2.1
    have hδj_pos : 0 < δ_j := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
    have hw_sq : ‖w‖ ^ 2 ≤ (1 / 8 : ℝ) * δ_j * κ_sec * Δ := by
      have h1 : ‖w‖ ^ 2 ≤ 16 * M_T ^ 2 * Δ ^ 2 := by nlinarith only [hw_norm, norm_nonneg w, hMT_pos, hΔ_pos]
      have h2 : 16 * M_T ^ 2 * δ_in ≤ (1 / 8 : ℝ) * δ_j * κ_sec := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * M_T ^ 2)).mp hδin_inw
        dsimp only [δ_j]; linarith
      nlinarith only [h1, h2, hΔ_le, hΔ_pos, sq_nonneg M_T]
    have hexpand : ‖ps.1.1 - (S1.C t.1).u t.2.1‖ ^ 2 = δ_j ^ 2 + 2 * δ_j * inner ℝ z_s.1 w + ‖w‖ ^ 2 := by
      have hrew : ps.1.1 - (S1.C t.1).u t.2.1 = δ_j • z_s.1 + w := by
        dsimp only [w, a, δ_j]; rw [hT1_eq]; abel
      rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj_pos.le, norm_eq_one_of_boundaryS1 z_s,
        mul_one, inner_smul_left]; simp only [conj_trivial]; ring
    have hge : δ_j ≤ ‖ps.1.1 - (S1.C t.1).u t.2.1‖ := hps t.2.1
    have hge_sq : δ_j ^ 2 ≤ ‖ps.1.1 - (S1.C t.1).u t.2.1‖ ^ 2 := by nlinarith only [hge, hδj_pos]
    have hneg : 2 * δ_j * inner ℝ z_s.1 w + ‖w‖ ^ 2 < 0 := by
      nlinarith only [hInw_bd, hw_sq, hδj_pos, mul_pos (mul_pos hδj_pos hκ0) hΔ_pos]
    linarith [hexpand, hge_sq, hneg]

/-- Compactness margin `d_vinj ∈ (0, 1/16]` from `J.hWideV`: for every `‖u‖ = 1`, `‖w‖ ≤ 1`,
and `1 ≤ R ≤ 1 + d_vinj`, the wide shell image of the exit ring lies inside `J.D.V.V_inj t`. -/
theorem swMidJ_wideExit_Vinj_margin
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (p : S2BPuncIdx Sel) (sgn : Bool) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ d_vinj : ℝ, 0 < d_vinj ∧ d_vinj ≤ 1 / 16 ∧
      ∀ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 → ‖w‖ ≤ 1 → 1 ≤ R → R ≤ 1 + d_vinj →
        cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
          (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) sgn
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) u
            (R • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0)) ∈ J.D.V.V_inj t := by
  intro t
  let τ := J.D.W.old.τ_star p
  let φ := J.D.W.old.φ_star p
  let s := J.D.W.old.s_star p
  let ε_s := J.D.W.old.ε_s p
  let ε_t0 := J.D.W.old.ε_t0 p
  let ε_t1 := J.D.W.old.ε_t1 p
  let f : (Euc 2 × Euc 2) × ℝ → Euc4 := fun x =>
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * x.1.2 0) torusAntiE0) x.1.1
        (x.2 • rotAngle2D ((1 / 8 : ℝ) * x.1.2 1) torusAntiE0))
  let g_chart : (Euc 2 × Euc 2) × ℝ → Euc4 := fun x =>
    cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8)
      (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1),
                         φ + (1 / 8 : ℝ) * x.1.2 0],
         (1 + ε_s - ε_t0 * x.2 * Real.cos ((1 / 8 : ℝ) * x.1.2 1)) • s31cCircleIso false s 1 x.1.1)))
  have hhp := J.D.W.old.hp_params p
  have hf_eq : ∀ x : (Euc 2 × Euc 2) × ℝ, ‖x.1.1‖ = 1 → 0 ≤ x.2 → x.2 < 2 → f x = g_chart x := fun x hu hR0 hR2 => by
    dsimp only [f, g_chart, cdxUltra25_widePinchedA]
    rw [childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu hR0 hR2]
  have hg_cont : ContinuousOn g_chart
      ((Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2) ×ˢ Set.Icc (1 : ℝ) (1 + 1 / 16)) := by
    have hinner_cont : Continuous (fun x : (Euc 2 × Euc 2) × ℝ =>
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1),
                           φ + (1 / 8 : ℝ) * x.1.2 0],
           (1 + ε_s - ε_t0 * x.2 * Real.cos ((1 / 8 : ℝ) * x.1.2 1)) • s31cCircleIso false s 1 x.1.1))) := by
      have hw0 : Continuous (fun x : (Euc 2 × Euc 2) × ℝ => x.1.2 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd.comp continuous_fst)
      have hw1 : Continuous (fun x : (Euc 2 × Euc 2) × ℝ => x.1.2 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp continuous_fst)
      have hc0 : Continuous (fun x : (Euc 2 × Euc 2) × ℝ =>
          τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1)) :=
        continuous_const.sub ((continuous_const.mul continuous_snd).mul (Real.continuous_sin.comp (continuous_const.mul hw1)))
      have hc1 : Continuous (fun x : (Euc 2 × Euc 2) × ℝ => φ + (1 / 8 : ℝ) * x.1.2 0) :=
        continuous_const.add (continuous_const.mul hw0)
      have hvec : Continuous (fun x : (Euc 2 × Euc 2) × ℝ =>
          (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1),
                           φ + (1 / 8 : ℝ) * x.1.2 0] : Euc 2)) := by
        have hEq : (fun x : (Euc 2 × Euc 2) × ℝ =>
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1),
                             φ + (1 / 8 : ℝ) * x.1.2 0] : Euc 2)) =
            fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
              match i with
              | ⟨0, _⟩ => τ - childBWireSgnVal sgn * ε_t1 * x.2 * Real.sin ((1 / 8 : ℝ) * x.1.2 1)
              | ⟨1, _⟩ => φ + (1 / 8 : ℝ) * x.1.2 0) := by funext x; ext i; fin_cases i <;> rfl
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> [exact hc0; exact hc1])
      have hrad : Continuous (fun x : (Euc 2 × Euc 2) × ℝ =>
          1 + ε_s - ε_t0 * x.2 * Real.cos ((1 / 8 : ℝ) * x.1.2 1)) :=
        continuous_const.sub ((continuous_const.mul continuous_snd).mul (Real.continuous_cos.comp (continuous_const.mul hw1)))
      have hciso : Continuous (fun x : (Euc 2 × Euc 2) × ℝ => s31cCircleIso false s 1 x.1.1) := by
        have hEq : (fun u : Euc 2 => s31cCircleIso false s 1 u) = fun u => rotAngle2D s (s2bPinch2D u) :=
          funext fun u => s31cCircleIso_one false s u
        change Continuous ((fun u => s31cCircleIso false s 1 u) ∘ (fun x : (Euc 2 × Euc 2) × ℝ => x.1.1))
        rw [hEq]
        exact (contDiff_rotAngle2D.continuous.comp (continuous_const.prodMk s2bPinch2D_contDiff.continuous)).comp
          (continuous_fst.comp continuous_fst)
      exact (s31cMerTubeChart4D_contDiff false).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (hvec.prodMk (hrad.smul hciso)))
    refine (cdxUltra25_wideAngularTwist_smooth (Real.pi / 2 + 1 / 8)).continuousOn.comp
      hinner_cont.continuousOn ?_
    rintro ⟨⟨u, w⟩, R⟩ ⟨⟨hu, _⟩, hR⟩
    rw [s31cMerTubeChart4D_apply]
    have hnorm_iso : ‖s31cCircleIso false s 1 u‖ = 1 := by
      rw [s31cCircleIso_one, norm_rotAngle2D, norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp hu]
    have hrad_bd : 0 ≤ 1 + ε_s - ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1) ∧
        1 + ε_s - ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1) < 2 := by
      have hcos_abs : |Real.cos ((1 / 8 : ℝ) * w 1)| ≤ 1 := Real.abs_cos_le_one _
      have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hhp.hεt0_le, hhp.hεt1_le]
      have hprod : |ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1)| ≤ 2 * ε_t0 := by
        rw [abs_mul, abs_mul, abs_of_pos hhp.hεt0_pos, abs_of_nonneg (by linarith [hR.1])]
        calc ε_t0 * R * |Real.cos ((1 / 8 : ℝ) * w 1)| ≤ ε_t0 * R * 1 := by gcongr
          _ ≤ ε_t0 * 2 := by nlinarith only [hhp.hεt0_pos, hR.2]
          _ = 2 * ε_t0 := by ring
      exact ⟨by linarith [(abs_le.mp hprod).2, hhp.hεs0, hεt0_le],
        by linarith [(abs_le.mp hprod).1, hhp.hεs_le, hεt0_le]⟩
    have hv_lt2 : ‖(1 + ε_s - ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1)) • s31cCircleIso false s 1 u‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hrad_bd.1, hnorm_iso, mul_one]; exact hrad_bd.2
    have hv0 : |((1 + ε_s - ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1)) • s31cCircleIso false s 1 u) 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hv_lt2
    have hv1 : |((1 + ε_s - ε_t0 * R * Real.cos ((1 / 8 : ℝ) * w 1)) • s31cCircleIso false s 1 u) 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hv_lt2
    exact (torusThickInv_leftInverse_open (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0])
      (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1).2.2.2
  -- Compact base slice `K1 = (S¹ × ClosedD2) × {1}` maps into open `J.D.V.V_inj t`:
  let S_dom : Set ((Euc 2 × Euc 2) × ℝ) := (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2) ×ˢ Set.Icc (1 : ℝ) (1 + 1 / 16)
  have hS_cpt : IsCompact S_dom :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).prod isCompact_Icc
  let K_bad : Set ((Euc 2 × Euc 2) × ℝ) := S_dom ∩ g_chart ⁻¹' (J.D.V.V_inj t)ᶜ
  have hKbad_cl : IsClosed K_bad := hg_cont.preimage_isClosed_of_isClosed hS_cpt.isClosed (J.D.V.hVinj_open t).isClosed_compl
  let K1 : Set ((Euc 2 × Euc 2) × ℝ) := (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2) ×ˢ {(1 : ℝ)}
  have hK1_cpt : IsCompact K1 :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).prod isCompact_singleton
  have hK1_sub : K1 ⊆ K_badᶜ := by
    rintro ⟨⟨u, w⟩, R⟩ ⟨⟨hu, hw⟩, hR⟩ hbad
    have hR1 : R = 1 := hR
    subst hR1
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hraw_mem : torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) u
        ((1 : ℝ) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) ∈ swarmFullThickTorus4D :=
      ⟨⟨⟨rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
        ⟨u, hu⟩⟩,
       ⟨(1 : ℝ) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0,
          mem_closedBall_zero_iff.mpr (by rw [one_smul, norm_rotAngle2D, norm_torusAntiE0])⟩, rfl⟩
    have hin : g_chart ((u, w), 1) ∈ J.D.V.V_inj t := by
      rw [← hf_eq ((u, w), 1) hu1 zero_le_one one_lt_two]
      exact J.hWideV p sgn ⟨_, hraw_mem, rfl⟩
    exact hbad.2 hin
  obtain ⟨e, he, hTh⟩ := hK1_cpt.exists_thickening_subset_open hKbad_cl.isOpen_compl hK1_sub
  refine ⟨min (1 / 16 : ℝ) (e / 2), lt_min (by norm_num) (half_pos he), min_le_left _ _, ?_⟩
  intro u w R hu hw hR1 hR2
  have hR_16 : R ≤ 1 + 1 / 16 := hR2.trans (add_le_add_left (min_le_left _ _) 1)
  have hR_e : R - 1 < e := by linarith [hR2, min_le_right (1 / 16 : ℝ) (e / 2)]
  rw [hf_eq ((u, w), R) hu (by linarith) (by linarith)]
  by_contra hnot
  have hbad : ((u, w), R) ∈ K_bad :=
    ⟨⟨⟨mem_sphere_zero_iff_norm.mpr hu, mem_closedBall_zero_iff.mpr hw⟩, ⟨hR1, hR_16⟩⟩, hnot⟩
  have hth : ((u, w), R) ∈ Metric.thickening e K1 := by
    refine Metric.mem_thickening_iff.mpr ⟨((u, w), 1),
      ⟨⟨mem_sphere_zero_iff_norm.mpr hu, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq, abs_of_nonneg (by linarith)]
    exact hR_e
  exact hTh hth hbad

end Box4AndWideExitMargins


#print axioms Poincare4DModern.Core.swMidJ_box4_margin
#print axioms Poincare4DModern.Core.swMidJ_box4_clear_retainedBase_near_seam
#print axioms Poincare4DModern.Core.swMidJ_wideExit_Vinj_margin

end Poincare4DModern.Core
