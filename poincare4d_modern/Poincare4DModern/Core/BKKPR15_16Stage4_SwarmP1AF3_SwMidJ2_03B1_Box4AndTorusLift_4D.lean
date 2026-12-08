import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02_WideTorusConnector4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03A_JointReservedBody_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C1_SeamConeAndSector4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01C_ReserveClearEndsAndZone4_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B1A_SeamBridgeAndObsRed_4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 03B1: `Box4`/`V_inj` Margins & Torus Connector Lift
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03B1_Box4AndTorusLift_4D`)

Strictly on ALREADY-COMPILED `.olean`s + `SwMidJ2_03A`:
1. `swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha`: `2 ≤ α ≤ α_seam, ‖v‖ ≤ 1 → modelPuncturedTorus4D`.
2. `swMidJ2_box4_margin`: compact `Box4` envelope margin `e_box4 ∈ (0, 1/8]` in `D.V.V_inj t` and `Room t`,
   clearing `cdx25B2_seamFixedObs`, other own tori, `A.F '' cdx25B_annulus`, and (for `α ≤ α_seam - δ_in`)
   landing in `U_far4 \ S1.B.swarmRetainedBase S1.ρ t.1`.
3. `swMidJ2_wideExit_Vinj_margin`: `d_vinj ∈ (0, 1/16]` so every `y ∈ swarmParTorusOpenDom` with
   `‖torusThickInvV y‖ ≤ 1 + d_vinj` maps under `cdxUltra25_widePinchedA` into `D.V.V_inj t`.
4. `swMidJ2_lift_torusConnector_from02`: lifts `SwMidJ2_02.swMidJ2_torus_connector4D` through
   `(S1.t t.1).torusMap t.2.1 ∘ T_tap` directly at `δ_tor`, proving exact boundaries, full
   carrier/exact/sphere/`A` clearances, and 5-branch `Disjoint (T_tor_M.F '' openAnnulus) (E.F '' annulus)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

section SwMidJ2Box4AndVinj

/-- Any point `(α, 0, v)` with `2 ≤ α ≤ s31cMerTubeSeamAlpha` and `‖v‖ ≤ 1` lies in `modelPuncturedTorus4D`. -/
lemma swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha
    {α : ℝ} {v : Euc 2} (hα1 : (2 : ℝ) ≤ α) (hα2 : α ≤ s31cMerTubeSeamAlpha) (hv : ‖v‖ ≤ 1) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v)) ∈ modelPuncturedTorus4D := by
  obtain ⟨_, hcosS, _, hS_lt_pi⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  have hcos_ge : Real.cos s31cMerTubeSeamAlpha ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hS_lt_pi.le⟩ hα2
  have hnorm_sq : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq α; linarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]
  refine ⟨(⟨⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
    ⟨rotAngle2D 0 torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩⟩,
    ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨?_, mem_univ _⟩, ?_⟩
  · dsimp [torusPunctured2D]
    rw [hnorm_sq, rotAngle2D_zero, sub_self, norm_zero]
    linarith [hcos_ge, hcosS]
  · simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]

private lemma swMidJ2_sin_seamAngle_gt_eighth : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAngle := by
  have h1 := cdx25B2_sin_seamAlpha_gt_eighth.1
  unfold s31cMerTubeSeamAlpha at h1
  rwa [Real.sin_pi_sub] at h1

/-- Compact `Box4` envelope margin `e_box4 ∈ (0, 1/8]` around the foot
`{2 ≤ α ≤ α_seam, ψ = 0, ‖v‖ ≤ 1}` clearing `cdx25B2_seamFixedObs`, other own tori, `A`,
staying in `D.V.V_inj t` and `Room t`, and sending `α ≤ α_seam - δ_in` into `U_far4 \ swarmRetainedBase`. -/
theorem swMidJ2_box4_margin
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (hCor : SwMidJ2JointCorridorProp D Room)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra0 : Set M}
    (hClear : V0Stage1ClearV3 ε Z_extra0 S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
    (A : Cdx25B2RegularAnnulus M)
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x))
    {δ_in : ℝ} (hδin0 : 0 < δ_in)
    {U_far4 : Set M} (hUfar4_open : IsOpen U_far4)
    (hFar4_sub : ∀ α : ℝ, (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v))) ∈ U_far4) :
    let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ e_box4 : ℝ, 0 < e_box4 ∧ e_box4 ≤ 1 / 8 ∧
      let K_env : Set Euc4 :=
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)
      K_env ⊆ D.V.V_inj t ∧
      IsCompact ((S1.t t.1).torusMap t.2.1 '' K_env) ∧
      (S1.t t.1).torusMap t.2.1 '' K_env ⊆ Room t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env) (cdx25B2_seamFixedObs D.B t.1 Sph) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env)
        (⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env) (A.F '' cdx25B_annulus) ∧
      (∀ α ψ : ℝ, ∀ v : Euc 2,
        (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → |ψ| ≤ e_box4 / 2 →
        1 ≤ ‖v‖ → ‖v‖ ≤ 1 + e_box4 →
        let pt := (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
        pt ∈ U_far4 ∧ pt ∉ S1.B.swarmRetainedBase S1.ρ t.1) := by
  intro p t
  obtain ⟨hRoom_open, hRoom_sub, _, _⟩ := hCor
  let g : Euc4 → Euc4 := s31cMerTubeChart4D false
  have hg_cont : Continuous g := (s31cMerTubeChart4D_contDiff false).continuous
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1},
    (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D
  have hZoth_cl : IsClosed Z_othTor := isClosed_iUnion_of_finite fun m =>
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd m.1).continuousOn.mono ((S1.t t.1).htor_dom m.1))).isClosed
  let Z_all : Set M := (cdx25B2_seamFixedObs D.B t.1 Sph ∪ Z_othTor) ∪ A.F '' cdx25B_annulus
  have hZall_cl : IsClosed Z_all :=
    ((cdx25B2_seamFixedObs_closed D.B t.1 Sph hFull).union hZoth_cl).union
      (cdx25B_regular_annulus_compact A).isClosed
  let U_dom : Set Euc4 := g ⁻¹' (D.V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (Room t ∩ Z_allᶜ))
  have hUdom_open : IsOpen U_dom :=
    ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (D.V.hVinj_dom t)).isOpen_inter_preimage
      (D.V.hVinj_open t) ((hRoom_open t).inter hZall_cl.isOpen_compl)).preimage hg_cont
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
        ext i; fin_cases i <;> [rfl; exact h3.symm; rfl; rfl]
      · rintro ⟨⟨α, v⟩, ⟨⟨h1, h2⟩, hv⟩, rfl⟩
        exact ⟨h1, h2, rfl, by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]; exact (isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmk
  have hK0_foot : ∀ q ∈ K0, g q ∈ cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle := fun q hq => by
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, 0], euc4SndCLM q) := by
      ext i; fin_cases i <;> [rfl; exact hq.2.2.1; rfl; rfl]
    have hmod : g q ∈ modelPuncturedTorus4D := by
      rw [hq_eq]; exact swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hq.1 hq.2.1 hq.2.2.2
    have hI := torusThickInv_leftInverse
      (θ := rotAngle2D (q 0) torusAntiE0) (φ := rotAngle2D 0 torusBaseE0) (v := euc4SndCLM q)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hq.2.2.2
    have hgq : g q = torusThickMap (rotAngle2D (q 0) torusAntiE0) (rotAngle2D 0 torusBaseE0) (euc4SndCLM q) := by
      rw [hq_eq]; dsimp only [g]; rw [s31cMerTubeChart4D_apply]; rfl
    refine ⟨hmod, ?_, ?_⟩
    · rw [hgq, hI.1]
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_one, neg_le_neg_iff]
      rw [← Real.sin_pi_sub (q 0)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [s31cMerTubeSeamAngle_bounds.1, Real.pi_pos])
        (by linarith [hq.1, Real.pi_lt_four])
        (by unfold s31cMerTubeSeamAlpha at hq; linarith [hq.2.1])
    · rw [hgq, hI.2.1]; simp [rotAngle2D_torusBaseE0]
  have hK0_sub : K0 ⊆ U_dom := fun q hq => by
    have hft := hK0_foot q hq
    have hT_mem : (S1.t t.1).torusMap t.2.1 (g q) ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
      ⟨g q, hft.1, rfl⟩
    have hSt_mem : (S1.t t.1).torusMap t.2.1 (g q) ∈ (S1.T t.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hT_mem⟩)
    refine ⟨D.V.hMod_Vinj t hft.1, hRoom_sub t hSt_mem, ?_⟩
    rintro ((hSeam | hOth) | hA)
    · rcases hSeam with ((((hCar | hOwnNS) | hLocCol) | hForSt) | hSph)
      · rcases hCar with (((hK | hBody) | hM1) | hForNS)
        · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hT_mem hK
        · exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body D.B t.1 t.2.1
            swMidJ2_sin_seamAngle_gt_eighth) ⟨g q, hft, rfl⟩ hBody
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
  let U_far_dom : Set Euc4 := g ⁻¹' (D.V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹'
    (U_far4 ∩ (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ))
  have hUfar_open : IsOpen U_far_dom :=
    ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (D.V.hVinj_dom t)).isOpen_inter_preimage
      (D.V.hVinj_open t) (hUfar4_open.inter (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl)).preimage hg_cont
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
      rw [hq_eq]; exact swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hq.1 (by linarith [hq.2.1, hδin0]) hq.2.2.2
    refine ⟨D.V.hMod_Vinj t hmod, ?_, ?_⟩
    · rw [hq_eq]; exact hFar4_sub (q 0) hq.1 hq.2.1 (euc4SndCLM q) hq.2.2.2
    · rw [hq_eq]; dsimp only [g]; rw [s31cMerTubeChart4D_apply]
      let Θ : BoundaryS1 := ⟨rotAngle2D (q 0) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
      let Φ : BoundaryS1 := ⟨rotAngle2D 0 torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
      have hgt : (1 / 16 : ℝ) < ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2 := by
        obtain ⟨_, hcosS, _, hS_lt_pi⟩ := cdx25B2_sin_seamAlpha_gt_eighth
        have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos (q 0) :=
          Real.strictAntiOn_cos ⟨by linarith [hq.1], by linarith [hq.2.1, hδin0, hS_lt_pi]⟩
            ⟨by linarith [hq.1, hq.2.1, hδin0], hS_lt_pi.le⟩ (by linarith [hq.2.1, hδin0])
        have hnorm_th : ‖Θ.1 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos (q 0) := by
          dsimp only [Θ]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hcs := Real.sin_sq_add_cos_sq (q 0); linarith [sq_nonneg (Real.cos (q 0)), sq_nonneg (Real.sin (q 0))]
        nlinarith only [hnorm_th, hcos_gt, hcosS, sq_nonneg ‖Φ.1 - torusBaseE0‖]
      exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 t.1 t.2.1 (θ := Θ) (φ := Φ) hgt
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
    have hα₀_ge : (2 : ℝ) ≤ α₀ := le_min h1 (by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1])
    have hdα : |q 0 - α₀| ≤ e_box4 / 2 := by
      dsimp only [α₀]
      by_cases hle : q 0 ≤ s31cMerTubeSeamAlpha
      · rw [min_eq_left hle, sub_self, abs_zero]; linarith
      · rw [min_eq_right (le_of_not_ge hle), abs_of_nonneg (by linarith)]; linarith
    let q₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![α₀, 0], v₀)
    have hq₀_K0 : q₀ ∈ K0 := ⟨hα₀_ge, min_le_right _ _, rfl, by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv₀⟩
    have hq_eq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], euc4SndCLM q) := by ext i; fin_cases i <;> rfl
    refine hThick1 (Metric.mem_thickening_iff.mpr ⟨q₀, hq₀_K0, ?_⟩)
    rw [hq_eq]
    have hd := hDist_euc4 (q 0) α₀ (q 1) 0 (euc4SndCLM q) v₀
    rw [sub_zero] at hd; linarith
  refine ⟨e_box4, he4_pos, he4_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩; exact (hKenv_Udom q h1 h2 h3 h4 h5).1
  · refine (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono ?_)
    rintro _ ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩; exact D.V.hVinj_dom t (hKenv_Udom q h1 h2 h3 h4 h5).1
  · rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩; exact (hKenv_Udom q h1 h2 h3 h4 h5).2.1
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.2 (Or.inl (Or.inl hmem))
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
    exact (hKenv_Udom q h1 h2 h3 h4 h5).2.2 (Or.inl (Or.inr hmem))
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩, rfl⟩ hmem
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

/-- Compactness margin `d_vinj ∈ (0, 1/16]` so every `y ∈ swarmParTorusOpenDom` with
`‖torusThickInvV y‖ ≤ 1 + d_vinj` maps under `cdxUltra25_widePinchedA` into `D.V.V_inj t`. -/
theorem swMidJ2_wideExit_Vinj_margin
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (hCor : SwMidJ2JointCorridorProp D Room)
    (p : S2BPuncIdx Sel) (sgn : Bool) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ d_vinj : ℝ, 0 < d_vinj ∧ d_vinj ≤ 1 / 16 ∧
      ∀ y ∈ swarmParTorusOpenDom, ‖torusThickInvV y‖ ≤ 1 + d_vinj →
        cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
          (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn y ∈ D.V.V_inj t := by
  intro t
  let f : Euc4 → Euc4 := cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
    (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn
  have hf_cont : ContinuousOn f swarmParTorusOpenDom :=
    (cdxUltra25_widePinchedA_smooth (D.W.old.hp_params p) sgn).continuousOn
  let U_open : Set Euc4 := swarmParTorusOpenDom ∩ f ⁻¹' D.V.V_inj t
  have hU_open : IsOpen U_open := hf_cont.isOpen_inter_preimage isOpen_swarmParTorusOpenDom (D.V.hVinj_open t)
  have hFull_sub : swarmFullThickTorus4D ⊆ U_open := fun y hy =>
    ⟨swarmFullThickTorus4D_subset_openDom hy, (hCor.2.2.2 p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sgn ⟨y, hy, rfl⟩⟩
  have hFull_cpt : IsCompact swarmFullThickTorus4D := by
    let g : (Euc 2 × Euc 2) × Euc 2 → Euc4 := fun x => torusThickMap x.1.1 x.1.2 x.2
    have hEq : swarmFullThickTorus4D = g '' ((Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) ×ˢ ClosedD2) := by
      ext z; constructor
      · rintro ⟨⟨⟨θ, hθ⟩, ⟨φ, hφ⟩⟩, ⟨v, hv⟩, rfl⟩
        exact ⟨((θ, φ), v), ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
      · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        exact ⟨(⟨θ, hθ⟩, ⟨φ, hφ⟩), ⟨v, hv⟩, rfl⟩
    rw [hEq]
    exact (((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_sphere (0 : Euc 2) 1)).prod
      (isCompact_closedBall (0 : Euc 2) 1)).image
      (contDiff_torusThickMap.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  obtain ⟨e, he, hTh⟩ := hFull_cpt.exists_thickening_subset_open hU_open hFull_sub
  refine ⟨min (1 / 16 : ℝ) (e / 2), lt_min (by norm_num) (half_pos he), min_le_left _ _, fun y hy hv => ?_⟩
  by_cases hv1 : ‖torusThickInvV y‖ ≤ 1
  · obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hy.1
    have hmem : y ∈ swarmFullThickTorus4D := by
      rw [← torusThickMap_torusThickInv hy.1]
      exact ⟨(⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    exact (hFull_sub hmem).2
  · push Not at hv1
    obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hy.1
    let v := torusThickInvV y
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hvpos : 0 < ‖v‖ := by linarith
    have hv0_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    have hdv : ‖v - v₀‖ = ‖v‖ - 1 := by
      have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']
    let y₀ : Euc4 := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v₀
    have hy0_mem : y₀ ∈ swarmFullThickTorus4D :=
      ⟨(⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨v₀, mem_closedBall_zero_iff.mpr hv0_norm.le⟩, rfl⟩
    have hdist : dist y y₀ < e := by
      rw [dist_eq_norm, ← torusThickMap_torusThickInv hy.1]
      dsimp only [y₀, v]
      have hsub : torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) (torusThickInvV y) -
          torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v₀ =
          euc2ProdToEuc4 (((torusThickInvV y - v₀) 0 / 4) • torusThickInvTheta y,
            ((torusThickInvV y - v₀) 1 / 4) • torusThickInvPhi y) := by
        ext i; fin_cases i <;> (simp [torusThickMap, euc2ProdToEuc4, mkEuc2]; ring)
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (((torusThickInvV y - v₀) 0 / 4) • torusThickInvTheta y,
          ((torusThickInvV y - v₀) 1 / 4) • torusThickInvPhi y)‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v₀‖ ^ 2 := by
        rw [childBAnn_euc2ProdToEuc4_norm_eq, norm_smul, norm_smul, hθ1, hφ1, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have hle : ‖euc2ProdToEuc4 (((torusThickInvV y - v₀) 0 / 4) • torusThickInvTheta y,
          ((torusThickInvV y - v₀) 1 / 4) • torusThickInvPhi y)‖ ≤ ‖v - v₀‖ := by
        nlinarith only [hsq, norm_nonneg (v - v₀),
          norm_nonneg (euc2ProdToEuc4 (((torusThickInvV y - v₀) 0 / 4) • torusThickInvTheta y,
            ((torusThickInvV y - v₀) 1 / 4) • torusThickInvPhi y))]
      have hmin : min (1 / 16 : ℝ) (e / 2) ≤ e / 2 := min_le_right _ _
      linarith [hle, hdv, hv, hmin]
    exact (hTh (Metric.mem_thickening_iff.mpr ⟨y₀, hy0_mem, hdist⟩)).2

end SwMidJ2Box4AndVinj

section SwMidJ2TorusLift

/-- Lifts `SwMidJ2_02.swMidJ2_torus_connector4D` (instantiated directly at `δ_tor`) through
`(S1.t t.1).torusMap t.2.1 ∘ T_tap`, proving exact boundaries matching `B_seam(3/2)` and `E(1)`,
full carrier/exact/sphere/`A` clearances, and 5-branch `Disjoint (T_tor_M.F '' openAnnulus) (E.F '' annulus)`. -/
theorem swMidJ2_lift_torusConnector_from02
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (hCor : SwMidJ2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
    (A E : Cdx25B2RegularAnnulus M)
    {e_box4 d σ d_vinj e_seam α_exit r_end δ_tor : ℝ}
    (T_tor : Cdx25B2RegularAnnulus Euc4)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16) (hd_vinj : d ≤ d_vinj)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam)
    (h4e_μ : 4 * e_seam < D.W.old.ε_min_tor
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 8)
    (hrend_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hrend_hi : r_end ≤ 1 + 2 * e_seam)
    (hSph_cor : let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      Disjoint (Set.range Sph.D_sph.disc.framing)
        (cdxUltra25_selectedDescentReserve D.W p τ_m ∪ cdx25B2_horizReserve S1 t τ_m μ ∪
          cdx25B2_farReserve S1 t μ))
    (hA_cor : let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      Disjoint (A.F '' cdx25B_annulus)
        (cdxUltra25_selectedDescentReserve D.W p τ_m ∪ cdx25B2_horizReserve S1 t τ_m μ ∪
          cdx25B2_farReserve S1 t μ))
    (hBox4_sub_Kenv : cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end ⊆
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
    (hKenv_Vinj : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4) ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hKenv_Room : (S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4) ⊆
      Room (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hKenv_seamFix : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (cdx25B2_seamFixedObs D.B (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1 Sph))
    (hKenv_oth : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (⋃ m : {m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).g //
        m ≠ (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1},
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap m.1 '' modelPuncturedTorus4D))
    (hKenv_A : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (A.F '' cdx25B_annulus))
    (hBox4_ret : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end)
      (S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1))
    (hWide_Vinj : ∀ y ∈ swarmParTorusOpenDom, ‖torusThickInvV y‖ ≤ 1 + d_vinj →
      cdxUltra25_widePinchedA
        (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.s_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t1 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 y ∈
        D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hE_in : ∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
      cdxUltra25_widePlanTEnd D.W.old ⟨x, (D.B.branch x).puncEquiv j⟩
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hE_dom : E.F '' cdx25B_annulus ⊆
      cdxUltra25_widePlanTEnd D.W.old ⟨x, (D.B.branch x).puncEquiv j⟩
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 ''
        (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d}))
    (hE_openCar : Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x))
    (hE_disj_HFK : let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      Disjoint (E.F '' cdx25B_annulus)
        ((cdx25B2_horizReserve S1 t τ_m μ ∪ cdx25B2_farReserve S1 t μ) ∪
          (S1.t t.1).torusMap t.2.1 ''
            cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)))
    (hT_in : ∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
      s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM
          (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 q.1.2.1, r_end • q.1.1.1)))
    (hT_out : ∀ q : attachingRegion, T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      s2bShellPinched false
        (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.s_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t1 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hT_ann : ∀ z ∈ T_tor.F '' cdx25B_annulus,
      let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      z ∈ cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
            (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end)
    (hT_open : ∀ z ∈ T_tor.F '' cdx25B_openAnnulus,
      let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      (z ∈ cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
            (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ∧
        ‖torusThickInvV z‖ < 1 + D.W.old.ε_s p - (1 + d) * D.W.old.ε_t0 p) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end ∨
      ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ 1 + (5 / 4 : ℝ) * d ∧
        z = s2bShellPinched false (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
          (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) (D.GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
            (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) :
    let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    let sgn := (D.GN.glued p).sgnV1
    let Box4 : Set Euc4 := cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end
    ∃ T_tor_M : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, T_tor_M.F (handleToEuc4 q.1) =
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)))) ∧
      (∀ q : attachingRegion, T_tor_M.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E.F (handleToEuc4 q.1)) ∧
      T_tor_M.F '' cdx25B_annulus ⊆
        (cdxUltra25_selectedDescentReserve D.W p τ_m ∪ cdx25B2_horizReserve S1 t τ_m μ ∪
          cdx25B2_farReserve S1 t μ) ∪ (S1.t t.1).torusMap t.2.1 '' Box4 ∧
      T_tor_M.F '' cdx25B_annulus ⊆ Room t ∧
      Disjoint (A.F '' cdx25B_annulus) (T_tor_M.F '' cdx25B_annulus) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
  intro p t τ_m μ sgn Box4
  let τ := D.W.old.τ_star p
  let φ := D.W.old.φ_star p
  let s := D.W.old.s_star p
  let ε_s := D.W.old.ε_s p
  let ε_t0 := D.W.old.ε_t0 p
  let ε_t1 := D.W.old.ε_t1 p
  have hhp := D.W.old.hp_params p
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le : μ ≤ ε_s - ε_t0 := D.W.old.hεmin_le p
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hhp.hεt0_le, hhp.hεt1_le]
  obtain ⟨_, _, _, hRP⟩ := hCor
  obtain ⟨_, _, _, _, _, _, _, hLv_Rm, hLh_Rm, hLf_Rm, hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hLh_body, hLf_body, hLv_strict_body, hLv_fix, hLh_fix, hLf_fix,
    hLv_st, hLh_st, _, _, _, _, _⟩ := hRP p
  let T_tap : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hlo_nn : (0 : ℝ) ≤ 1 + μ / 4 := by linarith
  have hlo_lt : (1 + μ / 4 : ℝ) < 1 + μ / 2 := by linarith
  -- Helpers on torusBox4D and s2bShellPinched:
  have hBox_id : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi ≤ 1 + μ / 4 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ T_tap z = z := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hrhi hz
    obtain ⟨α, ψ, v, _, _, _, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hlt2 : ‖v‖ < 2 := by linarith [hv2, hrhi, hμ_le, hhp.hεs_le, hhp.hεt0_pos]
    have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hlt2
    have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hlt2
    have hInv := torusThickInv_leftInverse_open
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
    exact ⟨hInv.2.2.2, cdxUltra25_radialTaperTwist_eq_id _ hlo_nn hlo_lt (by rw [hInv.2.2.1]; linarith)⟩
  have hPinch_gen : ∀ {y : Euc4}, y ∈ swarmParTorusOpenDom → ‖torusThickInvV y‖ ≤ 1 + (5 / 4 : ℝ) * d →
      let z := s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn y
      z ∈ torusThickOpenDom ∧
      1 + ε_s - ‖torusThickInvV y‖ * ε_t0 ≤ ‖torusThickInvV z‖ ∧
      T_tap z = cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn y := by
    intro y hy hvy z
    have hpy_dom : s2bPinchTorus y ∈ swarmParTorusOpenDom := s2bPinchTorus_mapsTo_openDom hy
    have hpy_V : torusThickInvV (s2bPinchTorus y) = torusThickInvV y := by
      obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hy.1
      have hv0 : |(torusThickInvV y) 0| < 2 := hy.2.1.trans (by norm_num)
      have hv1 : |(torusThickInvV y) 1| < 2 := hy.2.2.trans (by norm_num)
      rw [← torusThickMap_torusThickInv hy.1, s2bPinchTorus_on_thick hv1]
      exact (torusThickInv_leftInverse_open hθ1 (by rw [norm_s2bPinch2D, hφ1]) hv0 hv1).2.2.1
    have hmid := s2bShellMid_mem_and_leftInv false hhp sgn hpy_dom
    have hV_eq : ‖torusThickInvV z‖ = 1 + ε_s + ε_t0 * (torusThickInvV y) 0 := by
      change ‖torusThickInvV (s2bShellMid false τ φ s ε_s ε_t0 ε_t1 sgn (s2bPinchTorus y))‖ = _
      rw [hmid.2.1, hpy_V]
      have h0 : (tgReflY2D (!sgn) (torusThickInvV y)) 0 = (torusThickInvV y) 0 := by
        cases sgn <;> simp [tgReflY2D]
      rw [h0]
    have hcoord0 : -‖torusThickInvV y‖ ≤ (torusThickInvV y) 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV y) (0 : Fin 2))
      exact (abs_le.mp this).1
    have hlo : 1 + ε_s - ‖torusThickInvV y‖ * ε_t0 ≤ ‖torusThickInvV z‖ := by
      rw [hV_eq]; nlinarith only [hcoord0, hhp.hεt0_pos]
    have hge_hi : 1 + μ / 2 ≤ ‖torusThickInvV z‖ := by
      have hvy2 : ‖torusThickInvV y‖ < 2 := by linarith [hvy, hd16]
      nlinarith only [hlo, hεt0_le, hμ_le, hhp.hεs0, hhp.hεt0_pos, hvy2]
    exact ⟨hmid.1, hlo, cdxUltra25_radialTaperTwist_eq_wide _ hlo_nn hlo_lt hge_hi⟩
  -- Open domain `V_tor := torusThickOpenDom ∩ T_tap ⁻¹' D.V.V_inj t`:
  let V_tor : Set Euc4 := torusThickOpenDom ∩ T_tap ⁻¹' D.V.V_inj t
  have hVtor_open : IsOpen V_tor :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).continuousOn.isOpen_inter_preimage
      isOpen_torusThickOpenDom (D.V.hVinj_open t)
  let F_tor : Euc4 → M := (S1.t t.1).torusMap t.2.1 ∘ T_tap
  have hFtor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tor V_tor :=
    (((S1.t t.1).htor_cd t.2.1).mono (D.V.hVinj_dom t)).comp
      (contMDiffOn_iff_contDiffOn.mpr ((cdxUltra25_radialTaperTwist_smooth _ _ _).mono inter_subset_left))
      (fun _ hz => hz.2)
  have hFtor_bij : ∀ z ∈ V_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tor z) ∘ F_tor) z) := fun z hz => by
    have hTap_diff : DifferentiableAt ℝ T_tap z :=
      ((cdxUltra25_radialTaperTwist_smooth _ _ _).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
    have hTor_diff : DifferentiableAt ℝ (chartAt Euc4 ((S1.t t.1).torusMap t.2.1 (T_tap z)) ∘ (S1.t t.1).torusMap t.2.1) (T_tap z) := by
      have hmd := (((S1.t t.1).htor_cd t.2.1).contMDiffAt
        (((S1.t t.1).htor_open t.2.1).mem_nhds (D.V.hVinj_dom t hz.2)))
      have hc := (contMDiffAt_iff.mp hmd).2
      exact ((hc.contDiffAt Filter.univ_mem).differentiableAt (by simp)).congr_of_eventuallyEq (by
        filter_upwards with y; simp [chartAt_self_eq, extChartAt_self_eq])
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((S1.t t.1).torusMap t.2.1 (T_tap z)) ∘
      (S1.t t.1).torusMap t.2.1) ∘ T_tap) z)
    rw [fderiv_comp z hTor_diff hTap_diff]
    exact ((S1.t t.1).htor_bij t.2.1 (T_tap z) (D.V.hVinj_dom t hz.2)).comp
      (cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hz.1)
  have hFtor_inj : Set.InjOn F_tor V_tor := fun z₁ hz₁ z₂ hz₂ hEq =>
    (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective (D.V.hVinj_inj t hz₁.2 hz₂.2 hEq)
  have hTtor_Vtor : T_tor.F '' cdx25B_annulus ⊆ V_tor := by
    intro z hz
    rcases hT_ann z hz with hV | hH | hF | hB4
    · have hcr := cdxUltra25_radialDescentBand_coordinates (by linarith) (by linarith [hhp.hεs_le, hhp.hεt0_pos]) hV
      exact ⟨hcr.1.1, hLv_Vinj ⟨z, hV, rfl⟩⟩
    · obtain ⟨ho, hid⟩ := hBox_id le_rfl hH
      exact ⟨ho, by rw [hid]; exact hLh_Vinj hH⟩
    · obtain ⟨ho, hid⟩ := hBox_id le_rfl hF
      exact ⟨ho, by
        rw [hid]; exact hLf_Vinj (cdx25B2_torusBox4D_mem_iff.mpr (by
          obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
          exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩))⟩
    · obtain ⟨ho, hid⟩ := hBox_id (by linarith [hrend_hi, h4e_μ]) hB4
      exact ⟨ho, by rw [hid]; exact hKenv_Vinj (hBox4_sub_Kenv hB4)⟩
  let T_tor_M : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular T_tor hVtor_open hFtor_cd hFtor_bij hFtor_inj hTtor_Vtor
  -- Boundaries:
  have hM_in : ∀ q : attachingRegion, T_tor_M.F (handleToEuc4 q.1) =
      (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1))) := fun q => by
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_tor.F (handleToEuc4 q.1))) = _
    rw [hT_in q]
    have hv_norm : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hrend_lo, he0]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hlt2 : ‖r_end • q.1.1.1‖ < 2 := by rw [hv_norm]; linarith [hrend_hi, h4e_μ, hμ_le, hhp.hεs_le, hhp.hεt0_pos]
    have hv0 : |(r_end • q.1.1.1) 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hlt2
    have hv1 : |(r_end • q.1.1.1) 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hlt2
    have hq_vec : WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1 =
        WithLp.toLp 2 ![(WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 0,
          (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 1] := by
      ext i; fin_cases i <;> rfl
    have hInv := torusThickInv_leftInverse_open
      (θ := rotAngle2D ((WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 0) torusAntiE0)
      (φ := rotAngle2D ((WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
    have hChart : s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)) =
        torusThickMap
          (rotAngle2D ((WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 0) torusAntiE0)
          (rotAngle2D ((WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1) 1) torusBaseE0)
          (r_end • q.1.1.1) := by
      conv_lhs => rw [hq_vec]
      rw [s31cMerTubeChart4D_apply]; rfl
    have hid : T_tap (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1))) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)) :=
      cdxUltra25_radialTaperTwist_eq_id _ hlo_nn hlo_lt (by rw [hChart, hInv.2.2.1, hv_norm]; linarith [hrend_hi, h4e_μ])
    rw [hid]
  have hM_out : ∀ q : attachingRegion, T_tor_M.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      E.F (handleToEuc4 q.1) := fun q => by
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hT_out q, hE_in q]
    let yq : Euc4 := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
      q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)
    have hnv : ‖(1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0‖ = 1 + d := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hv0 : |((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0) 0| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hnv).trans_lt (by linarith)
    have hv1 : |((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0) 1| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hnv).trans_lt (by linarith)
    have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2) (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
    have hyq_dom : yq ∈ swarmParTorusOpenDom := ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hv0, by rw [hI.2.2.1]; exact hv1⟩
    have hyq_v : ‖torusThickInvV yq‖ ≤ 1 + (5 / 4 : ℝ) * d := by rw [hI.2.2.1, hnv]; linarith
    exact congrArg ((S1.t t.1).torusMap t.2.1) (hPinch_gen hyq_dom hyq_v).2.2
  -- Containment in `Z_cor ∪ torusMap '' Box4`, `Room t`, and clearances from `A`, `Sph`, `Kobs ∪ exact`:
  have hM_res : T_tor_M.F '' cdx25B_annulus ⊆
      (cdxUltra25_selectedDescentReserve D.W p τ_m ∪ cdx25B2_horizReserve S1 t τ_m μ ∪
        cdx25B2_farReserve S1 t μ) ∪ (S1.t t.1).torusMap t.2.1 '' Box4 := by
    rintro _ ⟨z, hz, rfl⟩
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_tor.F z)) ∈ _
    rcases hT_ann (T_tor.F z) ⟨z, hz, rfl⟩ with hV | hH | hF | hB4
    · exact Or.inl (Or.inl (Or.inl ⟨T_tap (T_tor.F z), ⟨T_tor.F z, hV, rfl⟩, rfl⟩))
    · obtain ⟨_, hid⟩ := hBox_id le_rfl hH
      rw [hid]; exact Or.inl (Or.inl (Or.inr ⟨T_tor.F z, hH, rfl⟩))
    · obtain ⟨_, hid⟩ := hBox_id le_rfl hF
      rw [hid]; refine Or.inl (Or.inr ⟨T_tor.F z, cdx25B2_torusBox4D_mem_iff.mpr ?_, rfl⟩)
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
      exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩
    · obtain ⟨_, hid⟩ := hBox_id (by linarith [hrend_hi, h4e_μ]) hB4
      rw [hid]; exact Or.inr ⟨T_tor.F z, hB4, rfl⟩
  have hM_room : T_tor_M.F '' cdx25B_annulus ⊆ Room t :=
    hM_res.trans (union_subset (union_subset (union_subset hLv_Rm hLh_Rm) hLf_Rm)
      ((Set.image_mono hBox4_sub_Kenv).trans hKenv_Room))
  have hM_A : Disjoint (A.F '' cdx25B_annulus) (T_tor_M.F '' cdx25B_annulus) :=
    (Disjoint.union_right hA_cor (hKenv_A.symm.mono_right (Set.image_mono hBox4_sub_Kenv))).mono_right hM_res
  have hBox4_ownTor : Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4)
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hzEq : z₁ = z₂ := D.V.hVinj_inj t (hKenv_Vinj (hBox4_sub_Kenv hz₁)) (D.V.hMod_Vinj t hz₂) hEq.symm
    obtain ⟨α, ψ, v₁, _, _, _, hr₁, hr₂, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
    obtain ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, _, hEq2⟩ := hz₂
    have hv1 : ‖v₁‖ < 2 := by linarith [hr₂, hrend_hi, h4e_μ, hμ_le, hhp.hεs_le, hhp.hεt0_pos]
    have hv0 : |v₁ 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (0 : Fin 2)).trans_lt hv1
    have hv1' : |v₁ 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (1 : Fin 2)).trans_lt hv1
    have hinv1 := (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1').2.2.1
    have hinv2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₂)
      (norm_eq_one_of_boundaryS1 φ₂) (mem_closedBall_zero_iff.mp v₂.2)).2.2
    have hvEq : v₁ = v₂.1 := by rw [← hinv1, hzEq, ← hEq2]; exact hinv2
    linarith [hvEq ▸ mem_closedBall_zero_iff.mp v₂.2]
  have hBox4_all := swMidJ_clear_carrier_and_exact_of_seamFixedObs D.B x t Sph
    (hKenv_seamFix.mono_left (Set.image_mono hBox4_sub_Kenv))
    (hKenv_oth.mono_left (Set.image_mono hBox4_sub_Kenv)) hBox4_ret hBox4_ownTor
  have hFar_ownTor : Disjoint ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4))
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁' : z₁ ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, by linarith, h5, rfl⟩
    have hzEq : z₁ = z₂ := D.V.hVinj_inj t (hLf_Vinj hz₁') (D.V.hMod_Vinj t hz₂) hEq.symm
    obtain ⟨α, ψ, v₁, _, _, _, hr₁, hr₂, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
    obtain ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, _, hEq2⟩ := hz₂
    have hv1 : ‖v₁‖ < 2 := by linarith [hr₂, hμ_le, hhp.hεs_le, hhp.hεt0_pos]
    have hv0 : |v₁ 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (0 : Fin 2)).trans_lt hv1
    have hv1' : |v₁ 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (1 : Fin 2)).trans_lt hv1
    have hinv1 := (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1').2.2.1
    have hinv2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₂)
      (norm_eq_one_of_boundaryS1 φ₂) (mem_closedBall_zero_iff.mp v₂.2)).2.2
    have hvEq : v₁ = v₂.1 := by rw [← hinv1, hzEq, ← hEq2]; exact hinv2
    linarith [hvEq ▸ mem_closedBall_zero_iff.mp v₂.2]
  have hH_all := swMidJ_clear_carrier_and_exact_of_fixedShellObs D.B x t hLh_body
    (hLh_st.mono_right (fun _ h => mem_iUnion.mpr ⟨t.1, S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)⟩))
    hLh_fix
  have hF_sub : (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ⊆
      cdx25B2_farReserve S1 t μ :=
    Set.image_mono (fun z hz => by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, by linarith, h5, rfl⟩)
  have hF_all := swMidJ_clear_carrier_and_exact_of_fixedShellObs D.B x t
    (hLf_body.mono_left hF_sub) hFar_ownTor (hLf_fix.mono_left hF_sub)
  have hM_exact : Disjoint (T_tor_M.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    have hV_ex : Disjoint (cdxUltra25_selectedDescentReserve D.W p τ_m)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
      Disjoint.union_right
        (hLv_fix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))
        (disjoint_iUnion_right.mpr fun m => (hRP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m)
    have hF_ex : Disjoint (cdx25B2_farReserve S1 t μ)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
      Disjoint.union_right
        (hLf_fix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))
        (disjoint_iUnion_right.mpr fun m => (hRP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m)
    exact (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left hV_ex hH_all.2) hF_ex) hBox4_all.2.1).mono_left hM_res
  have hM_sph : Disjoint (T_tor_M.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) :=
    (Disjoint.union_left hSph_cor.symm hBox4_all.2.2).mono_left hM_res
  -- Carrier clearance for `T_tor_M.F '' cdx25B_annulus`:
  have hM_car : Disjoint (T_tor_M.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hCar
    by_cases hopen : z ∈ cdx25B_openAnnulus
    · rcases hT_open (T_tor.F z) ⟨z, hopen, rfl⟩ with ⟨hV, hV_lt⟩ | hH | hF | hB4 | ⟨u, w, R, hu, hw, hRlo, hRhi, hPin⟩
      · have hV_sub : T_tor.F z ∈ cdxUltra25_radialDescentBand τ φ (τ_m / 64) (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0) := by
          obtain ⟨α, ψ, v, h1, h2, h3, h4, hEq⟩ := hV
          have hlt2 : ‖v‖ < 2 := by linarith [h4, hhp.hεs_le, hhp.hεt0_pos]
          have hInv := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (by rw [norm_rotAngle2D, norm_torusBaseE0])
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hlt2)
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hlt2)
          rw [hEq, hInv.2.2.1] at hV_lt
          exact ⟨α, ψ, v, h1, h2, h3, hV_lt.le, hEq⟩
        have hb_lt : 1 + ε_s - (1 + d) * ε_t0 < 1 + ε_s - ε_t0 := by nlinarith only [hd0, hhp.hεt0_pos]
        have hV_car := (swMidJ_clear_carrier_and_exact_of_fixedShellObs D.B x t
          (hLv_strict_body _ (by linarith [hμ_le, hεt0_le, hd16, hhp.hεs0]) hb_lt)
          ((hLv_st.mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
            ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩)))).mono_right
            (fun _ h => mem_iUnion.mpr ⟨t.1, S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)⟩))
          (hLv_fix.mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
            ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))))).1
        exact Set.disjoint_left.mp hV_car ⟨T_tap (T_tor.F z), ⟨T_tor.F z, hV_sub, rfl⟩, rfl⟩ hCar
      · obtain ⟨_, hid⟩ := hBox_id le_rfl hH
        exact Set.disjoint_left.mp hH_all.1 ⟨T_tor.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · obtain ⟨_, hid⟩ := hBox_id le_rfl hF
        exact Set.disjoint_left.mp hF_all.1 ⟨T_tor.F z, hF, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · obtain ⟨_, hid⟩ := hBox_id (by linarith [hrend_hi, h4e_μ]) hB4
        exact Set.disjoint_left.mp hBox4_all.1 ⟨T_tor.F z, hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · rcases hT_ann (T_tor.F z) ⟨z, hz, rfl⟩ with hV | hH | hF | hB4
        · have hz_eq := childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu (by linarith) (by linarith : R < 2)
          have hrad_ge : 1 + (7 / 8 : ℝ) * d ≤ R * Real.cos ((σ / 8) * w 1) := by
            have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw
            have hcos_ge : 1 - d / 16 ≤ Real.cos ((σ / 8) * w 1) := by
              have h1 := Real.one_sub_sq_div_two_le_cos (x := (σ / 8) * w 1)
              have h2 : ((σ / 8) * w 1) ^ 2 ≤ (σ / 8) ^ 2 := by
                have h1w : |w 1| ^ 2 ≤ 1 := by nlinarith only [hw1, abs_nonneg (w 1)]
                nlinarith only [h1w, sq_abs (w 1), sq_nonneg (σ / 8)]
              linarith [h1, h2, hCos]
            nlinarith only [hRlo, hcos_ge, hd0, hd16]
          have hV_bd : ‖torusThickInvV (T_tor.F z)‖ ≤ 1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0 := by
            rw [hPin, hz_eq, s31cMerTubeChart4D_apply]
            have hrad_nn : 0 ≤ 1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1) := by
              have hcos := (abs_le.mp (Real.abs_cos_le_one ((σ / 8) * w 1))).2
              nlinarith only [hhp.hεt0_pos, hεt0_le, hhp.hεs0, hRlo, hRhi, hd16, hcos]
            have hrad_lt2 : 1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1) < 2 := by
              have hcos := (abs_le.mp (Real.abs_cos_le_one ((σ / 8) * w 1))).1
              nlinarith only [hhp.hεt0_pos, hεt0_le, hhp.hεs_le, hRlo, hRhi, hd16, hcos]
            have hiso : ‖s31cCircleIso false s 1 u‖ = 1 := (s31cCircleIso_norm false s 1 u).trans hu
            have hnv : ‖(1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1)) • s31cCircleIso false s 1 u‖ =
                1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1) := by
              rw [norm_smul, Real.norm_of_nonneg hrad_nn, hiso, mul_one]
            have hInv := torusThickInv_leftInverse_open
              (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0])
              (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusBaseE0])
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans_eq hnv).trans_lt hrad_lt2)
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans_eq hnv).trans_lt hrad_lt2)
            rw [hInv.2.2.1, hnv]; nlinarith only [hrad_ge, hhp.hεt0_pos]
          have hV_sub : T_tor.F z ∈ cdxUltra25_radialDescentBand τ φ (τ_m / 64) (1 + μ / 4)
              (1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0) := by
            obtain ⟨α, ψ, v, h1, h2, h3, h4, hEq⟩ := hV
            have hlt2 : ‖v‖ < 2 := by linarith [h4, hhp.hεs_le, hhp.hεt0_pos]
            have hInv := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
              (by rw [norm_rotAngle2D, norm_torusBaseE0])
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hlt2)
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hlt2)
            rw [hEq, hInv.2.2.1] at hV_bd
            exact ⟨α, ψ, v, h1, h2, h3, hV_bd, hEq⟩
          have hb_lt : 1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0 < 1 + ε_s - ε_t0 := by nlinarith only [hd0, hhp.hεt0_pos]
          have hV_car := (swMidJ_clear_carrier_and_exact_of_fixedShellObs D.B x t
            (hLv_strict_body _ (by linarith [hμ_le, hεt0_le, hd16, hhp.hεs0]) hb_lt)
            ((hLv_st.mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
              ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩)))).mono_right
              (fun _ h => mem_iUnion.mpr ⟨t.1, S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)⟩))
            (hLv_fix.mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
              ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))))).1
          exact Set.disjoint_left.mp hV_car ⟨T_tap (T_tor.F z), ⟨T_tor.F z, hV_sub, rfl⟩, rfl⟩ hCar
        · obtain ⟨_, hid⟩ := hBox_id le_rfl hH
          exact Set.disjoint_left.mp hH_all.1 ⟨T_tor.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
        · obtain ⟨_, hid⟩ := hBox_id le_rfl hF
          exact Set.disjoint_left.mp hF_all.1 ⟨T_tor.F z, hF, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
        · obtain ⟨_, hid⟩ := hBox_id (by linarith [hrend_hi, h4e_μ]) hB4
          exact Set.disjoint_left.mp hBox4_all.1 ⟨T_tor.F z, hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
    · have hn32 : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hz.2.1 (not_lt.mp fun hlt => hopen ⟨hz.1, hlt, hz.2.2⟩)
      let u1 : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod z).1
      have hu1 : ‖u1‖ = 1 := by dsimp only [u1]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn32]; norm_num
      let q : attachingRegion := ⟨(⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hz_eq : z = euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
        have : (3 / 2 : ℝ) • q.1.1.1 = (euc4ToEuc2Prod z).1 := by dsimp only [q, u1]; rw [smul_smul]; norm_num
        rw [this]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      have hmem_Eopen : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_openAnnulus :=
        ⟨handleToEuc4 q.1, ⟨by change 1 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1],
          by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ < 3 / 2; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; norm_num,
          by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2.2⟩, rfl⟩
      exact Set.disjoint_left.mp hE_openCar ((by rw [hz_eq]; exact hM_out q : T_tor_M.F z = E.F (handleToEuc4 q.1)) ▸ hmem_Eopen) hCar
  -- 5-branch separation `Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus)`:
  have hSep_TE : Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt ⟨z, hz, rfl⟩ hE
    obtain ⟨y_E, ⟨hyE_dom, hyE_v⟩, hEqE⟩ := hE_dom hE
    have hE_Vinj : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn y_E ∈ D.V.V_inj t :=
      hWide_Vinj y_E hyE_dom (hyE_v.trans (by linarith))
    have hE_pin := hPinch_gen hyE_dom (hyE_v.trans (by linarith))
    have hE_ge : 1 + ε_s - (1 + d) * ε_t0 ≤ ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn y_E)‖ := by
      nlinarith only [hE_pin.2.1, hyE_v, hhp.hεt0_pos]
    rcases hT_open (T_tor.F z) ⟨z, hz, rfl⟩ with ⟨hV, hV_lt⟩ | hH | hF | hB4 | ⟨u_T, w_T, R_T, huT, hwT, hRT1, hRT2, hPin⟩
    · have hTap_eq : T_tap (T_tor.F z) = T_tap (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn y_E) := by
        rw [hE_pin.2.2]
        exact D.V.hVinj_inj t (hLv_Vinj ⟨T_tor.F z, hV, rfl⟩) hE_Vinj hEqE.symm
      have hz_eq := (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective hTap_eq
      rw [hz_eq] at hV_lt; linarith
    · obtain ⟨_, hid⟩ := hBox_id le_rfl hH
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inl (Or.inl ⟨T_tor.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩))
    · obtain ⟨_, hid⟩ := hBox_id le_rfl hF
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inl (Or.inr ⟨T_tor.F z, cdx25B2_torusBox4D_mem_iff.mpr (by
          obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
          exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩), by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩))
    · obtain ⟨_, hid⟩ := hBox_id (by linarith [hrend_hi, h4e_μ]) hB4
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inr ⟨T_tor.F z, hBox4_sub_Kenv hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩)
    · let z_T_raw : Euc4 := torusThickMap (rotAngle2D ((σ / 8) * w_T 0) torusAntiE0)
        u_T (R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0)
      have hnv : ‖R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0‖ = R_T := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
      have hv0 : |(R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0) 0| < 5 / 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRT2, hd16])
      have hv1 : |(R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0) 1| < 5 / 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRT2, hd16])
      have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0]) huT
        (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
      have hT_dom : z_T_raw ∈ swarmParTorusOpenDom := ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hv0, by rw [hI.2.2.1]; exact hv1⟩
      have hRT_norm : ‖torusThickInvV z_T_raw‖ = R_T := by rw [hI.2.2.1, hnv]
      have hT_pin := hPinch_gen hT_dom (by rw [hRT_norm]; exact hRT2)
      have hFend_eq : cdxUltra25_widePlanTEnd D.W.old p sgn z_T_raw =
          cdxUltra25_widePlanTEnd D.W.old p sgn y_E := by
        change (S1.t t.1).torusMap t.2.1 (T_tap (T_tor.F z)) = _ at hEqE
        rw [hPin, hT_pin.2.2] at hEqE
        exact hEqE.symm
      have hraw_eq : z_T_raw = y_E := (D.W.regular p sgn).2.2.1 hT_dom hyE_dom hFend_eq
      rw [← hraw_eq, hRT_norm] at hyE_v
      linarith
  exact ⟨T_tor_M, hM_in, hM_out, hM_res, hM_room, hM_A, hM_car, hM_exact, hM_sph, hSep_TE⟩

end SwMidJ2TorusLift

#print axioms Poincare4DModern.Core.swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha
#print axioms Poincare4DModern.Core.swMidJ2_box4_margin
#print axioms Poincare4DModern.Core.swMidJ2_wideExit_Vinj_margin
#print axioms Poincare4DModern.Core.swMidJ2_lift_torusConnector_from02

end Poincare4DModern.Core
