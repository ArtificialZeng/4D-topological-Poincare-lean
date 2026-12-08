import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_01_JointReservedBodyAndSpecV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02A1_SeamConeAndSector_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_93_ActualBudgetedSeamReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02A2: Reserve-Clear Base Exit & Narrowed Shell Exit
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02A2_BaseAndShellExit_4D`)

Exports `swMidJ_join_radial_exit_avoid_extra`, `swMidJ_budgeted_seamReady_avoid_reserve`,
and `swMidJ_narrowed_exit_clear_all` on one fixed `SwMidJJointBodyData`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 3: Reserve-Avoiding Budgeted Base Exit & Seam Box -/

section ReserveClearBaseExit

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
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Variant of `Cdx25B_75.cdx25B_join_radial_exit_pieces` preserving avoidance of an additional
closed set `Z_extra` (used for `swMidJ_corridorReserve J p = L_vert p ∪ L_horiz p ∪ L_far p`). -/
theorem swMidJ_join_radial_exit_avoid_extra
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ} {Z_extra : Set M} (hZextra_cl : IsClosed Z_extra)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep ((⋃ y, (B.branch y).bodyEnv) ∪ Z_extra) k)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    (hMeet : (Room ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty)
    (C E : Cdx25B2RegularAnnulus M)
    (hCin : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q)
    (hSeam : ∀ q : attachingRegion,
      C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hCW : C.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall)
    (hEW : E.F '' cdx25B_annulus ⊆ Room)
    (hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hObs : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ y, (B.branch y).bodyEnv) ∪ Z_extra) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))
    {R_out : ℝ} {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hC_above : C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_above : E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_closed : E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hExt : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (A.F '' cdx25B_annulus) Z_extra ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  let Z := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph.D_sph.disc.framing
  have hKex : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed))
  have hSq : IsClosed Sq := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hExtra_disj : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z_extra :=
    hObs.mono_right (subset_union_right.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  have hCar : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z := by
    unfold Z cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      (hObs.mono_right (subset_union_right.trans subset_union_left))) (hExt.mono_right subset_union_left))
      (hExt.mono_right ?_)) (hExt.mono_right ?_)
    · intro p hp; exact Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hp⟩)
    · rintro p hp; obtain ⟨l, hl⟩ := mem_iUnion.mp hp; exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩)
  have hEx : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  let Hi := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hU_nat.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V := (Room ∩ (((Z ∪ Kex) ∪ Sq) ∪ Z_extra)ᶜ) ∩ Hi
  have hV : IsOpen V :=
    (hRoom.inter ((((cdxUltra25_directChildCarrierObs_isClosed B x).union hKex).union hSq).union hZextra_cl).isOpen_compl).inter hHi
  have hVclear : Disjoint V (((Z ∪ Kex) ∪ Sq) ∪ Z_extra) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro (((hz | hk) | hs) | hex)
    · exact Set.disjoint_left.mp hCar (Or.inr he) hz
    · exact Set.disjoint_left.mp hEx (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
    · exact Set.disjoint_left.mp hExtra_disj (Or.inr he) hex
  obtain ⟨A, hAin, hAout, hSub, hOpenSub⟩ := cdx25B2_join_annuli C E hV hSeam hSep hSeamV
  have hAW : A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    hSub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have split {S : Set M}
      (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V S) : Disjoint (A.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hSub
  have hSphere : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _))
  let Lo := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono (fun p hp => ⟨hp.1, le_of_lt hp.2⟩)
  have hAopen : A.F '' cdx25B_openAnnulus ⊆ Hi :=
    hOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above)
  have hAclosed : A.F '' cdx25B_annulus ⊆ Lo :=
    hSub.trans (union_subset (union_subset (hC_above.trans hHiLo) (inter_subset_right.trans hHiLo)) hE_closed)
  refine ⟨A, fun q => (hAin q).trans (hCin q), hAout, hAopen, hAclosed, hAW,
    split hExtra_disj (hVclear.mono_right subset_union_right),
    split hCar (hVclear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    split hEx (hVclear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    split hSphere (hVclear.mono_right ((Set.image_subset_range _ _).trans (subset_union_right.trans subset_union_left))), ?_⟩
  exact (cdx25B_two_native_segments_small η_fill hSmall (s31c_sub25_cball_props Qv sep k).1 hMeet).mono hAW

set_option maxHeartbeats 3000000 in
/-- **Reserve-Avoiding Budgeted Base Exit (`swMidJ_budgeted_seamReady_avoid_reserve`)**:
On ONE fixed `SwMidJJointBodyData` `J` and puncture `(x, j)`, builds simultaneously:
- the punctured dual sphere `Sph` AND budgeted base exit `A` BOTH avoiding `swMidJ_corridorReserve J p`,
- the common open injective native chart `U_nat` and seam transition `(W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, M_st, κ_sec)`,
- the forward-sector clearance radii `(r_half, ε_sec)` for `θ_sec = min (1/2) (κ_sec / (6 * M_T)) / 2`,
- the inward margin `δ_in > 0` and disjoint open separation `U_far4` of the compact far `Box4` core,
- the seam box `childBAnnProdBox a d_box (1 + d_box)` inside `U_nat`, `J.Room t`, and clearing fixed
  obstacles, other own tori `m ≠ t.2.1`, `swMidJ_corridorReserve J p`, and `U_far4`. -/
theorem swMidJ_budgeted_seamReady_avoid_reserve
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) {C : ℝ} (hC : 0 < C) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
    let Z_extra : Set M := swMidJ_corridorReserve J p
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv) t.1)
      (U_nat W_tr : Set Euc4) (Φ_tr : Euc4 → Euc4)
      (δ_0 ε_0 c_A M_T M_st κ_sec r_half ε_sec δ_in : ℝ)
      (U_far4 : Set M) (d_box src : ℝ) (a_exit : Euc 2) (δ_out R_out : ℝ)
      (A : Cdx25B2RegularAnnulus M),
      Disjoint (Set.range Sph.D_sph.disc.framing) Z_extra ∧
      IsOpen U_nat ∧
      cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph.ε_punc) ⊆ U_nat ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_nat ∧
      (∀ q ∈ U_nat, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base q) ∘ F_base) q)) ∧
      Set.InjOn F_base U_nat ∧
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧
      ContDiffOn ℝ ∞ Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Function.Bijective (fderiv ℝ Φ_tr q)) ∧
      Set.InjOn Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Φ_tr q ∈ U_nat ∧ F_base (Φ_tr q) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q)) ∧
      (∀ v ∈ ClosedD2, Φ_tr (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (a, v)) ∧
      0 < δ_0 ∧ 0 < ε_0 ∧ ε_0 ≤ 1 / 4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧ 1 ≤ M_st ∧
      (∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M_st) ∧ 0 < κ_sec ∧
      childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr ∧
      (∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ Φ_tr q) (childBAnnInl4 h))‖) ∧
        Function.Bijective (euc4FstCLM.comp ((fderiv ℝ Φ_tr q).comp childBAnnInl4)) ∧
        ‖fderiv ℝ Φ_tr q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ Φ_tr) q‖ ≤ M_T) ∧
      (∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - a‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2)) ∧
      (∀ v ∈ ClosedD2,
        κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_s.1 ∧
        inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_s.1 = 0) ∧
      0 < r_half ∧ 0 < ε_sec ∧ ε_sec ≤ ε_0 ∧
      childBAnnProdBox a r_half (1 + ε_sec) ⊆ U_nat ∧
      (∀ u : Euc 2, 0 < ‖u - a‖ → ‖u - a‖ ≤ r_half →
        (min (1 / 2 : ℝ) (κ_sec / (6 * M_T)) / 2) * ‖u - a‖ ≤ inner ℝ z_s.1 (u - a) →
        u ∈ cdx25B_strictBase S1 t.1 ∧
        ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
          F_base (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧
          F_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) ∧
      0 < δ_in ∧ δ_in ≤ 1 / 8 ∧ δ_in ≤ δ_0 / 2 ∧
      δ_in ≤ κ_sec / (4 * M_T) ∧
      δ_in ≤ ((S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2) ∧
      IsOpen U_far4 ∧
      (∀ α : ℝ, (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v))) ∈ U_far4) ∧
      0 < d_box ∧ d_box ≤ r_half / 2 ∧ d_box ≤ ε_sec / 2 ∧ d_box ≤ ε_0 / 2 ∧
      childBAnnProdBox a d_box (1 + d_box) ⊆ U_nat ∧
      F_base '' childBAnnProdBox a d_box (1 + d_box) ⊆ J.Room t ∧
      Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) (cdx25B2_seamFixedObs J.D.B t.1 Sph) ∧
      Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box))
        (⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D) ∧
      Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) Z_extra ∧
      Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) U_far4 ∧
      0 < src ∧ src < d_box / 2 ∧ 0 < δ_out ∧ 1 < R_out ∧
      R_out < 1 + d_box / 2 ∧ R_out < 1 + ε_0 / 2 ∧ R_out < 1 + src / C ∧
      (∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈ Metric.ball (a + src • z_s.1) (src / 4)) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        F_base (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ F_base '' (U_nat ∩ {q | R_out < ‖(euc4ToEuc2Prod q).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ F_base '' (U_nat ∩ {q | R_out ≤ ‖(euc4ToEuc2Prod q).2‖}) ∧
      Disjoint (A.F '' cdx25B_annulus) Z_extra ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x) ∧
      Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro p t z_s a p_0 F_base Z_extra
  -- 1. Build `Sph_plus` avoiding `(⋃ y, bodyEnv) ∪ Z_extra`:
  obtain ⟨hZextra_cl, hZextra_ret, hZextra_exact⟩ := swMidJ_corridorReserve_props J p
  let Z_body_plus : Set M := (⋃ y, (J.D.B.branch y).bodyEnv) ∪ Z_extra
  have hZplus_cl : IsClosed Z_body_plus := J.D.B.hBody_union_cl.union hZextra_cl
  have hZplus_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body_plus (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := fun m =>
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun y => ((J.D.B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right)
      (hZextra_exact m)
  have hZplus_ret : ∀ l : Qv.Q.S.κ, Disjoint Z_body_plus (S1.B.swarmRetainedBase S1.ρ l) := fun l =>
    Disjoint.union_left (cdx25B_wide_body_clear_retained J.D.B l) (hZextra_ret l)
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  obtain ⟨Sph_plus⟩ := cdx25B2_dualSpherePieceV2 η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep
    Z_body_plus hZplus_cl hZplus_exact hZplus_ret t.1
  let Sph0 := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus
  -- 2. Native chart `U_nat` and seam transition `(W_tr, Φ_tr)` inside `U_nat`:
  obtain ⟨U_nat, hUnat_open, hUnat_sub, hUnat_cd, hUnat_bij, hUnat_inj⟩ := cdx25B_native_chart_of_sphere Sph_plus
  have hRet_Unat : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hUnat_sub
  obtain ⟨W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, κ_sec, hWtr_open, hDisc_Wtr, hΦ_cd, hΦ_bij, hΦ_inj,
      hΦ_compat, hΦ_seam, hδ0, hε0, hε0_le, hcA, hMT1, hκ0, hBox_Wtr, hBox_est, hDeriv_est, hκ_bd, hSec⟩ :=
    swMidJ_stage1_seamTransition_and_sector_in_chart S1 t.1 t.2.1 false hUnat_open hRet_Unat hUnat_inj
  obtain ⟨M_st, hMst1, hMst_bd⟩ := childBAnn_smoothTransition_deriv_bound
  let θ_sec : ℝ := min (1 / 2 : ℝ) (κ_sec / (6 * M_T)) / 2
  have hθsec0 : 0 < θ_sec := half_pos (lt_min (by norm_num) (div_pos hκ0 (by linarith)))
  have hθsec1 : θ_sec ≤ 1 := by dsimp only [θ_sec]; linarith [min_le_left (1 / 2 : ℝ) (κ_sec / (6 * M_T))]
  obtain ⟨r_half, ε_sec, hrh0, hεsec0, hεsec_le, hBox_sec_Unat, hForward⟩ := hSec θ_sec hθsec0 hθsec1
  -- 3. Inward margin `δ_in` and open separation `U_seam ⊥ U_far4` of compact far-`Box4` core from seam disc:
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  let δ_in : ℝ := min (1 / 8 : ℝ) (min (δ_0 / 2) (min (κ_sec / (4 * M_T))
    (((S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2))))
  have hδin0 : 0 < δ_in := lt_min (by norm_num) (lt_min (half_pos hδ0) (lt_min (by positivity) (by positivity)))
  have hδin8 : δ_in ≤ 1 / 8 := min_le_left _ _
  have hδin_δ0 : δ_in ≤ δ_0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδin_κ : δ_in ≤ κ_sec / (4 * M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδin_inw : δ_in ≤ ((S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K_seam_euc : Set Euc4 := euc2ProdToEuc4 '' ({a} ×ˢ ClosedD2)
  have hKseam_cpt : IsCompact K_seam_euc :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKseam_sub_Unat : K_seam_euc ⊆ U_nat := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    exact hRet_Unat (cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s (mem_closedBall_zero_iff.mp hv))
  have hKseam_cl : IsClosed (F_base '' K_seam_euc) :=
    (hKseam_cpt.image_of_continuousOn (hUnat_cd.continuousOn.mono hKseam_sub_Unat)).isClosed
  let K_far4_dom : Set (ℝ × Euc 2) := Set.Icc (2 : ℝ) (s31cMerTubeSeamAlpha - δ_in) ×ˢ ClosedD2
  let g_far4 : ℝ × Euc 2 → Euc4 := fun q => s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![q.1, 0], q.2))
  have hgfar4_cont : Continuous g_far4 :=
    (s31cMerTubeChart4D_contDiff false).continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_const])).prodMk continuous_snd)))
  have hKfar4_mod : g_far4 '' K_far4_dom ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨α, v⟩, ⟨hα, hv⟩, rfl⟩
    exact swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hα.1 (by linarith [hα.2, hδin0])
      (mem_closedBall_zero_iff.mp hv)
  let K_far4 : Set M := (S1.t t.1).torusMap t.2.1 '' (g_far4 '' K_far4_dom)
  have hKfar4_cl : IsClosed K_far4 :=
    (((isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) 1)).image hgfar4_cont).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hKfar4_mod.trans ((S1.t t.1).htor_dom t.2.1)))).isClosed
  have hKseam_disj_far4 : Disjoint (F_base '' K_seam_euc) K_far4 := by
    rw [Set.disjoint_left]
    rintro pt ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨α, v'⟩, ⟨hα, hv'⟩, rfl⟩, hEq⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hp0_mem : euc2ProdToEuc4 (p_0, v) ∈ W_tr := hDisc_Wtr ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    have hF_eq : F_base (euc2ProdToEuc4 (a, v)) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v))) := by
      rw [← hΦ_seam v hv]; exact (hΦ_compat _ hp0_mem).2
    have hm1 : s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v)) ∈ modelPuncturedTorus4D := by
      have hα_lo : (2 : ℝ) ≤ s31cMerTubeSeamAlpha := by
        unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]
      exact swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hα_lo le_rfl hv1
    have hm2 : g_far4 (α, v') ∈ modelPuncturedTorus4D := hKfar4_mod ⟨(α, v'), ⟨hα, hv'⟩, rfl⟩
    have hModEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v)) = g_far4 (α, v') :=
      (S1.t t.1).htor_inj t.2.1 hm1 hm2 (hF_eq.symm.trans hEq.symm)
    have hθ_eq : rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 = rotAngle2D α torusAntiE0 := by
      have h1 := torusThickInv_leftInverse
        (θ := rotAngle2D s31cMerTubeSeamAlpha torusAntiE0) (φ := rotAngle2D 0 torusBaseE0) (v := v)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv1
      have h2 := torusThickInv_leftInverse
        (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D 0 torusBaseE0) (v := v')
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
        (mem_closedBall_zero_iff.mp hv')
      have hinv := congrArg torusThickInvTheta hModEq
      dsimp only [g_far4, p_0] at hinv
      rw [s31cMerTubeChart4D_apply, s31cMerTubeChart4D_apply] at hinv
      simpa only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, h1.1, h2.1] using hinv
    have hcos_eq : Real.cos s31cMerTubeSeamAlpha = Real.cos α := by
      have h0 := congrArg (fun u : Euc 2 => u 0) hθ_eq
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at h0; linarith
    have hne_cos : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
      Real.strictAntiOn_cos ⟨by linarith [hα.1], by unfold s31cMerTubeSeamAlpha at hα; linarith [hα.2, hδin0, s31cMerTubeSeamAngle_bounds.1]⟩
        ⟨by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2],
         by unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.1]⟩
        (by linarith [hα.2, hδin0])
    exact ne_of_lt hne_cos hcos_eq
  obtain ⟨U_seam, U_far4, hUseam_open, hUfar4_open, hKseam_Useam, hKfar4_Ufar4, hDisj_sf⟩ :=
    normal_separation hKseam_cl hKfar4_cl hKseam_disj_far4
  -- 4. Build `d_box` avoiding fixed obstacles, other own tori, `Z_extra`, and `U_far4`:
  obtain ⟨d_box0, hdbox0, hBox0_Unat, hBox0_Room, hBox0_fixed⟩ :=
    cdx25B2_native_seam_clear_box J.D.B t.1 Sph0 hFull probe hClear t.2.1 z_s hUnat_open hRet_Unat
      hUnat_cd (J.hRoom_open t) (J.hRoom_sub t)
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D
  have hZothTor_cl : IsClosed Z_othTor :=
    isClosed_iUnion_of_finite fun m =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t t.1).htor_cd m.1).continuousOn.mono ((S1.t t.1).htor_dom m.1))).isClosed
  have hKseam_ret : F_base '' K_seam_euc ⊆ S1.B.swarmRetainedBase S1.ρ t.1 := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    have hmem := cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s (mem_closedBall_zero_iff.mp hv)
    rcases hmem with ⟨⟨u, v'⟩, ⟨hu, hv'⟩, hEq⟩
    have hu_eq : u = a := by simpa only [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq
    have hv_eq : v' = v := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    subst hu_eq; subst hv_eq
    let ps : StandardHandle := (⟨a, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, hv'⟩)
    exact ⟨handleToEuc4 ps, ⟨ps, hu.2, rfl⟩, rfl⟩
  have hKseam_tor : F_base '' K_seam_euc ⊆ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    have hp0_mem : euc2ProdToEuc4 (p_0, v) ∈ W_tr := hDisc_Wtr ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    rw [← hΦ_seam v hv, (hΦ_compat _ hp0_mem).2]
    have hα_lo : (2 : ℝ) ≤ s31cMerTubeSeamAlpha := by
      unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]
    exact ⟨_, swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hα_lo le_rfl (mem_closedBall_zero_iff.mp hv), rfl⟩
  have hKseam_disj_oth : Disjoint (F_base '' K_seam_euc) Z_othTor :=
    disjoint_iUnion_right.mpr fun m => ((S1.t t.1).htor_pw m.2.symm).mono_left hKseam_tor
  have hKseam_disj_extra : Disjoint (F_base '' K_seam_euc) Z_extra :=
    (hZextra_ret t.1).symm.mono_left hKseam_ret
  let V_box : Set Euc4 := U_nat ∩ F_base ⁻¹' (U_seam ∩ (Z_othTor ∪ Z_extra)ᶜ)
  have hVbox_open : IsOpen V_box :=
    hUnat_cd.continuousOn.isOpen_inter_preimage hUnat_open
      (hUseam_open.inter (hZothTor_cl.union hZextra_cl).isOpen_compl)
  have hKseam_Vbox : K_seam_euc ⊆ V_box := fun q hq =>
    ⟨hKseam_sub_Unat hq, hKseam_Useam ⟨q, hq, rfl⟩, fun h => h.elim
      (Set.disjoint_left.mp hKseam_disj_oth ⟨q, hq, rfl⟩)
      (Set.disjoint_left.mp hKseam_disj_extra ⟨q, hq, rfl⟩)⟩
  obtain ⟨d_box1, hdbox1, hBox1_sub⟩ := cdx25B2_prod_box_subset_open a hVbox_open hKseam_Vbox
  let d_box : ℝ := min (min d_box0 d_box1) (min (r_half / 2) (min (ε_sec / 2) (ε_0 / 2)))
  have hdbox0' : 0 < d_box :=
    lt_min (lt_min hdbox0 hdbox1) (lt_min (half_pos hrh0) (lt_min (half_pos hεsec0) (half_pos hε0)))
  have hdbox_le0 : d_box ≤ d_box0 := (min_le_left _ _).trans (min_le_left _ _)
  have hdbox_le1 : d_box ≤ d_box1 := (min_le_left _ _).trans (min_le_right _ _)
  have hDbox_sub0 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box0 (1 + d_box0) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hdbox_le0)
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hDbox_sub1 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box1 (1 + d_box1) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hdbox_le1)
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hDbox_Useam : F_base '' childBAnnProdBox a d_box (1 + d_box) ⊆ U_seam := by
    rintro _ ⟨q, hq, rfl⟩; exact (hBox1_sub (hDbox_sub1 hq)).2.1
  -- 5. Build budgeted base annulus `A` on `Sph_plus` (clearing `Z_body_plus`) inside `J.Room t`:
  let bd : ℝ → ℝ := fun v => min (d_box / 2) (min (ε_0 / 2) (v / C))
  have hbd : ∀ v > 0, 0 < bd v := fun v hv => lt_min (half_pos hdbox0') (lt_min (half_pos hε0) (div_pos hv hC))
  have hRet_Room : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ J.Room t :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from by
      rw [S1.stage1_thickening_eq]; exact subset_union_left).trans (J.hRoom_sub t)
  have hSeg := cdx25B_carrier_base_annulus_radius_budget Z_body_plus t.1 Sph_plus hZplus_cl
    (hZplus_ret t.1).symm hFull own hOwn (fun m hm => hNS m t.1 hm) t.2.1 z_s (half_pos hdbox0') bd hbd
    (cdx25B_carrierLocalAndCollar_closed S1 t.1)
    (cdx25B_straight_carrier_patch_clear Sph_plus.toS31CSub25PuncturedDualSphere)
    (J.hRoom_open t) hRet_Room (J.hRoom_small t)
  obtain ⟨Sph_plus', _, _, hε_eq, hRange_sub, TChart, hTC_valid, hTC_bd, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_body_plus t.1 Sph_plus t.2.1 z_s (d_box / 2) (J.Room t) bd hSeg
  have hUnat_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_plus'.ε_punc) ⊆ U_nat := by
    rw [hε_eq]
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hUnat_sub
  have hsrc0 : 0 < TChart.t := hTC_valid.2.1
  have hsrc_lt : TChart.t < d_box / 2 := hTC_valid.2.2.1
  obtain ⟨a_exit, δ_raw, R_out, C_ann, E_ann, hδraw0, hRout1, hRout_lt, hPos,
      hC_above, hE_above, hE_closed, hCin, hSeamCE, hEout, hSepCE, hCW, hEW, hMeet,
      hCSph, hESph, hObsCE, hExtCE⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model cdx25B_exit_turn_model4D TChart hTC_valid
      hHsnd hHfix hNative (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hsrc0)
  obtain ⟨A_raw, hAr_in, hAr_out, hAr_open, hAr_closed, _, hAr_extra, hAr_car, hAr_exact, hAr_sph, hAr_small⟩ :=
    swMidJ_join_radial_exit_avoid_extra J.D.B x hZextra_cl Sph_plus' (J.hRoom_open t) (J.hRoom_small t) hMeet
      C_ann E_ann hCin hSeamCE hSepCE hCW hEW hCSph hESph hObsCE hUnat_open hUnat_cd hUnat_bij
      (hC_above.trans (Set.image_mono (Set.inter_subset_inter hUnat_small Subset.rfl)))
      (hE_above.trans (Set.image_mono (Set.inter_subset_inter hUnat_small Subset.rfl)))
      (hE_closed.trans (Set.image_mono (Set.inter_subset_inter hUnat_small Subset.rfl))) hExtCE
  let b_ctr : Euc 2 := a + TChart.t • z_s.1
  have hb_ctr : b_ctr = (S1.C t.1).u t.2.1 + ((S1.δ t.1).1 t.2.1 + TChart.t) • z_s.1 := by
    dsimp only [b_ctr, a]; rw [add_smul]; abel
  have hPos' : dist a_exit b_ctr < (TChart.t / 4) / 2 := by rw [hb_ctr]; linarith
  obtain ⟨δ_out, A, hδout0, _, _, hAcl_sub, hAop_sub, hA_in, hA_out, hFaceBall⟩ :=
    cdx25B_full_base_exit_face_in_ball A_raw F_base a_exit b_ctr hδraw0 (by positivity) hPos'
      (fun q => (hAr_out q).trans (hEout q))
  have hR_bd : R_out < 1 + bd TChart.t := by
    have he0 : 0 < TChart.e_band := hTC_valid.2.2.2.2.1
    linarith
  let Sph := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus'
  have hSph_extra : Disjoint (Set.range Sph.D_sph.disc.framing) Z_extra :=
    Sph_plus'.hFraming_disj_body.mono_right subset_union_right
  have hFixed_sub : cdx25B2_seamFixedObs J.D.B t.1 Sph ⊆ cdx25B2_seamFixedObs J.D.B t.1 Sph0 :=
    union_subset_union Subset.rfl hRange_sub
  have hUnat_sub' : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph.ε_punc) ⊆ U_nat := by
    change cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph_plus'.ε_punc) ⊆ U_nat
    rw [hε_eq]; exact hUnat_sub
  refine ⟨Sph, U_nat, W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, M_st, κ_sec, r_half, ε_sec, δ_in,
    U_far4, d_box, TChart.t, a_exit, δ_out, R_out, A,
    hSph_extra, hUnat_open, hUnat_sub', hUnat_cd, hUnat_bij, hUnat_inj,
    hWtr_open, hDisc_Wtr, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_compat, hΦ_seam,
    hδ0, hε0, hε0_le, hcA, hMT1, hMst1, hMst_bd, hκ0, hBox_Wtr, hBox_est, hDeriv_est, hκ_bd,
    hrh0, hεsec0, hεsec_le, hBox_sec_Unat, hForward,
    hδin0, hδin8, hδin_δ0, hδin_κ, hδin_inw, hUfar4_open,
    fun α hα1 hα2 v hv => hKfar4_Ufar4 ⟨_, ⟨(α, v), ⟨⟨hα1, hα2⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩,
    hdbox0', (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hDbox_sub0.trans hBox0_Unat, (Set.image_mono hDbox_sub0).trans hBox0_Room,
    (hBox0_fixed.mono_left (Set.image_mono hDbox_sub0)).mono_right hFixed_sub,
    Set.disjoint_left.mpr (fun _ ⟨q, hq, hEq⟩ h => (hBox1_sub (hDbox_sub1 hq)).2.2 (Or.inl (hEq ▸ h))),
    Set.disjoint_left.mpr (fun _ ⟨q, hq, hEq⟩ h => (hBox1_sub (hDbox_sub1 hq)).2.2 (Or.inr (hEq ▸ h))),
    hDisj_sf.mono_left hDbox_Useam,
    hsrc0, hsrc_lt, hδout0, hRout1,
    hR_bd.trans_le (by dsimp only [bd]; exact add_le_add_left (min_le_left _ _) 1),
    hR_bd.trans_le (by dsimp only [bd]; exact add_le_add_left ((min_le_right _ _).trans (min_le_left _ _)) 1),
    hR_bd.trans_le (by dsimp only [bd]; exact add_le_add_left ((min_le_right _ _).trans (min_le_right _ _)) 1),
    hFaceBall, fun q => (hA_in q).trans (hAr_in q), hA_out,
    hAop_sub.trans hAr_open, hAcl_sub.trans hAr_closed,
    hAr_extra.mono_left hAcl_sub, hAr_car.mono_left hAcl_sub, hAr_exact.mono_left hAcl_sub,
    hAr_sph.mono_left hAcl_sub, hAr_small.mono hAcl_sub⟩

end ReserveClearBaseExit

/-! ## Section 4: Narrowed Shell-Side Departure Avoiding Any Closed Obstacle -/

section NarrowedShellExit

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
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- **Narrowed Shell-Side Departure (`swMidJ_narrowed_exit_clear_all`)**:
Shortens `d ∈ (0, 1/16]` so the shell departure avoids any closed set `Z_avoid` disjoint from
`Set.range ((B.branch x).bB j).map`, then thins the normal frame by `σ ∈ (0, 1]` satisfying all
`ChildBWire_04T` top-adapter bounds (`hAng, hPhi, hCos`), and records the exact `(u, w, R)`
shell-model parametrization of `E.F '' cdx25B_annulus`. -/
theorem swMidJ_narrowed_exit_clear_all
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj_bB : Disjoint (Set.range ((B.branch x).bB j).map) Z_avoid)
    {δ_desc d_cap : ℝ} (hδdesc0 : 0 < δ_desc) (hdcap0 : 0 < d_cap) :
    let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    let sgn := (GN.glued p).sgnV1
    let F_end := cdxUltra25_widePlanTEnd W.old p sgn
    ∃ (d σ : ℝ) (E : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1 / 16 ∧ d ≤ d_cap ∧ 0 < σ ∧ σ ≤ 1 ∧
      W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc ∧
      σ / 8 < δ_desc ∧
      (σ / 8) ^ 2 / 2 < d / 16 ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        F_end (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ pt ∈ E.F '' cdx25B_annulus, ∃ (u w : Euc 2) (R : ℝ),
        ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 ≤ R ∧ R ≤ 1 + d ∧
        pt = F_end (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
          u (R • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0))) ∧
      Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (E.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (E.F '' cdx25B_annulus) Z_avoid ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  intro p sgn F_end
  obtain ⟨d₀, hd₀, hd₀', _, _, _, _, _, _, _, hOpen0, hExact0, hSmall0⟩ := cdx25B_wide_regular_exit B x j
  have hSeam (q : attachingRegion) : F_end (torusBasisBMap q) = ((B.branch x).bB j).map q := by
    rw [(B.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hClear : Disjoint (Set.range (F_end ∘ torusBasisBMap)) Z_avoid := by
    refine hZ_disj_bB.mono_left ?_
    rintro _ ⟨q, rfl⟩; exact ⟨q, (hSeam q).symm⟩
  obtain ⟨e, he, _, hAvoid⟩ := cdxUltra25_wide_framed_exit_shrink_closed F_end
    (W.regular p sgn).1.continuousOn Z_avoid hZ_cl hClear
  let d : ℝ := min (min d₀ e) d_cap
  have hd : 0 < d := lt_min (lt_min hd₀ he) hdcap0
  have hd_le_d0 : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hd_le_e : d ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hd_le_cap : d ≤ d_cap := min_le_right _ _
  have hd' : d ≤ 1 / 16 := hd_le_d0.trans hd₀'
  obtain ⟨hMono, hMonoOpen⟩ := cdx25B_exit_image_mono hd₀ hd₀' hd hd_le_d0
  have hSub : (F_end ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      (F_end ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, heq⟩ := hMono ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_end heq⟩
  have hSubOpen : (F_end ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus ⊆
      (F_end ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, heq⟩ := hMonoOpen ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_end heq⟩
  have hDisjZ : Disjoint ((F_end ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus) Z_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd' z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale he hd hd_le_e u
    apply hAvoid v
    change F_end (cdxUltra25_meridianExitAnnulusModel d z) ∈ Z_avoid at hmem
    rwa [← hv, ← hu]
  obtain ⟨hU, hSubU, hcd, hbij, hinj, hOut, hIn, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let E_raw : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F_end ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSubU, hcd := hcd, hbij := hbij, hinj := hinj.mono hSubU }
  have hεt1_pos : 0 < W.old.ε_t1 p := (W.old.hp_params p).hεt1_pos
  have hRbot_pos : 0 < 1 + (5 / 4 : ℝ) * d := by linarith
  let σ : ℝ := min 1 (min (4 * δ_desc) (min (4 * δ_desc / (W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d))) (Real.sqrt d)))
  have hσ0 : 0 < σ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr hd)))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hPhi : σ / 8 < δ_desc := by
    have h1 : σ ≤ 4 * δ_desc := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hAng : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc := by
    have h1 : σ ≤ 4 * δ_desc / (W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * σ ≤ 4 * δ_desc := by
      have := (le_div_iff₀ (mul_pos hεt1_pos hRbot_pos)).mp h1; linarith
    linarith
  have hCos : (σ / 8) ^ 2 / 2 < d / 16 := by
    have h1 : σ ≤ Real.sqrt d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : σ ^ 2 ≤ d := by
      have := mul_le_mul h1 h1 hσ0.le (Real.sqrt_nonneg d)
      rwa [Real.mul_self_sqrt hd.le, ← sq] at this
    nlinarith only [h2, hd]
  obtain ⟨E, hFullE, hOpenE, hOuterE, hInnerE⟩ := cdxUltra25_relative_regularMeridianThin E_raw hσ0 hσ1
  have hInnerEq (q : attachingRegion) :
      E.F (handleToEuc4 q.1) =
        F_end (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hσ0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    rw [hInnerE]
    change (F_end ∘ cdxUltra25_meridianExitAnnulusModel d) (handleToEuc4 q'.1) = _
    rw [Function.comp_apply, hIn q']
    simp only [cdxUltra25_wideExitRawFramed, one_mul, q']
  have hParam (pt : M) (hpt : pt ∈ E.F '' cdx25B_annulus) :
      ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 ≤ R ∧ R ≤ 1 + d ∧
        pt = F_end (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
          u (R • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0)) := by
    rcases hFullE hpt with ⟨z, hz, rfl⟩
    obtain ⟨⟨t_u, q⟩, _, hEq⟩ := cdx25B_exit_annulus_param hd hd' z hz
    refine ⟨q.1.1.1, q.1.2.1, 1 + (t_u : ℝ) * d, mem_sphere_zero_iff_norm.mp q.2,
      mem_closedBall_zero_iff.mp q.1.2.2, by nlinarith only [t_u.2.1, hd], by nlinarith only [t_u.2.2, hd], ?_⟩
    change F_end (cdxUltra25_meridianExitAnnulusModel d z) = _
    rw [hEq]; rfl
  refine ⟨d, σ, E, hd, hd', hd_le_cap, hσ0, hσ1, hAng, hPhi, hCos,
    fun q => (hOuterE q).trans (hOut q), hInnerEq, hParam,
    (hOpen0.mono_left hSubOpen).mono_left hOpenE,
    (hExact0.mono_left hSub).mono_left hFullE,
    hDisjZ.mono_left hFullE,
    (hSmall0.mono hSub).mono hFullE⟩

end NarrowedShellExit


#print axioms Poincare4DModern.Core.swMidJ_join_radial_exit_avoid_extra
#print axioms Poincare4DModern.Core.swMidJ_budgeted_seamReady_avoid_reserve
#print axioms Poincare4DModern.Core.swMidJ_narrowed_exit_clear_all

end Poincare4DModern.Core
