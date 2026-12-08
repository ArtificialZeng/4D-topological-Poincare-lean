import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_01_SeamBridgeFrom54_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03B1_Box4AndTorusLift_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_38_NativeSeamTransition4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C3_OwnTorusSeamBox4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 03B2: Seam Bridge Lift & `Box4` Separation
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03B2_SeamBridgeLift_4D`)

Strictly on ALREADY-COMPILED `.olean`s + `SwMidJ2_03B1`:
1. `swMidJ2_natUnat_gt1_not_retBase` & `swMidJ2_natUnat_inward_not_retBase`: 5-line `InjOn F_base U_nat`
   retained-base avoidance for `1 < ‖p.2‖` and for inward-disk points `‖p.1 - u_j‖ < δ_j`.
2. `swMidJ2_seamBridge_lift_and_box4_clear`: lifts OUR compiled `SwMidJ2_01` Euclidean seam bridge
   `C_seam` through `F_base` on `U_nat` into `B_seam : Cdx25B2RegularAnnulus M`, proving:
   - exact inner/outer boundaries matching `A_flip(3/2)` and `T_tor_M(1)`,
   - `B_seam.F '' cdx25B_annulus ⊆ F_base '' D_box ⊆ Room t`,
   - positive forward-cone membership (`c_cone * ‖p.1 - a‖ ≤ inner (p.1 - a) z_s`), clearing own torus
     via compiled `Cdx25B2_52C3.cdx25B2_forward_cone_box_clear_own_torus`,
   - full carrier/exact/sphere clearance via compiled `SwMidJ_02B1A.swMidJ_clear_carrier_and_exact_of_seamFixedObs`,
   - radial separation `Disjoint (A_flip.F '' openAnnulus) (B_seam.F '' annulus)` via `Cdx25B2_38`,
   - 3-region `Disjoint (torusMap '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1)` and
   - 3-region `Disjoint (B_seam.F '' openAnnulus) (torusMap '' Box4)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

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

section SwMidJ2RetBaseHelpers

/-- Any `p ∈ U_nat` with `1 < ‖p.2‖` avoids `S1.B.swarmRetainedBase S1.ρ k` by `InjOn F_base U_nat`. -/
lemma swMidJ2_natUnat_gt1_not_retBase (k : Qv.Q.S.κ) {U_nat : Set Euc4}
    (hRet_sub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hU_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_nat)
    {p : Euc4} (hpU : p ∈ U_nat) (hgt : 1 < ‖(euc4ToEuc2Prod p).2‖) :
    (S1.B.base k).F (S1.ρ k) p ∉ S1.B.swarmRetainedBase S1.ρ k := by
  rintro ⟨_, ⟨q, hqRet, rfl⟩, hEq⟩
  have hqProd : handleToEuc4 q ∈ cdx25B_nativeRetProduct (S1 := S1) k 1 :=
    ⟨(q.1.1, q.2.1), ⟨⟨mem_closedBall_zero_iff.mp q.1.2, hqRet⟩, q.2.2⟩, rfl⟩
  have hpq : p = handleToEuc4 q := hU_inj hpU (hRet_sub hqProd) hEq.symm
  rw [hpq] at hgt
  change 1 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).2‖ at hgt
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hgt
  linarith [mem_closedBall_zero_iff.mp q.2.2]

/-- Any `p ∈ U_nat` with `‖p.1 - (S1.C k).u j‖ < (S1.δ k).1 j` avoids `S1.B.swarmRetainedBase S1.ρ k`. -/
lemma swMidJ2_natUnat_inward_not_retBase (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {U_nat : Set Euc4}
    (hRet_sub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hU_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_nat)
    {p : Euc4} (hpU : p ∈ U_nat) (hlt : ‖(euc4ToEuc2Prod p).1 - (S1.C k).u j‖ < (S1.δ k).1 j) :
    (S1.B.base k).F (S1.ρ k) p ∉ S1.B.swarmRetainedBase S1.ρ k := by
  rintro ⟨_, ⟨q, hqRet, rfl⟩, hEq⟩
  have hqProd : handleToEuc4 q ∈ cdx25B_nativeRetProduct (S1 := S1) k 1 :=
    ⟨(q.1.1, q.2.1), ⟨⟨mem_closedBall_zero_iff.mp q.1.2, hqRet⟩, q.2.2⟩, rfl⟩
  have hpq : p = handleToEuc4 q := hU_inj hpU (hRet_sub hqProd) hEq.symm
  rw [hpq] at hlt
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).1 - (S1.C k).u j‖ < (S1.δ k).1 j at hlt
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hlt
  linarith [hqRet j]

end SwMidJ2RetBaseHelpers

section SwMidJ2SeamBridgeLift

/-- Lifts `SwMidJ2_01` Euclidean seam bridge `C_seam` into `B_seam : Cdx25B2RegularAnnulus M`
via `F_base` on `U_nat`, and simultaneously discharges:
1. Positive forward-cone own-torus clearance & full carrier/exact/sphere clearance of `B_seam`,
2. Radial separation `Disjoint (A_flip.F '' openAnnulus) (B_seam.F '' annulus)`,
3. 3-region `Disjoint (torusMap '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1)`,
4. 3-region `Disjoint (B_seam.F '' openAnnulus) (torusMap '' Box4)`. -/
theorem swMidJ2_seamBridge_lift_and_box4_clear
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
    (A A_flip : Cdx25B2RegularAnnulus M) (flipW : Bool)
    (hAf_open : A_flip.F '' cdx25B_openAnnulus = A.F '' cdx25B_openAnnulus)
    {U_nat W_t : Set Euc4} {T : Euc4 → Euc4}
    (hU_open : IsOpen U_nat)
    (hRet_sub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1 1 ⊆ U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)) U_nat)
    (hU_bij : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      ∀ p ∈ U_nat, Bijective (fderiv ℝ
        (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p))
    (hU_inj : Set.InjOn
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)) U_nat)
    (hT_inj : Set.InjOn T W_t)
    (hCompat : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      ∀ q ∈ W_t, T q ∈ U_nat ∧
        (S1.B.base t.1).F (S1.ρ t.1) (T q) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q))
    (Est : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      Cdx25B2SeamEstimateData T W_t (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) a)
    {κ_sec : ℝ} (hκ0 : 0 < κ_sec) (hκ_le_MT : κ_sec ≤ Est.M_T)
    (hκ_ge : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      ∀ v : Euc 2, ‖v‖ ≤ 1 →
        κ_sec ≤ inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))
          (WithLp.toLp 2 ![1, 0])) z_s.1)
    (hTay : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      ∀ q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) Est.δ₀,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
        let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
        let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
        let err := Est.M_T * (‖q - p₀‖ ^ 2 + ‖q - p₀‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
        ‖v₀‖ ≤ 1 ∧
        |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_s.1 -
          (q - p₀) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))
            (WithLp.toLp 2 ![1, 0])) z_s.1| ≤ err)
    {d_box δ_in e_box4 t_src δ_out R_out ell e_seam δ_tor : ℝ} {a_exit : Euc 2}
    {U_far4 : Set M}
    (hdbox0 : 0 < d_box)
    (hDbox_U : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      childBAnnProdBox a d_box (1 + d_box) ⊆ U_nat)
    (hDbox_Room : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      (S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room t)
    (hDbox_fix : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box))
        (cdx25B2_seamFixedObs D.B t.1 Sph))
    (hDbox_oth : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box))
        (⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D))
    (hDbox_far4 : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box)) U_far4)
    (hDbox_cone : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      let c_cone : ℝ := min (2 / 3 : ℝ) (κ_sec / (5 * Est.M_T)) / 2
      ∀ p ∈ childBAnnProdBox a d_box (1 + d_box), p ∈ U_nat →
        0 < inner ℝ (euc4FstCLM p - a) z_s.1 →
        c_cone * ‖euc4FstCLM p - a‖ ≤ inner ℝ (euc4FstCLM p - a) z_s.1 →
        (S1.B.base t.1).F (S1.ρ t.1) p ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D)
    (hA_open : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hFaceBall : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
      Metric.closedBall a_exit δ_out ⊆ Metric.ball (a + t_src • z_s.1) (t_src / 5))
    (hFar4_box : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      ∀ α ψ : ℝ, ∀ v : Euc 2,
        (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → |ψ| ≤ e_box4 / 2 →
        1 ≤ ‖v‖ → ‖v‖ ≤ 1 + e_box4 →
        let pt := (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
        pt ∈ U_far4 ∧ pt ∉ S1.B.swarmRetainedBase S1.ρ t.1)
    -- Parameter inequalities:
    (hδin0 : 0 < δ_in) (hδin_δ0 : δ_in ≤ Est.δ₀ / 2)
    (hδin_inw : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * δ_in ≤ κ_sec / 4)
    (htsrc0 : 0 < t_src) (htsrc_box : (6 / 5 : ℝ) * t_src ≤ d_box / 2)
    (hδout0 : 0 < δ_out) (hRout_lo : 1 + 4 * e_seam < R_out) (hRout_box : R_out ≤ 1 + d_box)
    (hell0 : 0 < ell) (hell_MT : ell ≤ 1 / (64 * Est.M_T))
    (he0 : 0 < e_seam) (he_ε0 : 4 * e_seam ≤ Est.ε₀) (he_e4 : 2 * e_seam ≤ e_box4)
    (he_δ0 : e_seam ≤ Est.δ₀ / 4) (he_ell : e_seam ≤ ell / 64)
    (he_MT1024 : e_seam ≤ 1 / (1024 * Est.M_T))
    (he_κell : e_seam ≤ κ_sec * ell / (80 * Est.M_T))
    (he_inw1 : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      (2 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * (2 * e_seam) ≤ κ_sec / 4)
    (he_inw2 : let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      (2 * Est.M_T + 32 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * (4 * e_seam ^ 2) ≤
        (κ_sec / 4) * (e_seam / (64 * Est.M_T)))
    (he_box : 3 * Est.M_T * ell * e_seam ≤ d_box / 2)
    (hδtor0 : 0 < δ_tor) (hδtor_e : δ_tor ≤ e_seam / (128 * Est.M_T))
    (hδtor_e4 : 2 * δ_tor ≤ e_box4 / 2)
    (hδtor_src : 2 * Est.M_T * δ_tor ≤ t_src / 5)
    (hδtor_κ : 2 * Est.M_T * δ_tor ≤ (κ_sec / 8) * (ell * e_seam))
    (hδtor_box : 2 * Est.M_T * δ_tor ≤ d_box / 4)
    -- Euclidean seam bridge `C_seam` from `SwMidJ2_01`:
    (C_seam : Cdx25B2RegularAnnulus Euc4)
    (hC_in : ∀ q : attachingRegion, C_seam.F (handleToEuc4 q.1) =
      euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))
    (hC_out : let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
      let sgn := (D.GN.glued p).sgnV1
      let q_ex : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e_seam, 0]
      ∀ q : attachingRegion, C_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T (euc2ProdToEuc4 (q_ex + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, (1 + (7 / 4 : ℝ) * e_seam) • q.1.1.1)))
    (hC_ann : let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
      let q_ex : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e_seam, 0]
      let r_end : ℝ := 1 + (7 / 4 : ℝ) * e_seam
      let r_mid_1 : ℝ := 1 + 3 * e_seam
      let r_mid : ℝ := 1 + 4 * e_seam
      ∀ y ∈ C_seam.F '' cdx25B_annulus,
        let p := euc4ToEuc2Prod y
        ‖p.2‖ ≤ R_out ∧
        r_end - (2 * Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor) ≤ ‖p.2‖ ∧
        ((r_mid ≤ ‖p.2‖ ∧ p.1 ∈ Metric.closedBall a_exit δ_out) ∨
         (r_mid_1 < ‖p.2‖ ∧
           ∃ v_m : Euc 2, ‖v_m‖ = r_mid ∧
             ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))),
               ‖p.1 - c‖ ≤ 2 * Est.M_T * δ_tor) ∨
         (∃ v_z : Euc 2, r_end ≤ ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
           ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * Est.M_T * δ_tor ∧
           ‖p.2 - v_z‖ ≤ 2 * Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor ∧
           ‖p.2‖ ≤ r_mid)))
    (hC_open : let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
      let q_ex : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e_seam, 0]
      let r_end : ℝ := 1 + (7 / 4 : ℝ) * e_seam
      let r_mid_1 : ℝ := 1 + 3 * e_seam
      let r_mid : ℝ := 1 + 4 * e_seam
      let sgn := (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
      ∀ y ∈ C_seam.F '' cdx25B_openAnnulus,
        let p := euc4ToEuc2Prod y
        r_mid_1 < ‖p.2‖ ∨
        (∃ v_z : Euc 2, r_end + (r_mid_1 - r_end) / 4 < ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
          ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * Est.M_T * δ_tor ∧
          ‖p.2 - v_z‖ ≤ 2 * Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor) ∨
        (∃ v_z w : Euc 2, r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + (r_mid_1 - r_end) / 4 ∧ ‖w‖ ≤ 1 ∧
          y = T (euc2ProdToEuc4 (q_ex + δ_tor • swMidJ2_seamFrameCLM sgn w, v_z)))) :
    let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let sgn := (D.GN.glued p).sgnV1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    let F_base := (S1.B.base t.1).F (S1.ρ t.1)
    let α_exit : ℝ := s31cMerTubeSeamAlpha + ell * e_seam
    let r_end : ℝ := 1 + (7 / 4 : ℝ) * e_seam
    let Box4 : Set Euc4 := cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end
    ∃ B_seam : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, B_seam.F (handleToEuc4 q.1) =
        F_base (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))) ∧
      (∀ q : attachingRegion, B_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)))) ∧
      B_seam.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) ∧
      B_seam.F '' cdx25B_annulus ⊆ Room t ∧
      Disjoint (A_flip.F '' cdx25B_openAnnulus) (B_seam.F '' cdx25B_annulus) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1) ∧
      Disjoint (B_seam.F '' cdx25B_openAnnulus) ((S1.t t.1).torusMap t.2.1 '' Box4) := by
  intro p t sgn z_s a F_base α_exit r_end Box4
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  let r_mid_1 : ℝ := 1 + 3 * e_seam
  let r_mid : ℝ := 1 + 4 * e_seam
  let L_push : ℝ := ell * e_seam
  let c₀ : ℝ := min (2 / 3 : ℝ) (κ_sec / (5 * Est.M_T))
  let c_cone : ℝ := c₀ / 2
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hMT0 : 0 < Est.M_T := by linarith
  have hzs : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hLp0 : 0 < L_push := mul_pos hell0 he0
  have hell_le_64 : ell ≤ 1 / 64 := hell_MT.trans (by
    have := one_div_le_one_div_of_le (show (0 : ℝ) < 64 by norm_num) (show (64 : ℝ) ≤ 64 * Est.M_T by nlinarith)
    exact this)
  have hqex_dist : ‖q_ex - p_0‖ = L_push := by
    have hsq : ‖q_ex - p_0‖ ^ 2 = L_push ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, p_0, α_exit, L_push, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, norm_nonneg (q_ex - p_0), hLp0]
  have hqex_δ0 : q_ex ∈ Metric.closedBall p_0 Est.δ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]
    have : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell_le_64, he0]
    linarith
  have hErr_small : 2 * Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor ≤ (3 / 32 : ℝ) * e_seam := by
    rw [hqex_dist]
    have h1 : Est.M_T * ell ≤ 1 / 64 := (le_div_iff₀ (show (0 : ℝ) < 64 * Est.M_T by positivity)).mp hell_MT |> fun h => by linarith
    have h2 : Est.M_T * e_seam ≤ 1 / 1024 := (le_div_iff₀ (show (0 : ℝ) < 1024 * Est.M_T by positivity)).mp he_MT1024 |> fun h => by linarith
    have h3 : Est.M_T * δ_tor ≤ e_seam / 128 := (le_div_iff₀ (show (0 : ℝ) < 128 * Est.M_T by positivity)).mp hδtor_e |> fun h => by linarith
    have h4 : 2 * Est.M_T * L_push ≤ (1 / 32 : ℝ) * e_seam := by dsimp only [L_push]; nlinarith only [h1, he0]
    have h5 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ (1 / 32 : ℝ) * e_seam := by
      have : r_mid - 1 = 4 * e_seam := by dsimp only [r_mid]; ring
      rw [this]; nlinarith only [h2, he0]
    linarith
  -- Forward-cone estimates on `closedBall a_exit δ_out` and on `T₁(q_ex, v)` for `‖v‖ ≤ r_mid`:
  have hBall_cone : ∀ u ∈ Metric.closedBall a_exit δ_out,
      ‖u - a‖ ≤ (6 / 5 : ℝ) * t_src ∧ (4 / 5 : ℝ) * t_src < inner ℝ (u - a) z_s.1 ∧
      c₀ * ‖u - a‖ ≤ inner ℝ (u - a) z_s.1 := fun u hu => by
    have hdist : ‖u - (a + t_src • z_s.1)‖ < t_src / 5 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hFaceBall hu
    have hnorm : ‖u - a‖ ≤ (6 / 5 : ℝ) * t_src := by
      have htri := norm_add_le (u - (a + t_src • z_s.1)) (t_src • z_s.1)
      rw [show u - (a + t_src • z_s.1) + t_src • z_s.1 = u - a by abel, norm_smul,
        Real.norm_of_nonneg htsrc0.le, hzs, mul_one] at htri
      linarith
    have hinn : (4 / 5 : ℝ) * t_src < inner ℝ (u - a) z_s.1 := by
      have hsplit : inner ℝ (u - a) z_s.1 = t_src + inner ℝ (u - (a + t_src • z_s.1)) z_s.1 := by
        rw [show u - a = t_src • z_s.1 + (u - (a + t_src • z_s.1)) by abel, inner_add_left,
          inner_smul_left, real_inner_self_eq_norm_sq, hzs]; simp
      have hcs := (abs_le.mp ((abs_real_inner_le_norm (u - (a + t_src • z_s.1)) z_s.1).trans (by rw [hzs, mul_one]; exact hdist.le))).1
      linarith
    have hc0_le : c₀ ≤ 2 / 3 := min_le_left _ _
    refine ⟨hnorm, hinn, ?_⟩
    have : (2 / 3 : ℝ) * ‖u - a‖ ≤ (4 / 5 : ℝ) * t_src := by linarith
    nlinarith only [hc0_le, norm_nonneg (u - a), this, hinn]
  have hT1_cone : ∀ v : Euc 2, ‖v‖ ≤ r_mid →
      let w := euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
      ‖w - a‖ ≤ (5 / 2 : ℝ) * Est.M_T * L_push ∧
      (κ_sec / 2) * L_push ≤ inner ℝ (w - a) z_s.1 ∧
      c₀ * ‖w - a‖ ≤ inner ℝ (w - a) z_s.1 := fun v hv => by
    intro w
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) := mem_closedBall_zero_iff.mpr (by dsimp only [r_mid] at hv; linarith)
    have hmax : max (0 : ℝ) (‖v‖ - 1) ≤ 4 * e_seam := max_le (by linarith) (by dsimp only [r_mid] at hv; linarith)
    have hmax_sq : (max (0 : ℝ) (‖v‖ - 1)) ^ 2 ≤ 16 * e_seam ^ 2 := by nlinarith [le_max_left (0 : ℝ) (‖v‖ - 1), hmax]
    have hw_norm : ‖w - a‖ ≤ (5 / 2 : ℝ) * Est.M_T * L_push := by
      have h1 := (Est.hTaylor q_ex hqex_δ0 v hv_mem).2.2.1
      rw [hqex_dist] at h1
      have h2 : 16 * e_seam ^ 2 ≤ L_push / 4 := by dsimp only [L_push]; nlinarith only [he_ell, he0]
      nlinarith only [h1, hmax_sq, h2, hMT0]
    have hT := hTay q_ex hqex_δ0 v hv_mem
    have hq0 : (q_ex - p_0) 0 = L_push := by simp [q_ex, p_0, α_exit, L_push]
    have hinn : (κ_sec / 2) * L_push ≤ inner ℝ (w - a) z_s.1 := by
      have h1 := (abs_le.mp hT.2).1
      rw [hq0, hqex_dist] at h1
      have h2 := hκ_ge _ hT.1
      have hL_le_e : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell_le_64, he0]
      have h3 : L_push ^ 2 + L_push * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2 ≤ 37 * e_seam ^ 2 := by
        nlinarith only [hL_le_e, hLp0, hmax, hmax_sq, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
      have h4 : Est.M_T * (37 * e_seam ^ 2) ≤ (κ_sec / 2) * L_push := by
        have hke : 80 * Est.M_T * e_seam ≤ κ_sec * ell := (le_div_iff₀ (by positivity : (0 : ℝ) < 80 * Est.M_T)).mp he_κell |> fun h => by linarith
        dsimp only [L_push]; nlinarith only [hke, he0, hMT0]
      nlinarith only [h1, h2, h3, h4, hLp0, hMT0]
    have hc0_le2 : c₀ ≤ κ_sec / (5 * Est.M_T) := min_le_right _ _
    have hc0_mul : c₀ * ((5 / 2 : ℝ) * Est.M_T * L_push) ≤ (κ_sec / 2) * L_push := by
      have h1 : 5 * Est.M_T * c₀ ≤ κ_sec := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * Est.M_T)).mp hc0_le2 |> fun h => by linarith
      nlinarith only [h1, hLp0]
    exact ⟨hw_norm, hinn, by nlinarith only [hc0_mul, hw_norm, hinn, show 0 ≤ c₀ from le_min (by norm_num) (by positivity)]⟩
  -- Every `y ∈ C_seam.F '' cdx25B_annulus` lies in `childBAnnProdBox a d_box (1 + d_box)` with `1 < ‖p.2‖ ≤ R_out` and positive cone:
  have hC_props : ∀ y ∈ C_seam.F '' cdx25B_annulus,
      let q := euc4ToEuc2Prod y
      y ∈ childBAnnProdBox a d_box (1 + d_box) ∧ 1 < ‖q.2‖ ∧ ‖q.2‖ ≤ R_out ∧
      0 < inner ℝ (q.1 - a) z_s.1 ∧ c_cone * ‖q.1 - a‖ ≤ inner ℝ (q.1 - a) z_s.1 := by
    intro y hy q
    obtain ⟨hhi, hlo, hzones⟩ := hC_ann y hy
    have hq2_gt1 : 1 < ‖q.2‖ := by dsimp only [r_end] at hlo; linarith [hlo, hErr_small, he0]
    have hq2_box : ‖q.2‖ ≤ 1 + d_box := hhi.trans hRout_box
    have hcone_and_box : ‖q.1 - a‖ ≤ d_box ∧ 0 < inner ℝ (q.1 - a) z_s.1 ∧ c_cone * ‖q.1 - a‖ ≤ inner ℝ (q.1 - a) z_s.1 := by
      have hc0_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
      have hc0_le23 : c₀ ≤ 2 / 3 := min_le_left _ _
      rcases hzones with ⟨_, hball⟩ | ⟨_, v_m, hvm, c, hc, hpc⟩ | ⟨v_z, _, hvz_hi, hp1, _, _⟩
      · obtain ⟨hn, hi, hco⟩ := hBall_cone q.1 hball
        exact ⟨by linarith, by linarith, by dsimp only [c_cone]; nlinarith only [hco, hc0_pos, norm_nonneg (q.1 - a)]⟩
      · obtain ⟨λ₁, λ₂, hλ1, hλ2, hλsum, hceq⟩ := hc
        have hu0 := hBall_cone a_exit (mem_closedBall_self hδout0.le)
        have hu1 := hT1_cone v_m hvm.le
        have hca_eq : c - a = λ₁ • (a_exit - a) + λ₂ • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
          rw [← hceq, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hλsum, one_smul]
        have hca_norm : ‖c - a‖ ≤ λ₁ * ‖a_exit - a‖ + λ₂ * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖ := by
          rw [hca_eq]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hλ1, Real.norm_of_nonneg hλ2]
        have hca_inn : inner ℝ (c - a) z_s.1 =
            λ₁ * inner ℝ (a_exit - a) z_s.1 + λ₂ * inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) z_s.1 := by
          rw [hca_eq, inner_add_left, inner_smul_left, inner_smul_left]; simp
        have hca_cone : c₀ * ‖c - a‖ ≤ inner ℝ (c - a) z_s.1 := by
          rw [hca_inn]; nlinarith only [hca_norm, hu0.2.2, hu1.2.2, hλ1, hλ2, hc0_pos]
        have hca_lo : 4 * (2 * Est.M_T * δ_tor) ≤ inner ℝ (c - a) z_s.1 := by
          rw [hca_inn]; nlinarith only [hu0.2.1, hu1.2.1, hλ1, hλ2, hλsum, hδtor_src, hδtor_κ]
        have hca_pos : 0 < inner ℝ (c - a) z_s.1 := by linarith [mul_pos (by positivity : (0 : ℝ) < 8 * Est.M_T) hδtor0]
        have hca_box : ‖c - a‖ ≤ d_box / 2 := by
          have h1 : ‖a_exit - a‖ ≤ d_box / 2 := by linarith [hu0.1, htsrc_box]
          have h2 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖ ≤ d_box / 2 := by dsimp only [L_push] at hu1; linarith [hu1.1, he_box, hMT0, hLp0]
          nlinarith only [hca_norm, h1, h2, hλ1, hλ2, hλsum]
        have hq_norm : ‖q.1 - a‖ ≤ ‖c - a‖ + 2 * Est.M_T * δ_tor := by
          have htri := norm_add_le (q.1 - c) (c - a); rw [sub_add_sub_cancel] at htri; linarith
        have hq_inn : inner ℝ (c - a) z_s.1 - 2 * Est.M_T * δ_tor ≤ inner ℝ (q.1 - a) z_s.1 := by
          rw [show q.1 - a = (q.1 - c) + (c - a) by abel, inner_add_left]
          have hcs := (abs_le.mp ((abs_real_inner_le_norm (q.1 - c) z_s.1).trans (by rw [hzs, mul_one]; exact hpc))).1
          linarith
        refine ⟨by linarith [hq_norm, hca_box, hδtor_box], by linarith, ?_⟩
        dsimp only [c_cone]
        nlinarith only [hca_cone, hca_lo, hq_norm, hq_inn, hc0_pos, hc0_le23, hca_pos]
      · have hu1 := hT1_cone v_z hvz_hi
        have hq_norm : ‖q.1 - a‖ ≤ ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a‖ + 2 * Est.M_T * δ_tor := by
          have htri := norm_add_le (q.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a)
          rw [sub_add_sub_cancel] at htri; linarith
        have hq_inn : inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a) z_s.1 - 2 * Est.M_T * δ_tor ≤ inner ℝ (q.1 - a) z_s.1 := by
          rw [show q.1 - a = (q.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) + (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a) by abel, inner_add_left]
          have hcs := (abs_le.mp ((abs_real_inner_le_norm _ z_s.1).trans (by rw [hzs, mul_one]; exact hp1))).1
          linarith
        have hbox1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a‖ ≤ d_box / 2 := by
          dsimp only [L_push] at hu1; linarith [hu1.1, he_box, hMT0, hLp0]
        refine ⟨by linarith [hq_norm, hbox1, hδtor_box], by linarith [hu1.2.1, hq_inn, hδtor_κ, mul_pos hκ0 hLp0], ?_⟩
        dsimp only [c_cone]
        nlinarith only [hu1.2.1, hu1.2.2, hq_norm, hq_inn, hδtor_κ, hc0_pos, hc0_le23, mul_pos hκ0 hLp0]
    refine ⟨⟨q, ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcone_and_box.1), mem_closedBall_zero_iff.mpr hq2_box⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod y⟩, hq2_gt1, hhi, hcone_and_box.2.1, hcone_and_box.2.2⟩
  -- Lift `C_seam` through `F_base` on `U_nat`:
  let B_seam : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular C_seam hU_open hU_cd hU_bij hU_inj (fun y hy => hDbox_U (hC_props y hy).1)
  have hB_Dbox : B_seam.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨C_seam.F z, (hC_props _ ⟨z, hz, rfl⟩).1, rfl⟩
  have hB_Room : B_seam.F '' cdx25B_annulus ⊆ Room t := hB_Dbox.trans hDbox_Room
  have hB_ret : Disjoint (B_seam.F '' cdx25B_annulus) (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    have hp := hC_props _ ⟨z, hz, rfl⟩
    exact swMidJ2_natUnat_gt1_not_retBase t.1 hRet_sub hU_inj (hDbox_U hp.1) hp.2.1
  have hB_ownTor : Disjoint (B_seam.F '' cdx25B_annulus) ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    have hp := hC_props _ ⟨z, hz, rfl⟩
    exact hDbox_cone (C_seam.F z) hp.1 (hDbox_U hp.1) hp.2.2.2.1 hp.2.2.2.2
  have hB_all := swMidJ_clear_carrier_and_exact_of_seamFixedObs D.B x t Sph
    (hDbox_fix.mono_left hB_Dbox) (hDbox_oth.mono_left hB_Dbox) hB_ret hB_ownTor
  have hSep_AB : Disjoint (A_flip.F '' cdx25B_openAnnulus) (B_seam.F '' cdx25B_annulus) := by
    refine cdx25B2_native_seam_radial_separation F_base hU_inj A_flip B_seam R_out (by rw [hAf_open]; exact hA_open) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hp := hC_props _ ⟨z, hz, rfl⟩
    exact ⟨C_seam.F z, ⟨hDbox_U hp.1, hp.2.2.1⟩, rfl⟩
  -- Shared 3-region helper on `Box4`:
  let s_min : ℝ := e_seam / (64 * Est.M_T)
  have hsmin0 : 0 < s_min := by positivity
  have hBox4_W_inw : ∀ {α ψ : ℝ} {v : Euc 2},
      s31cMerTubeSeamAlpha - δ_in ≤ α → α ≤ α_exit + δ_tor → |ψ| ≤ 2 * δ_tor →
      1 + e_seam / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
      let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
      q ∈ Metric.closedBall p_0 Est.δ₀ ∧ euc2ProdToEuc4 (q, v) ∈ W_t := by
    intro α ψ v h1 h2 h3 _ h5 q
    have hq_norm : ‖q - p_0‖ ≤ max δ_in (L_push + δ_tor) + 2 * δ_tor := by
      have hsq : ‖q - p_0‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, p_0, Real.norm_eq_abs, sq_abs]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ max δ_in (L_push + δ_tor) :=
        abs_le.mpr ⟨by linarith [le_max_left δ_in (L_push + δ_tor)],
          by dsimp only [α_exit, L_push] at *; linarith [le_max_right δ_in (L_push + δ_tor)]⟩
      have hle : ‖q - p_0‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
        nlinarith only [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ, abs_nonneg (α - s31cMerTubeSeamAlpha),
          abs_nonneg ψ, norm_nonneg (q - p_0)]
      linarith
    have hL_le : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell_le_64, he0]
    have hδt_le : δ_tor ≤ e_seam / 128 := hδtor_e.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith))
    have hq_δ0 : ‖q - p_0‖ ≤ Est.δ₀ := by
      have : max δ_in (L_push + δ_tor) ≤ Est.δ₀ / 2 := max_le hδin_δ0 (by linarith)
      linarith
    refine ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq_δ0), Est.hBox ⟨(q, v), ⟨?_, ?_⟩, rfl⟩⟩
    · exact mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [Est.hδ])
    · exact mem_closedBall_zero_iff.mpr (by dsimp only [r_end] at h5; linarith [Est.hε])
  have hBox4_near_T2 : ∀ {α ψ : ℝ} {v : Euc 2},
      s31cMerTubeSeamAlpha - s_min ≤ α → α ≤ α_exit + δ_tor → |ψ| ≤ 2 * δ_tor →
      1 + e_seam / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
      ‖euc4SndCLM (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) - v‖ ≤ (1 / 8 : ℝ) * e_seam := by
    intro α ψ v h1 h2 h3 _ h5
    let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
    have hq_norm : ‖q - p_0‖ ≤ s_min + L_push + 3 * δ_tor := by
      have hsq : ‖q - p_0‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, p_0, Real.norm_eq_abs, sq_abs]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ s_min + L_push + δ_tor :=
        abs_le.mpr ⟨by linarith [hLp0, hδtor0], by dsimp only [α_exit, L_push] at *; linarith [hsmin0]⟩
      have hle : ‖q - p_0‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
        nlinarith only [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ, abs_nonneg (α - s31cMerTubeSeamAlpha),
          abs_nonneg ψ, norm_nonneg (q - p_0)]
      linarith
    have hMT_q : Est.M_T * ‖q - p_0‖ ≤ (7 / 128 : ℝ) * e_seam := by
      have hA : Est.M_T * s_min = e_seam / 64 := by dsimp only [s_min]; field_simp [hMT0.ne']
      have hB : Est.M_T * L_push ≤ e_seam / 64 := by
        have h1' : 64 * Est.M_T * ell ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Est.M_T)).mp hell_MT |> fun h => by linarith
        dsimp only [L_push]; nlinarith only [h1', he0]
      have hC : Est.M_T * δ_tor ≤ e_seam / 128 := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * Est.M_T)).mp hδtor_e |> fun h => by linarith
      nlinarith only [hq_norm, hA, hB, hC, hMT0]
    have hq_δ0 : q ∈ Metric.closedBall p_0 Est.δ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : ‖q - p_0‖ ≤ e_seam := by nlinarith only [hMT_q, hMT1, norm_nonneg (q - p_0)]
      linarith
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by dsimp only [r_end] at h5; linarith)
    have hT2 := (Est.hTaylor q hq_δ0 v hv_mem).2.2.2
    have hmax : max (0 : ℝ) (‖v‖ - 1) ≤ 2 * e_seam := max_le (by linarith) (by dsimp only [r_end] at h5; linarith)
    have hmax_sq : (max (0 : ℝ) (‖v‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by nlinarith [le_max_left (0 : ℝ) (‖v‖ - 1), hmax]
    have hMT_e2 : Est.M_T * (4 * e_seam ^ 2) ≤ (1 / 256 : ℝ) * e_seam := by
      have h1' : 1024 * Est.M_T * e_seam ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * Est.M_T)).mp he_MT1024 |> fun h => by linarith
      nlinarith only [h1', he0]
    nlinarith only [hT2, hMT_q, hmax_sq, hMT_e2, hMT0]
  have hInw_apply : ∀ {α ψ : ℝ} {v : Euc 2},
      s31cMerTubeSeamAlpha - δ_in ≤ α → α ≤ s31cMerTubeSeamAlpha - s_min → |ψ| ≤ 2 * δ_tor →
      ‖v‖ ≤ r_end →
      let p₁ := euc4FstCLM (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
      inner ℝ (p₁ - a) z_s.1 < 0 ∧ ‖p₁ - (S1.C t.1).u t.2.1‖ < (S1.δ t.1).1 t.2.1 := by
    intro α ψ v h1 h2 h3 h5
    have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
    have h2δt_smin : 2 * δ_tor ≤ s_min := by
      dsimp only [s_min]; linarith [hδtor_e]
    have hδin_plus : δ_in + 2 * δ_tor ≤ Est.δ₀ := by
      have : 2 * δ_tor ≤ e_seam / 64 := by
        have := hδtor_e.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith : (128 : ℝ) ≤ 128 * Est.M_T))
        linarith
      linarith
    exact cdx25B2_inward_sector_clear_retBase T ((S1.C t.1).u t.2.1) z_s.1 hδj0 hzs Est hκ0 hTay hκ_ge
      hsmin0 (by positivity) he0.le hδin_plus (by linarith) h2δt_smin
      hδin_inw he_inw1 he_inw2 h1 h2 h3 (by dsimp only [r_end] at h5; linarith)
  -- 3-region proof of `Disjoint (torusMap '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1)`:
  have hBox4_ret : Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, hαlo, hαhi, hψ, hvlo, hvhi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    by_cases hfar : α ≤ s31cMerTubeSeamAlpha - δ_in
    · exact (hFar4_box α ψ v hαlo hfar (hψ.trans hδtor_e4) (by linarith) (by dsimp only [r_end] at hvhi; linarith)).2
    · push Not at hfar
      have hW := (hBox4_W_inw hfar.le hαhi hψ hvlo hvhi).2
      have hEq : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) =
          F_base (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := (hCompat _ hW).2.symm
      rw [hEq]
      by_cases hinw : α ≤ s31cMerTubeSeamAlpha - s_min
      · exact swMidJ2_natUnat_inward_not_retBase t.1 t.2.1 hRet_sub hU_inj (hCompat _ hW).1
          (hInw_apply hfar.le hinw hψ hvhi).2
      · push Not at hinw
        have hT2 := hBox4_near_T2 hinw.le hαhi hψ hvlo hvhi
        have htri := norm_sub_norm_le v (euc4SndCLM (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))))
        rw [norm_sub_rev] at htri
        exact swMidJ2_natUnat_gt1_not_retBase t.1 hRet_sub hU_inj (hCompat _ hW).1 (by linarith)
  -- 3-region proof of `Disjoint (B_seam.F '' cdx25B_openAnnulus) (torusMap '' Box4)`:
  have hSep_BBox4 : Disjoint (B_seam.F '' cdx25B_openAnnulus) ((S1.t t.1).torusMap t.2.1 '' Box4) := by
    rw [Set.disjoint_left]
    rintro pt ⟨zB, hzB, rfl⟩ ⟨zT, hzT, hEq⟩
    obtain ⟨α, ψ, v, hαlo, hαhi, hψ, hvlo, hvhi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hzT
    have hzB_ann : zB ∈ cdx25B_annulus := ⟨hzB.1, hzB.2.1.le, hzB.2.2⟩
    have hB_p := hC_props (C_seam.F zB) ⟨zB, hzB_ann, rfl⟩
    by_cases hfar : α ≤ s31cMerTubeSeamAlpha - δ_in
    · have hinFar := (hFar4_box α ψ v hαlo hfar (hψ.trans hδtor_e4) (by linarith) (by dsimp only [r_end] at hvhi; linarith)).1
      exact Set.disjoint_left.mp hDbox_far4 ⟨C_seam.F zB, hB_p.1, rfl⟩ (hEq ▸ hinFar)
    · push Not at hfar
      have hW := (hBox4_W_inw hfar.le hαhi hψ hvlo hvhi).2
      have hU_T := (hCompat _ hW).1
      have hF_T := (hCompat _ hW).2
      have hEq_euc : C_seam.F zB = T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) :=
        hU_inj (hDbox_U hB_p.1) hU_T (hEq.symm.trans hF_T.symm)
      by_cases hinw : α ≤ s31cMerTubeSeamAlpha - s_min
      · have hneg := (hInw_apply hfar.le hinw hψ hvhi).1
        have hpos := hB_p.2.2.2.1
        rw [hEq_euc] at hpos; exact lt_irrefl _ (hpos.trans hneg)
      · push Not at hinw
        have hT2 := hBox4_near_T2 hinw.le hαhi hψ hvlo hvhi
        have hNorm_hi : ‖(euc4ToEuc2Prod (C_seam.F zB)).2‖ ≤ r_end + (1 / 8 : ℝ) * e_seam := by
          rw [hEq_euc]
          have htri := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) - v) v
          rw [sub_add_cancel] at htri; linarith
        rcases hC_open (C_seam.F zB) ⟨zB, hzB, rfl⟩ with h1 | ⟨v_z, hvz_lo, _, _, hp2⟩ | ⟨v_z, w, hvz_gt, hvz_hi, hw1, hExact⟩
        · dsimp only [r_mid_1, r_end] at h1 hNorm_hi; linarith
        · have htri := norm_sub_norm_le v_z (euc4ToEuc2Prod (C_seam.F zB)).2
          rw [norm_sub_rev] at htri
          dsimp only [r_mid_1, r_end] at hvz_lo hNorm_hi
          linarith [hErr_small]
        · have hW_ex : euc2ProdToEuc4 (q_ex + δ_tor • swMidJ2_seamFrameCLM sgn w, v_z) ∈ W_t := by
            refine Est.hBox ⟨(q_ex + δ_tor • swMidJ2_seamFrameCLM sgn w, v_z), ⟨?_, ?_⟩, rfl⟩
            · rw [mem_closedBall, dist_eq_norm, show q_ex + δ_tor • swMidJ2_seamFrameCLM sgn w - p_0 =
                (q_ex - p_0) + δ_tor • swMidJ2_seamFrameCLM sgn w by abel]
              refine (norm_add_le _ _).trans ?_
              rw [hqex_dist, norm_smul, Real.norm_of_nonneg hδtor0.le, swMidJ2_seamFrameCLM_norm]
              have hL_le : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell_le_64, he0]
              have hδt_le : δ_tor ≤ e_seam := hδtor_e.trans (by
                have := div_le_div_of_nonneg_left he0.le (show (0 : ℝ) < 128 by norm_num) (show (128 : ℝ) ≤ 128 * Est.M_T by nlinarith)
                linarith)
              nlinarith only [hL_le, hδt_le, hw1, he_δ0, Est.hδ]
            · exact mem_closedBall_zero_iff.mpr (by dsimp only [r_end, r_mid_1] at hvz_hi; linarith [Est.hε])
          have hArg_eq := hT_inj hW hW_ex (hEq_euc.symm.trans hExact)
          have hv_eq : v = v_z := by
            have := congrArg euc4SndCLM hArg_eq
            simpa only [childBAnn_euc4Snd_mk] using this
          rw [hv_eq] at hvhi; linarith
  refine ⟨B_seam, fun q => congrArg F_base (hC_in q), ?_, hB_Dbox, hB_Room, hSep_AB,
    hB_all.1, hB_all.2.1, hB_all.2.2, hBox4_ret, hSep_BBox4⟩
  intro q
  change F_base (C_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
  rw [hC_out q]
  have hW_q : euc2ProdToEuc4 (q_ex + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1) ∈ W_t := by
    refine Est.hBox ⟨(q_ex + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1, r_end • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall, dist_eq_norm, show q_ex + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1 - p_0 =
        (q_ex - p_0) + δ_tor • swMidJ2_seamFrameCLM sgn q.1.2.1 by abel]
      refine (norm_add_le _ _).trans ?_
      rw [hqex_dist, norm_smul, Real.norm_of_nonneg hδtor0.le, swMidJ2_seamFrameCLM_norm]
      have hL_le : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell_le_64, he0]
      have hδt_le : δ_tor ≤ e_seam := hδtor_e.trans (by
        have := div_le_div_of_nonneg_left he0.le (show (0 : ℝ) < 128 by norm_num) (show (128 : ℝ) ≤ 128 * Est.M_T by nlinarith)
        linarith)
      nlinarith only [hL_le, hδt_le, mem_closedBall_zero_iff.mp q.1.2.2, he_δ0, Est.hδ]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by dsimp only [r_end]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [r_end]; linarith [Est.hε]
  exact (hCompat _ hW_q).2

end SwMidJ2SeamBridgeLift

#print axioms Poincare4DModern.Core.swMidJ2_natUnat_gt1_not_retBase
#print axioms Poincare4DModern.Core.swMidJ2_natUnat_inward_not_retBase
#print axioms Poincare4DModern.Core.swMidJ2_seamBridge_lift_and_box4_clear

end Poincare4DModern.Core
