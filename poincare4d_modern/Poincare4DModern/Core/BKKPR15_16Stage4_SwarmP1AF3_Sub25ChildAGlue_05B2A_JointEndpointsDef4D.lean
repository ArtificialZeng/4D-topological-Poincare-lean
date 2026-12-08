import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05A2_JointReservedBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B1_SeamGeomHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 05B2A: Joint Corridor-Clear Endpoint Structure
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B2A_JointEndpointsDef4D`)

Defines the helper seam-disc lemmas, puncture/seam shorthands (`sub25EP_*`), and the
`Sub25ChildAGlueJointEndpointData` structure bundling the dual sphere, native chart,
seam transition, seam product box, budgeted base annulus `A_base`, and thinned exit `E_exit`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Small Model-Torus & Seam-Disk Helpers -/

section SeamDiscHelpers

lemma sub25EP_seamPt_mem_model {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (s31cSeamP0, v)) ∈ modelPuncturedTorus4D := by
  have h0 : s31cMerTubeChart4D false (euc2ProdToEuc4 (s31cSeamP0, v)) =
      torusThickMap (rotAngle2D s31cMerTubeSeamAlpha torusAntiE0) (rotAngle2D 0 torusBaseE0) v := by
    rw [show s31cSeamP0 = WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0] from rfl, s31cMerTubeChart4D_apply]; rfl
  rw [h0]
  refine ⟨((⟨rotAngle2D s31cMerTubeSeamAlpha torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
      ⟨rotAngle2D 0 torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨?_, trivial⟩, rfl⟩
  have h1 : ‖rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 - torusBaseE0‖ ^ 2 = 1 / 16 := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcos : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
      unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
      rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
    linarith [Real.cos_sq_add_sin_sq s31cMerTubeSeamAlpha, hcos,
      show (-Real.cos s31cMerTubeSeamAlpha - 1) ^ 2 + (-Real.sin s31cMerTubeSeamAlpha) ^ 2 =
        (Real.cos s31cMerTubeSeamAlpha ^ 2 + Real.sin s31cMerTubeSeamAlpha ^ 2) + 1 +
          2 * Real.cos s31cMerTubeSeamAlpha by ring]
  rw [h1]; linarith [sq_nonneg ‖rotAngle2D 0 torusBaseE0 - torusBaseE0‖]

lemma sub25EP_torusBox_unit_mem_model {α_hi : ℝ} (hhi : α_hi < s31cMerTubeSeamAlpha)
    {z : Euc4} (hz : z ∈ cdx25B2_torusBox4D (1 / 4) α_hi (1 / 8) 1 1) :
    z ∈ modelPuncturedTorus4D ∧
      ∀ v : Euc 2, ‖v‖ ≤ 1 → z ≠ s31cMerTubeChart4D false (euc2ProdToEuc4 (s31cSeamP0, v)) := by
  obtain ⟨α, ψ, v, hα1, hα2, _, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  have hα_lt_pi : α < Real.pi := by
    have := s31cMerTubeSeamAngle_bounds; unfold s31cMerTubeSeamAlpha at hhi; linarith
  have hs_lt_pi : s31cMerTubeSeamAlpha < Real.pi := by
    have := s31cMerTubeSeamAngle_bounds; unfold s31cMerTubeSeamAlpha; linarith
  have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
    Real.strictAntiOn_cos ⟨by linarith, hα_lt_pi.le⟩ ⟨by linarith [hα1, hα2, hhi], hs_lt_pi.le⟩ (hα2.trans_lt hhi)
  have hcos_s : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hnorm_sq : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
      (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
  refine ⟨⟨((⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
      ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), ⟨by rw [hnorm_sq]; linarith [sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖], trivial⟩, rfl⟩, ?_⟩
  intro v' hv' hEq
  have hchart : s31cMerTubeChart4D false (euc2ProdToEuc4 (s31cSeamP0, v')) =
      torusThickMap (rotAngle2D s31cMerTubeSeamAlpha torusAntiE0) (rotAngle2D 0 torusBaseE0) v' := by
    rw [show s31cSeamP0 = WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0] from rfl, s31cMerTubeChart4D_apply]; rfl
  rw [hchart] at hEq
  have hI1 := torusThickInv_leftInverse (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv2
  have hI2 := torusThickInv_leftInverse (θ := rotAngle2D s31cMerTubeSeamAlpha torusAntiE0) (φ := rotAngle2D 0 torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv'
  have hθ : rotAngle2D α torusAntiE0 = rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 := by
    rw [← hI1.1, ← hI2.1, hEq]
  have hcos_eq : Real.cos α = Real.cos s31cMerTubeSeamAlpha := by
    simpa [rotAngle2D_torusAntiE0] using congrArg (fun u : Euc 2 => -u 0) hθ
  linarith

lemma sub25EP_seamBox_eq_prodBox (p₀ : Euc 2) (δ r : ℝ) :
    s31cSeamBox p₀ δ r = childBAnnProdBox p₀ δ r := by
  ext z; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨euc4ToEuc2Prod z, ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using h1),
      mem_closedBall_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact ⟨by simpa [s31c_euc4Fst_euc2Prod, dist_eq_norm] using Metric.mem_closedBall.mp hq,
      by simpa [s31c_euc4Snd_euc2Prod] using mem_closedBall_zero_iff.mp hv⟩

end SeamDiscHelpers

/-! ## Section 2: Joint Corridor-Clear Endpoint Structure -/

section JointEndpointsDef

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}

abbrev sub25EP_p (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (J.D.B.branch x).g) : S2BPuncIdx Sel :=
  ⟨x, (J.D.B.branch x).puncEquiv j⟩

abbrev sub25EP_t (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (J.D.B.branch x).g) :=
  s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1

abbrev sub25EP_z (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (J.D.B.branch x).g) :=
  ((S1.t (sub25EP_t J x j).1).seamParam (sub25EP_t J x j).2.1).symm (s31cMerTubeSeamPt false)

abbrev sub25EP_a (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (J.D.B.branch x).g) : Euc 2 :=
  (S1.C (sub25EP_t J x j).1).u (sub25EP_t J x j).2.1 +
    (S1.δ (sub25EP_t J x j).1).1 (sub25EP_t J x j).2.1 • (sub25EP_z J x j).1

abbrev sub25EP_torCor (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (J.D.B.branch x).g) : Set M :=
  let p := sub25EP_p J x j; let t := sub25EP_t J x j
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
  cdx25B2_horizReserve S1 t τ_m (J.D.W.old.ε_min_tor t) ∪
    cdx25B2_farReserve S1 t (J.D.W.old.ε_min_tor t) ∪ cdxUltra25_selectedDescentReserve J.D.W p τ_m

/-- Complete corridor-clear endpoint data for ONE puncture `(x, j)` on a jointly reserved wide body `J`. -/
structure Sub25ChildAGlueJointEndpointData
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) where
  Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv) (sub25EP_t J x j).1
  hSph_torCor : Disjoint (Set.range Sph.D_sph.disc.framing) (sub25EP_torCor J x j)
  U_nat : Set Euc4
  hU_open : IsOpen U_nat
  hU_ret : cdx25B_nativeRetProduct (S1 := S1) (sub25EP_t J x j).1 (1 + 2 * Sph.ε_punc) ⊆ U_nat
  hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1)) U_nat
  hU_bij : ∀ q ∈ U_nat, Function.Bijective (fderiv ℝ
    (chartAt Euc4 ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) q) ∘
      (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1)) q)
  hU_inj : Set.InjOn ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1)) U_nat
  Wtr : Set Euc4
  Ttr : Euc4 → Euc4
  hWtr_open : IsOpen Wtr
  hWtr_disc : s31cSeamDisc4D ⊆ Wtr
  hTtr_cd : ContDiffOn ℝ ∞ Ttr Wtr
  hTtr_bij : ∀ q ∈ Wtr, Function.Bijective (fderiv ℝ Ttr q)
  hTtr_inj : Set.InjOn Ttr Wtr
  hTtr_compat : ∀ q ∈ Wtr, Ttr q ∈ U_nat ∧
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) (Ttr q) =
      (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 (s31cMerTubeChart4D false q)
  hTtr_seam : ∀ v : Euc 2, ‖v‖ ≤ 1 → Ttr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (sub25EP_a J x j, v)
  hTtr_jac : ∀ v : Euc 2, ‖v‖ ≤ 1 →
    let q₀ := euc2ProdToEuc4 (s31cSeamP0, v)
    (∀ dv : Euc 2, fderiv ℝ Ttr q₀ (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv)) ∧
    Function.Bijective (s31cSeamBlockU Ttr q₀) ∧
    inner ℝ (s31cSeamBlockU Ttr q₀ (WithLp.toLp 2 ![0, 1])) (sub25EP_z J x j).1 = 0 ∧
    0 < inner ℝ (s31cSeamBlockU Ttr q₀ (WithLp.toLp 2 ![1, 0])) (sub25EP_z J x j).1
  Est : Cdx25B2SeamEstimateData Ttr Wtr s31cSeamP0 (sub25EP_a J x j)
  δ_u : ℝ
  ε_u : ℝ
  c_Au : ℝ
  c_out : ℝ
  M_Tu : ℝ
  hδu0 : 0 < δ_u
  hδu_le : δ_u ≤ 1 / 16
  hεu0 : 0 < ε_u
  hεu_le : ε_u ≤ 1 / 16
  hcAu0 : 0 < c_Au
  hcout0 : 0 < c_out
  hMTu1 : 1 ≤ M_Tu
  hBox_u_Wtr : s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) ⊆ Wtr
  hBd_u : ∀ q ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ‖fderiv ℝ Ttr q‖ ≤ M_Tu
  hLip_u : ∀ q₁ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ q₂ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u),
    ‖fderiv ℝ Ttr q₁ - fderiv ℝ Ttr q₂‖ ≤ M_Tu * ‖q₁ - q₂‖
  hAT_low_u : ∀ q ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ h : Euc 2, c_Au * ‖h‖ ≤ ‖s31cSeamAT Ttr q h‖
  hOut_u : ∀ v : Euc 2, ‖v‖ ≤ 1 →
    c_out ≤ inner ℝ (s31cSeamAT Ttr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) (sub25EP_z J x j).1
  δ_near : ℝ
  ε_near : ℝ
  hδnear0 : 0 < δ_near
  hδnear_le_u : δ_near ≤ δ_u
  hδnear_le_est : δ_near ≤ Est.δ₀ / 2
  hδnear_le_cA : δ_near ≤ c_Au / (2 * M_Tu)
  hδnear_lt_two : δ_near < s31cMerTubeSeamAlpha - 2
  hεnear0 : 0 < ε_near
  hεnear_le_u : ε_near ≤ ε_u
  hεnear_le_est : ε_near ≤ Est.ε₀ / 2
  hInward_ret : ∀ (q v : Euc 2), ‖q - s31cSeamP0‖ ≤ δ_near → 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_near →
    q 0 < s31cMerTubeSeamAlpha → |q 1| ≤ (s31cMerTubeSeamAlpha - q 0) / 2 →
    1 < ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v)))‖ ∨
    ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - (S1.C (sub25EP_t J x j).1).u (sub25EP_t J x j).2.1‖ <
      (S1.δ (sub25EP_t J x j).1).1 (sub25EP_t J x j).2.1
  hSeamBox_Vinj : s31cMerTubeChart4D false '' s31cSeamBox s31cSeamP0 δ_near (1 + ε_near) ⊆ J.D.V.V_inj (sub25EP_t J x j)
  d_box : ℝ
  hdbox0 : 0 < d_box
  hdbox_cone : d_box < 1 / (16 * (20 * M_Tu / c_Au ^ 2))
  hBox_U : childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box) ⊆ U_nat
  hBox_Room : (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
    childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box) ⊆ J.Room (sub25EP_t J x j)
  hBox_fixed : Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
    childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box)) (cdx25B2_seamFixedObs J.D.B (sub25EP_t J x j).1 Sph)
  hBox_torCor : Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
    childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box)) (sub25EP_torCor J x j)
  hBox_otherTor : ∀ m : Fin (S1.C (sub25EP_t J x j).1).g, m ≠ (sub25EP_t J x j).2.1 →
    Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box)) ((S1.t (sub25EP_t J x j).1).torusMap m '' modelPuncturedTorus4D)
  hBox_ownAway : Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box))
    ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 '' (modelPuncturedTorus4D \
      s31cMerTubeChart4D false '' {q : Euc4 | ‖euc4FstCLM q - s31cSeamP0‖ < δ_near ∧ ‖euc4SndCLM q‖ < 1 + ε_near}))
  hBox_Moff : Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box))
    ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
      cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_near) (1 / 8) 1 1)
  src : ℝ
  a_exit : Euc 2
  δ_out : ℝ
  R_out : ℝ
  A_base : Cdx25B2RegularAnnulus M
  hsrc0 : 0 < src
  hsrc_box : src < d_box / 2
  hδout0 : 0 < δ_out
  hRout1 : 1 < R_out
  hRout_box : R_out < 1 + d_box / 2
  hRout_eps : R_out < 1 + Est.ε₀ / 2
  hExitBall : Metric.closedBall a_exit δ_out ⊆ Metric.ball (sub25EP_a J x j + src • (sub25EP_z J x j).1) (src / 4)
  hAbase_in : ∀ q : attachingRegion, A_base.F (handleToEuc4 q.1) = Sph.b_punc.map q
  hAbase_out : ∀ q : attachingRegion, A_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))
  hAbase_open_above : A_base.F '' cdx25B_openAnnulus ⊆
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) '' (U_nat ∩ {q | R_out < ‖(euc4ToEuc2Prod q).2‖})
  hAbase_cl_above : A_base.F '' cdx25B_annulus ⊆
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) '' (U_nat ∩ {q | R_out ≤ ‖(euc4ToEuc2Prod q).2‖})
  hAbase_room : A_base.F '' cdx25B_annulus ⊆ J.Room (sub25EP_t J x j) ∪ (Qv.Q.cornerChart (sub25EP_t J x j).1).chart.imgBall
  hAbase_car : Disjoint (A_base.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x)
  hAbase_torCor : Disjoint (A_base.F '' cdx25B_annulus) (sub25EP_torCor J x j)
  hAbase_exact : Disjoint (A_base.F '' cdx25B_annulus)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hAbase_sph : Disjoint (A_base.F '' cdx25B_annulus)
    (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
  hAbase_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A_base.F '' cdx25B_annulus)
  hRoom_meet_cball : (J.Room (sub25EP_t J x j) ∩ (Qv.Q.cornerChart (sub25EP_t J x j).1).chart.imgBall).Nonempty
  d_ex : ℝ
  σ_ex : ℝ
  E_exit : Cdx25B2RegularAnnulus M
  hdex0 : 0 < d_ex
  hdex_le : d_ex ≤ 1 / 16
  hdex_mu : d_ex * J.D.W.old.ε_t0 (sub25EP_p J x j) ≤ J.D.W.old.ε_min_tor (sub25EP_t J x j) / 4
  hσex0 : 0 < σ_ex
  hσex_le : σ_ex ≤ 1
  hσex_tau : σ_ex / 8 ≤ sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 64
  hσex_et1 : J.D.W.old.ε_t1 (sub25EP_p J x j) * (1 + d_ex) * (σ_ex / 8) ≤
    sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 64
  hσex_sq : σ_ex ^ 2 ≤ d_ex
  hEexit_out : ∀ q : attachingRegion,
    E_exit.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((J.D.B.branch x).bB j).map q
  hEexit_in : ∀ q : attachingRegion, E_exit.F (handleToEuc4 q.1) =
    cdxUltra25_widePlanTEnd J.D.W.old (sub25EP_p J x j) (J.D.GN.glued (sub25EP_p J x j)).sgnV1
      (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ_ex • q.1.2.1) 0) torusAntiE0) q.1.1.1
        ((1 + d_ex) • rotAngle2D ((1 / 8 : ℝ) * (σ_ex • q.1.2.1) 1) torusAntiE0))
  hEexit_sub_model : E_exit.F '' cdx25B_annulus ⊆
    (cdxUltra25_widePlanTEnd J.D.W.old (sub25EP_p J x j) (J.D.GN.glued (sub25EP_p J x j)).sgnV1 ∘
      cdxUltra25_meridianExitAnnulusModel d_ex) '' cdx25B_annulus
  hEexit_open_car : Disjoint (E_exit.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs J.D.B x)
  hEexit_exact : Disjoint (E_exit.F '' cdx25B_annulus)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hEexit_sph : Disjoint (E_exit.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing)
  hEexit_Abase : Disjoint (E_exit.F '' cdx25B_annulus) (A_base.F '' cdx25B_annulus)
  hEexit_box : Disjoint (E_exit.F '' cdx25B_annulus)
    ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) '' childBAnnProdBox (sub25EP_a J x j) d_box (1 + d_box))
  hEexit_small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E_exit.F '' cdx25B_annulus)

end JointEndpointsDef

end Poincare4DModern.Core
