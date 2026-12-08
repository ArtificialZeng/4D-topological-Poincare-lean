import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_51C_FullTorusCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C2_NativeSeamCrossing4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C3_OwnTorusSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_86_CommonSeamEstimates4D

/-! Per-puncture seam preparation, upgraded corridor-avoiding dual sphere, and
forward-cone native seam box (`Cdx25B2_53B1_SeamPrepAndBox4D`):
bundles the acyclic geometric setup before building `A_base`, `C_seam`, `T_tor`, and `E_exit'`:
1. Constructs `Sph_0` avoiding `bodyEnv ∪ L_vert ∪ L_horiz ∪ L_far`, extracts `U_nat`, `(W, T, Est)`,
   `(κ_sec, hTay)`, and `δ_sec`;
2. Shrinks `e_foot` so `K_reg3` avoids BOTH `Set.range Sph_0` and `cdx25B_turnArrival Sph_0`,
   upgrading `Sph_0` to `Sph_big` avoiding `bodyEnv ∪ Z_cor_closed` on the SAME `U_nat`;
3. Produces `d_box` (clearing `seamFixedObs`, `Z_cor_closed`, sibling handles `i ≠ t.2.1`, and
   own torus on the positive forward cone), `e_sph`, `Q₂`, `(ell, e_cap)`, and `e_master_cap`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Bundled pre-bridge geometric data on puncture `(x, j)` of the jointly reserved body `D`. -/
structure Cdx25B2PerPuncturePrep
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) where
  δ_sec : ℝ
  e_foot : ℝ
  hδsec0 : 0 < δ_sec
  hδsec_le : δ_sec ≤ 1 / 2
  hefoot0 : 0 < e_foot
  hefoot_le : e_foot ≤ 1 / 32
  Z_cor : Set M
  hZcor_eq :
    let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let τm := sub25ChildAGlue_tauMin Sel y
    let μ := D.W.old.ε_min_tor t
    Z_cor = ((cdxUltra25_selectedDescentReserve D.W p τm ∪ cdx25B2_horizReserve S1 t τm μ) ∪
      cdx25B2_farReserve S1 t μ) ∪
      ((S1.t t.1).torusMap t.2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot))
  hZcor_cl : IsClosed Z_cor
  hZcor_ret : ∀ l : Qv.Q.S.κ, Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l)
  hZcor_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hR3_Vinj :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ D.V.V_inj t
  hR3_Rm :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    (S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ Room t
  hR3_body :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    Disjoint ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot))
      (⋃ y, (D.B.branch y).bodyEnv)
  hR3_fix :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    Disjoint ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  Sph_big : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
    ((⋃ y, (D.B.branch y).bodyEnv) ∪ Z_cor)
    (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1
  U_nat : Set Euc4
  hUnat_open : IsOpen U_nat
  hUnat_sub :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph_big.ε_punc) ⊆ U_nat
  hUnat_cd :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base t.1).F (S1.ρ t.1)) U_nat
  hUnat_bij :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    ∀ q ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) q) ∘ (S1.B.base t.1).F (S1.ρ t.1)) q)
  hUnat_inj :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U_nat
  W_seam : Set Euc4
  T_seam : Euc4 → Euc4
  hW_open : IsOpen W_seam
  hT_cd : ContDiffOn ℝ ∞ T_seam W_seam
  hT_inj : InjOn T_seam W_seam
  hCompat :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    ∀ q ∈ W_seam, T_seam q ∈ U_nat ∧
      (S1.B.base t.1).F (S1.ρ t.1) (T_seam q) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q)
  Est :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    Cdx25B2SeamEstimateData T_seam W_seam (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) a
  κ_sec : ℝ
  hκ0 : 0 < κ_sec
  hκ_ge :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    ∀ v : Euc 2, ‖v‖ ≤ 1 →
      κ_sec ≤ inner ℝ (s31cSeamBlockU T_seam
        (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![1, 0])) z_s.1
  hTay :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    ∀ q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) Est.δ₀,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
        let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
        let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
        let err := Est.M_T * (‖q - p₀‖ ^ 2 + ‖q - p₀‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
        ‖v₀‖ ≤ 1 ∧
        |inner ℝ (euc4FstCLM (T_seam (euc2ProdToEuc4 (q, v))) - a) z_s.1 -
          (q - p₀) 0 * inner ℝ (s31cSeamBlockU T_seam (euc2ProdToEuc4 (p₀, v₀))
            (WithLp.toLp 2 ![1, 0])) z_s.1| ≤ err
  hδsec_Est : δ_sec ≤ Est.δ₀ / 2
  hδsec_small :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * δ_sec ≤ κ_sec / 4
  d_box : ℝ
  hdbox0 : 0 < d_box
  hBox_sub_Unat :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box)) ⊆ U_nat
  hBox_Rm :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    (S1.B.base t.1).F (S1.ρ t.1) ''
      (euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box))) ⊆ Room t
  hBox_fixed :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    Disjoint ((S1.B.base t.1).F (S1.ρ t.1) ''
      (euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box))))
      (cdx25B2_seamFixedObs D.B t.1 (cdx25B2_sphereV2_mono_body subset_union_left Sph_big) ∪ Z_cor ∪
        (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D))
  hBox_ownTor :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    let c_cone : ℝ := min (1 / 2) (3 * κ_sec / (16 * Est.M_T)) / 2
    ∀ q ∈ euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box)),
      0 < inner ℝ (euc4FstCLM q - a) z_s.1 →
      c_cone * ‖euc4FstCLM q - a‖ ≤ inner ℝ (euc4FstCLM q - a) z_s.1 →
      (S1.B.base t.1).F (S1.ρ t.1) q ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  e_sph : ℝ
  hesph0 : 0 < e_sph
  hReg12_margin :
    let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    ∀ {e ell α ψ : ℝ} {v : Euc 2}, 0 < e → e ≤ min e_foot e_sph → 0 < ell → ell ≤ 1 / 8 →
      ‖v‖ ≤ 1 + 2 * e →
      (WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∨
        (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha ∧ |ψ| ≤ 1 / 8)) →
      let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
      z ∈ D.V.V_inj t ∧ (S1.t t.1).torusMap t.2.1 z ∈ Room t ∧
      (S1.t t.1).torusMap t.2.1 z ∉ (⋃ y, (D.B.branch y).bodyEnv) ∧
      (S1.t t.1).torusMap t.2.1 z ∉ cdx25B2_fixedShellObsNoOwnBase sep t.1 t.2.1 ∧
      (S1.t t.1).torusMap t.2.1 z ∉ Set.range Sph_big.D_sph.disc.framing

/-- Constructs the complete acyclic pre-bridge geometric preparation `Cdx25B2PerPuncturePrep`
for any puncture `(x, j)` on the jointly reserved body `D`. -/
theorem cdx25B2_build_perPuncture_prep
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hJ : Cdx25B2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) :
    Nonempty (Cdx25B2PerPuncturePrep D Room x j) := by
  classical
  let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := D.W.old.ε_min_tor t
  let L_vert := cdxUltra25_selectedDescentReserve D.W p τm
  let L_horiz := cdx25B2_horizReserve S1 t τm μ
  let L_far := cdx25B2_farReserve S1 t μ
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let F_tor := (S1.t t.1).torusMap t.2.1
  let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  have hzs1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  obtain ⟨_, _, _, _, hLv_cpt, hLh_cpt, hLf_cpt, _, _, _, _, _, _, _, _, _,
      _, _, _, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex, _⟩ := hJ.2.2.2 p
  -- Step 1: Preliminary dual sphere `Sph_0` avoiding `bodyEnv ∪ L_vert ∪ L_horiz ∪ L_far`
  let Z_cor0 : Set M := (L_vert ∪ L_horiz) ∪ L_far
  have hZcor0_cl : IsClosed Z_cor0 := (hLv_cpt.isClosed.union hLh_cpt.isClosed).union hLf_cpt.isClosed
  have hZcor0_ret (l : Qv.Q.S.κ) : Disjoint Z_cor0 (S1.B.swarmRetainedBase S1.ρ l) := by
    have hRet_st : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ m, (S1.T m).stage.toThickened.thickening :=
      fun _ h => mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩
    exact ((hLv_st.mono_right hRet_st).union_left (hLh_st.mono_right hRet_st)).union_left (hLf_ret l)
  have hZcor0_ex (m : Qv.Q.S.κ) : Disjoint Z_cor0 (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    ((hLv_ex m).union_left (hLh_ex m)).union_left (hLf_ex m)
  have hBody_ex (m : Qv.Q.S.κ) :
      Disjoint (⋃ u, (D.B.branch u).bodyEnv) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_left.mpr fun u => ((D.B.branch u).hBody_clear_MA1_exact m).mono_right subset_union_right
  obtain ⟨own, hOwn⟩ := hClear.1.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear.1 m l hml
  obtain ⟨Sph_0⟩ := cdx25B2_dualSpherePieceV2 η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep
    ((⋃ u, (D.B.branch u).bodyEnv) ∪ Z_cor0) (D.B.hBody_union_cl.union hZcor0_cl)
    (fun m => (hBody_ex m).union_left (hZcor0_ex m))
    (fun l => (cdx25B_wide_body_clear_retained D.B l).union_left (hZcor0_ret l)) t.1
  -- Step 2: Native chart `U_nat`, seam transition `(W, T, Est)`, `κ_sec`, `δ_sec`
  obtain ⟨U_nat, hUnat_open, hUnat_sub, hUnat_cd, hUnat_bij, hUnat_inj⟩ :=
    cdx25B_native_chart_of_sphere Sph_0
  have hRet1_Unat : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_0.hε_pos])))).trans hUnat_sub
  obtain ⟨W_seam, T_seam, δ₀, ε₀, c_A, M_T, M_st, hW_open, _, hT_cd, _, hT_inj, hCompat, hSeam, hJac,
      hδ0, hε0, hεle, hcA, hMT, hMst, hStDeriv, hBoxW, hEstW, hTaylorW⟩ :=
    cdx25B_common_seam_transition_estimates (S1 := S1) t.1 t.2.1 false hUnat_open hRet1_Unat
  let Est : Cdx25B2SeamEstimateData T_seam W_seam p₀ a := {
    δ₀ := δ₀, ε₀ := ε₀, c_A := c_A, M_T := M_T, M_st := M_st,
    hδ := hδ0, hε := hε0, hεle := hεle, hc := hcA, hM := hMT, hS := hMst,
    hSbound := hStDeriv, hBox := hBoxW, hBlock := hEstW, hTaylor := hTaylorW }
  have hSeamDeriv : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T_seam (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![0, 1])) z_s.1 = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T_seam (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![1, 0])) z_s.1 :=
    fun v hv => ⟨(hJac v hv).2.2.1, (hJac v hv).2.2.2⟩
  obtain ⟨κ_sec, hκ0, hκ_ge, hTay⟩ :=
    cdx25B2_seam_kappa_and_taylor T_seam hW_open p₀ a z_s.1 hzs1 hT_cd Est hSeamDeriv
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  let δ_sec : ℝ := min (1 / 2) (min (Est.δ₀ / 2)
    (κ_sec / (4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1))))
  have hδsec0 : 0 < δ_sec := lt_min (by norm_num) (lt_min (half_pos Est.hδ) (by positivity))
  have hδsec_le : δ_sec ≤ 1 / 2 := min_le_left _ _
  have hδsec_Est : δ_sec ≤ Est.δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδsec_small : (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * δ_sec ≤ κ_sec / 4 := by
    have hD : 0 < 4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1 := by positivity
    have h1 : δ_sec ≤ κ_sec / (4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hD.le
    have hEq : (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) *
        (κ_sec / (4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1))) = κ_sec / 4 := by
      field_simp [hD.ne']
    linarith
  -- Step 3: Seam-foot margin & shrinking `e_foot` against `Set.range Sph_0 ∪ K_arr_cl`
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv := subset_union_right
  obtain ⟨e_foot0, hefoot0_pos, hefoot0_32, _, hR30_Vinj, hR30_Rm, hR30_body, hR30_ret, hR30_fix, hR30_ex, hReg12_0⟩ :=
    cdx25B2_seamFoot_clear_margin hFull hCr hClear.1.1 D Room hJ p hδsec0 hδsec_le
  let F_str := F_base ∘ Sph_0.Φ_str.toEquiv
  let K_arr_dom : Set Euc4 := euc2ProdToEuc4 ''
    (Metric.closedBall Sph_0.x_hit.1 Sph_0.ρ_punc ×ˢ {v : Euc 2 | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + Sph_0.ε_punc})
  obtain ⟨V_str, hVstr_open, hVstr_sub, hVstr_cd, _, _⟩ := Sph_0.hFstr_open_dom
  have hKarr_sub_Vstr : K_arr_dom ⊆ V_str := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩
    have hsb := Sph_0.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph_0.hρ_lt_box, Sph_0.hρ_pos]) hu)
    exact hVstr_sub ⟨(u, v), ⟨⟨hsb.1.le, fun l => (hsb.2 l).le⟩,
      mem_closedBall_zero_iff.mpr (by linarith [Sph_0.hε_pos])⟩, rfl⟩
  have hKarr_cpt : IsCompact (F_str '' K_arr_dom) := by
    have hv_cpt : IsCompact {v : Euc 2 | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + Sph_0.ε_punc} :=
      (isCompact_closedBall (0 : Euc 2) (1 + Sph_0.ε_punc)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun v hv => mem_closedBall_zero_iff.mpr hv.2)
    exact (((isCompact_closedBall _ _).prod hv_cpt).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hVstr_cd.continuousOn.mono hKarr_sub_Vstr)
  let K_sph_arr : Set M := Set.range Sph_0.D_sph.disc.framing ∪ F_str '' K_arr_dom
  have hKsa_cl : IsClosed K_sph_arr :=
    (isCompact_range Sph_0.D_sph.disc.framing.continuous).isClosed.union hKarr_cpt.isClosed
  let K0_r3 : Set Euc4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 0 1
  let U_sa : Set Euc4 := (S1.t t.1).torusOpenDom t.2.1 ∩ F_tor ⁻¹' K_sph_arrᶜ
  have hUsa_open : IsOpen U_sa :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1) hKsa_cl.isOpen_compl
  have hK0_sa : K0_r3 ⊆ U_sa := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hpt := cdx25B2_torusPt_mem_seamFoot h1 (by linarith) h3 h5
    have hStage : F_tor (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) ∈
        (S1.T t.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, _, hpt.1.1, rfl⟩)
    refine ⟨(S1.t t.1).htor_dom t.2.1 hpt.1.1, ?_⟩
    rintro (hFr | ⟨_, ⟨⟨u, w⟩, ⟨hu, hw1, hw2⟩, rfl⟩, hEq⟩)
    · exact Set.disjoint_left.mp (Sph_0.hFraming_disj_stage1 t.1) hFr hStage
    · by_cases hgt : 1 < ‖w‖
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs
          ⟨_, ⟨(u, w), ⟨hu, hgt, hw2⟩, rfl⟩, hEq⟩
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hStage⟩)))))
      · have hle1 : ‖w‖ ≤ 1 := le_of_not_gt hgt
        have hsb := Sph_0.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph_0.hρ_lt_box, Sph_0.hρ_pos]) hu)
        have hImgRet := cdx25B_straightening_image_retained Sph_0.toS31CSub25PuncturedDualSphere
        have hm : Sph_0.Φ_str.toEquiv (euc2ProdToEuc4 (u, w)) ∈
            euc2ProdToEuc4 '' ({u' : Euc 2 | ‖u'‖ ≤ 1 ∧ ∀ l, (S1.δ t.1).1 l ≤ ‖u' - (S1.C t.1).u l‖} ×ˢ ClosedD2) := by
          rw [← hImgRet]
          exact ⟨_, ⟨(u, w), ⟨⟨hsb.1.le, fun l => (hsb.2 l).le⟩, mem_closedBall_zero_iff.mpr hle1⟩, rfl⟩, rfl⟩
        rcases hm with ⟨⟨u', w'⟩, ⟨hu', hw'⟩, hEq2⟩
        let ph : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'.1⟩, ⟨w', hw'⟩)
        have hInRet : F_tor (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) ∈
            S1.B.swarmRetainedBase S1.ρ t.1 := by
          rw [← hEq]; exact ⟨handleToEuc4 ph, ⟨ph, hu'.2, rfl⟩, congrArg F_base hEq2⟩
        let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 t.1 t.2.1
          (hpt.2 (by linarith)) ⟨v, mem_closedBall_zero_iff.mpr h5⟩ hInRet
  obtain ⟨a_sa, hasa0, hasa_sub⟩ :=
    (cdx25B2_torusBox4D_compact 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 0 1).exists_thickening_subset_open
      hUsa_open hK0_sa
  let e_foot : ℝ := min e_foot0 (a_sa / 2)
  have hefoot0 : 0 < e_foot := lt_min hefoot0_pos (half_pos hasa0)
  have hefoot_le0 : e_foot ≤ e_foot0 := min_le_left _ _
  have hefoot_sa : e_foot < a_sa := by have := min_le_right e_foot0 (a_sa / 2); linarith
  have hBox_mono : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot0) := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, h4, by linarith, rfl⟩
  let K_reg3 : Set M := F_tor '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot)
  have hR3_Vinj : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ D.V.V_inj t :=
    hBox_mono.trans hR30_Vinj
  have hR3_cpt : IsCompact K_reg3 := (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hR3_Vinj.trans (D.V.hVinj_dom t)))
  have hR3_sa : Disjoint K_reg3 K_sph_arr := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) hefoot0.le h5
    exact (hasa_sub (Metric.mem_thickening_iff.mpr
      ⟨_, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v₀, h1, h2, h3, norm_nonneg v₀, hv₀, rfl⟩,
        hDist.trans_lt hefoot_sa⟩)).2 hmem
  -- Step 4: Upgrade `Sph_0` to `Sph_big` avoiding `bodyEnv ∪ Z_cor` on the EXACT SAME `U_nat`
  let Z_cor : Set M := Z_cor0 ∪ K_reg3
  have hZcor_cl : IsClosed Z_cor := hZcor0_cl.union hR3_cpt.isClosed
  have hKreg3_sub0 : K_reg3 ⊆ F_tor '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot0) :=
    Set.image_mono hBox_mono
  let Sph_big : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep ((⋃ u, (D.B.branch u).bodyEnv) ∪ Z_cor) t.1 := {
    toS31CSub25PuncturedDualSphere := {
      Sph_0.toS31CSub25PuncturedDualSphere with
      hFraming_disj_body := by
        have h1 : Disjoint (Set.range Sph_0.D_sph.disc.framing) ((⋃ u, (D.B.branch u).bodyEnv) ∪ Z_cor0) :=
          Sph_0.hFraming_disj_body
        have h2 : Disjoint (Set.range Sph_0.D_sph.disc.framing) K_reg3 :=
          hR3_sa.symm.mono_left subset_union_left
        exact (h1.union_right h2).mono_right (by rintro _ (h | (h | h)); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h) }
    hCollar_inj := Sph_0.hCollar_inj
    hCore_half_disj := Sph_0.hCore_half_disj
    hArr_sub_cball := Sph_0.hArr_sub_cball
    hArr_disj_obs := by
      have hArr_sub_cl : F_str '' (euc2ProdToEuc4 '' (Metric.closedBall Sph_0.x_hit.1 Sph_0.ρ_punc ×ˢ
          {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + Sph_0.ε_punc})) ⊆ F_str '' K_arr_dom :=
        Set.image_mono (Set.image_mono (Set.prod_mono Subset.rfl fun v hv => ⟨hv.1.le, hv.2⟩))
      have hDisjK : Disjoint (F_str '' (euc2ProdToEuc4 '' (Metric.closedBall Sph_0.x_hit.1 Sph_0.ρ_punc ×ˢ
          {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + Sph_0.ε_punc}))) K_reg3 :=
        hR3_sa.symm.mono_left (hArr_sub_cl.trans subset_union_right)
      rw [Set.disjoint_left]
      intro pt hpt hObs
      rcases hObs with (((((h1 | (hB | (hC0 | hR3))) | h3) | h4) | h5) | h6)
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hB))))))
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hC0))))))
      · exact Set.disjoint_left.mp hDisjK hpt hR3
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inl (Or.inl (Or.inr h3))))
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inl (Or.inr h4)))
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inl (Or.inr h5))
      · exact Set.disjoint_left.mp Sph_0.hArr_disj_obs hpt (Or.inr h6)
    hNeck_avoid_x_hit := Sph_0.hNeck_avoid_x_hit }
  -- Step 5: `e_sph` (clearing `Set.range Sph_big` on Regions 1 & 2) and `d_box` (seam box)
  have hSph_disj_tor : Disjoint (F_tor '' modelPuncturedTorus4D) (Set.range Sph_big.D_sph.disc.framing) :=
    (Sph_0.hFraming_disj_stage1 t.1).symm.mono_left fun _ h =>
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)
  obtain ⟨e_sph, hesph0, hReg12_sph⟩ :=
    cdx25B2_seamFoot_clear_closed D t (isCompact_range Sph_big.D_sph.disc.framing.continuous).isClosed hSph_disj_tor
  let Sph_body := cdx25B2_sphereV2_mono_body subset_union_left Sph_big
  obtain ⟨d_b1, hdb1_0, hdb1_U, hdb1_Rm, hdb1_fix⟩ :=
    cdx25B2_native_seam_clear_box D.B t.1 Sph_body hFull probe hClear.1 t.2.1 z_s
      hUnat_open hRet1_Unat hUnat_cd (hJ.1 t) (hJ.2.1 t)
  let Z_oth : Set M := ⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D
  have hZoth_cl : IsClosed Z_oth := isClosed_iUnion_of_finite fun i =>
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
  let V_box : Set Euc4 := U_nat ∩ F_base ⁻¹' (Z_cor ∪ Z_oth)ᶜ
  have hVbox_open : IsOpen V_box :=
    hUnat_cd.continuousOn.isOpen_inter_preimage hUnat_open (hZcor_cl.union hZoth_cl).isOpen_compl
  have hDisc_Vbox : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V_box := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [show u = a from hu]
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hRetPt := cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s hv1
    refine ⟨hRet1_Unat hRetPt, ?_⟩
    rintro (hZc | hZo)
    · rcases hRetPt with ⟨⟨u', v'⟩, ⟨⟨hu1, huRet⟩, hv'⟩, hEq⟩
      let ph : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu1⟩, ⟨v', hv'⟩)
      have hInRet : F_base (euc2ProdToEuc4 (a, v)) ∈ S1.B.swarmRetainedBase S1.ρ t.1 :=
        ⟨handleToEuc4 ph, ⟨ph, huRet, rfl⟩, congrArg F_base hEq⟩
      exact Set.disjoint_left.mp ((hZcor0_ret t.1).union_left ((hR30_ret t.1).mono_left hKreg3_sub0)) hZc hInRet
    · obtain ⟨⟨i, hi⟩, hInI⟩ := mem_iUnion.mp hZo
      have hW_pt : euc2ProdToEuc4 (p₀, v) ∈ W_seam :=
        Est.hBox ⟨(p₀, v), ⟨mem_closedBall_self (by linarith [Est.hδ]),
          mem_closedBall_zero_iff.mpr (by linarith [Est.hε])⟩, rfl⟩
      have hEqTor : F_base (euc2ProdToEuc4 (a, v)) = F_tor (s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v))) := by
        rw [← hSeam v hv1]; exact (hCompat _ hW_pt).2
      have hMod : s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v)) ∈ modelPuncturedTorus4D := by
        obtain ⟨_, _, hS2, _⟩ := cdx25B2_sin_seamAlpha_gt_eighth
        simpa [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, p₀] using
          (cdx25B2_torusPt_mem_seamFoot (α := s31cMerTubeSeamAlpha) (ψ := 0) (v := v)
            hS2.le le_rfl (by norm_num) hv1).1.1
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hi.symm) ⟨_, hMod, hEqTor.symm⟩ hInI
  obtain ⟨d_b2, hdb2_0, hdb2_sub⟩ := cdx25B2_prod_box_subset_open a hVbox_open hDisc_Vbox
  let c_cone : ℝ := min (1 / 2) (3 * κ_sec / (16 * Est.M_T)) / 2
  have hcc0 : 0 < c_cone := half_pos (lt_min (by norm_num) (by positivity))
  obtain ⟨d_b3, hdb3_0, hdb3_own⟩ := cdx25B2_forward_cone_box_clear_own_torus
    hUnat_open hUnat_cd.continuousOn hUnat_inj ((S1.t t.1).htor_cd t.2.1).continuousOn
    ((S1.t t.1).htor_dom t.2.1) ((S1.t t.1).htor_inj t.2.1) hW_open hT_cd hCompat
    a z_s.1 hzs1 Est hSeam hSeamDeriv hcc0
  let d_box : ℝ := min d_b1 (min d_b2 d_b3)
  have hdbox0 : 0 < d_box := lt_min hdb1_0 (lt_min hdb2_0 hdb3_0)
  have hBox_sub_1 : euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box)) ⊆
      euc2ProdToEuc4 '' (Metric.closedBall a d_b1 ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_b1)) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
      (Metric.closedBall_subset_closedBall (by linarith [min_le_left d_b1 (min d_b2 d_b3)])))
  have hBox_sub_2 : euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box)) ⊆
      euc2ProdToEuc4 '' (Metric.closedBall a d_b2 ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_b2)) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)))
      (Metric.closedBall_subset_closedBall (by linarith [(min_le_right d_b1 (min d_b2 d_b3)).trans (min_le_left _ _)])))
  have hBox_sub_3 : euc2ProdToEuc4 '' (Metric.closedBall a d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_box)) ⊆
      euc2ProdToEuc4 '' (Metric.closedBall a d_b3 ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_b3)) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)))
      (Metric.closedBall_subset_closedBall (by linarith [(min_le_right d_b1 (min d_b2 d_b3)).trans (min_le_right _ _)])))
  exact ⟨{
    δ_sec := δ_sec, e_foot := e_foot, hδsec0 := hδsec0, hδsec_le := hδsec_le,
    hefoot0 := hefoot0, hefoot_le := hefoot_le0.trans hefoot0_32,
    Z_cor := Z_cor, hZcor_eq := rfl, hZcor_cl := hZcor_cl,
    hZcor_ret := fun l => (hZcor0_ret l).union_left ((hR30_ret l).mono_left hKreg3_sub0),
    hZcor_exact := fun m => (hZcor0_ex m).union_left ((hR30_ex m).mono_left hKreg3_sub0),
    hR3_Vinj := hR3_Vinj, hR3_Rm := hKreg3_sub0.trans hR30_Rm,
    hR3_body := hR30_body.mono_left hKreg3_sub0, hR3_fix := hR30_fix.mono_left hKreg3_sub0,
    Sph_big := Sph_big, U_nat := U_nat, hUnat_open := hUnat_open, hUnat_sub := hUnat_sub,
    hUnat_cd := hUnat_cd, hUnat_bij := hUnat_bij, hUnat_inj := hUnat_inj,
    W_seam := W_seam, T_seam := T_seam, hW_open := hW_open, hT_cd := hT_cd, hT_inj := hT_inj,
    hCompat := hCompat, Est := Est, κ_sec := κ_sec, hκ0 := hκ0, hκ_ge := hκ_ge,
    hTay := fun q hq v hv => ⟨(hTay q hq v hv).1, (hTay q hq v hv).2.2⟩,
    hδsec_Est := hδsec_Est, hδsec_small := hδsec_small,
    d_box := d_box, hdbox0 := hdbox0,
    hBox_sub_Unat := hBox_sub_1.trans hdb1_U,
    hBox_Rm := (Set.image_mono hBox_sub_1).trans hdb1_Rm,
    hBox_fixed := by
      refine Disjoint.union_right (Disjoint.union_right (hdb1_fix.mono_left (Set.image_mono hBox_sub_1)) ?_) ?_
      · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ h; exact (hdb2_sub (hBox_sub_2 hq)).2 (Or.inl h)
      · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ h; exact (hdb2_sub (hBox_sub_2 hq)).2 (Or.inr h)
    hBox_ownTor := fun q hq => hdb3_own q (hBox_sub_3 hq) ((hBox_sub_1.trans hdb1_U) hq)
    e_sph := e_sph, hesph0 := hesph0,
    hReg12_margin := fun {e ell α ψ v} he0 he_m hell0 hell8 hv hcase =>
      let h1 := hReg12_0 he0 ((he_m.trans (min_le_left _ _)).trans hefoot_le0) hell0 hell8 hv hcase
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        hReg12_sph he0 (he_m.trans (min_le_right _ _)) hell0 hell8 hv hcase⟩ }⟩

end Pointwise

#print axioms cdx25B2_build_perPuncture_prep

end Poincare4DModern.Core
