import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 01A: Pre-Halving Plan & Explicit `τ`-Slab Spacing
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01A_SlabSepPlanStagesAB4D`)

Packages Stages A and B of the tight global shell plan (`CdxUltra25_35Child_TightGlobalPlan4D`)
into a reusable pre-halving bundle `Sub25ChildAGluePreHalvingData`, while explicitly exposing:
1. The pre-plan target angle step `sub25ChildAGlue_tauMin Sel y := 1 / (64 * (mY y + 1))`, and
2. Exact pairwise ray-angle separation `τ_min y ≤ |τ_p p₁ - τ_p p₂|` for distinct punctures
   `p₁ ≠ p₂` targeting the same branch `y`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Pre-plan positive target `τ`-angle step depending ONLY on `Sel` and the target branch `y`. -/
def sub25ChildAGlue_tauMin
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : ℝ :=
  1 / (64 * (((s2b_inPunc_finite Sel y).toFinset.card : ℝ) + 1))

lemma sub25ChildAGlue_tauMin_bounds
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    0 < sub25ChildAGlue_tauMin Sel y ∧ sub25ChildAGlue_tauMin Sel y ≤ 1 / 64 := by
  have hm_ge : (1 : ℝ) ≤ (((s2b_inPunc_finite Sel y).toFinset.card : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (s2b_inPunc_finite Sel y).toFinset.card]
  refine ⟨by unfold sub25ChildAGlue_tauMin; positivity, ?_⟩
  unfold sub25ChildAGlue_tauMin
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
  linarith only [hm_ge]

/-- Pre-halving data bundle (Stages A & B of `TightGlobalPlan4D`) with explicit `τ_min` identity
and pairwise ray-angle separation `τ_min y ≤ |τ_p p₁ - τ_p p₂|`. -/
structure Sub25ChildAGluePreHalvingData
    {η η_cap η_pre2 η_sep : ControlRadius} (η_tor : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ) where
  tr : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight
  r_lo : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  r_1 : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hr_lo_ge : ∀ y, 1 / 2 ≤ r_lo y
  hr_lo_r1 : ∀ y, r_lo y < r_1 y
  hr_1_lt1 : ∀ y, r_1 y < 1
  hP_lt_rlo : ∀ y, ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y
  hPart_lt_rlo : ∀ p : S2BPuncIdx Sel, ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1
  H_y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → (Euc 2 ≃ₜ Euc 2)
  ε_strip : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hH_cd : ∀ y, ContDiff ℝ ∞ (H_y y)
  hHinv_cd : ∀ y, ContDiff ℝ ∞ (H_y y).symm
  hH_out : ∀ y u, r_1 y ≤ ‖u‖ → H_y y u = u ∧ (H_y y).symm u = u
  hH_lt : ∀ y u, ‖u‖ < r_1 y → ‖H_y y u‖ < r_1 y
  hεstrip : ∀ y, 0 < ε_strip y ∧ ε_strip y ≤ (r_lo y / 2) / 8
  τ_p : S2BPuncIdx Sel → ℝ
  hτp_mem : ∀ p, τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64)
  hτp_ge : ∀ p, sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 ≤ τ_p p
  hτp_sep : ∀ p₁ p₂ : S2BPuncIdx Sel,
    (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    sub25ChildAGlue_tauMin Sel (Sel.partner p₁.1 p₁.2).1 ≤ |τ_p p₁ - τ_p p₂|
  hH_ray : ∀ p, H_y (Sel.partner p.1 p.2).1
    ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) = (Sel.partner p.1 p.2).2.1
  hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
    (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    let y := (Sel.partner p₁.1 p₁.2).1
    ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
      -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
      s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
      s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂
  hRay_off_P : ∀ p (s : Euc 2),
    let y := (Sel.partner p.1 p.2).1;
    -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
    H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
      (Subtype.val '' (Sel.P y : Set ClosedD2))
  R_Ψ : S2BPuncIdx Sel → ℝ
  ε_Ψ : S2BPuncIdx Sel → ℝ
  hRΨ : ∀ p, 0 < R_Ψ p ∧ R_Ψ p ≤ 1
  hεΨ : ∀ p, 0 < ε_Ψ p ∧ ε_Ψ p ≤ ε_strip (Sel.partner p.1 p.2).1
  hUnif_hit : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    ∀ {r_h : ℝ}, r_1 y < r_h → r_h < 1 →
      let U : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ p ∧
        (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_Ψ p)) ((r_h - r_lo y / 2) + ε_Ψ p) ∧
        |(euc4SndCLM z) 1| < ε_Ψ p}
      IsOpen U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4
        ((G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
          (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) ∘
        fun z => (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
          (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) z)) ∧
      Set.InjOn (fun z => (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
        (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) U
  r_H : S2BPuncIdx Sel → ℝ
  r_H_hit : S2BPuncIdx Sel → ℝ
  r_col_hit : S2BPuncIdx Sel → ℝ
  H_start : S2BPuncIdx Sel → (Euc4 → Euc4)
  hrH : ∀ p, 0 < r_H p ∧ r_H p ≤ 1 / 4
  hrH_le_hit : ∀ p, r_H p ≤ r_H_hit p
  hrH_in : ∀ p, ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1
  hrlo_rcol : ∀ p, (r_1 (Sel.partner p.1 p.2).1 + 1) / 2 < r_col_hit p
  hrcol_lt1 : ∀ p, r_col_hit p < 1
  hHs_cd : ∀ p, ContDiffOn ℝ ∞ (H_start p) (Metric.ball (0 : Euc4) (r_H p))
  hHs0 : ∀ p, H_start p 0 = 0
  hHs_bij : ∀ p, Function.Bijective (fderiv ℝ (H_start p) 0)
  hAs_bij : ∀ p, Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (H_start p) 0).comp
    (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ p (u : Euc 2), 0 < ‖u‖ → ‖u‖ < r_H p →
    (euc4ToEuc2Prod (H_start p (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHs_lift : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    ∀ w ∈ Metric.ball (0 : Euc4) (r_H p),
      (‖euc4FstCLM (H_start p w)‖ < R_Ψ p ∧
        (euc4SndCLM (H_start p w)) 0 ∈ Set.Ioo (-(ε_Ψ p)) (((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p) ∧
        |(euc4SndCLM (H_start p w)) 1| < ε_Ψ p) ∧
      (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
        (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM (H_start p w))), euc4FstCLM (H_start p w))) =
        (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + euc4FstCLM w, euc4SndCLM w))
  hRay_W_col : ∀ p r, r ∈ Set.Icc (r_col_hit p) 1 →
    euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0) ∈ (tr (Sel.partner p.1 p.2).1).W_col
  hHitBuilder : ∀ p (ε_max : ℝ), 0 < ε_max →
    let y := (Sel.partner p.1 p.2).1
    let τ_m := sub25ChildAGlue_tauMin Sel y
    ∃ r_hit τ_s φ_s s_s ε_s δ_t : ℝ,
      r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
      |τ_s - τ_p p| < τ_m / 4 ∧ |τ_s| ≤ 1 / 32 ∧
      |φ_s| < min (τ_m / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
      |s_s| < min (τ_m / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧
      0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
      ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
        let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
        S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
        S (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)) ∧
        (∀ w ∈ Metric.ball (0 : Euc4) (r_H_hit p),
          S (torusChordMap w) ∈ (tr y).V_col ∧
          ‖(tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
            min (min (R_Ψ p) (ε_Ψ p)) ((1 - r_1 y) / 2)) ∧
        Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
        (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit p →
          euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
        (∀ r ∈ Set.Icc (r_col_hit p) r_hit,
          (tr y).H (euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0)) ∉
            S '' (swarmFullThickTorus4D ∩
              {z : Euc4 | (r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  r_far_p : S2BPuncIdx Sel → ℝ
  δ_far_p : S2BPuncIdx Sel → ℝ
  hδfar0 : ∀ p, 0 < δ_far_p p
  hFar_spec : ∀ p (u : ClosedD2), r_far_p p ≤ ‖(u : Euc 2)‖ →
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ sgn : Bool,
      |φ| < δ_far_p p → |s| < δ_far_p p → ε_s < δ_far_p p →
      (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V.V_inj t) →
      (G.C y).disc.core u ∉ (S1.t t.1).torusMap t.2.1 ''
        (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' (swarmFullThickTorus4D ∩
          {z : Euc4 | (r_H p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  r_opp_p : S2BPuncIdx Sel → ℝ
  hOpp_spec : ∀ p (u : ClosedD2), r_opp_p p ≤ ‖(u : Euc 2)‖ →
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let τ_m := sub25ChildAGlue_tauMin Sel y
    ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ sgn : Bool,
      τ_m / 2 ≤ τ → ε_t1 ≤ (τ_m / 2) / 4 →
      (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V.V_inj t) →
      (G.C (s2bOppBranch y)).disc.core u ∉ (S1.t t.1).torusMap t.2.1 ''
        (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D)
  r_far_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hr_far_lt : ∀ y, r_far_cap y < 1
  hr_far_W : ∀ y (u : ClosedD2), r_far_cap y ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col
  hr_far_le : ∀ p, r_far_p p ≤ r_far_cap (Sel.partner p.1 p.2).1
  hr_opp_lt : ∀ y, r_opp_cap y < 1
  hr_opp_le : ∀ p, r_opp_p p ≤ r_opp_cap (s2bOppBranch (Sel.partner p.1 p.2).1)
  ε_th : SwarmV5.SwarmStage1ParPunctureIdx S1 → Bool → ℝ
  V_th : SwarmV5.SwarmStage1ParPunctureIdx S1 → Bool → Set Euc4
  hεth0 : ∀ t isB, 0 < ε_th t isB
  hVth_sub : ∀ t isB, V_th t isB ⊆ V.V_inj t
  hTh_spec : ∀ t isB {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
    ∀ sgn : Bool, ε_s < ε_th t isB →
      let S := s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn
      let Gmap := (S1.t t.1).torusMap t.2.1
      IsOpen (swarmParTorusOpenDom ∩ S ⁻¹' V_th t isB) ∧
      swarmFullThickTorus4D ⊆ swarmParTorusOpenDom ∩ S ⁻¹' V_th t isB ∧
      S '' swarmFullThickTorus4D ⊆ V_th t isB ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Gmap ∘ S) (swarmParTorusOpenDom ∩ S ⁻¹' V_th t isB) ∧
      (∀ z ∈ swarmParTorusOpenDom ∩ S ⁻¹' V_th t isB,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Gmap (S z)) ∘ (Gmap ∘ S)) z)) ∧
      Set.InjOn (Gmap ∘ S) swarmFullThickTorus4D ∧
      Disjoint ((Gmap ∘ S) '' swarmFullThickTorus4D) (Gmap '' modelPuncturedTorus4D) ∧
      Disjoint ((Gmap ∘ S) '' swarmFullThickTorus4D)
        (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB) ∧
      HasControlDiameter r η_tor ((Gmap ∘ S) '' swarmFullThickTorus4D)
  δ_col_opp : SwarmV5.SwarmStage1ParPunctureIdx S1 → Bool → ℝ
  hδcol_opp : ∀ t isB,
    let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
    0 < δ_col_opp t isB ∧ δ_col_opp t isB < 1 / 2 ∧
    ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col_opp t isB →
      let q := s2bCollarOutPt (!isB) θ w_in δ_v
      q ∈ (tr y_opp).V_col ∧
      max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
      ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧
      ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
      ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16

theorem sub25ChildAGlue_exists_preHalvingData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) :
    Nonempty (Sub25ChildAGluePreHalvingData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have htr_ex (y : Idx) := s2b_exists_parBranch_collarTransition G V y
  let tr : ∀ y : Idx, S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight :=
    fun y => Classical.choice (htr_ex y)
  let inPuncFin (y : Idx) : Finset (S2BPuncIdx Sel) := (s2b_inPunc_finite Sel y).toFinset
  let mY (y : Idx) : ℕ := (inPuncFin y).card
  let eY (y : Idx) : Fin (mY y) ≃ {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y} :=
    ((inPuncFin y).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inPunc_finite Sel y))
  let ptsY (y : Idx) : Finset ClosedD2 :=
    Sel.P y ∪ (inPuncFin y).image fun p => (Sel.partner p.1 p.2).2
  let maxNormY (y : Idx) : ℝ :=
    if hne : (ptsY y).Nonempty then (ptsY y).sup' hne (fun u => ‖(u : Euc 2)‖) else 0
  have hmaxNorm_lt (y : Idx) : maxNormY y < G.r_col y := by
    dsimp only [maxNormY]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]; intro u hu
      rcases Finset.mem_union.mp hu with huP | huV
      · exact Sel.P_lt_rcol y u huP
      · rcases Finset.mem_image.mp huV with ⟨p, hp, rfl⟩
        have hpy : (Sel.partner p.1 p.2).1 = y := (s2b_inPunc_finite Sel y).mem_toFinset.mp hp
        have hlt := Sel.partner_lt_rcol p.1 p.2; rwa [hpy] at hlt
    · linarith only [(G.hr_col y).1]
  have hnorm_le_max (y : Idx) {u : ClosedD2} (hu : u ∈ ptsY y) : ‖(u : Euc 2)‖ ≤ maxNormY y := by
    dsimp only [maxNormY]
    have hne : (ptsY y).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne]; exact Finset.le_sup' (fun w : ClosedD2 => ‖(w : Euc 2)‖) hu
  let r_lo (y : Idx) : ℝ := (max (1 / 2) (maxNormY y) + 1) / 2
  let r_1 (y : Idx) : ℝ := (r_lo y + 1) / 2
  have hmax_lt1 (y : Idx) : max (1 / 2) (maxNormY y) < 1 :=
    max_lt (by norm_num) ((hmaxNorm_lt y).trans (G.hr_col y).2)
  have hrlo_ge (y : Idx) : 1 / 2 ≤ r_lo y := by dsimp only [r_lo]; linarith only [le_max_left (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_gt_max (y : Idx) : maxNormY y < r_lo y := by dsimp only [r_lo]; linarith only [le_max_right (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_lt1 (y : Idx) : r_lo y < 1 := by dsimp only [r_lo]; linarith only [hmax_lt1 y]
  have hrlo_lt_r1 (y : Idx) : r_lo y < r_1 y := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hr1_lt1 (y : Idx) : r_1 y < 1 := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hP_lt_rlo (y : Idx) : ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y := fun u hu => (hnorm_le_max y (Finset.mem_union_left _ hu)).trans_lt (hrlo_gt_max y)
  have hPart_lt_rlo (p : S2BPuncIdx Sel) : ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1; have hp_in : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    exact (hnorm_le_max y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).trans_lt (hrlo_gt_max y)
  let τ_min (y : Idx) : ℝ := sub25ChildAGlue_tauMin Sel y
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel y
  let τ_fin (y : Idx) (i : Fin (mY y)) : ℝ := ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1))
  have hτfin_sep (y : Idx) {i j : Fin (mY y)} (hne : i ≠ j) :
      τ_min y ≤ |τ_fin y i - τ_fin y j| := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hdiff : τ_fin y i - τ_fin y j = ((i.1 : ℝ) - (j.1 : ℝ)) / (64 * ((mY y : ℝ) + 1)) := by
      dsimp only [τ_fin]; ring
    rw [hdiff, abs_div, abs_of_pos hden]
    have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith only [hle])]; linarith only [hle]
      · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith only [hle])]; linarith only [hle]
    exact div_le_div_of_nonneg_right h1 hden.le
  have hτfin_inj (y : Idx) : Function.Injective (τ_fin y) := fun i j hEq => by
    by_contra hne
    have hsep := hτfin_sep y hne
    rw [hEq, sub_self, abs_zero] at hsep
    linarith only [hsep, (hτmin y).1]
  have hτfin_mem (y : Idx) (i : Fin (mY y)) : τ_fin y i ∈ Set.Ioc (0 : ℝ) (1 / 64) := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_le : (i.1 : ℝ) + 1 ≤ (mY y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨by dsimp only [τ_fin]; positivity, ?_⟩
    dsimp only [τ_fin]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]; linarith only [hi_le]
  have hτfin_ge (y : Idx) (i : Fin (mY y)) : τ_min y ≤ τ_fin y i := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    exact div_le_div_of_nonneg_right hi_ge hden.le
  have hStrip_ex (y : Idx) := s2b_exists_multi_ray_strips_2d
    (hrlo_ge y) (hrlo_lt_r1 y) (hr1_lt1 y)
    (v := fun i : Fin (mY y) => ((Sel.partner (eY y i).1.1 (eY y i).1.2).2 : Euc 2))
    (fun i j hEq => (eY y).injective (Subtype.ext (s2b_partner_snd_inj Sel
      (Prod.ext ((eY y i).2.trans (eY y j).2.symm) (Subtype.ext hEq)))))
    (fun i => by
      rw [mem_ball_zero_iff]
      have hlt := hPart_lt_rlo (eY y i).1; rwa [(eY y i).2] at hlt)
    ((Sel.P y).finite_toSet.image Subtype.val)
    (fun z ⟨u, hu, hzu⟩ => by rw [← hzu, mem_ball_zero_iff]; exact hP_lt_rlo y u hu)
    (fun i ⟨u, hu, huEq⟩ => by
      have hnot := Sel.partner_not_P (eY y i).1.1 (eY y i).1.2
      rw [(eY y i).2] at hnot
      exact hnot (Subtype.ext huEq ▸ hu))
    (τ_fin y) (hτfin_inj y) (hτfin_mem y)
  choose H_y ε_strip hH_cd hHinv_cd hH_out hH_lt hH_ray_fin hεstrip0 hεstrip_le hRay_pw_fin hRay_off_fin
    using hStrip_ex
  let idxY (p : S2BPuncIdx Sel) : Fin (mY (Sel.partner p.1 p.2).1) :=
    (eY (Sel.partner p.1 p.2).1).symm ⟨p, rfl⟩
  have hidxY_eq (p : S2BPuncIdx Sel) : (eY (Sel.partner p.1 p.2).1 (idxY p)).1 = p :=
    congrArg Subtype.val ((eY (Sel.partner p.1 p.2).1).apply_symm_apply ⟨p, rfl⟩)
  let τ_p (p : S2BPuncIdx Sel) : ℝ := τ_fin (Sel.partner p.1 p.2).1 (idxY p)
  have hτ_eq_any {p : S2BPuncIdx Sel} {y : Idx} (hy : (Sel.partner p.1 p.2).1 = y) :
      τ_p p = τ_fin y ((eY y).symm ⟨p, hy⟩) := by
    subst hy; rfl
  have hτp_sep : ∀ p₁ p₂ : S2BPuncIdx Sel,
      (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      τ_min (Sel.partner p₁.1 p₁.2).1 ≤ |τ_p p₁ - τ_p p₂| := by
    intro p₁ p₂ hy hne
    set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩
    let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eY y k).1) h
      simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]
    exact hτfin_sep y hi_ne
  have hH_ray (p : S2BPuncIdx Sel) :
      H_y (Sel.partner p.1 p.2).1 ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) =
        (Sel.partner p.1 p.2).2.1 := by
    dsimp only [τ_p]
    have h1 := hH_ray_fin (Sel.partner p.1 p.2).1 (idxY p)
    dsimp only at h1; rw [h1, hidxY_eq p]
  have hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
      (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      let y := (Sel.partner p₁.1 p₁.2).1
      ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
        -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂ := by
    intro p₁ p₂ hy hne
    set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩
    let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eY y k).1) h
      simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]
    exact hRay_pw_fin y i₁ i₂ hi_ne
  have hRay_off_P : ∀ p (s : Euc 2),
      let y := (Sel.partner p.1 p.2).1;
      -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
      H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
        (Subtype.val '' (Sel.P y : Set ClosedD2)) := fun p s hs0 hs1 =>
    hRay_off_fin (Sel.partner p.1 p.2).1 (idxY p) s hs0 hs1
  have hθp_n (p : S2BPuncIdx Sel) : ‖rotAngle2D (τ_p p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hUnif_ex (p : S2BPuncIdx Sel) :=
    s2b_exists_cap_uniform_strip_params (G.C (Sel.partner p.1 p.2).1)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1] : 0 < r_lo (Sel.partner p.1 p.2).1 / 2)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1, hrlo_lt_r1 (Sel.partner p.1 p.2).1] :
        r_lo (Sel.partner p.1 p.2).1 / 2 < r_1 (Sel.partner p.1 p.2).1)
      (hr1_lt1 (Sel.partner p.1 p.2).1) (hεstrip0 (Sel.partner p.1 p.2).1)
      (hεstrip_le (Sel.partner p.1 p.2).1) (hθp_n p)
      (H_y (Sel.partner p.1 p.2).1) (hH_cd (Sel.partner p.1 p.2).1)
      (hHinv_cd (Sel.partner p.1 p.2).1) (hH_out (Sel.partner p.1 p.2).1)
      (hH_lt (Sel.partner p.1 p.2).1)
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        set y := (Sel.partner p.1 p.2).1
        have hnotP : ∀ x : ClosedD2,
            (x.1 ∈ H_y y '' (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) ''
              {s : Euc 2 | s 0 ∈ Set.Icc (-(ε_strip y)) (1 - r_lo y / 2) ∧ |s 1| ≤ ε_strip y}) ∨
              r_1 y ≤ ‖x.1‖) → x ∉ Sel.P y := by
          intro x hx hmem
          rcases hx with ⟨_, ⟨s, hs, rfl⟩, hxEq⟩ | hr1x
          · exact hRay_off_P p s hs.1.1 hs.2 ⟨x, hmem, hxEq.symm⟩
          · linarith only [hP_lt_rlo y x hmem, hrlo_lt_r1 y, hr1x]
        by_contra hne
        exact Sel.self_inj_off_P y x₁ x₂ (hnotP x₁ hx₁) (hnotP x₂ hx₂) hne hEq)
  choose R_Ψ ε_Ψ hRΨ0 hRΨ1 hεΨ0 hεΨ_le _hΨ_cd hUnif_hit using hUnif_ex
  have hStart_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let Φ_p : Euc 2 ≃ₜ Euc 2 := (s2bRayAff (r_lo y / 2) (hθp_n p)).trans (H_y y)
    let hmid_gt : r_1 y < (r_1 y + 1) / 2 := by linarith only [hr1_lt1 y]
    let hmid_lt : (r_1 y + 1) / 2 < 1 := by linarith only [hr1_lt1 y]
    let hU0 := hUnif_hit p hmid_gt hmid_lt
    s2b_exists_start_transition_4d (G.C p.1) (G.C y) (Sel.partner_hit p.1 p.2)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact Sel.partner_hit p.1 p.2)).mp
        (Sel.partner_transv p.1 p.2))
      Φ_p ((hH_cd y).comp (contDiff_s2bRayAffFun _ _))
      ((contDiff_s2bRayAffInv _ _).comp (hHinv_cd y))
      (by
        change H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) 0) = _
        have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [h0, s2bRayAffFun_axis, add_zero]; exact hH_ray p)
      hU0.1
      (by
        refine ⟨by rw [map_zero, norm_zero]; exact hRΨ0 p, ⟨?_, ?_⟩, ?_⟩
        · rw [map_zero]; change -(ε_Ψ p) < 0; linarith only [hεΨ0 p]
        · rw [map_zero]; change (0 : ℝ) < ((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p
          linarith only [hrlo_ge y, hrlo_lt_r1 y, hmid_gt, hεΨ0 p]
        · rw [map_zero]; simp [hεΨ0 p])
      hU0.2.1 hU0.2.2
  choose r_Hs H_start hrHs0 hHs_cd_raw hHs0 hHs_bij hAs_bij hHs_axis_raw hHs_lift_raw using hStart_ex
  have hHit_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_exists_collar_hit (tr y)
      (by rw [abs_of_pos (hτfin_mem y (idxY p)).1]; linarith only [(hτfin_mem y (idxY p)).2] : |τ_p p| < 1 / 32)
      (lt_min (lt_min (hRΨ0 p) (hεΨ0 p)) (by linarith only [hr1_lt1 y] : 0 < (1 - r_1 y) / 2))
      (by linarith only [(hτmin y).1] : 0 < τ_min y / 4)
      (by linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y] : 1 / 2 ≤ (r_1 y + 1) / 2)
      (by linarith only [hr1_lt1 y] : (r_1 y + 1) / 2 < 1)
  choose r_H_hit r_col_hit hrHh0 hrHh_le hrlo_rcol hrcol_lt1 hRay_W_col hHitBuilder using hHit_ex
  let r_H (p : S2BPuncIdx Sel) : ℝ := min (min (r_Hs p) (r_H_hit p)) ((1 - ‖(p.2.1 : Euc 2)‖) / 2)
  have hrH0 (p : S2BPuncIdx Sel) : 0 < r_H p :=
    lt_min (lt_min (hrHs0 p) (hrHh0 p)) (by
      have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
      linarith only [h1])
  have hrH_le (p : S2BPuncIdx Sel) : r_H p ≤ 1 / 4 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (hrHh_le p)
  have hrH_in (p : S2BPuncIdx Sel) : ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1 := by
    have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    have h2 : r_H p ≤ (1 - ‖(p.2.1 : Euc 2)‖) / 2 := min_le_right _ _
    linarith only [h1, h2]
  have hFar_ex (p : S2BPuncIdx Sel) :=
    s2b_cap_core_disj_shell_far (V.hVinj_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (tr (Sel.partner p.1 p.2).1) (hrH0 p)
  choose r_far_p δ_far_p _hrf_ge hrf_lt1 hδfar0 hFar_spec using hFar_ex
  have hOpp_ex_y (y : Idx) :
      ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
        ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ →
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
            τ_min y / 2 ≤ τ → ε_t1 ≤ (τ_min y / 2) / 4 →
            (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆
              V.V_inj (s2bParBranchTorusIdx y)) →
            (G.C (s2bOppBranch y)).disc.core u ∉
              (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1 ''
                (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inr j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).2])
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inl j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).2])
  choose r_opp_p _hro_ge hro_lt1 hOpp_spec using fun p : S2BPuncIdx Sel => hOpp_ex_y (Sel.partner p.1 p.2).1
  have hrW_ex (y : Idx) : ∃ r_W : ℝ, 1 / 2 ≤ r_W ∧ r_W < 1 ∧
      ∀ u : ClosedD2, r_W ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open (tr y).hW_open (tr y).hAtt_sub
    refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun u hu => ?_⟩
    have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
    have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
    have hθ : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    apply hδ
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, 0),
      ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ],
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (θ, 0) = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
    rw [hnm]; linarith only [(le_max_right _ _).trans hu, hδ0]
  choose r_W _hrW_ge hrW_lt1 hrW_mem using hrW_ex
  let r_far_cap (y : Idx) : ℝ := if hne : (inPuncFin y).Nonempty then max (r_W y) ((inPuncFin y).sup' hne r_far_p) else r_W y
  have hrfar_lt (y : Idx) : r_far_cap y < 1 := by
    dsimp only [r_far_cap]; split_ifs with hne
    · exact max_lt (hrW_lt1 y) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrf_lt1 p)
    · exact hrW_lt1 y
  let r_opp_cap (y : Idx) : ℝ := if hne : (inPuncFin (s2bOppBranch y)).Nonempty then max (1 / 2) ((inPuncFin (s2bOppBranch y)).sup' hne r_opp_p) else 1 / 2
  have hropp_lt (y : Idx) : r_opp_cap y < 1 := by
    dsimp only [r_opp_cap]; split_ifs with hne
    · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun p _ => hro_lt1 p)
    · norm_num
  have hTh_ex (t : TorIdx) (isB : Bool) :=
    s2b_stage1Shell_threshold P.continuous_r (R_target := stage4TwoRoundEta_v4 η_fill) (V.hVinj_open t)
      (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t)) (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      (V.hMod_Vinj t) ((V.hVinj_inj t).mono (V.hMod_Vinj t)) isB
      (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB)
      (s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB)
      ((V.hUtor_small t).mono ((Set.image_mono (by exact fun _ hz => hz.1)).trans (V.hUtor_sub t)))
  choose ε_th V_th hεth0 _hεth64 _hVth_open _hMod_Vth hVth_sub _hVth_inj hTh_spec using hTh_ex
  have hColOpp_ex (t : TorIdx) (isB : Bool) :
      let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
      ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
        ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
          let q := s2bCollarOutPt (!isB) θ w_in δ_v
          q ∈ (tr y_opp).V_col ∧ max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧ ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16 := by
    intro y_opp
    have hlo0 : 0 < max (G.r_col y_opp) (3 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlo1 : max (G.r_col y_opp) (3 / 4) < 1 := max_lt (G.hr_col y_opp).2 (by norm_num)
    have hisB_eq : y_opp.2.1.isRight = !isB := s2bBranchOfTor_isRight sep.hG_eq t (!isB)
    obtain ⟨δ, hδ0, hδ1, hspec⟩ := s2b_collar_pullback_into_open (tr y_opp) hlo0 hlo1 (by norm_num : (0 : ℝ) < 1 / 16)
    exact ⟨δ, hδ0, hδ1, fun hθ hw hdv0 hdv1 => by simpa only [hisB_eq] using hspec hθ hw hdv0 hdv1⟩
  choose δ_col_opp hδcol_opp_spec using hColOpp_ex
  exact ⟨{
    tr := tr, r_lo := r_lo, r_1 := r_1, hr_lo_ge := hrlo_ge, hr_lo_r1 := hrlo_lt_r1, hr_1_lt1 := hr1_lt1
    hP_lt_rlo := hP_lt_rlo, hPart_lt_rlo := hPart_lt_rlo, H_y := H_y, ε_strip := ε_strip
    hH_cd := hH_cd, hHinv_cd := hHinv_cd, hH_out := hH_out, hH_lt := hH_lt, hεstrip := fun y => ⟨hεstrip0 y, hεstrip_le y⟩
    τ_p := τ_p, hτp_mem := fun p => hτfin_mem (Sel.partner p.1 p.2).1 (idxY p), hτp_ge := fun p => hτfin_ge (Sel.partner p.1 p.2).1 (idxY p), hτp_sep := hτp_sep
    hH_ray := hH_ray, hRay_pw := hRay_pw, hRay_off_P := hRay_off_P
    R_Ψ := R_Ψ, ε_Ψ := ε_Ψ, hRΨ := fun p => ⟨hRΨ0 p, hRΨ1 p⟩, hεΨ := fun p => ⟨hεΨ0 p, hεΨ_le p⟩, hUnif_hit := hUnif_hit
    r_H := r_H, r_H_hit := r_H_hit, r_col_hit := r_col_hit, H_start := H_start
    hrH := fun p => ⟨hrH0 p, hrH_le p⟩, hrH_le_hit := fun p => (min_le_left _ _).trans (min_le_right _ _)
    hrH_in := hrH_in, hrlo_rcol := hrlo_rcol, hrcol_lt1 := hrcol_lt1
    hHs_cd := fun p => (hHs_cd_raw p).mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij
    hHs_axis := fun p u hu0 hu => hHs_axis_raw p u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hHs_lift := fun p w hw => hHs_lift_raw p w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
    hRay_W_col := hRay_W_col, hHitBuilder := hHitBuilder
    r_far_p := r_far_p, δ_far_p := δ_far_p, hδfar0 := hδfar0, hFar_spec := hFar_spec
    r_opp_p := r_opp_p, hOpp_spec := hOpp_spec, r_far_cap := r_far_cap, r_opp_cap := r_opp_cap, hr_far_lt := hrfar_lt
    hr_far_W := fun y u hu => hrW_mem y u (le_trans (by dsimp only [r_far_cap]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]) hu)
    hr_far_le := fun p => by
      set y := (Sel.partner p.1 p.2).1; have hp : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
      dsimp only [r_far_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact le_trans (Finset.le_sup' r_far_p hp) (le_max_right _ _)
    hr_opp_lt := hropp_lt
    hr_opp_le := fun p => by
      set y := (Sel.partner p.1 p.2).1; have hopp2 : s2bOppBranch (s2bOppBranch y) = y := by rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
      have hp : p ∈ inPuncFin (s2bOppBranch (s2bOppBranch y)) := by rw [hopp2]; exact (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
      dsimp only [r_opp_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact le_trans (Finset.le_sup' r_opp_p hp) (le_max_right _ _)
    ε_th := ε_th, V_th := V_th, hεth0 := hεth0, hVth_sub := hVth_sub, hTh_spec := hTh_spec
    δ_col_opp := δ_col_opp, hδcol_opp := hδcol_opp_spec }⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_tauMin_bounds
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_preHalvingData

end Poincare4DModern.Core
