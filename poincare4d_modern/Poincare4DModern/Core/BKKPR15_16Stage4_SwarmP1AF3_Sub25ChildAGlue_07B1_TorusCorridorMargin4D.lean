import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06B_SeamBridgeModelAndLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A1_TorusArcAndSlide4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A2_TorusVertCapAndSep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A3_ExitFaceAndSep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50C_TorusOpenBox4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07B1: Torus Annulus Lifters & Compact Foot Margin
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B1_TorusCorridorMargin4D`)

Provides:
1. `sub25ChildAGlue_lift_torus_annulus` & `sub25ChildAGlue_lift_twisted_torus_annulus`:
   lifts `07A1`/`07A2` Euclidean annuli (un-twisted for `T1..T7`, twisted via `cdxUltra25_radialTaperTwist`
   for `T8..T9`) into `Cdx25B2RegularAnnulus M`.
2. `sub25ChildAGlue_torusSet_clear_carrier_and_exact`:
   converts `bodyEnv` + `cdxUltra25_fixedShellObs` + own-`modelPuncturedTorus4D` clearance into
   `cdxUltra25_directChildCarrierObs J.D.B x` and `stage3WhitneyObstacle ∪ ⋃ m, exactDualCore` clearance.
3. `sub25ChildAGlue_seamAlpha_props` and `sub25ChildAGlue_torus_foot_clear_margin`:
   compactness thickening of `K_foot` (`α ∈ [1/4, α_seam - δ_cut]`) and `K_Moff`
   (`α ∈ [1/4, α_seam - δ_near + ε_off]`), yielding positive `(e_foot, ε_off)` independent of `(e, δ_tor)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section TorusLiftersAndFootMargin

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

/-! ## Section 1: Torus Annulus Lifters & General Obstacle Conversion -/

/-- Lifts a Euclidean regular annulus `Φ` whose image lies in `J.D.V.V_inj t` through `(S1.t t.1).torusMap t.2.1`. -/
theorem sub25ChildAGlue_lift_torus_annulus
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {U : Set Euc4} {Φ : Euc4 → Euc4}
    (hU : IsOpen U) (hSub : cdx25B_annulus ⊆ U) (hcd : ContDiffOn ℝ ∞ Φ U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z))
    (hinj : Set.InjOn Φ cdx25B_annulus)
    (hVinj : Φ '' cdx25B_annulus ⊆ J.D.V.V_inj t) :
    ∃ T : Cdx25B2RegularAnnulus M, T.F = (S1.t t.1).torusMap t.2.1 ∘ Φ := by
  let U' : Set Euc4 := U ∩ Φ ⁻¹' J.D.V.V_inj t
  have hU' : IsOpen U' := hcd.continuousOn.isOpen_inter_preimage hU (J.D.V.hVinj_open t)
  have hSub' : cdx25B_annulus ⊆ U' := fun z hz => ⟨hSub hz, hVinj ⟨z, hz, rfl⟩⟩
  have hMaps : MapsTo Φ U' ((S1.t t.1).torusOpenDom t.2.1) := fun _ hz => J.D.V.hVinj_dom t hz.2
  have hcdM : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.t t.1).torusMap t.2.1 ∘ Φ) U' :=
    ((S1.t t.1).htor_cd t.2.1).comp ((hcd.mono inter_subset_left).contMDiffOn) hMaps
  have hbijM : ∀ z ∈ U', Function.Bijective (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ((S1.t t.1).torusMap t.2.1 ∘ Φ) z) := by
    intro z hz
    have hdΦ : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) Φ z :=
      ((hcd.mono inter_subset_left).contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt (hU'.mem_nhds hz)
    have hdT : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ((S1.t t.1).torusMap t.2.1) (Φ z) :=
      (((S1.t t.1).htor_cd t.2.1).mdifferentiableOn (by simp)).mdifferentiableAt
        (((S1.t t.1).htor_open t.2.1).mem_nhds (hMaps hz))
    rw [mfderiv_comp z hdT hdΦ, mfderiv_eq_fderiv]
    exact ((S1.t t.1).htor_bij t.2.1 (Φ z) (hMaps hz)).comp (hbij z hz.1)
  have hinjM : Set.InjOn ((S1.t t.1).torusMap t.2.1 ∘ Φ) cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq =>
    hinj hz₁ hz₂ (J.D.V.hVinj_inj t (hVinj ⟨z₁, hz₁, rfl⟩) (hVinj ⟨z₂, hz₂, rfl⟩) hEq)
  exact ⟨⟨U', (S1.t t.1).torusMap t.2.1 ∘ Φ, hU', hSub', hcdM, hbijM, hinjM⟩, rfl⟩

/-- Lifts a Euclidean regular annulus `Φ` composed with `cdxUltra25_radialTaperTwist` (`T8, T9`). -/
theorem sub25ChildAGlue_lift_twisted_torus_annulus
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {U : Set Euc4} {Φ : Euc4 → Euc4}
    (hU : IsOpen U) (hSub : cdx25B_annulus ⊆ U) (hcd : ContDiffOn ℝ ∞ Φ U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z))
    (hinj : Set.InjOn Φ cdx25B_annulus)
    (hDom : Φ '' cdx25B_annulus ⊆ torusThickOpenDom)
    (hVinj : cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
        (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2) ''
        (Φ '' cdx25B_annulus) ⊆ J.D.V.V_inj t) :
    let Tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
      (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2)
    ∃ T : Cdx25B2RegularAnnulus M, T.F = (S1.t t.1).torusMap t.2.1 ∘ Tw ∘ Φ := by
  intro Tw
  let U₁ : Set Euc4 := U ∩ Φ ⁻¹' torusThickOpenDom
  have hU₁ : IsOpen U₁ := hcd.continuousOn.isOpen_inter_preimage hU isOpen_torusThickOpenDom
  have hSub₁ : cdx25B_annulus ⊆ U₁ := fun z hz => ⟨hSub hz, hDom ⟨z, hz, rfl⟩⟩
  have hcd₁ : ContDiffOn ℝ ∞ (Tw ∘ Φ) U₁ :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).comp (hcd.mono inter_subset_left) (fun _ hz => hz.2)
  have hbij₁ : ∀ z ∈ U₁, Function.Bijective (fderiv ℝ (Tw ∘ Φ) z) := by
    intro z hz
    have hdΦ : DifferentiableAt ℝ Φ z :=
      ((hcd.mono inter_subset_left).differentiableOn (by simp)).differentiableAt (hU₁.mem_nhds hz)
    have hdTw : DifferentiableAt ℝ Tw (Φ z) :=
      ((cdxUltra25_radialTaperTwist_smooth _ _ _).differentiableOn (by simp)).differentiableAt
        (isOpen_torusThickOpenDom.mem_nhds hz.2)
    rw [fderiv_comp z hdTw hdΦ]
    exact (cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hz.2).comp (hbij z hz.1)
  have hinj₁ : Set.InjOn (Tw ∘ Φ) cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq =>
    hinj hz₁ hz₂ ((cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective hEq)
  have hVinj₁ : (Tw ∘ Φ) '' cdx25B_annulus ⊆ J.D.V.V_inj t := by rw [Set.image_comp]; exact hVinj
  exact sub25ChildAGlue_lift_torus_annulus J t hU₁ hSub₁ hcd₁ hbij₁ hinj₁ hVinj₁

/-- Converts `bodyEnv` + `cdxUltra25_fixedShellObs` + own-`modelPuncturedTorus4D` clearance into
`cdxUltra25_directChildCarrierObs J.D.B x` and `stage3WhitneyObstacle ∪ ⋃ m, exactDualCore` clearance. -/
theorem sub25ChildAGlue_torusSet_clear_carrier_and_exact
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    {S : Set M}
    (hBody : Disjoint S (⋃ y, (J.D.B.branch y).bodyEnv))
    (hFix : Disjoint S (cdxUltra25_fixedShellObs sep (sub25EP_t J x j).1 (sub25EP_t J x j).2.1))
    (hOwnTor : Disjoint S ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 '' modelPuncturedTorus4D)) :
    Disjoint S (cdxUltra25_directChildCarrierObs J.D.B x) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  let t := sub25EP_t J x j
  have hFix_noCap : Disjoint S (v0Stage4Obs_noCapBdy Qv) :=
    hFix.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hFix_forSt : Disjoint S (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hFix_forCol : Disjoint S (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
  have hFix_othTor : Disjoint S (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left))))
  have hFix_ret : Disjoint S (S1.B.swarmRetainedBase S1.ρ t.1) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hFix_loc : Disjoint S (s2bLocalFillGropeUnion S1) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hFix_M1 : Disjoint S (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    hFix.mono_right (subset_union_right.trans subset_union_left)
  have hStage1 : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l; rw [S1.stage1_thickening_eq]
      refine Disjoint.union_right hFix_ret (disjoint_iUnion_right.mpr fun i => ?_)
      by_cases hi : i = t.2.1
      · subst i; exact hOwnTor
      · exact hFix_othTor.mono_right (Set.subset_iUnion (fun q : {q : Fin (S1.C t.1).g // q ≠ t.2.1} =>
          (S1.t t.1).torusMap q.1 '' modelPuncturedTorus4D) ⟨i, hi⟩)
    · exact hFix_forSt.mono_right (Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
        (S1.T q.1).stage.toThickened.thickening) ⟨l, hl⟩)
  have hAllCol : Disjoint S (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l
      have hHalf : Disjoint S ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) :=
        hFix_noCap.mono_right ((Set.subset_iUnion (fun m : Qv.Q.S.κ =>
          (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) t.1).trans
          (subset_union_right.trans subset_union_left))
      exact (Disjoint.union_right hHalf hFix_ret).mono_right (cdx25B_ownCollar_sub_half_union_retained (S1 := S1) t.1)
    · exact hFix_forCol.mono_right (Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
        Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨l, hl⟩)
  refine ⟨?_, ?_⟩
  · unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hBody hStage1) hFix_loc) ?_) ?_
    · exact hAllCol.mono_right ((Set.image_subset_range _ _).trans (Set.subset_iUnion _ x.1))
    · exact hAllCol.mono_right (Set.iUnion_subset fun l => Set.subset_iUnion _ l.1)
  · exact Disjoint.union_right (hFix_noCap.mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_right.mpr fun m =>
        hFix_M1.mono_right (subset_union_right.trans (Set.subset_iUnion _ m)))

/-! ## Section 2: Compact Foot Thickening (`K_foot`, `K_Moff`) -/

/-- Exact cosine value and interval bounds for `s31cMerTubeSeamAlpha`. -/
theorem sub25ChildAGlue_seamAlpha_props :
    Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) ∧
    (2 : ℝ) < s31cMerTubeSeamAlpha ∧ s31cMerTubeSeamAlpha ≤ Real.pi - 1 / 4 := by
  have hcos : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hAng_ge : (0 : ℝ) ≤ Real.arccos (31 / 32 : ℝ) := Real.arccos_nonneg _
  have hAng_le : Real.arccos (31 / 32 : ℝ) ≤ 1 / 4 := by
    have hc : Real.cos (1 / 4 : ℝ) ≥ 31 / 32 := by
      have := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ)); norm_num at this; linarith
    have h1 : Real.arccos (Real.cos (1 / 4 : ℝ)) = 1 / 4 := Real.arccos_cos (by norm_num) (by linarith)
    rw [← h1]; exact Real.arccos_le_arccos (by norm_num) hc
  exact ⟨hcos, by unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle; linarith,
    by unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle; linarith⟩

/-- Canonical near-seam cut radius `δ_cut ≤ EP.δ_near / 2`. -/
def sub25ChildAGlue_deltaCut
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) : ℝ :=
  min (EP.δ_near / 2) (min (EP.c_out / (16 * EP.M_Tu))
    (min (EP.d_box / (8 * EP.Est.M_T)) ((EP.R_out - 1) / (16 * EP.Est.M_T))))

private lemma sub25_torusThickMap_dist_le {α₁ α₂ ψ : ℝ} {v₁ v₂ : Euc 2} (hv1 : ‖v₁‖ ≤ 2) :
    dist (torusThickMap (rotAngle2D α₁ torusAntiE0) (rotAngle2D ψ torusBaseE0) v₁)
         (torusThickMap (rotAngle2D α₂ torusAntiE0) (rotAngle2D ψ torusBaseE0) v₂) ≤
      (3 / 2 : ℝ) * |α₁ - α₂| + (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
  let θ₁ := rotAngle2D α₁ torusAntiE0; let θ₂ := rotAngle2D α₂ torusAntiE0
  let φ := rotAngle2D ψ torusBaseE0
  have hθ2 : ‖θ₂‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖φ‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hθd : ‖θ₁ - θ₂‖ ≤ |α₁ - α₂| := by
    have hsq : ‖θ₁ - θ₂‖ ^ 2 = 2 - 2 * Real.cos (α₁ - α₂) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [θ₁, θ₂, PiLp.sub_apply, rotAngle2D_torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hc := Real.cos_sub α₁ α₂
      have hs1 := Real.cos_sq_add_sin_sq α₁; have hs2 := Real.cos_sq_add_sin_sq α₂
      nlinarith
    have hcos := Real.one_sub_sq_div_two_le_cos (x := α₁ - α₂)
    nlinarith [hsq, hcos, norm_nonneg (θ₁ - θ₂), sq_abs (α₁ - α₂), abs_nonneg (α₁ - α₂)]
  have hmid : dist (torusThickMap θ₁ φ v₁) (torusThickMap θ₂ φ v₁) ≤ (3 / 2 : ℝ) * |α₁ - α₂| := by
    rw [dist_eq_norm]
    have hsub : torusThickMap θ₁ φ v₁ - torusThickMap θ₂ φ v₁ =
        euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂), 0) := by
      unfold torusThickMap; ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂), (0 : Euc 2))‖ =
        |1 + (1 / 4 : ℝ) * v₁ 0| * ‖θ₁ - θ₂‖ := by
      have h1 : ‖euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂), (0 : Euc 2))‖ ^ 2 =
          (|1 + (1 / 4 : ℝ) * v₁ 0| * ‖θ₁ - θ₂‖) ^ 2 := by
        rw [v0_euc4_norm_sq_split]
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ^ 2 + ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ^ 2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, Real.norm_eq_abs]
        ring
      nlinarith [h1, norm_nonneg (euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂), (0 : Euc 2))),
        mul_nonneg (abs_nonneg (1 + (1 / 4 : ℝ) * v₁ 0)) (norm_nonneg (θ₁ - θ₂))]
    have hv0 : |v₁ 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans hv1
    have hc_le : |1 + (1 / 4 : ℝ) * v₁ 0| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2]⟩
    rw [hsq]; nlinarith [hc_le, hθd, norm_nonneg (θ₁ - θ₂), abs_nonneg (α₁ - α₂)]
  have hv_d : dist (torusThickMap θ₂ φ v₁) (torusThickMap θ₂ φ v₂) = (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
    rw [dist_eq_norm]
    have hsub : torusThickMap θ₂ φ v₁ - torusThickMap θ₂ φ v₂ =
        euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂, ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ) := by
      unfold torusThickMap; ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂, ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ)‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
      rw [v0_euc4_norm_sq_split]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ^ 2 + ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ^ 2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_smul, hθ2, hφ, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂, ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ)),
      norm_nonneg (v₁ - v₂)]
  linarith [dist_triangle (torusThickMap θ₁ φ v₁) (torusThickMap θ₂ φ v₁) (torusThickMap θ₂ φ v₂), hmid, hv_d]

private lemma sub25_torusBox_open_thickening {α_lo α_hi ψ_lim : ℝ} (hα : α_lo ≤ α_hi)
    {U : Set Euc4} (hU : IsOpen U) (hSub : cdx25B2_torusBox4D α_lo α_hi ψ_lim 1 1 ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      cdx25B2_torusBox4D α_lo (α_hi + ρ / 4) ψ_lim 1 (1 + 2 * ρ) ⊆ U := by
  obtain ⟨r₀, hr₀, hThick⟩ := (cdx25B2_torusBox4D_compact α_lo α_hi ψ_lim 1 1).exists_thickening_subset_open hU hSub
  let ρ : ℝ := min (1 / 4) r₀
  have hρ0 : 0 < ρ := lt_min (by norm_num) hr₀
  refine ⟨ρ, hρ0, min_le_left _ _, fun z hz => hThick ?_⟩
  obtain ⟨α, ψ, v, hα1, hα2, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  let α₀ := min α α_hi; let v₀ := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := by linarith
  have hv0_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hsub_v : ‖v - v₀‖ = ‖v‖ - 1 := by
    have hEq : v - v₀ = (‖v‖ - 1) • v₀ := by
      dsimp only [v₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [hEq, norm_smul, hv0_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  have hz₀ : torusThickMap (rotAngle2D α₀ torusAntiE0) (rotAngle2D ψ torusBaseE0) v₀ ∈
      cdx25B2_torusBox4D α_lo α_hi ψ_lim 1 1 :=
    cdx25B2_torusBox4D_mem_iff.mpr ⟨α₀, ψ, v₀, le_min hα1 hα, min_le_right _ _, hψ, hv0_norm.ge, hv0_norm.le, rfl⟩
  have hd_α : |α - α₀| ≤ ρ / 4 := by
    dsimp only [α₀]; by_cases h : α ≤ α_hi
    · rw [min_eq_left h, sub_self, abs_zero]; positivity
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (by linarith)]; linarith
  have hdist := sub25_torusThickMap_dist_le (α₁ := α) (α₂ := α₀) (ψ := ψ) (v₁ := v) (v₂ := v₀) (by linarith [min_le_left (1 / 4 : ℝ) r₀])
  rw [Metric.mem_thickening_iff]
  exact ⟨_, hz₀, by rw [hsub_v] at hdist; linarith [min_le_right (1 / 4 : ℝ) r₀]⟩

/-- Compactness margin `(e_foot, ε_off)` for `K_foot` (`α ∈ [1/4, α_seam - δ_cut]`) and `K_Moff`
(`α ∈ [1/4, α_seam - δ_near + ε_off]`), independent of `(e, δ_tor)`. -/
theorem sub25ChildAGlue_torus_foot_clear_margin
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_ext : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_ext)
    (hS1_clear : P1AStage4Stage1Clear ε Z_ext S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) :
    let t := sub25EP_t J x j
    let δ_cut := sub25ChildAGlue_deltaCut J x j EP
    ∃ (e_foot ε_off : ℝ), 0 < e_foot ∧ 0 < ε_off ∧ ε_off ≤ EP.δ_near / 4 ∧
      e_foot ≤ min (EP.ε_near / 4) (min (EP.Est.ε₀ / 4) (J.D.W.old.ε_min_tor t / 16)) ∧
      cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 (1 + 2 * e_foot) ⊆ J.D.V.V_inj t ∧
      (S1.t t.1).torusMap t.2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 (1 + 2 * e_foot) ⊆ J.Room t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 (1 + 2 * e_foot))
        ((⋃ y, (J.D.B.branch y).bodyEnv) ∪ cdxUltra25_fixedShellObs sep t.1 t.2.1 ∪
          Set.range EP.Sph.D_sph.disc.framing ∪ EP.A_base.F '' cdx25B_annulus) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near + ε_off) (1 / 8) 1 (1 + 2 * e_foot))
        ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box)) := by
  intro t δ_cut
  have hMT0 : 0 < EP.Est.M_T := by linarith [EP.Est.hM]
  have hMTu0 : 0 < EP.M_Tu := by linarith [EP.hMTu1]
  have hδcut0 : 0 < δ_cut :=
    lt_min (half_pos EP.hδnear0) (lt_min (div_pos EP.hcout0 (by positivity))
      (lt_min (div_pos EP.hdbox0 (by positivity)) (div_pos (by linarith [EP.hRout1]) (by positivity))))
  have hδcut_near : δ_cut ≤ EP.δ_near / 2 := min_le_left _ _
  have hSeamP := sub25ChildAGlue_seamAlpha_props
  have hα_order : (1 / 4 : ℝ) ≤ s31cMerTubeSeamAlpha - EP.δ_near := by linarith [EP.hδnear_lt_two]
  have hα_order2 : (1 / 4 : ℝ) ≤ s31cMerTubeSeamAlpha - δ_cut := by linarith [EP.hδnear0]
  have hFix_cl : IsClosed (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have h1 := v0Stage4Obs_noCapBdy_isClosed Qv hLift
    have h2 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)
    have h3 := (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h4 : IsClosed (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
    exact ((((((h1.union h2).union h3).union h4).union (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  let Z_foot : Set M := (⋃ y, (J.D.B.branch y).bodyEnv) ∪ cdxUltra25_fixedShellObs sep t.1 t.2.1 ∪
    Set.range EP.Sph.D_sph.disc.framing ∪ EP.A_base.F '' cdx25B_annulus
  have hZfoot_cl : IsClosed Z_foot :=
    ((J.D.B.hBody_union_cl.union hFix_cl).union (isCompact_range EP.Sph.D_sph.disc.framing.continuous).isClosed).union
      (cdx25B_regular_annulus_compact EP.A_base).isClosed
  let U_foot : Set Euc4 := J.D.V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1 ⁻¹' (J.Room t ∩ Z_footᶜ))
  have hUfoot_open : IsOpen U_foot :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (J.D.V.hVinj_dom t)).isOpen_inter_preimage
      (J.D.V.hVinj_open t) ((J.hRoom_open t).inter hZfoot_cl.isOpen_compl)
  have hFoot_sub : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 1 ⊆ U_foot := by
    intro z hz
    obtain ⟨α, ψ, v, hα1, hα2, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hθ_n : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hφ_n : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hgt16 : (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
      have hnorm : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
        rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, sub_zero]
        linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
      have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith [hSeamP.2.2]⟩
          ⟨by linarith [hSeamP.2.1], by linarith [hSeamP.2.2]⟩ (by linarith)
      nlinarith [hnorm, hcos_gt, hSeamP.1, sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
    have hMod : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v ∈ modelPuncturedTorus4D :=
      ⟨⟨(⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr hθ_n⟩,
         ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr hφ_n⟩),
        ⟨v, mem_closedBall_zero_iff.mpr hv2⟩⟩, hgt16.le, rfl⟩
    have hT_mem : (S1.t t.1).torusMap t.2.1 (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) ∈
        (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := ⟨_, hMod, rfl⟩
    have hSt_mem : (S1.t t.1).torusMap t.2.1 (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) ∈
        (S1.T t.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hT_mem⟩)
    refine ⟨J.D.V.hMod_Vinj t hMod, J.hRoom_sub t hSt_mem, ?_⟩
    rintro (((hBody | hFix) | hSph) | hAbase)
    · have hLow : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v ∈
          cdxUltra25_lowDescentFoot (1 / 4) := by
        have hI := torusThickInv_leftInverse hθ_n hφ_n hv2
        refine ⟨hMod, ?_, ?_⟩
        · rw [hI.1, rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_one]
          have hsin : Real.sin (1 / 4 : ℝ) ≤ Real.sin α := by
            by_cases hle : α ≤ Real.pi / 2
            · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
                ⟨by linarith [Real.pi_gt_three], hle⟩ hα1
            · rw [← Real.sin_pi_sub α]
              exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
                ⟨by linarith [hSeamP.2.2], by linarith⟩ (by linarith [hSeamP.2.2])
          linarith
        · rw [hI.2.1, rotAngle2D_torusBaseE0]; simp only [Matrix.cons_val_zero]
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hψ).1, Real.pi_gt_three],
            by linarith [(abs_le.mp hψ).2, Real.pi_gt_three]⟩).le
      exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body J.D.B t.1 t.2.1 cdx25B2_sin_quarter_gt_eighth)
        ⟨_, hLow, rfl⟩ hBody
    · rcases hFix with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
      · rcases h1 with (hW | hCol) | hNS
        · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hT_mem hW
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
          by_cases hl' : l = t.1
          · subst l; exact Set.disjoint_left.mp (S1.torus_own_collar t.1 t.2.1) hT_mem hl
          · exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l (Ne.symm hl') t.2.1) hT_mem (Set.image_subset_range _ _ hl)
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hNS; exact Set.disjoint_left.mp (hS1_clear.2.1 l t.1 t.2.1) hT_mem hl
      · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h2; exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) hSt_mem hL
      · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h3; exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hl.symm t.2.1) hT_mem hL
      · obtain ⟨⟨i, hi⟩, hI⟩ := mem_iUnion.mp h4; exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hi.symm) hT_mem hI
      · exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 t.1 t.2.1
          (θ := ⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr hθ_n⟩)
          (φ := ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr hφ_n⟩) hgt16
          ⟨v, mem_closedBall_zero_iff.mpr hv2⟩ h5
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) hT_mem h6
      · obtain ⟨m, hm⟩ := mem_iUnion.mp h7; exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) hT_mem hm
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift
          hFull.cornerChart_imgBall_pairwise_disjoint hCr hS1_clear t.2.2) hT_mem h8
    · exact Set.disjoint_left.mp (EP.Sph.hFraming_disj_stage1 t.1) hSph hSt_mem
    · exact Set.disjoint_left.mp EP.hAbase_car hAbase
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hSt_mem⟩)))))
  have hBox_cl : IsClosed ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box)) :=
    (((isCompact_closedBall (sub25EP_a J x j) EP.d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + EP.d_box)) |>.image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        (EP.hU_cd.continuousOn.mono EP.hBox_U)).isClosed
  let U_off : Set Euc4 := J.D.V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1 ⁻¹'
    ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box))ᶜ)
  have hUoff_open : IsOpen U_off :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (J.D.V.hVinj_dom t)).isOpen_inter_preimage
      (J.D.V.hVinj_open t) hBox_cl.isOpen_compl
  have hOff_sub : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near) (1 / 8) 1 1 ⊆ U_off := fun z hz =>
    ⟨(hFoot_sub (by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, by linarith [EP.hδnear0], h3, h4, h5, rfl⟩)).1,
     fun hmem => Set.disjoint_left.mp EP.hBox_Moff hmem ⟨z, hz, rfl⟩⟩
  obtain ⟨ρ₁, hρ10, _, hTh1⟩ := sub25_torusBox_open_thickening hα_order2 hUfoot_open hFoot_sub
  obtain ⟨ρ₂, hρ20, _, hTh2⟩ := sub25_torusBox_open_thickening hα_order hUoff_open hOff_sub
  let e_foot : ℝ := min (min ρ₁ ρ₂) (min (EP.ε_near / 4) (min (EP.Est.ε₀ / 4) (J.D.W.old.ε_min_tor t / 16)))
  let ε_off : ℝ := min (EP.δ_near / 4) (ρ₂ / 4)
  have hefoot0 : 0 < e_foot :=
    lt_min (lt_min hρ10 hρ20) (lt_min (by linarith [EP.hεnear0]) (lt_min (by linarith [EP.Est.hε]) (by linarith [J.D.W.old.hεmin_pos t])))
  have hεoff0 : 0 < ε_off := lt_min (by linarith [EP.hδnear0]) (by linarith)
  have hBox1_sub : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 (1 + 2 * e_foot) ⊆ U_foot := fun z hz =>
    hTh1 (by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      have hle : e_foot ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, by linarith, h3, h4, by linarith, rfl⟩)
  have hBox2_sub : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near + ε_off) (1 / 8) 1 (1 + 2 * e_foot) ⊆ U_off := fun z hz =>
    hTh2 (by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      have hle1 : e_foot ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hle2 : ε_off ≤ ρ₂ / 4 := min_le_right _ _
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, by linarith, h3, h4, by linarith, rfl⟩)
  refine ⟨e_foot, ε_off, hefoot0, hεoff0, min_le_left _ _, min_le_right _ _,
    fun z hz => (hBox1_sub hz).1,
    by rintro _ ⟨z, hz, rfl⟩; exact (hBox1_sub hz).2.1,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩ hZ; exact (hBox1_sub hz).2.2 hZ),
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩ hB; exact (hBox2_sub hz).2 hB)⟩

end TorusLiftersAndFootMargin

#print axioms Poincare4DModern.Core.sub25ChildAGlue_lift_torus_annulus
#print axioms Poincare4DModern.Core.sub25ChildAGlue_lift_twisted_torus_annulus
#print axioms Poincare4DModern.Core.sub25ChildAGlue_torusSet_clear_carrier_and_exact
#print axioms Poincare4DModern.Core.sub25ChildAGlue_torus_foot_clear_margin

end Poincare4DModern.Core
