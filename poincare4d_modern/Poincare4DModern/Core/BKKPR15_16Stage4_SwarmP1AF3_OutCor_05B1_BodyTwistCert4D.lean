import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A6_TorusTwistNoGo4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B_CaseAOutCorBodyCert4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05B1`: Torus-Twist Surgery & `Sub25SealOutCorBodyCert` Preservation
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05B1_BodyTwistCert4D`)

Lifts the smooth degree-1 normal-bundle self-diffeomorphisms `outCorTwistTorus side false`
(`OutCor_05A5_TorusTwistDiffeo4D`) onto literal Stage-2 bodies `Body : Extra05ESub25BodyData G`:
1. `outCor_twistPuncturedBranch` / `outCor_twistBody`: twists a single puncture `(x₀, j₀)` while
   preserving `bodyEnv`, seam gluing, all clearances, and the opposite attaching boundary verbatim.
2. `outCor_twistBodyB_cert` (**UNCONDITIONAL**): twisting any puncture by `outCorTwistTorus true false`
   preserves `Sub25SealOutCorBodyCert` for EVERY `(Body, Cert)`.
3. `outCor_twistBodyA_cert`: twisting by `outCorTwistTorus false false` preserves
   `Sub25SealOutCorBodyCert` whenever the unit normal `S¹`-tube around `bA j₀` lies in `M_opp`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BodyTwist

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

private lemma outCor_compactSpace_attachingRegion : CompactSpace attachingRegion := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
    isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  exact isCompact_iff_compactSpace.mp hcl.isCompact

private lemma outCor_torusBasis_mem_model (side : Bool) (p : attachingRegion) :
    (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
  have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have hcos : 1 / 2 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := outCor_cos_small_gt_half ha
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    nlinarith [sq_nonneg (-Real.sin ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0))]
  cases side
  · unfold torusBasisAMap
    refine ⟨⟨⟨⟨p.1.1.1, p.2⟩,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩⟩,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩⟩, ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
  · unfold torusBasisBMap
    refine ⟨⟨⟨⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
      ⟨p.1.1.1, p.2⟩⟩,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩⟩, ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma outCor_continuous_torusBasis (side : Bool) :
    Continuous (fun p : attachingRegion => if side then torusBasisBMap p else torusBasisAMap p) := by
  have heq : (fun p : attachingRegion => if side then torusBasisBMap p else torusBasisAMap p) =
      fun p => extBasisModel4D side (handleToEuc4 p.1) := funext fun p => (extBasisModel4D_seam side p).symm
  rw [heq]
  have hhc : Continuous (fun p : attachingRegion => handleToEuc4 p.1) :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
       (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  refine (contDiffOn_extBasisModel4D side).continuousOn.comp_continuous hhc fun p => ?_
  have he : euc4ToEuc2Prod (handleToEuc4 p.1) = ((p.1.1 : Euc 2), (p.1.2 : Euc 2)) :=
    euc4ToEuc2Prod_euc2ProdToEuc4 _
  have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h20 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have h21 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  exact ⟨by rw [he, h1]; norm_num, by rw [he, h1]; norm_num, by rw [he]; linarith, by rw [he]; linarith⟩

/-- Twist a single punctured torus `j₀` of `Q : Extra05ESub25PuncturedBody G x` by the global `C^∞`
degree-1 normal-bundle self-diffeomorphism `outCorTwistTorus side false`. Preserves `bodyEnv`,
seam gluing, clearances, and the opposite attaching boundary (`bA` if `side = true`, `bB` if
`side = false`) verbatim! -/
def outCor_twistPuncturedBranch
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (Q : Extra05ESub25PuncturedBody G x) (j₀ : Fin Q.g) (side : Bool) :
    Extra05ESub25PuncturedBody G x := by
  let Ψ : Euc4 → Euc4 := outCorTwistTorus side false
  let tMap (j : Fin Q.g) : Euc4 → M := if j = j₀ then Q.torusMap j₀ ∘ Ψ else Q.torusMap j
  let tDom (j : Fin Q.g) : Set Euc4 :=
    if j = j₀ then outCorTorusBallDom ∩ Ψ ⁻¹' (Q.torusOpenDom j₀) else Q.torusOpenDom j
  have hImg (j : Fin Q.g) : tMap j '' modelPuncturedTorus4D = Q.torusMap j '' modelPuncturedTorus4D := by
    dsimp only [tMap]; split_ifs with h
    · subst h; rw [Set.image_comp, outCorTwistTorus_image_modelPuncturedTorus4D]
    · rfl
  have hImgInt (j : Fin Q.g) : tMap j '' modelPuncturedTorus4DInt = Q.torusMap j '' modelPuncturedTorus4DInt := by
    dsimp only [tMap]; split_ifs with h
    · subst h; rw [Set.image_comp, outCorTwistTorus_image_modelPuncturedTorus4DInt]
    · rfl
  have hUnionImg : (⋃ j, tMap j '' modelPuncturedTorus4D) = ⋃ j, Q.torusMap j '' modelPuncturedTorus4D :=
    congrArg Set.iUnion (funext hImg)
  let hTwBdry (s : Bool)
      (hOld : ∀ p : attachingRegion, (if s then (Q.bB j₀).map p else (Q.bA j₀).map p) =
        Q.torusMap j₀ (if s then torusBasisBMap p else torusBasisAMap p))
      (hInjOld : Function.Injective (if s then (Q.bB j₀).map else (Q.bA j₀).map)) :
      FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') := {
    map := fun p => Q.torusMap j₀ (Ψ (if s then torusBasisBMap p else torusBasisAMap p))
    isEmbedding := by
      have : CompactSpace attachingRegion := outCor_compactSpace_attachingRegion
      have hcont : Continuous (fun p : attachingRegion =>
          Q.torusMap j₀ (Ψ (if s then torusBasisBMap p else torusBasisAMap p))) := by
        have hΨc : Continuous (fun p : attachingRegion =>
            Ψ (if s then torusBasisBMap p else torusBasisAMap p)) :=
          (outCorTwistTorus_contDiffOn side false).continuousOn.comp_continuous
            (outCor_continuous_torusBasis s) fun p =>
              modelPuncturedTorus4D_subset_ballDom (outCor_torusBasis_mem_model s p)
        exact (Q.htor_cd j₀).continuousOn.comp_continuous hΨc fun p =>
          Q.htor_dom j₀ (by rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]
                            exact ⟨_, outCor_torusBasis_mem_model s p, rfl⟩)
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have hm1 : Ψ (if s then torusBasisBMap p₁ else torusBasisAMap p₁) ∈ modelPuncturedTorus4D := by
        rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]
        exact ⟨_, outCor_torusBasis_mem_model s p₁, rfl⟩
      have hm2 : Ψ (if s then torusBasisBMap p₂ else torusBasisAMap p₂) ∈ modelPuncturedTorus4D := by
        rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]
        exact ⟨_, outCor_torusBasis_mem_model s p₂, rfl⟩
      have h1 := Q.htor_inj j₀ hm1 hm2 hEq
      have h2 := outCorTwistTorus_injOn side false
        (modelPuncturedTorus4D_subset_ballDom (outCor_torusBasis_mem_model s p₁))
        (modelPuncturedTorus4D_subset_ballDom (outCor_torusBasis_mem_model s p₂)) h1
      exact hInjOld (by
        have e1 := hOld p₁; have e2 := hOld p₂
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at e1 e2 h2 ⊢ <;> rw [e1, e2, h2])
    disjoint_obstacle := (Q.htor_K j₀).mono_left <| by
      rintro _ ⟨p, rfl⟩
      refine ⟨Ψ (if s then torusBasisBMap p else torusBasisAMap p), ?_, rfl⟩
      rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]
      exact ⟨_, outCor_torusBasis_mem_model s p, rfl⟩
  }
  exact {
    C := Q.C
    hSub_G := Q.hSub_G
    g := Q.g
    hg := Q.hg
    u := Q.u
    δ := Q.δ
    hδ0 := Q.hδ0
    hu_in := Q.hu_in
    hu_disj := Q.hu_disj
    hC_inj := Q.hC_inj
    torusMap := tMap
    torusOpenDom := tDom
    htor_open := fun j => by
      dsimp only [tDom]; split_ifs with h
      · exact (outCorTwistTorus_contDiffOn side false).continuousOn.isOpen_inter_preimage
          isOpen_outCorTorusBallDom (Q.htor_open j₀)
      · exact Q.htor_open j
    htor_cd := fun j => by
      dsimp only [tMap, tDom]; split_ifs with h
      · exact (Q.htor_cd j₀).comp
          ((outCorTwistTorus_contDiffOn side false).mono fun _ hz => hz.1).contMDiffOn fun _ hz => hz.2
      · exact Q.htor_cd j
    htor_bij := fun j z hz => by
      dsimp only [tMap, tDom] at hz ⊢; split_ifs at hz ⊢ with h
      · let c := chartAt Euc4 (Q.torusMap j₀ (Ψ z))
        have hTd : DifferentiableAt ℝ (c ∘ Q.torusMap j₀) (Ψ z) :=
          (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            ((Q.htor_cd j₀).contMDiffAt ((Q.htor_open j₀).mem_nhds hz.2)))).differentiableAt (by simp)
        have hΨd : DifferentiableAt ℝ Ψ z :=
          ((outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hz.1)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((c ∘ Q.torusMap j₀) ∘ Ψ) z)
        rw [fderiv_comp z hTd hΨd]
        exact (Q.htor_bij j₀ (Ψ z) hz.2).comp (outCorTwistTorus_bijective_fderiv side false hz.1)
      · exact Q.htor_bij j z hz
    htor_dom := fun j => by
      dsimp only [tDom]; split_ifs with h
      · intro z hz
        exact ⟨modelPuncturedTorus4D_subset_ballDom hz, Q.htor_dom j₀
          (by rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]; exact ⟨z, hz, rfl⟩)⟩
      · exact Q.htor_dom j
    htor_inj := fun j => by
      dsimp only [tMap]; split_ifs with h
      · intro z₁ hz₁ z₂ hz₂ hEq
        have hm1 : Ψ z₁ ∈ modelPuncturedTorus4D := by
          rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]; exact ⟨z₁, hz₁, rfl⟩
        have hm2 : Ψ z₂ ∈ modelPuncturedTorus4D := by
          rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]; exact ⟨z₂, hz₂, rfl⟩
        exact outCorTwistTorus_injOn side false (modelPuncturedTorus4D_subset_ballDom hz₁)
          (modelPuncturedTorus4D_subset_ballDom hz₂) (Q.htor_inj j₀ hm1 hm2 hEq)
      · exact Q.htor_inj j
    htor_pw := fun j₁ j₂ hne => by dsimp only; rw [hImg j₁, hImg j₂]; exact Q.htor_pw hne
    htor_K := fun j => by rw [hImg j]; exact Q.htor_K j
    seamParam := Q.seamParam
    hseam_glue := fun j p => by
      dsimp only [tMap]; split_ifs with h
      · subst h; dsimp only [Function.comp_apply, Ψ]
        rw [outCorTwistTorus_eq_id_seam]; exact Q.hseam_glue j p
      · exact Q.hseam_glue j p
    hbase_inter_torus := fun j => by rw [hImg j]; exact Q.hbase_inter_torus j
    hseam_open := fun j p hp1 hp2 => by rw [hImgInt j]; exact Q.hseam_open j p hp1 hp2
    bA := fun j =>
      if side then Q.bA j
      else if j = j₀ then hTwBdry false (fun p => Q.hbA_eq j₀ p) (Q.bA j₀).isEmbedding.injective
      else Q.bA j
    bB := fun j =>
      if side then
        if j = j₀ then hTwBdry true (fun p => Q.hbB_eq j₀ p) (Q.bB j₀).isEmbedding.injective
        else Q.bB j
      else Q.bB j
    hbA_eq := fun j p => by
      dsimp only [tMap]; cases side <;> simp only [↓reduceIte, Bool.false_eq_true]
      · split_ifs with h
        · subst h; rfl
        · exact Q.hbA_eq j p
      · split_ifs with h
        · subst h; dsimp only [Function.comp_apply, Ψ]
          rw [outCorTwistTorus_true_basisA]; exact Q.hbA_eq j p
        · exact Q.hbA_eq j p
    hbB_eq := fun j p => by
      dsimp only [tMap]; cases side <;> simp only [↓reduceIte, Bool.false_eq_true]
      · split_ifs with h
        · subst h; dsimp only [Function.comp_apply, Ψ]
          rw [outCorTwistTorus_false_basisB]; exact Q.hbB_eq j p
        · exact Q.hbB_eq j p
      · split_ifs with h
        · subst h; rfl
        · exact Q.hbB_eq j p
    hC_punc_lower := Q.hC_punc_lower
    htor_lower := fun j => by rw [hImg j]; exact Q.htor_lower j
    target := Q.target
    T_arm := Q.T_arm
    S_shell := Q.S_shell
    hT_sub := Q.hT_sub
    hS_small := Q.hS_small
    hCT := Q.hCT
    hTS := Q.hTS
    htor_sub_armShell := fun j => by rw [hImg j]; exact Q.htor_sub_armShell j
    hBody_clear_exact := fun m => by rw [hUnionImg]; exact Q.hBody_clear_exact m
    hBody_clear_MA1 := fun m => by rw [hUnionImg]; exact Q.hBody_clear_MA1 m
    hBody_clear_crescent := fun m => by rw [hUnionImg]; exact Q.hBody_clear_crescent m
    hBody_clear_ext := by rw [hUnionImg]; exact Q.hBody_clear_ext
    hOpenBody_clear_bB := fun m => by rw [hUnionImg]; exact Q.hOpenBody_clear_bB m
  }

lemma outCor_twistPuncturedBranch_bodyEnv
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (Q : Extra05ESub25PuncturedBody G x) (j₀ : Fin Q.g) (side : Bool) :
    (Extra05ESub25BodyBranch.punctured (outCor_twistPuncturedBranch Q j₀ side)).bodyEnv =
      (Extra05ESub25BodyBranch.punctured Q).bodyEnv := by
  simp only [Extra05ESub25BodyBranch.bodyEnv, outCor_twistPuncturedBranch]
  congr 1; apply congrArg Set.iUnion; funext j
  split_ifs with h
  · subst h; rw [Set.image_comp, outCorTwistTorus_image_modelPuncturedTorus4D]
  · rfl

lemma outCor_twistPuncturedBranch_bA_j0_map
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (Q : Extra05ESub25PuncturedBody G x) (j₀ : Fin Q.g) (q : attachingRegion) :
    ((outCor_twistPuncturedBranch Q j₀ false).bA j₀).map q =
      Q.torusMap j₀ (outCorTwistTorus false false (torusBasisAMap q)) := by
  rw [(outCor_twistPuncturedBranch Q j₀ false).hbA_eq j₀ q]
  simp only [outCor_twistPuncturedBranch, ↓reduceIte, Function.comp_apply]

lemma outCor_twistPuncturedBranch_bB_j0_map
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (Q : Extra05ESub25PuncturedBody G x) (j₀ : Fin Q.g) (q : attachingRegion) :
    ((outCor_twistPuncturedBranch Q j₀ true).bB j₀).map q =
      Q.torusMap j₀ (outCorTwistTorus true false (torusBasisBMap q)) := by
  rw [(outCor_twistPuncturedBranch Q j₀ true).hbB_eq j₀ q]
  simp only [outCor_twistPuncturedBranch, ↓reduceIte, Function.comp_apply]

/-- Twist a single puncture `(x₀, j₀)` inside a global `Body : Extra05ESub25BodyData G`. -/
def outCor_twistBody (Body : Extra05ESub25BodyData G)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) (side : Bool) : Extra05ESub25BodyData G where
  branch x :=
    if h : x = x₀ then h ▸ .punctured (outCor_twistPuncturedBranch Q j₀ side)
    else Body.branch x
  bodies_pw := by
    intro x y hxy
    have hEnv (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
        (if h : z = x₀ then h ▸ Extra05ESub25BodyBranch.punctured (outCor_twistPuncturedBranch Q j₀ side)
         else Body.branch z).bodyEnv = (Body.branch z).bodyEnv := by
      split_ifs with h
      · subst h; rw [hQ]; exact outCor_twistPuncturedBranch_bodyEnv Q j₀ side
      · rfl
    rw [hEnv x, hEnv y]
    exact Body.bodies_pw hxy

lemma outCor_twistBody_bodyEnv_eq (Body : Extra05ESub25BodyData G)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) (side : Bool) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ((outCor_twistBody Body x₀ Q hQ j₀ side).branch x).bodyEnv = (Body.branch x).bodyEnv := by
  dsimp only [outCor_twistBody]; split_ifs with h
  · subst h; rw [hQ]; exact outCor_twistPuncturedBranch_bodyEnv Q j₀ side
  · rfl

lemma outCor_twistBody_branch_x0 (Body : Extra05ESub25BodyData G)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) (side : Bool) :
    (outCor_twistBody Body x₀ Q hQ j₀ side).branch x₀ =
      .punctured (outCor_twistPuncturedBranch Q j₀ side) := by
  simp [outCor_twistBody]

lemma outCor_branch_cast_proj {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x} (hQ : B = .punctured Q)
    (j : Fin B.genus) (jQ : Fin Q.g) (hj : j.val = jQ.val) :
    B.target j = Q.target jQ ∧ B.bA j = Q.bA jQ ∧ B.bB j = Q.bB jQ := by
  subst hQ
  have : j = jQ := Fin.ext hj
  subst this
  exact ⟨rfl, rfl, rfl⟩

lemma outCor_branch_eq_proj {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B₁ B₂ : Extra05ESub25BodyBranch G x} (h : B₁ = B₂) (j : Fin B₁.genus) :
    B₁.target j = B₂.target (j.cast (congrArg Extra05ESub25BodyBranch.genus h)) ∧
    B₁.bA j = B₂.bA (j.cast (congrArg Extra05ESub25BodyBranch.genus h)) ∧
    B₁.bB j = B₂.bB (j.cast (congrArg Extra05ESub25BodyBranch.genus h)) := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- **UNCONDITIONAL Certificate Preservation for `B`-Twists (`outCor_twistBodyB_cert`)**:
For EVERY `Body` and EVERY `Sub25SealOutCorBodyCert Body`, twisting ANY puncture `(x₀, j₀)`
by `outCorTwistTorus true false` preserves `Sub25SealOutCorBodyCert` unconditionally! -/
def outCor_twistBodyB_cert {Body : Extra05ESub25BodyData G}
    (cert : Sub25SealOutCorBodyCert Body)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) :
    Sub25SealOutCorBodyCert (outCor_twistBody Body x₀ Q hQ j₀ true) := by
  let Body' := outCor_twistBody Body x₀ Q hQ j₀ true
  have hUnion : (⋃ y, (Body'.branch y).bodyEnv) = ⋃ y, (Body.branch y).bodyEnv :=
    congrArg Set.iUnion (funext (outCor_twistBody_bodyEnv_eq Body x₀ Q hQ j₀ true))
  have hGen (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (Body'.branch x).genus = (Body.branch x).genus := by
    dsimp only [Body', outCor_twistBody]; split_ifs with h
    · subst h; rw [hQ]; rfl
    · rfl
  have hMatch (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body'.branch x).genus) :
      (Body'.branch x).target j = (Body.branch x).target (j.cast (hGen x)) ∧
      (Body'.branch x).bA j = (Body.branch x).bA (j.cast (hGen x)) := by
    by_cases hx : x = x₀
    · subst hx
      have h1 : Body'.branch x = .punctured (outCor_twistPuncturedBranch Q j₀ true) :=
        outCor_twistBody_branch_x0 Body x Q hQ j₀ true
      let jQ : Fin Q.g := j.cast (by rw [h1]; rfl)
      have hp1 := outCor_branch_cast_proj h1 j jQ rfl
      have hp2 := outCor_branch_cast_proj hQ (j.cast (hGen x)) jQ rfl
      exact ⟨hp1.1.trans hp2.1.symm, hp1.2.1.trans hp2.2.1.symm⟩
    · have h1 : Body'.branch x = Body.branch x := by simp [Body', outCor_twistBody, hx]
      have hp := outCor_branch_eq_proj h1 j
      exact ⟨hp.1, hp.2.1⟩
  exact {
    hBody_union_cl := by rw [hUnion]; exact cert.hBody_union_cl
    hBA_sub_Mopp := fun x j => by
      dsimp only
      rw [(hMatch x j).1, (hMatch x j).2]
      exact cert.hBA_sub_Mopp x (j.cast (hGen x))
    V_inj := cert.V_inj
    hVinj_open := cert.hVinj_open
    hMod_Vinj := cert.hMod_Vinj
    hVinj_dom := cert.hVinj_dom
    hVinj_inj := cert.hVinj_inj
    U_mer := fun x j => cert.U_mer x (j.cast (hGen x))
    hUmer_open := fun x j => cert.hUmer_open x (j.cast (hGen x))
    hUmer_small := fun x j => cert.hUmer_small x (j.cast (hGen x))
    hUmer_stage1 := fun x j => by
      dsimp only; rw [(hMatch x j).1]; exact cert.hUmer_stage1 x (j.cast (hGen x))
  }

/-- **Certificate Preservation for `A`-Twists (`outCor_twistBodyA_cert`)**:
Whenever the full unit normal `S¹`-tube around `bA j₀` lies in `Set.range M_opp.disc.framing`,
twisting `(x₀, j₀)` by `outCorTwistTorus false false` ALSO preserves `Sub25SealOutCorBodyCert`! -/
def outCor_twistBodyA_cert {Body : Extra05ESub25BodyData G}
    (cert : Sub25SealOutCorBodyCert Body)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g)
    (hTube : ∀ (q : attachingRegion) (v : Euc 2), ‖v‖ = 1 →
      Q.torusMap j₀ (torusThickMap q.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0) v) ∈
        Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j₀)) (Q.target j₀).2.1.isRight).disc.framing) :
    Sub25SealOutCorBodyCert (outCor_twistBody Body x₀ Q hQ j₀ false) := by
  let Body' := outCor_twistBody Body x₀ Q hQ j₀ false
  have hUnion : (⋃ y, (Body'.branch y).bodyEnv) = ⋃ y, (Body.branch y).bodyEnv :=
    congrArg Set.iUnion (funext (outCor_twistBody_bodyEnv_eq Body x₀ Q hQ j₀ false))
  have hGen (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (Body'.branch x).genus = (Body.branch x).genus := by
    dsimp only [Body', outCor_twistBody]; split_ifs with h
    · subst h; rw [hQ]; rfl
    · rfl
  have hTarget (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body'.branch x).genus) :
      (Body'.branch x).target j = (Body.branch x).target (j.cast (hGen x)) := by
    by_cases hx : x = x₀
    · subst hx
      have h1 : Body'.branch x = .punctured (outCor_twistPuncturedBranch Q j₀ false) :=
        outCor_twistBody_branch_x0 Body x Q hQ j₀ false
      let jQ : Fin Q.g := j.cast (by rw [h1]; rfl)
      have hp1 := (outCor_branch_cast_proj h1 j jQ rfl).1
      have hp2 := (outCor_branch_cast_proj hQ (j.cast (hGen x)) jQ rfl).1
      exact hp1.trans hp2.symm
    · have h1 : Body'.branch x = Body.branch x := by simp [Body', outCor_twistBody, hx]
      exact (outCor_branch_eq_proj h1 j).1
  exact {
    hBody_union_cl := by rw [hUnion]; exact cert.hBody_union_cl
    hBA_sub_Mopp := fun x j => by
      dsimp only
      by_cases hx : x = x₀
      · subst hx
        have h1 : (outCor_twistBody Body x Q hQ j₀ false).branch x =
            .punctured (outCor_twistPuncturedBranch Q j₀ false) :=
          outCor_twistBody_branch_x0 Body x Q hQ j₀ false
        let jQ : Fin Q.g := j.cast (by rw [h1]; rfl)
        have hp1 := outCor_branch_cast_proj h1 j jQ rfl
        have hp2 := outCor_branch_cast_proj hQ (j.cast (hGen x)) jQ rfl
        have htgt : (outCor_twistPuncturedBranch Q j₀ false).target jQ = Q.target jQ := rfl
        rw [hp1.1, htgt, hp1.2.1]
        by_cases hj : jQ = j₀
        · rw [hj]
          rintro _ ⟨q, rfl⟩
          rw [outCor_twistPuncturedBranch_bA_j0_map]
          unfold torusBasisAMap
          have hθ : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
            rw [norm_rotAngle2D, norm_torusAntiE0]
          have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
            rw [norm_rotAngle2D, norm_torusBaseE0]
          rw [outCorTwistTorus_on_thick false false hθ hφ (by rw [hv]; norm_num)]
          exact hTube q _ (by rw [norm_outCorTwistRot, hv])
        · have hbA_eq : (outCor_twistPuncturedBranch Q j₀ false).bA jQ = Q.bA jQ := by
            simp [outCor_twistPuncturedBranch, hj]
          rw [hbA_eq, ← hp2.1, ← hp2.2.1]
          exact cert.hBA_sub_Mopp x (j.cast (hGen x))
      · have h1 : (outCor_twistBody Body x₀ Q hQ j₀ false).branch x = Body.branch x := by
          simp [outCor_twistBody, hx]
        have hp := outCor_branch_eq_proj h1 j
        rw [hp.1, hp.2.1]
        exact cert.hBA_sub_Mopp x (j.cast (congrArg Extra05ESub25BodyBranch.genus h1))
    V_inj := cert.V_inj
    hVinj_open := cert.hVinj_open
    hMod_Vinj := cert.hMod_Vinj
    hVinj_dom := cert.hVinj_dom
    hVinj_inj := cert.hVinj_inj
    U_mer := fun x j => cert.U_mer x (j.cast (hGen x))
    hUmer_open := fun x j => cert.hUmer_open x (j.cast (hGen x))
    hUmer_small := fun x j => cert.hUmer_small x (j.cast (hGen x))
    hUmer_stage1 := fun x j => by
      dsimp only; rw [hTarget x j]; exact cert.hUmer_stage1 x (j.cast (hGen x))
  }

end BodyTwist

#print axioms outCor_twistBodyB_cert
#print axioms outCor_twistBodyA_cert

end Poincare4DModern.Core
