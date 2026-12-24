import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedThreeLevel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Strengthen the existing Stage-2 construction with an exact base-plane
image classification. The original hot module and its interface are
unchanged; this is its construction with one additional retained invariant. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real
private lemma torusThickInv_recover_ST {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < _ ∧ _ < 3 / 2 ∧ 1 / 2 < _ ∧ _ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private def torusBasisMap_ST (f : TorusFactor) (qa : attachingRegion) : Euc4 :=
  match f with
  | .first => torusBasisAMap qa
  | .second => torusBasisBMap qa

private lemma torusBasisMap_ST_eq_ite (f : TorusFactor) (qa : attachingRegion) :
    (if (match f with | .first => false | .second => true) then torusBasisBMap qa else torusBasisAMap qa) =
      torusBasisMap_ST f qa := by
  cases f <;> rfl

private lemma torusBasisMap_ST_torus_prop (f : TorusFactor) (qa : attachingRegion) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ v ≠ 0 ∧
      torusBasisMap_ST f qa = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqa_norm_cr : 1 < ‖rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0‖ := by
    have hv0 : |qa.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qa.1.2.1 0).trans (mem_closedBall_zero_iff.mp qa.1.2.2)
    have hlt : |(1 / 8 : ℝ) * qa.1.2.1 0| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith [Real.pi_gt_three]
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * qa.1.2.1 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hcoord : (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) 0 < -1 := by
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero]; linarith
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle; linarith
  cases f
  · let θφ : BoundaryS1 × BoundaryS1 :=
      (⟨qa.1.1.1, qa.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩)
    let v : Euc2 := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0
    have hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖θφ.1.1 - torusBaseE0‖]
    exact ⟨θφ, v, by change (1 / 16 : ℝ) ≤ _; linarith, hdist,
      by dsimp [v]; rw [norm_rotAngle2D, norm_torusBaseE0],
      norm_ne_zero_iff.mp (by dsimp [v]; rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num), rfl⟩
  · let θφ : BoundaryS1 × BoundaryS1 :=
      (⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
       ⟨qa.1.1.1, qa.2⟩)
    let v : Euc2 := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0
    have hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖θφ.2.1 - torusBaseE0‖]
    exact ⟨θφ, v, by change (1 / 16 : ℝ) ≤ _; linarith, hdist,
      by dsimp [v]; rw [norm_rotAngle2D, norm_torusAntiE0],
      norm_ne_zero_iff.mp (by dsimp [v]; rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num), rfl⟩

private lemma torusBasisMap_ST_mem (f : TorusFactor) (qa : attachingRegion) :
    torusBasisMap_ST f qa ∈ modelPuncturedTorus4D := by
  obtain ⟨θφ, v, h1, _, h3, _, h5⟩ := torusBasisMap_ST_torus_prop f qa
  rw [h5]
  exact ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr h3⟩), ⟨h1, mem_univ _⟩, rfl⟩

private lemma torusBasisMap_ST_norm_v (f : TorusFactor) (qa : attachingRegion) :
    ‖torusThickInvV (torusBasisMap_ST f qa)‖ = 1 := by
  cases f
  · have hrb := torusThickInv_recover_ST
      (θ := qa.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp qa.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num)
    change ‖torusThickInvV (torusThickMap qa.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0)
      (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0))‖ = 1
    rw [hrb.2.2.2, norm_rotAngle2D, norm_torusBaseE0]
  · have hrb := torusThickInv_recover_ST
      (θ := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0) (φ := qa.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp qa.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num)
    change ‖torusThickInvV (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0) qa.1.1.1
      (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0))‖ = 1
    rw [hrb.2.2.2, norm_rotAngle2D, norm_torusAntiE0]

private lemma torusBasis_eq_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
    (f : TorusFactor) (qa : attachingRegion) :
    (match f with
      | .first => S₁.toThickened.basisA j
      | .second => S₁.toThickened.basisB j).map qa =
      S₁.torusMap j (torusBasisMap_ST f qa) := by
  cases f
  · change (S₁.toThickened.basisA j).map qa = S₁.torusMap j (torusBasisAMap qa)
    rw [S₁.basisA_eq j]
  · change (S₁.toThickened.basisB j).map qa = S₁.torusMap j (torusBasisBMap qa)
    rw [S₁.basisB_eq j]

private lemma stage2CollarH_ST_norm_invV_lt_one (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_gt : 3 / 4 < ‖p.1‖) (hr_le : ‖p.1‖ ≤ 1) (him : |p.2.im| ≤ 1 / 4) :
    ‖torusThickInvV (stage2CollarH_ST side ori s_im p)‖ < 1 := by
  have hv_lt1 : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ < 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hlt := stage2Rho_ST_norm_lt_one hr_gt hr_le him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hrec := torusThickInv_recover_ST
    (θ := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1)
    (φ := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re)
    (v := stage2CollarV_ST side s_im p.1 p.2.im)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarDir_ST_norm _ _ hqz
        · exact stage2CollarCross_ST_norm _ _ _)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarCross_ST_norm _ _ _
        · exact stage2CollarDir_ST_norm _ _ hqz)
    (by linarith)
  change ‖torusThickInvV (torusThickMap _ _ _)‖ < 1
  rwa [hrec.2.2.2]

private lemma stage2CollarH_ST_torus_prop (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_lo : 3 / 4 ≤ ‖p.1‖) (hr_lt : ‖p.1‖ < 1) (hre : |p.2.re| < 1 / 4) (him : |p.2.im| ≤ 1 / 4) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
      stage2CollarH_ST side ori s_im p = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let θv : Euc2 := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1
  let φv : Euc2 := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re
  have hθ : ‖θv‖ = 1 := by
    dsimp [θv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarDir_ST_norm _ _ hqz
    · exact stage2CollarCross_ST_norm _ _ _
  have hφ : ‖φv‖ = 1 := by
    dsimp [φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarCross_ST_norm _ _ _
    · exact stage2CollarDir_ST_norm _ _ hqz
  have hdist1 : 1 < ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    have hcr := stage2CollarCross_ST_dist_e0 side ori hre
    dsimp [θv, φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖stage2CollarDir_ST false ori p.1 - torusBaseE0‖,
        sq_nonneg ‖stage2CollarDir_ST true ori p.1 - torusBaseE0‖]
  have hv_le : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ ≤ 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hle := stage2Rho_ST_norm_le_one hr_lo (by linarith) him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hrho_pos : 0 < stage2Rho_ST ‖p.1‖ p.2.im := stage2Rho_ST_pos hr_lt him
  refine ⟨(⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    stage2CollarV_ST side s_im p.1 p.2.im,
    by change (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2; linarith,
    hdist1, hv_le, ?_, rfl⟩
  unfold stage2CollarV_ST
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;> linarith

set_option maxHeartbeats 2400000 in
/-- **Universal Stage-1-to-Stage-2 Gluing Theorem (`exists_stage2_atlas_with_base_sector_ST`)**:
Given ANY parent stage `S₁` with `E₁ : IntrinsicStageAtlas_ST S₁ (1/8) _ _ s_im₁`, an outlet
`(j, f)`, and ANY child stage `S₂ : SmoothModelSurfaceStage4D (basis{A,B} j)` meeting `S₁` only
along its attaching boundary (`S₂.thickening ∩ S₁.thickening = range (basis{A,B} j).map`),
constructs a child `IntrinsicStageAtlas_ST S₂ (1/8) _ _ s_im₂` whose:
- outer collar matches `E₁.Ψ ∘ C₁.outletChart p_j f 1` IDENTICALLY near `attachingCircle`,
- zero section maps into `S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D`,
- interior zero section (`C₂.interior ×ˢ {0}`) is **DISJOINT** from `E₁.Ψ '' C₁.zeroSection`,
  and satisfies the signed normal separation property for pairwise disjointness across outlets! -/
theorem exists_stage2_atlas_with_base_sector_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) {s_im₁ : Bool}
    (E₁ : IntrinsicStageAtlas_ST S₁ (1 / 8) (by norm_num) (by norm_num) s_im₁)
    (j : Fin S₁.toThickened.genus) (f : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D (match f with
      | .first => S₁.toThickened.basisA j
      | .second => S₁.toThickened.basisB j))
    (hS₂_inter : S₂.toThickened.thickening ∩ S₁.toThickened.thickening =
      Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map)
    (hE₁_disj_S₂ : Disjoint
      (E₁.Ψ '' (oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
        (by norm_num) (by norm_num)).zeroSection)
      (S₂.toThickened.thickening \ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map))
    (hE₁_base_disj : ∀ z ∈ (oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
        (by norm_num) (by norm_num)).puncturedDisk,
      ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D →
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 → v ≠ 0 →
        E₁.Ψ ((oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
          (by norm_num) (by norm_num)).planeInclusion z, 0) ≠
          S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) :
    let side : Bool := match f with | .first => false | .second => true
    let s_im₂ : Bool := stage2OutImSign_ST side (E₁.oriPos j) s_im₁
    let C₁ := oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) (by norm_num)
    let p_j := oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) j
    let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
    ∃ E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂,
      (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart p_j f 1) ∧
      (E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E₁.Ψ '' C₁.zeroSection) ∧
      (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
        E₂.Ψ x ∈ S₂.toThickened.thickening ∨
        ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
          θφ ∈ torusPunctured2D ∧
          1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
          ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
          E₂.Ψ x = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) ∧
      (∀ z ∈ C₂.puncturedDisk,
        E₂.Ψ (C₂.planeInclusion z,0) ∈
          S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos) ∪
            S₁.torusMap j '' modelPuncturedTorus4D) := by
  classical
  intro side s_im₂ C₁ p_j C₂
  let ori : Bool := E₁.oriPos j
  -- Step 1: Build `E₂_inner` on `S₂` via `exists_intrinsic_oai_stage_embedding_A9`!
  obtain ⟨flipIso, t₀, hIso⟩ := exists_oaiEuc2Iso_rotation_ST
  let H_rot : ℝ → ℝ := fun t => t₀ + turnBridgeShifted_ST t
  have hH_cd : ContDiff ℝ ∞ H_rot := contDiff_const.add turnBridgeShifted_ST_contDiff
  have hH_pos : ∀ t, 0 < deriv H_rot t := fun t => by
    have hd : HasDerivAt H_rot (deriv turnBridgeShifted_ST t) t := by
      have h1 := (hasDerivAt_const t t₀).add ((turnBridgeShifted_ST_contDiff.differentiable (by simp) t).hasDerivAt)
      rw [zero_add] at h1
      exact h1
    rw [hd.deriv]; exact turnBridgeShifted_ST_deriv_pos t
  have hH_per : ∀ t, H_rot (t + 1) = H_rot t + 1 := fun t => by
    dsimp [H_rot]; rw [turnBridgeShifted_ST_add_one]; ring
  let G_outer : ℂ → ℂ := circleCollarIsoRev_A9 H_rot
  let reflBase₂ : Bool := (side && !ori) != flipIso
  have hG_outer_eq : ∀ z : ℂ, 4 / 5 ≤ ‖z‖ →
      (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id) (oaiEuc2Iso.symm (G_outer z)) =
        ‖z‖ • stage2CollarDir_ST side ori z := by
    intro z hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let f_rot : unitCircle → unitCircle := fun u => circleParam t₀ * oaiCircleBridge_A9 u
    have hf_rot : ∀ t : ℝ, f_rot (circleParam t) = circleParam (H_rot t) := fun t => by
      simp [f_rot, H_rot, circleParam_add, oaiCircleBridge_A9_eq_turnBridgeShifted]
    have hG := circleCollarIsoRev_A9_eq_circle_map hf_rot hz
    change (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id) (oaiEuc2Iso.symm (circleCollarIsoRev_A9 H_rot z)) = _
    rw [hG, ← Complex.real_smul, map_smul]
    have hsm : (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id)
        (‖z‖ • oaiEuc2Iso.symm (f_rot (radialDirection z)).val) =
        ‖z‖ • (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id)
          (oaiEuc2Iso.symm (f_rot (radialDirection z)).val) := by
      cases reflBase₂ <;> simp
    rw [hsm]; congr 1
    have hval : (f_rot (radialDirection z)).val = (circleParam t₀).val * bridgeUnit_ST z := by
      change (circleParam t₀).val * (oaiCircleBridge_A9 (radialDirection z)).val = _
      rw [bridgeUnit_ST_eq hzne]
    rw [hval, ← hIso (bridgeUnit_ST z), LinearIsometryEquiv.symm_apply_apply]
    unfold stage2CollarDir_ST
    dsimp only [reflBase₂]
    have hrefl_aux (b fl : Bool) (v : Euc2) :
        (if (b != fl) then (euc2Refl1_A9 : Euc2 → Euc2) else id)
          ((if fl then (euc2Refl1_A9 : Euc2 → Euc2) else id) v) =
          (if b then (euc2Refl1_A9 : Euc2 → Euc2) else id) v := by
      cases b <;> cases fl <;> simp [euc2Refl1_A9_self]
    exact hrefl_aux (side && !ori) flipIso _
  obtain ⟨E₂_in⟩ := exists_intrinsic_oai_stage_embedding_A9 S₂ (1 / 8) (by norm_num) (by norm_num)
    reflBase₂ (G_outer := G_outer)
    (hG_cd := (circleCollarIsoRev_A9_contDiffOn hH_cd hH_per).mono fun z hz => norm_ne_zero_iff.mp (by linarith [show 1 / 4 < ‖z‖ from hz]))
    (hG_norm := fun z hz => circleCollarIsoRev_A9_norm H_rot (norm_ne_zero_iff.mp (by linarith)))
    (hG_id := fun z hz hle => circleCollarIsoRev_A9_eq_id (norm_ne_zero_iff.mp (by linarith)) (by linarith))
    (hG_inj := (circleCollarIsoRev_A9_injOn hH_cd hH_pos hH_per).mono fun z hz => norm_ne_zero_iff.mp (by linarith [show 1 / 4 < ‖z‖ from hz]))
    (hG_bij := fun z hz => circleCollarIsoRev_A9_bijective_fderiv hH_cd hH_pos hH_per (norm_ne_zero_iff.mp (by linarith)))
    (R_v := 1 / 128) (hRv_pos := by norm_num)
    (N_norm := stage2NormBridge_ST side ori s_im₁)
    (N_in := fun w => WithLp.toLp 2 ![w.re, (if s_im₂ then (1 : ℝ) else -1) * w.im])
    (hN_cd := (stage2NormBridge_ST_contDiffOn side ori s_im₁).mono
      (prod_mono Subset.rfl (ball_subset_ball (by norm_num))))
    (hN_zero := stage2NormBridge_ST_zero side ori s_im₁)
    (hN_in := fun r hr w _ => stage2NormBridge_ST_eq_in side ori s_im₁ hr w)
    (hN_le1 := fun r w hw => stage2NormBridge_ST_norm_le_one side ori s_im₁ r (mem_ball_zero_iff.mp hw))
    (hN_bij := fun r w hw => stage2NormBridge_ST_bijective_fderiv side ori s_im₁ r
      (ball_subset_ball (by norm_num) hw))
  -- Step 2: Choose uniform normal radius `R_w` small enough for `E₂_in.R_dom`, `R_inj`,
  -- `stage2Rho_ST_strict_deriv`, `stage2NormalAdj_ST` norm `≤ 1`, and `S₁.torusOpenDom j`!
  obtain ⟨R_inj, hRinj_pos, hRinj_lt, hE₂_inj_thick⟩ := E₂_in.toAtlas_ST.exists_injOn_thickened_surface_ST
  obtain ⟨R_ρ, hRρ_pos, hRρ_le, hRρ_deriv⟩ := exists_stage2Rho_ST_strict_deriv
  let R_w : ℝ := min (min (min (E₂_in.R_dom / 2) R_inj) (R_ρ / 2)) (1 / 256)
  have hRw_pos : 0 < R_w :=
    lt_min (lt_min (lt_min (half_pos E₂_in.R_dom_pos) hRinj_pos) (half_pos hRρ_pos)) (by norm_num)
  have hRw_dom : R_w < E₂_in.R_dom :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt (half_lt_self E₂_in.R_dom_pos)
  have hRw_inj : R_w ≤ R_inj :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hRw_ρ : R_w < R_ρ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hRρ_pos)
  have hRw_256 : R_w ≤ 1 / 256 := min_le_right _ _
  -- Step 3: Glue `F_in` (from `E₂_in` via `stage2RadMap_ST`) and `F_out` (from `S₁.torusMap j ∘ stage2CollarH_ST`)
  -- across the seam `‖u‖ = 1` (corresponding to `‖z‖ = 3/4` via `z = (3/4) • u`, `w = R_w • v`)!
  let L_sc (q : Euc4) : complexTwoSpace :=
    ((3 / 4 : ℝ) • (euc2ToComplex_A9 (euc4ToEuc2Prod q).1),
     R_w • (euc2ToComplex_A9 (euc4ToEuc2Prod q).2))
  let scaleComplex (c : ℝ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => c • z
        invFun := fun z => c⁻¹ • z
        left_inv := fun z => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        right_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        map_add' := fun x y => smul_add c x y
        map_smul' := fun r x => smul_comm c r x }
  let L_sc_cle : Euc4 ≃L[ℝ] complexTwoSpace :=
    euc2ProdToEuc4CLE_ST.symm.trans
      ((euc2ToComplex_A9.toContinuousLinearEquiv.trans (scaleComplex (3 / 4) (by norm_num))).prodCongr
        (euc2ToComplex_A9.toContinuousLinearEquiv.trans (scaleComplex R_w hRw_pos.ne')))
  have hLsc_eq : (⇑L_sc_cle : Euc4 → complexTwoSpace) = L_sc := by
    funext q; rfl
  have hLsc_norm1 (q : Euc4) : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := by
    simp [L_sc]
  have hLsc_norm2 (q : Euc4) : ‖(L_sc q).2‖ = R_w * ‖(euc4ToEuc2Prod q).2‖ := by
    simp [L_sc, abs_of_pos hRw_pos]
  let F_in : Euc4 → M := fun q =>
    E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc q).1), (L_sc q).2)
  let F_out : Euc4 → M := fun q =>
    S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc q))
  -- Verify `O_in` (`7/8 < ‖u‖ < 1 + ε_in, ‖v‖ < 1 + ε_in`) where `F_in` is smooth & regular:
  have hObase_open : IsOpen (E₂_in.O_base) := E₂_in.open_O_base
  have hbase_ann : {z : ℂ | 7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ E₂_in.O_base := fun z hz => by
    apply E₂_in.puncturedDisk_sub_O_base
    have hu : oaiEuc2Iso (oaiEuc2Iso.symm z) = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
    refine ⟨by simpa using hz.2, fun k => ?_⟩
    have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
    have htr : ‖oaiEuc2Iso.symm z‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
        ‖oaiEuc2Iso.symm z - punctureCenter S₂.toThickened.genus k‖ :=
      norm_sub_norm_le _ _
    have hr := punctureRadius_pos S₂.genus_pos
    rw [LinearIsometryEquiv.norm_map] at htr
    nlinarith [hz.1, norm_nonneg (punctureCenter S₂.toThickened.genus k)]
  let U_in : Set Euc4 :=
    {q | 11 / 12 < ‖(euc4ToEuc2Prod q).1‖ ∧ stage2RadMap_ST (L_sc q).1 ∈ E₂_in.O_base ∧
      ‖(L_sc q).2‖ < E₂_in.R_dom}
  have hU_in_open : IsOpen U_in :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (((stage2RadMap_ST_contDiff.continuous.comp (continuous_fst.comp L_sc_cle.continuous)).isOpen_preimage _ E₂_in.open_O_base).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp L_sc_cle.continuous)) continuous_const))
  have hSub_in : {q : Euc4 | 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_in := by
    intro q ⟨hlo, hhi, hv⟩
    have hn1 : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := hLsc_norm1 q
    have hrm_eq : stage2RadMap_ST (L_sc q).1 = euc2ToComplex_A9 (euc4ToEuc2Prod q).1 := by
      rw [stage2RadMap_ST_eq_four_thirds (by linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    refine ⟨by linarith, hbase_ann ?_, ?_⟩
    · show 7 / 8 ≤ ‖stage2RadMap_ST (L_sc q).1‖ ∧ ‖stage2RadMap_ST (L_sc q).1‖ ≤ 1
      rw [hrm_eq, LinearIsometryEquiv.norm_map]; exact ⟨by linarith, hhi⟩
    · rw [hLsc_norm2 q]; nlinarith
  have hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in := by
    let g_in : Euc4 → Euc4 := fun q => oaiComplexToEuc4_A9 (stage2RadMap_ST (L_sc q).1, (L_sc q).2)
    have hg_cd : ContDiff ℝ ∞ g_in :=
      oaiComplexToEuc4_A9.contDiff.comp
        ((stage2RadMap_ST_contDiff.comp (contDiff_fst.comp L_sc_cle.contDiff)).prodMk
          (contDiff_snd.comp L_sc_cle.contDiff))
    have hmaps : MapsTo g_in U_in (oaiEuc4ToComplex_A9 ⁻¹' (E₂_in.O_base ×ˢ ball 0 E₂_in.R_dom)) := by
      intro q hq
      rw [mem_preimage]
      dsimp only [g_in]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hq.2.1, mem_ball_zero_iff.mpr hq.2.2⟩
    have hcomp_eq : EqOn F_in (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) ∘ g_in) U_in := by
      intro q _
      change _ = E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _)))
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
    exact (E₂_in.base_smooth.comp hg_cd.contMDiff.contMDiffOn hmaps).congr hcomp_eq
  have hF_in_bij : ∀ q ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in q) ∘ F_in) q) := by
    intro q hq
    let g_in : Euc4 → Euc4 := fun x => oaiComplexToEuc4_A9 (stage2RadMap_ST (L_sc x).1, (L_sc x).2)
    have hg_cd : ContDiff ℝ ∞ g_in :=
      oaiComplexToEuc4_A9.contDiff.comp
        ((stage2RadMap_ST_contDiff.comp (contDiff_fst.comp L_sc_cle.contDiff)).prodMk
          (contDiff_snd.comp L_sc_cle.contDiff))
    have hg_bij : Function.Bijective (fderiv ℝ g_in q) := by
      have hpair_bij : Function.Bijective (fderiv ℝ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) (L_sc q)) := by
        have hfd : HasFDerivAt (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2))
            ((fderiv ℝ stage2RadMap_ST (L_sc q).1).prodMap (ContinuousLinearMap.id ℝ ℂ)) (L_sc q) :=
          ((stage2RadMap_ST_contDiff.differentiable (by simp) _).hasFDerivAt.comp (L_sc q)
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        rw [hfd.fderiv]
        exact (stage2RadMap_ST_bijective_fderiv (L_sc q).1).prodMap Function.bijective_id
      have hpair_diff : DifferentiableAt ℝ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) (L_sc_cle q) :=
        ((stage2RadMap_ST_contDiff.comp contDiff_fst).prodMk contDiff_snd).differentiable (by simp) _
      have h1 : g_in = oaiComplexToEuc4_A9 ∘ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) ∘ L_sc_cle := by
        funext x; simp [g_in, hLsc_eq]
      rw [h1, fderiv_comp q oaiComplexToEuc4_A9.differentiableAt (hpair_diff.comp q L_sc_cle.differentiableAt),
        fderiv_comp q hpair_diff L_sc_cle.differentiableAt,
        oaiComplexToEuc4_A9.fderiv, L_sc_cle.fderiv, show L_sc_cle q = L_sc q from congrFun hLsc_eq q]
      exact (oaiComplexToEuc4_A9.bijective.comp hpair_bij).comp L_sc_cle.bijective
    have hbase_mem : (stage2RadMap_ST (L_sc q).1, (L_sc q).2) ∈ E₂_in.O_base ×ˢ ball 0 E₂_in.R_dom :=
      ⟨hq.2.1, mem_ball_zero_iff.mpr hq.2.2⟩
    have hbase_bij := E₂_in.base_bij _ hbase_mem
    have hbase_cd : ContDiffAt ℝ ∞
        (chartAt Euc4 (F_in q) ∘ ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (g_in q) := by
      have hopen_pre : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' (E₂_in.O_base ×ˢ ball (0 : ℂ) E₂_in.R_dom)) :=
        oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E₂_in.open_O_base.prod isOpen_ball)
      have hm_cd := E₂_in.base_smooth.contMDiffAt (x := g_in q)
        (hopen_pre.mem_nhds (by simpa [g_in] using hbase_mem))
      have hval_eq : ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (g_in q) = F_in q := by
        change E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_in q))
          (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (g_in q)) :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_in q))
          (hval_eq.symm ▸ mem_chart_source Euc4 (F_in q))
      exact contMDiffAt_iff_contDiffAt.mp (hch.comp (g_in q) hm_cd)
    have hEq_f : chartAt Euc4 (F_in q) ∘ F_in =
        (chartAt Euc4 (F_in q) ∘ ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) ∘ g_in := by
      funext x
      change chartAt Euc4 (F_in q) (F_in x) =
        chartAt Euc4 (F_in q) (E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _))))
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
    rw [hEq_f, fderiv_comp q (hbase_cd.differentiableAt (by simp)) (hg_cd.differentiable (by simp) q)]
    exact hbase_bij.comp hg_bij
  -- Check `F_in` agrees with `S₂.baseMap (stage2CollarDir_ST ..., stage2NormalAdj_ST ...)` on `15/16 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1`:
  have hF_in_eq_base : ∀ q : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      F_in q = S₂.baseMap (euc2ProdToEuc4
        (‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
         stage2NormalAdj_ST side ori s_im₁ (L_sc q).2)) := by
    intro q hlo hhi hv
    have hrm_eq : stage2RadMap_ST (L_sc q).1 = euc2ToComplex_A9 (euc4ToEuc2Prod q).1 := by
      rw [stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q]; linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    have hnorm_rm : ‖stage2RadMap_ST (L_sc q).1‖ = ‖(euc4ToEuc2Prod q).1‖ := by
      rw [hrm_eq, LinearIsometryEquiv.norm_map]
    have hmem_O : stage2RadMap_ST (L_sc q).1 ∈ E₂_in.O_base :=
      hbase_ann ⟨by rw [hnorm_rm]; linarith, by rw [hnorm_rm]; exact hhi⟩
    have hmem_R : (L_sc q).2 ∈ ball (0 : ℂ) E₂_in.R_dom := by
      rw [mem_ball_zero_iff, hLsc_norm2 q]; nlinarith
    dsimp only [F_in]
    rw [E₂_in.outer_base_eq _ (by rw [hnorm_rm]; linarith) hmem_O _ hmem_R]
    rw [hG_outer_eq _ (by rw [hnorm_rm]; linarith), hnorm_rm,
      stage2NormBridge_ST_eq_adj side ori s_im₁ (by linarith)]
    have hdir_sc : stage2CollarDir_ST side ori (stage2RadMap_ST (L_sc q).1) =
        stage2CollarDir_ST side ori (L_sc q).1 := by
      have hz : (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q]; linarith)
      have hz' : stage2RadMap_ST (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_rm]; linarith)
      unfold stage2CollarDir_ST
      rw [bridgeUnit_ST_eq hz, bridgeUnit_ST_eq hz', stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q]; linarith),
        radialDirection_smul (by norm_num : (0 : ℝ) < 4 / 3)]
    rw [hdir_sc]
  have hAdj_le : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ‖stage2NormalAdj_ST side ori s_im₁ (L_sc q).2‖ ≤ 1 := by
    intro q hv
    have h2 : ‖(L_sc q).2‖ < 1 / 128 := by rw [hLsc_norm2 q]; nlinarith
    have := stage2NormBridge_ST_norm_le_one side ori s_im₁ 1 h2
    rwa [stage2NormBridge_ST_eq_adj side ori s_im₁ (by norm_num)] at this
  have hF_in_inj : InjOn F_in {q : Euc4 | 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [hF_in_eq_base q₁ hq₁.1 hq₁.2.1 hq₁.2.2, hF_in_eq_base q₂ hq₂.1 hq₂.2.1 hq₂.2.2] at hEq
    have hmem_pb (q : Euc4) (hq : 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
        euc2ProdToEuc4 (‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
          stage2NormalAdj_ST side ori s_im₁ (L_sc q).2) ∈
          handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      have hqz : (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q]; linarith [hq.1])
      have hnu : ‖‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1‖ = ‖(euc4ToEuc2Prod q).1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hq.1]),
          stage2CollarDir_ST_norm side ori hqz, mul_one]
      let p : StandardHandle :=
        (⟨‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
            mem_closedBall_zero_iff.mpr (hnu.le.trans hq.2.1)⟩,
         ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q).2,
            mem_closedBall_zero_iff.mpr (hAdj_le q hq.2.2)⟩)
      refine ⟨p, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have hr := punctureRadius_pos S₂.genus_pos
      change punctureRadius S₂.toThickened.genus ≤ ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖
      linarith [hnu, hq.1, norm_nonneg (punctureCenter S₂.toThickened.genus k)]
    have hEuc := S₂.injOn_base (hmem_pb q₁ hq₁) (hmem_pb q₂ hq₂) hEq
    have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hEuc
    have h2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hEuc
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hqz₁ : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith [hq₁.1])
    have hqz₂ : (L_sc q₂).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₂]; linarith [hq₂.1])
    have hn_eq : ‖(euc4ToEuc2Prod q₁).1‖ = ‖(euc4ToEuc2Prod q₂).1‖ := by
      have := congrArg norm h1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [hq₁.1]), abs_of_pos (by linarith [hq₂.1]),
        stage2CollarDir_ST_norm side ori hqz₁, stage2CollarDir_ST_norm side ori hqz₂, mul_one, mul_one] at this
      exact this
    have hdir_eq : stage2CollarDir_ST side ori (L_sc q₁).1 = stage2CollarDir_ST side ori (L_sc q₂).1 :=
      smul_right_injective Euc2 (by linarith [hq₁.1]) (hn_eq ▸ h1)
    have hrad_eq : radialDirection (L_sc q₁).1 = radialDirection (L_sc q₂).1 := by
      have hb_eq : bridgeUnit_ST (L_sc q₁).1 = bridgeUnit_ST (L_sc q₂).1 := by
        apply euc2ToComplex_A9.symm.injective
        unfold stage2CollarDir_ST at hdir_eq
        generalize hb : (side && !ori) = b at hdir_eq
        cases b
        · simpa using hdir_eq
        · exact euc2Refl1_A9.injective (by simpa using hdir_eq)
      rw [bridgeUnit_ST_eq hqz₁, bridgeUnit_ST_eq hqz₂] at hb_eq
      exact oaiCircleBridge_A9_bijective.1 (Subtype.ext hb_eq)
    have hu_eq : (euc4ToEuc2Prod q₁).1 = (euc4ToEuc2Prod q₂).1 := by
      apply euc2ToComplex_A9.injective
      apply smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0)
      change (L_sc q₁).1 = (L_sc q₂).1
      rw [← scale_radialDirection (L_sc q₁).1, ← scale_radialDirection (L_sc q₂).1,
        hLsc_norm1 q₁, hLsc_norm1 q₂, hn_eq, hrad_eq]
    have hv_eq : (euc4ToEuc2Prod q₁).2 = (euc4ToEuc2Prod q₂).2 := by
      apply euc2ToComplex_A9.injective
      apply smul_right_injective ℂ hRw_pos.ne'
      change (L_sc q₁).2 = (L_sc q₂).2
      have hre : (L_sc q₁).2.re = (L_sc q₂).2.re := by
        have h0 := congrArg (fun v : Euc2 => v 0) h2
        simp only [stage2NormalAdj_ST, Matrix.cons_val_zero] at h0
        generalize hb : (!side && !ori) = b at h0
        cases b <;> simp at h0 <;> exact h0
      have him : (L_sc q₁).2.im = (L_sc q₂).2.im := by
        have h1' := congrArg (fun v : Euc2 => v 1) h2
        simp only [stage2NormalAdj_ST, Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
        have ha_eq : Real.arcsin (L_sc q₁).2.im = Real.arcsin (L_sc q₂).2.im := by
          generalize hb : (side == s_im₁) = b at h1'
          cases b <;> simp at h1' <;> linarith
        have hlt₁ : |(L_sc q₁).2.im| ≤ 1 := by
          have h := Complex.abs_im_le_norm (L_sc q₁).2
          rw [hLsc_norm2 q₁] at h; nlinarith [hq₁.2.2, hRw_256]
        have hlt₂ : |(L_sc q₂).2.im| ≤ 1 := by
          have h := Complex.abs_im_le_norm (L_sc q₂).2
          rw [hLsc_norm2 q₂] at h; nlinarith [hq₂.2.2, hRw_256]
        have := congrArg Real.sin ha_eq
        rwa [Real.sin_arcsin (abs_le.mp hlt₁).1 (abs_le.mp hlt₁).2,
          Real.sin_arcsin (abs_le.mp hlt₂).1 (abs_le.mp hlt₂).2] at this
      exact Complex.ext hre him
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
  -- Now verify `U_out` and `F_out` hypotheses for `exists_glued_4d_annulus_seam_A9` with `r_hi = 4/3 + 1/96`!
  let r_hi : ℝ := 4 / 3 + 1 / 96
  let R_w_open : ℝ := min (R_ρ) (1 / 4)
  let U_out : Set Euc4 :=
    L_sc_cle ⁻¹' (stage2CollarOpenDom_ST R_w_open ∩ stage2CollarH_ST side ori s_im₁ ⁻¹' S₁.torusOpenDom j)
  have hU_out_open : IsOpen U_out := by
    have hinner : IsOpen (stage2CollarOpenDom_ST R_w_open ∩
        stage2CollarH_ST side ori s_im₁ ⁻¹' S₁.torusOpenDom j) :=
      ((stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).mono
        (stage2CollarOpenDom_ST_sub R_w_open)).continuousOn.isOpen_inter_preimage
        (stage2CollarOpenDom_ST_open R_w_open) (S₁.isOpen_torusOpenDom j)
    exact L_sc_cle.continuous.isOpen_preimage _ hinner
  have hSub_out : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_out := by
    intro q ⟨h1, hhi, hv⟩
    have hn1 : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := hLsc_norm1 q
    have hn2 : ‖(L_sc q).2‖ ≤ R_w := by rw [hLsc_norm2 q]; nlinarith
    have hre : |(L_sc q).2.re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt (by linarith)
    have him_R : |(L_sc q).2.im| < R_w_open :=
      (Complex.abs_im_le_norm _).trans_lt (lt_min (by linarith) (by linarith))
    have hmem_dom : L_sc q ∈ stage2CollarOpenDom_ST R_w_open :=
      ⟨by linarith, by dsimp [r_hi] at hhi; linarith, hre, him_R⟩
    have hmem_tor : stage2CollarH_ST side ori s_im₁ (L_sc q) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁ (by linarith)
        (by dsimp [r_hi] at hhi; linarith) hre (him_R.le.trans (min_le_right _ _))
    exact ⟨by rwa [hLsc_eq], by rw [hLsc_eq]; exact S₁.torus_subset_dom j hmem_tor⟩
  have hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have hH_cd : ContDiffOn ℝ ∞ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) U_out :=
      ((stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).mono
        (stage2CollarOpenDom_ST_sub R_w_open)).comp L_sc_cle.contDiff.contDiffOn (fun q hq => hq.1)
    have hEq_out : F_out = S₁.torusMap j ∘ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) := by
      funext q; simp [F_out, hLsc_eq]
    rw [hEq_out]
    exact (S₁.contMDiffOn_torusMap j).comp hH_cd.contMDiffOn (fun q hq => hq.2)
  have hF_out_bij : ∀ q ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out q) ∘ F_out) q) := by
    intro q hq
    have hH_at : ContDiffAt ℝ ∞ (stage2CollarH_ST side ori s_im₁) (L_sc q) :=
      (stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).contDiffAt
        ((stage2CollarDom_ST_open R_w_open).mem_nhds (stage2CollarOpenDom_ST_sub R_w_open (hLsc_eq ▸ hq.1)))
    have hH_bij : Function.Bijective (fderiv ℝ (stage2CollarH_ST side ori s_im₁) (L_sc q)) :=
      stage2CollarH_ST_bijective_fderiv side ori s_im₁ (min_le_right _ _)
        (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans (min_le_left _ _))) (hLsc_eq ▸ hq.1)
    have htm_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out q) ∘ S₁.torusMap j)
        (stage2CollarH_ST side ori s_im₁ (L_sc q)) := by
      have hm := (S₁.contMDiffOn_torusMap j).contMDiffAt
        ((S₁.isOpen_torusOpenDom j).mem_nhds (hLsc_eq ▸ hq.2))
      have hch := contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_out q))
        (mem_chart_source Euc4 (F_out q))
      exact contMDiffAt_iff_contDiffAt.mp (hch.comp (stage2CollarH_ST side ori s_im₁ (L_sc q)) hm)
    have htm_bij := S₁.bij_fderiv_torusMap j _ (hLsc_eq ▸ hq.2)
    have hEq_f : chartAt Euc4 (F_out q) ∘ F_out =
        (chartAt Euc4 (F_out q) ∘ S₁.torusMap j) ∘ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) := by
      funext x; simp [F_out, hLsc_eq]
    have hLsc_q : L_sc_cle q = L_sc q := congrFun hLsc_eq q
    have hH_at' : DifferentiableAt ℝ (stage2CollarH_ST side ori s_im₁) (L_sc_cle q) :=
      hLsc_q.symm ▸ hH_at.differentiableAt (by simp)
    rw [hEq_f, fderiv_comp q (by rw [Function.comp_apply, hLsc_q]; exact htm_cd.differentiableAt (by simp))
      (hH_at'.comp q L_sc_cle.differentiableAt),
      fderiv_comp q hH_at' L_sc_cle.differentiableAt, L_sc_cle.fderiv, hLsc_q]
    exact (htm_bij.comp hH_bij).comp L_sc_cle.bijective
  have hF_out_inj : InjOn F_out {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hm₁ := hSub_out hq₁
    have hm₂ := hSub_out hq₂
    have ht₁ := stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
      (by rw [hLsc_norm1 q₁]; linarith [hq₁.1])
      (by rw [hLsc_norm1 q₁]; dsimp [r_hi] at hq₁; linarith [hq₁.2.1])
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₁]; nlinarith [hq₁.2.2]))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₁]; nlinarith [hq₁.2.2]))
    have ht₂ := stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
      (by rw [hLsc_norm1 q₂]; linarith [hq₂.1])
      (by rw [hLsc_norm1 q₂]; dsimp [r_hi] at hq₂; linarith [hq₂.2.1])
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₂]; nlinarith [hq₂.2.2]))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₂]; nlinarith [hq₂.2.2]))
    have hH_eq := S₁.injOn_torus j ht₁ ht₂ hEq
    have hL_eq := stage2CollarH_ST_injOn side ori s_im₁ (min_le_right _ _)
      (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans (min_le_left _ _)))
      (hLsc_eq ▸ hm₁.1) (hLsc_eq ▸ hm₂.1) hH_eq
    exact L_sc_cle.injective (by simpa [hLsc_eq] using hL_eq)
  have hSeam : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ = 1 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → F_in q = F_out q := by
    intro q h1 hv
    rw [hF_in_eq_base q (by linarith) h1.le hv, h1, one_smul]
    have hL1 : ‖(L_sc q).1‖ = 3 / 4 := by rw [hLsc_norm1 q, h1, mul_one]
    have hw₁ : |(L_sc q).2.im| ≤ 1 / 4 :=
      (Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith)
    have hH_at := stage2CollarH_ST_at_seam side ori s_im₁ hL1 (hAdj_le q hv) hw₁
    dsimp only [F_out]
    rw [hH_at]
    let u_dir : BoundaryS1 := ⟨stage2CollarDir_ST side ori (L_sc q).1,
      mem_sphere_zero_iff_norm.mpr (stage2CollarDir_ST_norm side ori (norm_ne_zero_iff.mp (by linarith)))⟩
    let v_adj : ClosedD2 := ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q).2, mem_closedBall_zero_iff.mpr (hAdj_le q hv)⟩
    let qa : attachingRegion := ⟨(boundaryS1ToD2 u_dir, v_adj), u_dir.2⟩
    have hb_eq : S₂.baseMap (handleToEuc4 qa.1) =
        (match f with | .first => S₁.toThickened.basisA j | .second => S₁.toThickened.basisB j).map qa :=
      S₂.agrees_b qa
    rw [torusBasisMap_ST_eq_ite f qa]
    exact hb_eq.trans (torusBasis_eq_ST S₁ j f qa)
  have hDisj : ∀ q₁ q₂ : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q₁).1‖ → ‖(euc4ToEuc2Prod q₁).1‖ < 1 →
      ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod q₂).1‖ → ‖(euc4ToEuc2Prod q₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod q₂).2‖ ≤ 1 →
      F_in q₁ ≠ F_out q₂ := by
    intro q₁ q₂ h1lo h1lt h1v h2lo h2hi h2v hEq
    -- `F_in q₁ ∈ S₂.thickening` and `F_out q₂ ∈ S₁.thickening`, so `F_in q₁ ∈ range (basis{A,B} j).map`!
    -- But `S₂.agrees_b` + `S₂.injOn_base` forces `‖u₁‖ = 1`, contradicting `‖u₁‖ < 1`!
    have hmem2 : F_in q₁ ∈ S₂.toThickened.thickening := by
      rw [hF_in_eq_base q₁ h1lo h1lt.le h1v, S₂.thickening_eq]
      refine Or.inl ⟨_, ?_, rfl⟩
      have hqz : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith)
      have hnu : ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ = ‖(euc4ToEuc2Prod q₁).1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
      let p : StandardHandle :=
        (⟨‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1,
            mem_closedBall_zero_iff.mpr (hnu.le.trans h1lt.le)⟩,
         ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q₁).2,
            mem_closedBall_zero_iff.mpr (hAdj_le q₁ h1v)⟩)
      refine ⟨p, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hmem1 : F_out q₂ ∈ S₁.toThickened.thickening := by
      rw [S₁.thickening_eq]
      refine Or.inr (mem_iUnion.mpr ⟨j, _, ?_, rfl⟩)
      exact stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hLsc_norm1 q₂]; linarith) (by rw [hLsc_norm1 q₂]; dsimp [r_hi] at h2hi; linarith)
        ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₂]; nlinarith))
        ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₂]; nlinarith))
    have hinter : F_in q₁ ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
      rw [← hS₂_inter]; exact ⟨hmem2, hEq ▸ hmem1⟩
    obtain ⟨qa, hqa⟩ := hinter
    rw [← S₂.agrees_b qa, hF_in_eq_base q₁ h1lo h1lt.le h1v] at hqa
    have hqz : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith)
    have hnu : ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ = ‖(euc4ToEuc2Prod q₁).1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
    let p₁ : StandardHandle :=
      (⟨‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1,
          mem_closedBall_zero_iff.mpr (hnu.le.trans h1lt.le)⟩,
       ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q₁).2,
          mem_closedBall_zero_iff.mpr (hAdj_le q₁ h1v)⟩)
    have hp₁_mem : handleToEuc4 p₁ ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨p₁, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p₁.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p₁.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hqa_mem : handleToEuc4 qa.1 ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨qa.1, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖qa.1.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖qa.1.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have h1 := mem_sphere_zero_iff_norm.mp qa.2
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hE := S₂.injOn_base hqa_mem hp₁_mem hqa
    have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hE
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp qa.2] at hn1
    change (1 : ℝ) = ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ at hn1
    rw [hnu] at hn1; linarith
  -- Step 4: Call `exists_glued_4d_annulus_seam_A9` with `r_hi_glue = 5/4` so `1 + ε_hi < 5/4 < 4/3`,
  -- leaving an open collar `(r_cut_hi, 15/16)` where `F_glued = F_out` identically before reaching `‖z‖ = 1`!
  let r_hi_glue : ℝ := 5 / 4
  have hSub_out_glue : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi_glue ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_out := fun q hq =>
    hSub_out ⟨hq.1, hq.2.1.trans (by dsimp [r_hi_glue, r_hi]; norm_num), hq.2.2⟩
  have hF_out_inj_glue : InjOn F_out {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi_glue ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    refine hF_out_inj.mono ?_
    intro q hq
    exact ⟨hq.1, hq.2.1.trans (by dsimp [r_hi_glue, r_hi]; norm_num), hq.2.2⟩
  have hDisj_glue : ∀ q₁ q₂ : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q₁).1‖ → ‖(euc4ToEuc2Prod q₁).1‖ < 1 →
      ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod q₂).1‖ → ‖(euc4ToEuc2Prod q₂).1‖ ≤ r_hi_glue → ‖(euc4ToEuc2Prod q₂).2‖ ≤ 1 →
      F_in q₁ ≠ F_out q₂ := fun q₁ q₂ h1 h2 h3 h4 h5 h6 =>
    hDisj q₁ q₂ h1 h2 h3 h4 (h5.trans (by dsimp [r_hi_glue, r_hi]; norm_num)) h6
  obtain ⟨δ_g, ε_hi, W_glued, F_glued, _, hδ_pos, hδ_le, hrlo_lt, hε_pos, hε_lt,
      hWg_open, hWg_sub, hFg_cd, hFg_bij, hFg_inj, _, _, _, _, hFg_in, hFg_out, hFg_in_img, hFg_out_img⟩ :=
    exists_glued_4d_annulus_seam_A9 (r_lo := 15 / 16) (r_hi := r_hi_glue)
      (by norm_num) (by norm_num) (by dsimp [r_hi_glue]; norm_num)
      hU_in_open hU_out_open hSub_in hSub_out_glue hF_in_cd hF_in_bij hF_in_inj
      hF_out_cd hF_out_bij hF_out_inj_glue hSeam hDisj_glue
  have hLsc_symm_norm1 (p : complexTwoSpace) :
      ‖(euc4ToEuc2Prod (L_sc_cle.symm p)).1‖ = (4 / 3 : ℝ) * ‖p.1‖ := by
    have h1 := hLsc_norm1 (L_sc_cle.symm p)
    have h2 : L_sc (L_sc_cle.symm p) = p := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    rw [h2] at h1; linarith
  have hLsc_symm_norm2 (p : complexTwoSpace) :
      ‖(euc4ToEuc2Prod (L_sc_cle.symm p)).2‖ = R_w⁻¹ * ‖p.2‖ := by
    have h1 := hLsc_norm2 (L_sc_cle.symm p)
    have h2 : L_sc (L_sc_cle.symm p) = p := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    rw [h2] at h1
    rw [inv_mul_eq_div, eq_div_iff hRw_pos.ne']; linarith
  -- Key geometric property of `F_out q`: for `1 < ‖u‖ ≤ 4/3, ‖v‖ ≤ 1`, `F_out q ∉ S₂.toThickened.thickening`!
  -- And for `1 ≤ ‖u‖ < 4/3, ‖v‖ ≤ 1`, `F_out q` is `S₁.torusMap j (torusThickMap θφ v)` with `1 < dist²` and signed `v 0`!
  have hF_out_not_S₂ : ∀ q : Euc4, 1 < ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → F_out q ∉ S₂.toThickened.thickening := by
    intro q h1lt hle hv hmem2
    have hL1_gt : 3 / 4 < ‖(L_sc q).1‖ := by rw [hLsc_norm1 q]; linarith
    have hL1_le : ‖(L_sc q).1‖ ≤ 1 := by rw [hLsc_norm1 q]; linarith
    have hre : |(L_sc q).2.re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q]; nlinarith)
    have him : |(L_sc q).2.im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith)
    have hmem_tor : stage2CollarH_ST side ori s_im₁ (L_sc q) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁ hL1_gt.le (by linarith) hre him
    have hmem1 : F_out q ∈ S₁.toThickened.thickening := by
      rw [S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hmem_tor, rfl⟩)
    have hinter : F_out q ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
      rw [← hS₂_inter]; exact ⟨hmem2, hmem1⟩
    obtain ⟨qa, hqa⟩ := hinter
    rw [torusBasis_eq_ST S₁ j f qa] at hqa
    have hH_eq : torusBasisMap_ST f qa = stage2CollarH_ST side ori s_im₁ (L_sc q) :=
      S₁.injOn_torus j (torusBasisMap_ST_mem f qa) hmem_tor hqa
    have hv_eq := congrArg (fun x => ‖torusThickInvV x‖) hH_eq
    rw [torusBasisMap_ST_norm_v f qa] at hv_eq
    have hv_lt := stage2CollarH_ST_norm_invV_lt_one side ori s_im₁ hL1_gt hL1_le him
    linarith
  have hF_out_torus_prop : ∀ q : Euc4, 1 ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
        F_out q = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    intro q h1lo hlt hv
    obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := stage2CollarH_ST_torus_prop side ori s_im₁
      (by rw [hLsc_norm1 q]; linarith) (by rw [hLsc_norm1 q]; linarith)
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q]; nlinarith))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith))
    exact ⟨θφ, v, h1, h2, h3, h4, congrArg (S₁.torusMap j) h5⟩
  -- Define cutoffs `r_cut < (3/4)*(1 - 2*δ_g) < 3/4 < (3/4)*(1 + ε_hi) < r_cut_hi < 15/16 < 1`!
  let r_cut : ℝ := (3 / 4 : ℝ) * ((15 / 16 + (1 - 2 * δ_g)) / 2)
  have hr_cut_gt : 45 / 64 < r_cut := by dsimp [r_cut]; linarith
  have hr_cut_lt : r_cut < (3 / 4 : ℝ) * (1 - 2 * δ_g) := by dsimp [r_cut]; linarith
  have hr_cut_lt_34 : r_cut < 3 / 4 := by linarith
  let r_cut_hi : ℝ := (3 / 4 : ℝ) * ((1 + ε_hi + 5 / 4) / 2)
  have hr_cut_hi_gt : (3 / 4 : ℝ) * (1 + ε_hi) < r_cut_hi := by dsimp [r_cut_hi, r_hi_glue] at hε_lt ⊢; linarith
  have hr_cut_hi_lt : r_cut_hi < 15 / 16 := by dsimp [r_cut_hi, r_hi_glue] at hε_lt ⊢; linarith
  have h34_lt_rcuthi : 3 / 4 < r_cut_hi := by linarith
  -- Define global `Ψ₂ : C₂.ambientSurface × ℂ → M`:
  let Ψ₂ : C₂.ambientSurface × ℂ → M := fun p =>
    if h0 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 ∧ r_cut_hi < ‖z‖ then
      S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (Classical.choose h0, p.2))
    else if h1 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 ∧ r_cut < ‖z‖ then
      F_glued (L_sc_cle.symm (Classical.choose h1, p.2))
    else if h2 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 then
      E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (Classical.choose h2)), p.2)
    else
      E₂_in.Ψ p
  -- Exact evaluation of `Ψ₂` on all 3 base regions + overlaps + tori!
  have hΨ₂_plane_outer : ∀ z ∈ C₂.planeChartSource, r_cut_hi < ‖z‖ → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, w)) := by
    intro z hz hgt w
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ :=
      ⟨z, hz, rfl, hgt⟩
    dsimp only [Ψ₂]; rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2.1]
  have hΨ₂_plane_mid : ∀ z ∈ C₂.planeChartSource, r_cut < ‖z‖ → ‖z‖ ≤ r_cut_hi → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = F_glued (L_sc_cle.symm (z, w)) := by
    intro z hz hgt hle w
    have hnot0 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut < ‖z'‖ :=
      ⟨z, hz, rfl, hgt⟩
    dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2.1]
  have hΨ₂_plane_lo : ∀ z ∈ C₂.planeChartSource, ‖z‖ ≤ r_cut → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) := by
    intro z hz hle w
    have hnot0 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hnot1 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z := ⟨z, hz, rfl⟩
    dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2]
  have hΨ₂_plane_lo_all : ∀ z ∈ C₂.planeChartSource, ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g) →
      ∀ w : ℂ, ‖w‖ ≤ R_w →
      Ψ₂ (C₂.planeInclusion z, w) = E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) := by
    intro z hz hhi w hw
    by_cases hgt : r_cut < ‖z‖
    · rw [hΨ₂_plane_mid z hz hgt (by linarith) w]
      have hq_mem : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
        ⟨by rw [hLsc_symm_norm1]; linarith,
         by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
         by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
      rw [hFg_in _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
      change E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc (L_sc_cle.symm (z, w))).1),
        (L_sc (L_sc_cle.symm (z, w))).2) = _
      have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
      rw [hinv]
    · exact hΨ₂_plane_lo z hz (le_of_not_gt hgt) w
  have hΨ₂_plane_mid_all : ∀ z ∈ C₂.planeChartSource, 45 / 64 ≤ ‖z‖ → ‖z‖ ≤ 15 / 16 →
      ∀ w : ℂ, ‖w‖ ≤ R_w →
      Ψ₂ (C₂.planeInclusion z, w) = F_glued (L_sc_cle.symm (z, w)) := by
    intro z hz hlo hhi w hw
    have hq_mem : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
      ⟨by rw [hLsc_symm_norm1]; linarith,
       by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
       by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
    by_cases hhi' : r_cut_hi < ‖z‖
    · rw [hΨ₂_plane_outer z hz hhi' w, hFg_out _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
      change S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, w)) =
        S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc (L_sc_cle.symm (z, w))))
      have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
      rw [hinv]
    · push Not at hhi'
      by_cases hgt : r_cut < ‖z‖
      · exact hΨ₂_plane_mid z hz hgt hhi' w
      · push Not at hgt
        rw [hΨ₂_plane_lo z hz hgt w, hFg_in _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
        change E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) =
          E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc (L_sc_cle.symm (z, w))).1),
            (L_sc (L_sc_cle.symm (z, w))).2)
        have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
        rw [hinv]
  have hΨ₂_torus : ∀ (k : Fin S₂.toThickened.genus) (q : twoTorus), q ∈ E₂_in.O_tor → ∀ w : ℂ,
      Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, w) =
        E₂_in.Ψ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, w) := by
    intro k q hq w
    let pk := oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k
    have hpk_mem : pk ∈ C₂.sites := ⟨k, rfl⟩
    by_cases hex : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q
    · obtain ⟨z, hz, hEq⟩ := hex
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates hpk_mem hz (E₂_in.O_tor_sub_chart hq) hEq
      have hz_dd : pk.parametrize x_s ∈ pk.doubleDisk := pk.parametrize_mem_doubleDisk hx_ann.2.le
      have hz_lt14 : ‖pk.parametrize x_s‖ < 1 / 4 := by
        have hzu := oaiEuc2Iso.apply_symm_apply (pk.parametrize x_s)
        rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hz_dd
        have hr := punctureRadius_pos S₂.genus_pos
        have hle : ‖oaiEuc2Iso.symm (pk.parametrize x_s) - punctureCenter S₂.toThickened.genus k‖ ≤
            punctureRadius S₂.toThickened.genus := by linarith
        have hlt := punctureBall_norm_lt_quarter S₂.genus_pos k hle
        rwa [LinearIsometryEquiv.norm_map] at hlt
      rw [← hEq, hΨ₂_plane_lo (pk.parametrize x_s) hz (by linarith) w, stage2RadMap_ST_eq_id (by linarith)]
    · have hnot0 : ¬ ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q ∧ r_cut_hi < ‖z‖ :=
        fun ⟨z, hz, hEq, _⟩ => hex ⟨z, hz, hEq⟩
      have hnot1 : ¬ ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q ∧ r_cut < ‖z‖ :=
        fun ⟨z, hz, hEq, _⟩ => hex ⟨z, hz, hEq⟩
      dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_right hex]
  -- Define `O_base₂`:
  let O_base₂ : Set ℂ :=
    (stage2RadMap_ST ⁻¹' E₂_in.O_base ∩ {z : ℂ | ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)}) ∪
    ({z : ℂ | 45 / 64 < ‖z‖ ∧ ‖z‖ < 1 + 1 / 128} ∩ C₂.planeChartSource)
  have hObase₂_open : IsOpen O_base₂ :=
    ((stage2RadMap_ST_contDiff.continuous.isOpen_preimage _ E₂_in.open_O_base).inter
      (isOpen_lt continuous_norm continuous_const)).union
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).inter C₂.open_planeChartSource)
  have hObase₂_sub : O_base₂ ⊆ C₂.planeChartSource := by
    rintro z (⟨hz1, _⟩ | ⟨_, hz2⟩)
    · by_cases hle : ‖z‖ ≤ 1 / 2
      · rw [mem_preimage, stage2RadMap_ST_eq_id hle] at hz1; exact E₂_in.O_base_sub_chart hz1
      · push Not at hle
        rw [HandleSites.planeChartSource, HandleSites.remainingPlane_iff]
        rintro p ⟨k, rfl⟩ hmem
        have hzu := oaiEuc2Iso.apply_symm_apply z
        have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
        have htr : ‖oaiEuc2Iso.symm z‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
            ‖oaiEuc2Iso.symm z - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
        rw [LinearIsometryEquiv.norm_map] at htr
        have hdd : z ∈ (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).doubleDisk :=
          ScaledDisk.mem_image_iff.mpr (mem_closedBall.mpr (hmem.trans (by norm_num)))
        rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
        have hr := punctureRadius_pos S₂.genus_pos
        linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k)]
    · exact hz2
  have hpd_sub_Obase₂ : C₂.puncturedDisk ⊆ O_base₂ := by
    intro z hz
    by_cases hgt : 45 / 64 < ‖z‖
    · exact Or.inr ⟨⟨hgt, by linarith [mem_closedUnitDisk_iff.mp hz.1]⟩, C₂.puncturedDisk_subset_chart hz⟩
    · push Not at hgt
      refine Or.inl ⟨?_, show ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g) by linarith [hrlo_lt]⟩
      by_cases hle : ‖z‖ ≤ 1 / 2
      · rw [mem_preimage, stage2RadMap_ST_eq_id hle]; exact E₂_in.puncturedDisk_sub_O_base hz
      · push Not at hle
        apply E₂_in.puncturedDisk_sub_O_base
        have hnorm : ‖stage2RadMap_ST z‖ ≤ 1 := by
          rw [stage2RadMap_ST_norm]
          have hsc : stage2RadScale_ST ‖z‖ ≤ 4 / 3 := by
            unfold stage2RadScale_ST; linarith [Real.smoothTransition.le_one (8 * (‖z‖ - 1 / 2))]
          nlinarith [norm_nonneg z]
        have hgt12 : 1 / 2 < ‖stage2RadMap_ST z‖ := by
          rw [stage2RadMap_ST_norm]; nlinarith [stage2RadScale_ST_ge_one ‖z‖]
        have hu := oaiEuc2Iso.apply_symm_apply (stage2RadMap_ST z)
        rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
        refine ⟨by simpa using hnorm, fun k => ?_⟩
        have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
        have htr : ‖oaiEuc2Iso.symm (stage2RadMap_ST z)‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
            ‖oaiEuc2Iso.symm (stage2RadMap_ST z) - punctureCenter S₂.toThickened.genus k‖ :=
          norm_sub_norm_le _ _
        rw [LinearIsometryEquiv.norm_map] at htr
        linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
  -- Smoothness and bijective `fderiv` on `O_base₂ ×ˢ ball 0 R_w` (3 overlapping open regimes):
  have hbase_reg₂ : ∀ p ∈ O_base₂ ×ˢ ball (0 : ℂ) R_w,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ₂ (C₂.thickenedBase p)) ∘
          ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw_lt : ‖w‖ < R_w := mem_ball_zero_iff.mp hw
    have hz_ch : z ∈ C₂.planeChartSource := hObase₂_sub hz
    by_cases h1 : ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)
    · -- Regime 1: Inner `E₂_in.Ψ ∘ (stage2RadMap_ST, id)`!
      have hz_rm : stage2RadMap_ST z ∈ E₂_in.O_base := by
        rcases hz with ⟨hz1, _⟩ | ⟨⟨hlo, _⟩, _⟩
        · exact hz1
        · have hrm_norm : ‖stage2RadMap_ST z‖ = (4 / 3 : ℝ) * ‖z‖ := by
            rw [stage2RadMap_ST_eq_four_thirds (by linarith), norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num)]
          exact hbase_ann ⟨by rw [hrm_norm]; linarith, by rw [hrm_norm]; linarith⟩
      let U_loc : Set complexTwoSpace :=
        (C₂.planeChartSource ∩ (stage2RadMap_ST ⁻¹' E₂_in.O_base ∩ {z' | ‖z'‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)})) ×ˢ
          ball (0 : ℂ) R_w
      have hU_loc_open : IsOpen U_loc :=
        (C₂.open_planeChartSource.inter
          ((stage2RadMap_ST_contDiff.continuous.isOpen_preimage _ E₂_in.open_O_base).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
      have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)]
          fun q => E₂_in.Ψ (C₂.thickenedBase (stage2RadMap_ST q.1, q.2)) :=
        Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, hz_rm, h1⟩, hw⟩) fun q hq =>
          hΨ₂_plane_lo_all q.1 hq.1.1 hq.1.2.2 q.2 (mem_ball_zero_iff.mp hq.2).le
      have hld : LocalDiffeoAt (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2)) (z, w) :=
        (LocalDiffeoAt.of_iso (SmoothAt.of_contDiff stage2RadMap_ST_contDiff)
          (by rw [differential_eq_fderiv]; exact make_iso (stage2RadMap_ST_bijective_fderiv z))).prodMap
          (LocalDiffeoAt.id w)
      have hmem_in : (stage2RadMap_ST z, w) ∈ E₂_in.O_base ×ˢ ball (0 : ℂ) E₂_in.R_dom :=
        ⟨hz_rm, mem_ball_zero_iff.mpr (hw_lt.trans hRw_dom)⟩
      have hcd_in : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (stage2RadMap_ST z, w)) :=
        E₂_in.base_smooth.contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E₂_in.open_O_base.prod isOpen_ball)).mem_nhds
            (by simpa using hmem_in))
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_in (E₂_in.base_bij _ hmem_in) hld
      have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) ∘ oaiEuc4ToComplex_A9) := by
        have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
        have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
            (Ψ₂ ∘ C₂.thickenedBase) q = ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) q := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
        exact hc.eventually hev'
      have hval := hev.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (chartAt Euc4 (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) (z, w)) ∘
            (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) ∘ oaiEuc4ToComplex_A9)) := by
        rw [show Ψ₂ (C₂.thickenedBase (z, w)) = _ from hval]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]; exact hres.2
    · push Not at h1
      have hz_hi : ‖z‖ < 1 + 1 / 128 := by
        rcases hz with ⟨_, hlt⟩ | ⟨⟨_, hhi⟩, _⟩
        · change ‖z‖ < 3 / 4 * (1 - 2 * δ_g) at hlt; linarith
        · exact hhi
      by_cases h2 : ‖z‖ < 15 / 16
      · -- Regime 2: Glued collar `F_glued ∘ L_sc_cle.symm` on `(45/64, 15/16)`!
        let U_loc : Set complexTwoSpace :=
          (C₂.planeChartSource ∩ {z' | 45 / 64 < ‖z'‖ ∧ ‖z'‖ < 15 / 16}) ×ˢ ball (0 : ℂ) R_w
        have hU_loc_open : IsOpen U_loc :=
          (C₂.open_planeChartSource.inter ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
        have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)] (F_glued ∘ L_sc_cle.symm) :=
          Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, by linarith, h2⟩, hw⟩) fun q hq =>
            hΨ₂_plane_mid_all q.1 hq.1.1 hq.1.2.1.le hq.1.2.2.le q.2 (mem_ball_zero_iff.mp hq.2).le
        let T_cle : Euc4 ≃L[ℝ] Euc4 := oaiEuc4ToComplex_A9.trans L_sc_cle.symm
        have hT_eq : T_cle (oaiComplexToEuc4_A9 (z, w)) = L_sc_cle.symm (z, w) := by simp [T_cle]
        have hq_Wg : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
          ⟨by rw [hLsc_symm_norm1]; linarith,
           by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
           by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
        have hcd_fg := (hFg_cd.contMDiffAt (hWg_open.mem_nhds (hT_eq.symm ▸ hq_Wg))).comp
          (oaiComplexToEuc4_A9 (z, w)) T_cle.contDiff.contMDiff.contMDiffAt
        have hbij_fg : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘
            (F_glued ∘ T_cle)) (oaiComplexToEuc4_A9 (z, w))) := by
          have hcd_ch : ContDiffAt ℝ ∞ (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ F_glued)
              (L_sc_cle.symm (z, w)) := by
            have hm := hFg_cd.contMDiffAt (hWg_open.mem_nhds hq_Wg)
            have hch := contMDiffAt_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_glued (L_sc_cle.symm (z, w))))
              (mem_chart_source Euc4 (F_glued (L_sc_cle.symm (z, w))))
            exact contMDiffAt_iff_contDiffAt.mp (hch.comp _ hm)
          rw [show chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ (F_glued ∘ T_cle) =
              (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ F_glued) ∘ T_cle from rfl,
            fderiv_comp _ (by rw [hT_eq]; exact hcd_ch.differentiableAt (by simp)) T_cle.differentiableAt,
            T_cle.fderiv, hT_eq]
          exact (hFg_bij _ hq_Wg).comp T_cle.bijective
        have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (F_glued ∘ T_cle) := by
          have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
          have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
              (Ψ₂ ∘ C₂.thickenedBase) q = (F_glued ∘ L_sc_cle.symm) q := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
          exact (hc.eventually hev').mono fun x hx => hx
        have hval : Ψ₂ (C₂.thickenedBase (z, w)) = F_glued (L_sc_cle.symm (z, w)) := hev.self_of_nhds
        refine ⟨hcd_fg.congr_of_eventuallyEq hev_euc, ?_⟩
        have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ (F_glued ∘ T_cle)) := by
          rw [hval]; exact hev_euc.mono fun x hx => congrArg _ hx
        rw [hev_c.fderiv_eq]; exact hbij_fg
      · -- Regime 3: Outer exact torus collar `F_out ∘ L_sc_cle.symm` on `(r_cut_hi, 1 + 1/128)`!
        push Not at h2
        let U_loc : Set complexTwoSpace :=
          (C₂.planeChartSource ∩ {z' | r_cut_hi < ‖z'‖ ∧ ‖z'‖ < 1 + 1 / 128}) ×ˢ ball (0 : ℂ) R_w
        have hU_loc_open : IsOpen U_loc :=
          (C₂.open_planeChartSource.inter ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
        have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)] (F_out ∘ L_sc_cle.symm) :=
          Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, by linarith, hz_hi⟩, hw⟩) fun q hq => by
            rw [show (Ψ₂ ∘ C₂.thickenedBase) q = Ψ₂ (C₂.planeInclusion q.1, q.2) from rfl,
              hΨ₂_plane_outer q.1 hq.1.1 hq.1.2.1 q.2]
            change S₁.torusMap j (stage2CollarH_ST side ori s_im₁ q) =
              S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc (L_sc_cle.symm q)))
            have hinv : L_sc (L_sc_cle.symm q) = q := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
            rw [hinv]
        let T_cle : Euc4 ≃L[ℝ] Euc4 := oaiEuc4ToComplex_A9.trans L_sc_cle.symm
        have hT_eq : T_cle (oaiComplexToEuc4_A9 (z, w)) = L_sc_cle.symm (z, w) := by simp [T_cle]
        have hq_Uout : L_sc_cle.symm (z, w) ∈ U_out := hSub_out
          ⟨by rw [hLsc_symm_norm1]; linarith,
           by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith,
           by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
        have hcd_fo := (hF_out_cd.contMDiffAt (hU_out_open.mem_nhds (hT_eq.symm ▸ hq_Uout))).comp
          (oaiComplexToEuc4_A9 (z, w)) T_cle.contDiff.contMDiff.contMDiffAt
        have hbij_fo : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘
            (F_out ∘ T_cle)) (oaiComplexToEuc4_A9 (z, w))) := by
          have hcd_ch : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ F_out)
              (L_sc_cle.symm (z, w)) := by
            have hm := hF_out_cd.contMDiffAt (hU_out_open.mem_nhds hq_Uout)
            have hch := contMDiffAt_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_out (L_sc_cle.symm (z, w))))
              (mem_chart_source Euc4 (F_out (L_sc_cle.symm (z, w))))
            exact contMDiffAt_iff_contDiffAt.mp (hch.comp _ hm)
          rw [show chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ (F_out ∘ T_cle) =
              (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ F_out) ∘ T_cle from rfl,
            fderiv_comp _ (by rw [hT_eq]; exact hcd_ch.differentiableAt (by simp)) T_cle.differentiableAt,
            T_cle.fderiv, hT_eq]
          exact (hF_out_bij _ hq_Uout).comp T_cle.bijective
        have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (F_out ∘ T_cle) := by
          have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
          have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
              (Ψ₂ ∘ C₂.thickenedBase) q = (F_out ∘ L_sc_cle.symm) q := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
          exact (hc.eventually hev').mono fun x hx => hx
        have hval : Ψ₂ (C₂.thickenedBase (z, w)) = F_out (L_sc_cle.symm (z, w)) := hev.self_of_nhds
        refine ⟨hcd_fo.congr_of_eventuallyEq hev_euc, ?_⟩
        have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ (F_out ∘ T_cle)) := by
          rw [hval]; exact hev_euc.mono fun x hx => congrArg _ hx
        rw [hev_c.fderiv_eq]; exact hbij_fo
  -- Torus regularity on `(torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w` (identical to `E₂_in`):
  have htor_eq_fun : ∀ (k : Fin S₂.toThickened.genus),
      EqOn
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        ((E₂_in.Ψ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) := by
    intro k q hq
    exact hΨ₂_torus k (torusParam (oaiEuc4ToComplex_A9 q).1) hq.1 (oaiEuc4ToComplex_A9 q).2
  have htor_smooth₂ : ∀ k : Fin S₂.toThickened.genus,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) := fun k =>
    ((E₂_in.torus_smooth k).mono (preimage_mono (prod_mono Subset.rfl (ball_subset_ball hRw_dom.le)))).congr (htor_eq_fun k)
  have htor_bij₂ : ∀ (k : Fin S₂.toThickened.genus), ∀ p ∈ (torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball (0 : ℂ) R_w,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
          ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p)) := by
    intro k p hp
    have hopen : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) :=
      oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((continuous_torusParam.isOpen_preimage _ E₂_in.open_O_tor).prod isOpen_ball)
    have hp_mem : oaiComplexToEuc4_A9 p ∈ oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w) := by
      simpa using hp
    have hev : (chartAt Euc4 (Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 p)]
        (chartAt Euc4 (E₂_in.Ψ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
        ((E₂_in.Ψ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) := by
      rw [hΨ₂_torus k (torusParam p.1) hp.1 p.2]
      exact Filter.eventually_of_mem (hopen.mem_nhds hp_mem) fun q hq => congrArg _ (htor_eq_fun k hq)
    rw [hev.fderiv_eq]
    exact E₂_in.torus_bij k p ⟨hp.1, ball_subset_ball hRw_dom.le hp.2⟩
  -- Helper: mapping `Inner` points of `C₂.surface` into `C₂.surface` via `stage2RadMap_ST` (with `‖stage2RadMap_ST z‖ < 15/16`!):
  have hrad_mem_pd : ∀ z ∈ C₂.puncturedDisk, ‖z‖ < 45 / 64 →
      stage2RadMap_ST z ∈ C₂.puncturedDisk ∧ ‖stage2RadMap_ST z‖ < 15 / 16 := by
    intro z hz hlt
    have hnorm_lt : ‖stage2RadMap_ST z‖ < 15 / 16 := by
      rw [stage2RadMap_ST_norm]
      have hsc : stage2RadScale_ST ‖z‖ ≤ 4 / 3 := by
        unfold stage2RadScale_ST; linarith [Real.smoothTransition.le_one (8 * (‖z‖ - 1 / 2))]
      nlinarith [norm_nonneg z]
    refine ⟨?_, hnorm_lt⟩
    by_cases hle : ‖z‖ ≤ 1 / 2
    · rwa [stage2RadMap_ST_eq_id hle]
    · push Not at hle
      have hgt12 : 1 / 2 < ‖stage2RadMap_ST z‖ := by
        rw [stage2RadMap_ST_norm]; nlinarith [stage2RadScale_ST_ge_one ‖z‖]
      have hu := oaiEuc2Iso.apply_symm_apply (stage2RadMap_ST z)
      rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
      refine ⟨by rw [LinearIsometryEquiv.norm_map]; linarith, fun k => ?_⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖oaiEuc2Iso.symm (stage2RadMap_ST z)‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖oaiEuc2Iso.symm (stage2RadMap_ST z) - punctureCenter S₂.toThickened.genus k‖ :=
        norm_sub_norm_le _ _
      rw [LinearIsometryEquiv.norm_map] at htr
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
  -- Helper: any `q' ∈ {15/16 ≤ ‖u'‖ ≤ 1, ‖v'‖ ≤ 1}` has `F_in q' = E₂_in.Ψ (planeInclusion z', w')` with `15/16 ≤ ‖z'‖ ≤ 1, ‖w'‖ ≤ R_inj`!
  have hF_in_as_E₂ : ∀ q' : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q').1‖ → ‖(euc4ToEuc2Prod q').1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod q').2‖ ≤ 1 →
      ∃ (z' w' : ℂ), z' ∈ C₂.puncturedDisk ∧ 15 / 16 ≤ ‖z'‖ ∧ ‖z'‖ ≤ 1 ∧ ‖w'‖ ≤ R_inj ∧
        F_in q' = E₂_in.Ψ (C₂.planeInclusion z', w') := by
    intro q' hlo hhi hv
    let z' := stage2RadMap_ST (L_sc q').1
    have hrm : z' = euc2ToComplex_A9 (euc4ToEuc2Prod q').1 := by
      dsimp [z']; rw [stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q']; linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    have hnz : ‖z'‖ = ‖(euc4ToEuc2Prod q').1‖ := by rw [hrm, LinearIsometryEquiv.norm_map]
    have hz'_pd : z' ∈ C₂.puncturedDisk := by
      have hu := oaiEuc2Iso.apply_symm_apply z'
      rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
      refine ⟨by rw [LinearIsometryEquiv.norm_map, hnz]; exact hhi, fun k => ?_⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖oaiEuc2Iso.symm z'‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖oaiEuc2Iso.symm z' - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      rw [LinearIsometryEquiv.norm_map, hnz] at htr
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    exact ⟨z', (L_sc q').2, hz'_pd, by linarith, by linarith,
      by rw [hLsc_norm2 q']; nlinarith [hRw_inj], rfl⟩
  have hF_in_mem_base : ∀ q' : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q').1‖ → ‖(euc4ToEuc2Prod q').1‖ < 1 →
      ‖(euc4ToEuc2Prod q').2‖ ≤ 1 →
      F_in q' ∈ S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos) := by
    intro q' hq'_lo hq'_lt hq'_v
    have h2 := hF_in_eq_base q' hq'_lo hq'_lt.le hq'_v
    have hqz : (L_sc q').1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q']; linarith)
    have hnu : ‖‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1‖ = ‖(euc4ToEuc2Prod q').1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
    let p' : StandardHandle :=
      (⟨‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1,
          mem_closedBall_zero_iff.mpr (hnu.le.trans hq'_lt.le)⟩,
       ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q').2,
          mem_closedBall_zero_iff.mpr (hAdj_le q' hq'_v)⟩)
    have hp'_mem : handleToEuc4 p' ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨p', fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p'.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p'.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    rw [h2]; exact ⟨_, hp'_mem, rfl⟩
  -- Helper: `F_in q'` for `15/16 ≤ ‖u'‖ < 1, ‖v'‖ ≤ 1` lies in `S₂.toThickened.thickening \ range basis`!
  have hF_in_mem_S₂_sdiff : ∀ q' : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q').1‖ → ‖(euc4ToEuc2Prod q').1‖ < 1 →
      ‖(euc4ToEuc2Prod q').2‖ ≤ 1 →
      F_in q' ∈ S₂.toThickened.thickening \ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
    intro q' hq'_lo hq'_lt hq'_v
    have h2 := hF_in_eq_base q' hq'_lo hq'_lt.le hq'_v
    have hqz : (L_sc q').1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q']; linarith)
    have hnu : ‖‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1‖ = ‖(euc4ToEuc2Prod q').1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
    let p' : StandardHandle :=
      (⟨‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1,
          mem_closedBall_zero_iff.mpr (hnu.le.trans hq'_lt.le)⟩,
       ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q').2,
          mem_closedBall_zero_iff.mpr (hAdj_le q' hq'_v)⟩)
    have hp'_mem : handleToEuc4 p' ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨p', fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p'.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p'.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    refine ⟨by rw [h2, S₂.thickening_eq]; exact Or.inl ⟨_, hp'_mem, rfl⟩, ?_⟩
    rintro ⟨qa, hqa⟩
    rw [← S₂.agrees_b qa, h2] at hqa
    have hqa_mem : handleToEuc4 qa.1 ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨qa.1, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖qa.1.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖qa.1.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have h1 := mem_sphere_zero_iff_norm.mp qa.2
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hE := S₂.injOn_base hqa_mem hp'_mem hqa
    have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hE
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp qa.2] at hn1
    change (1 : ℝ) = ‖‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1‖ at hn1
    rw [hnu] at hn1; linarith
  -- Classify every `a ∈ C₂.surface` into 3 mutually exclusive regions:
  -- R1 (Inner): `a ∉ {C₂.planeInclusion z | z ∈ C₂.puncturedDisk ∧ 45/64 ≤ ‖z‖}` → maps via `E₂_in.Ψ x_in` into `S₂.thickening`!
  -- R2 (Mid): `a = C₂.planeInclusion z` with `45/64 ≤ ‖z‖ ≤ 15/16` → maps via `F_glued (L_sc_cle.symm (z, 0))`!
  -- R3 (Outer): `a = C₂.planeInclusion z` with `15/16 < ‖z‖ ≤ 1` → maps via `F_out (L_sc_cle.symm (z, 0))`!
  have hR1_prop : ∀ a ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a) →
      ∃ x_in ∈ C₂.zeroSection, Ψ₂ (a, 0) = E₂_in.Ψ x_in ∧
        (∀ z' ∈ C₂.puncturedDisk, 15 / 16 ≤ ‖z'‖ → C₂.planeInclusion z' ≠ x_in.1) ∧
        E₂_in.Ψ x_in ∈ S₂.toThickened.thickening := by
    intro a ha hnot
    rcases C₂.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · have hlt : ‖z‖ < 45 / 64 := by
        by_contra hge; push Not at hge; exact hnot ⟨z, hz, hge, rfl⟩
      obtain ⟨hrm_pd, hrm_lt⟩ := hrad_mem_pd z hz hlt
      refine ⟨(C₂.planeInclusion (stage2RadMap_ST z), 0), ⟨C₂.plane_mem_surface hrm_pd, rfl⟩,
        hΨ₂_plane_lo z (C₂.puncturedDisk_subset_chart hz) (by linarith) 0, ?_,
        E₂_in.zeroSection_sub_thickening ⟨(C₂.planeInclusion (stage2RadMap_ST z), 0),
          ⟨C₂.plane_mem_surface hrm_pd, rfl⟩, rfl⟩⟩
      intro z' hz' h15 hEq
      have heq := C₂.diffeoOn_planeInclusion.injOn (C₂.puncturedDisk_subset_chart hz') (C₂.puncturedDisk_subset_chart hrm_pd) hEq
      subst heq; linarith
    · rcases hp with ⟨k, rfl⟩
      refine ⟨(C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, 0),
        ⟨C₂.torus_mem_surface ⟨k, rfl⟩ q hq, rfl⟩,
        hΨ₂_torus k q (E₂_in.puncturedTorus_sub_O_tor hq) 0, ?_,
        E₂_in.zeroSection_sub_thickening ⟨(C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, 0),
          ⟨C₂.torus_mem_surface ⟨k, rfl⟩ q hq, rfl⟩, rfl⟩⟩
      intro z' hz' h15 hEq
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates ⟨k, rfl⟩ (C₂.puncturedDisk_subset_chart hz') (puncturedTorus_subset_chart hq) hEq
      have hdd := (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize_mem_doubleDisk hx_ann.2.le
      have hzu := oaiEuc2Iso.apply_symm_apply ((oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize x_s)
      rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
      have hr := punctureRadius_pos S₂.genus_pos
      have hlt14 := punctureBall_norm_lt_quarter S₂.genus_pos k (by linarith)
      rw [LinearIsometryEquiv.norm_map] at hlt14; linarith
  -- Injectivity on R1 (comparing `x_in₁ = x_in₂` recovers `a₁ = a₂`!):
  have hR1_inj : ∀ a₁ ∈ C₂.surface, ∀ a₂ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₂) →
      Ψ₂ (a₁, 0) = Ψ₂ (a₂, 0) → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hnot₁ hnot₂ hEq
    -- Map `φ_in a`: applies `stage2RadMap_ST` to plane points (fixing `{‖z‖ ≤ 1/2}`), fixes torus points!
    have hphi_eq : ∀ a ∈ C₂.surface, (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a) →
        ∀ z ∈ C₂.puncturedDisk, C₂.planeInclusion z = a → ‖z‖ < 45 / 64 := fun a _ hnot z hz heq => by
      by_contra hge; push Not at hge; exact hnot ⟨z, hz, hge, heq⟩
    have htor_lt14 : ∀ (k : Fin S₂.toThickened.genus) (q : twoTorus) (z : ℂ),
        q ∈ puncturedTorus → z ∈ C₂.puncturedDisk →
        C₂.planeInclusion z = C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q →
        ‖z‖ < 1 / 4 := fun k q z hq hz heq => by
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates ⟨k, rfl⟩ (C₂.puncturedDisk_subset_chart hz) (puncturedTorus_subset_chart hq) heq
      have hdd := (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize_mem_doubleDisk hx_ann.2.le
      have hzu := oaiEuc2Iso.apply_symm_apply ((oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize x_s)
      rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
      have hr := punctureRadius_pos S₂.genus_pos
      have hlt14 := punctureBall_norm_lt_quarter S₂.genus_pos k (by linarith)
      rwa [LinearIsometryEquiv.norm_map] at hlt14
    rcases C₂.mem_surface_iff.mp ha₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, ⟨k₁, rfl⟩, q₁, hq₁, rfl⟩
    · have hz₁_lt := hphi_eq _ ha₁ hnot₁ z₁ hz₁ rfl
      obtain ⟨hrm₁_pd, _⟩ := hrad_mem_pd z₁ hz₁ hz₁_lt
      rw [hΨ₂_plane_lo z₁ (C₂.puncturedDisk_subset_chart hz₁) (by linarith) 0] at hEq
      rcases C₂.mem_surface_iff.mp ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, ⟨k₂, rfl⟩, q₂, hq₂, rfl⟩
      · have hz₂_lt := hphi_eq _ ha₂ hnot₂ z₂ hz₂ rfl
        obtain ⟨hrm₂_pd, _⟩ := hrad_mem_pd z₂ hz₂ hz₂_lt
        rw [hΨ₂_plane_lo z₂ (C₂.puncturedDisk_subset_chart hz₂) (by linarith) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection (x₁ := (C₂.planeInclusion (stage2RadMap_ST z₁), 0))
          (x₂ := (C₂.planeInclusion (stage2RadMap_ST z₂), 0))
          ⟨C₂.plane_mem_surface hrm₁_pd, rfl⟩ ⟨C₂.plane_mem_surface hrm₂_pd, rfl⟩ hEq
        have hpeq := C₂.diffeoOn_planeInclusion.injOn (C₂.puncturedDisk_subset_chart hrm₁_pd)
          (C₂.puncturedDisk_subset_chart hrm₂_pd) (congrArg Prod.fst hinj)
        rw [stage2RadMap_ST_injective hpeq]
      · rw [hΨ₂_torus k₂ q₂ (E₂_in.puncturedTorus_sub_O_tor hq₂) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection (x₁ := (C₂.planeInclusion (stage2RadMap_ST z₁), 0))
          (x₂ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂, 0))
          ⟨C₂.plane_mem_surface hrm₁_pd, rfl⟩
          ⟨C₂.torus_mem_surface ⟨k₂, rfl⟩ q₂ hq₂, rfl⟩ hEq
        have hpeq : C₂.planeInclusion (stage2RadMap_ST z₁) =
            C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂ :=
          congrArg Prod.fst hinj
        have hlt14 := htor_lt14 k₂ q₂ (stage2RadMap_ST z₁) hq₂ hrm₁_pd hpeq
        have hz₁_le : ‖z₁‖ ≤ 1 / 2 := by
          rw [stage2RadMap_ST_norm] at hlt14
          have hge1 := stage2RadScale_ST_ge_one ‖z₁‖
          nlinarith [norm_nonneg z₁]
        rw [stage2RadMap_ST_eq_id hz₁_le] at hpeq; exact hpeq
    · rw [hΨ₂_torus k₁ q₁ (E₂_in.puncturedTorus_sub_O_tor hq₁) 0] at hEq
      rcases C₂.mem_surface_iff.mp ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, ⟨k₂, rfl⟩, q₂, hq₂, rfl⟩
      · have hz₂_lt := hphi_eq _ ha₂ hnot₂ z₂ hz₂ rfl
        obtain ⟨hrm₂_pd, _⟩ := hrad_mem_pd z₂ hz₂ hz₂_lt
        rw [hΨ₂_plane_lo z₂ (C₂.puncturedDisk_subset_chart hz₂) (by linarith) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection
          (x₁ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁, 0))
          (x₂ := (C₂.planeInclusion (stage2RadMap_ST z₂), 0))
          ⟨C₂.torus_mem_surface ⟨k₁, rfl⟩ q₁ hq₁, rfl⟩
          ⟨C₂.plane_mem_surface hrm₂_pd, rfl⟩ hEq
        have hpeq : C₂.planeInclusion (stage2RadMap_ST z₂) =
            C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁ :=
          (congrArg Prod.fst hinj).symm
        have hlt14 := htor_lt14 k₁ q₁ (stage2RadMap_ST z₂) hq₁ hrm₂_pd hpeq
        have hz₂_le : ‖z₂‖ ≤ 1 / 2 := by
          rw [stage2RadMap_ST_norm] at hlt14
          have hge1 := stage2RadScale_ST_ge_one ‖z₂‖
          nlinarith [norm_nonneg z₂]
        rw [stage2RadMap_ST_eq_id hz₂_le] at hpeq; exact hpeq.symm
      · rw [hΨ₂_torus k₂ q₂ (E₂_in.puncturedTorus_sub_O_tor hq₂) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection
          (x₁ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁, 0))
          (x₂ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂, 0))
          ⟨C₂.torus_mem_surface ⟨k₁, rfl⟩ q₁ hq₁, rfl⟩
          ⟨C₂.torus_mem_surface ⟨k₂, rfl⟩ q₂ hq₂, rfl⟩ hEq
        exact congrArg Prod.fst hinj
  -- Cross-disjointness helpers between R1, R2 (`45/64 ≤ ‖z‖ ≤ 15/16`), R3 (`15/16 < ‖z‖ ≤ 1`):
  have hR1_disj_R2 : ∀ a₁ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      ∀ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ → ‖z₂‖ ≤ 15 / 16 →
      Ψ₂ (a₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro a₁ ha₁ hnot₁ z₂ hz₂ h2lo h2hi hEq
    obtain ⟨x_in, hx_in, hΨ1, hne_hi, hx_th⟩ := hR1_prop a₁ ha₁ hnot₁
    rw [hΨ1, hΨ₂_plane_mid_all z₂ (C₂.puncturedDisk_subset_chart hz₂) h2lo h2hi 0 (by simp [hRw_pos.le])] at hEq
    by_cases h34 : ‖z₂‖ < 3 / 4
    · have hmem := hFg_in_img (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith)
        (by have h := hLsc_symm_norm2 (z₂, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
      obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hmem
      obtain ⟨z', w', hz'_pd, hz'lo, _, hw'_inj, hFin_eq⟩ := hF_in_as_E₂ q' hq'lo hq'lt.le hq'v
      have hEq' : E₂_in.Ψ x_in = E₂_in.Ψ (C₂.planeInclusion z', w') := by rw [hEq, ← hq'eq, hFin_eq]
      have hx_eq := hE₂_inj_thick ⟨hx_in.1, by rw [hx_in.2]; exact mem_closedBall_self hRinj_pos.le⟩
        ⟨C₂.plane_mem_surface hz'_pd, mem_closedBall_zero_iff.mpr hw'_inj⟩ hEq'
      exact hne_hi z' hz'_pd hz'lo (congrArg Prod.fst hx_eq).symm
    · push Not at h34
      have hmem := hFg_out_img (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
        (by rw [hLsc_symm_norm2]; simp)
      obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hmem
      by_cases h1 : ‖(euc4ToEuc2Prod q').1‖ = 1
      · rw [← hSeam q' h1 hq'v] at hq'eq
        obtain ⟨z', w', hz'_pd, hz'lo, _, hw'_inj, hFin_eq⟩ := hF_in_as_E₂ q' (by linarith) h1.le hq'v
        have hEq' : E₂_in.Ψ x_in = E₂_in.Ψ (C₂.planeInclusion z', w') := by rw [hEq, ← hq'eq, hFin_eq]
        have hx_eq := hE₂_inj_thick ⟨hx_in.1, by rw [hx_in.2]; exact mem_closedBall_self hRinj_pos.le⟩
          ⟨C₂.plane_mem_surface hz'_pd, mem_closedBall_zero_iff.mpr hw'_inj⟩ hEq'
        exact hne_hi z' hz'_pd hz'lo (congrArg Prod.fst hx_eq).symm
      · have h1lt : 1 < ‖(euc4ToEuc2Prod q').1‖ := lt_of_le_of_ne hq'lo (Ne.symm h1)
        exact hF_out_not_S₂ q' h1lt (by dsimp [r_hi_glue] at hq'hi; linarith) hq'v (hq'eq ▸ hEq ▸ hx_th)
  have hR1_disj_R3 : ∀ a₁ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      ∀ z₂ ∈ C₂.puncturedDisk, 15 / 16 < ‖z₂‖ →
      Ψ₂ (a₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro a₁ ha₁ hnot₁ z₂ hz₂ h2gt hEq
    obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a₁ ha₁ hnot₁
    rw [hΨ1, hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2gt) 0] at hEq
    have hinv : L_sc (L_sc_cle.symm (z₂, 0)) = (z₂, 0) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    have hfo_eq : F_out (L_sc_cle.symm (z₂, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z₂, 0)) := by
      dsimp only [F_out]; rw [hinv]
    exact hF_out_not_S₂ (L_sc_cle.symm (z₂, 0))
      (by rw [hLsc_symm_norm1]; linarith)
      (by rw [hLsc_symm_norm1]; linarith [mem_closedUnitDisk_iff.mp hz₂.1])
      (by rw [hLsc_symm_norm2]; simp) (hfo_eq ▸ hEq ▸ hx_th)
  have hR2_disj_R3 : ∀ z₁ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₁‖ → ‖z₁‖ ≤ 15 / 16 →
      ∀ z₂ ∈ C₂.puncturedDisk, 15 / 16 < ‖z₂‖ →
      Ψ₂ (C₂.planeInclusion z₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro z₁ hz₁ h1lo h1hi z₂ hz₂ h2gt hEq
    rw [hΨ₂_plane_mid_all z₁ (C₂.puncturedDisk_subset_chart hz₁) h1lo h1hi 0 (by simp [hRw_pos.le]),
      hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2gt) 0] at hEq
    have hinv : L_sc (L_sc_cle.symm (z₂, 0)) = (z₂, 0) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    have hfo_eq : F_out (L_sc_cle.symm (z₂, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z₂, 0)) := by
      dsimp only [F_out]; rw [hinv]
    rw [← hfo_eq] at hEq
    by_cases h34 : ‖z₁‖ < 3 / 4
    · have hmem := hFg_in_img (L_sc_cle.symm (z₁, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith)
        (by have h := hLsc_symm_norm2 (z₁, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
      obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hmem
      have hth := (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
      exact hF_out_not_S₂ (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith [mem_closedUnitDisk_iff.mp hz₂.1])
        (by rw [hLsc_symm_norm2]; simp) (hEq ▸ hq'eq ▸ hth)
    · push Not at h34
      have hmem := hFg_out_img (L_sc_cle.symm (z₁, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
        (by rw [hLsc_symm_norm2]; simp)
      obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hmem
      have hEq_fo : F_out q' = F_out (L_sc_cle.symm (z₂, 0)) := hq'eq.trans hEq
      have hq'_eq := hF_out_inj
        ⟨hq'lo, by dsimp [r_hi_glue, r_hi] at hq'hi ⊢; linarith, hq'v⟩
        ⟨by rw [hLsc_symm_norm1]; linarith,
         by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₂.1],
         by rw [hLsc_symm_norm2]; simp⟩
        hEq_fo
      have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hq'_eq
      rw [hLsc_symm_norm1] at hn1
      dsimp [r_hi_glue] at hq'hi; linarith
  -- Global injectivity on `C₂.zeroSection`:
  have hinj₂ : InjOn Ψ₂ C₂.zeroSection := by
    rintro ⟨a₁, w₁⟩ ⟨ha₁, rfl⟩ ⟨a₂, w₂⟩ ⟨ha₂, rfl⟩ hEq
    refine Prod.ext ?_ rfl
    by_cases h1 : ∃ z₁ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₁‖ ∧ C₂.planeInclusion z₁ = a₁
    · obtain ⟨z₁, hz₁, h1lo, rfl⟩ := h1
      by_cases h2 : ∃ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ ∧ C₂.planeInclusion z₂ = a₂
      · obtain ⟨z₂, hz₂, h2lo, rfl⟩ := h2
        by_cases h1hi : ‖z₁‖ ≤ 15 / 16
        · by_cases h2hi : ‖z₂‖ ≤ 15 / 16
          · rw [hΨ₂_plane_mid_all z₁ (C₂.puncturedDisk_subset_chart hz₁) h1lo h1hi 0 (by simp [hRw_pos.le]),
              hΨ₂_plane_mid_all z₂ (C₂.puncturedDisk_subset_chart hz₂) h2lo h2hi 0 (by simp [hRw_pos.le])] at hEq
            have hq1 : L_sc_cle.symm (z₁, 0) ∈ W_glued := hWg_sub
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
               by rw [hLsc_symm_norm2]; simp⟩
            have hq2 : L_sc_cle.symm (z₂, 0) ∈ W_glued := hWg_sub
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
               by rw [hLsc_symm_norm2]; simp⟩
            have hzeq : z₁ = z₂ := congrArg Prod.fst (L_sc_cle.symm.injective (hFg_inj hq1 hq2 hEq))
            exact congrArg C₂.planeInclusion hzeq
          · push Not at h2hi
            exact absurd hEq (hR2_disj_R3 z₁ hz₁ h1lo h1hi z₂ hz₂ h2hi)
        · push Not at h1hi
          by_cases h2hi : ‖z₂‖ ≤ 15 / 16
          · exact absurd hEq.symm (hR2_disj_R3 z₂ hz₂ h2lo h2hi z₁ hz₁ h1hi)
          · push Not at h2hi
            rw [hΨ₂_plane_outer z₁ (C₂.puncturedDisk_subset_chart hz₁) (hr_cut_hi_lt.trans h1hi) 0,
              hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2hi) 0] at hEq
            have hfo (z : ℂ) : F_out (L_sc_cle.symm (z, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, 0)) := by
              dsimp only [F_out]; rw [show L_sc (L_sc_cle.symm (z, 0)) = (z, 0) by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]]
            rw [← hfo z₁, ← hfo z₂] at hEq
            have hqeq := hF_out_inj
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₁.1],
               by rw [hLsc_symm_norm2]; simp⟩
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₂.1],
               by rw [hLsc_symm_norm2]; simp⟩ hEq
            have hzeq : z₁ = z₂ := congrArg Prod.fst (L_sc_cle.symm.injective hqeq)
            exact congrArg C₂.planeInclusion hzeq
      · by_cases h1hi : ‖z₁‖ ≤ 15 / 16
        · exact absurd hEq.symm (hR1_disj_R2 a₂ ha₂ h2 z₁ hz₁ h1lo h1hi)
        · push Not at h1hi
          exact absurd hEq.symm (hR1_disj_R3 a₂ ha₂ h2 z₁ hz₁ h1hi)
    · by_cases h2 : ∃ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ ∧ C₂.planeInclusion z₂ = a₂
      · obtain ⟨z₂, hz₂, h2lo, rfl⟩ := h2
        by_cases h2hi : ‖z₂‖ ≤ 15 / 16
        · exact absurd hEq (hR1_disj_R2 a₁ ha₁ h1 z₂ hz₂ h2lo h2hi)
        · push Not at h2hi
          exact absurd hEq (hR1_disj_R3 a₁ ha₁ h1 z₂ hz₂ h2hi)
      · exact hR1_inj a₁ ha₁ a₂ ha₂ h1 h2 hEq
  -- Package `E₂ : IntrinsicStageAtlas_ST S₂ (1/8) _ _ s_im₂`:
  let E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂ :=
    { Ψ := Ψ₂
      oriPos := E₂_in.oriPos
      δ_seam := E₂_in.δ_seam
      δ_seam_pos := E₂_in.δ_seam_pos
      δ_seam_lt := E₂_in.δ_seam_lt
      O_base := O_base₂
      O_tor := E₂_in.O_tor
      R_dom := R_w
      R_dom_pos := hRw_pos
      open_O_base := hObase₂_open
      open_O_tor := E₂_in.open_O_tor
      puncturedDisk_sub_O_base := hpd_sub_Obase₂
      O_base_sub_chart := hObase₂_sub
      puncturedTorus_sub_O_tor := E₂_in.puncturedTorus_sub_O_tor
      O_tor_sub_chart := E₂_in.O_tor_sub_chart
      base_smooth := by
        intro q hq
        have h := (hbase_reg₂ (oaiEuc4ToComplex_A9 q) hq).1
        simpa using h.contMDiffWithinAt
      base_bij := fun p hp => (hbase_reg₂ p hp).2
      torus_smooth := htor_smooth₂
      torus_bij := htor_bij₂
      torus_away_from_seam_eq := fun k q hq hnot w hw => by
        rw [hΨ₂_torus k q hq w]
        exact E₂_in.torus_away_from_seam_eq k q hq hnot w (ball_subset_ball hRw_dom.le hw)
      zeroSection_torus_or_seam := fun k q hq hnot => by
        obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := E₂_in.zeroSection_torus_or_seam k q hq hnot
        refine ⟨θφ, v, h1, h2, h3, h4, ?_⟩
        rw [hΨ₂_torus k q (E₂_in.puncturedTorus_sub_O_tor hq) 0]; exact h5
      injOn_zeroSection := hinj₂ }
  -- Helper: `E₁.Ψ '' C₁.zeroSection` avoids every `S₁.torusMap j (torusThickMap θφ v)` with `1 < dist²` and `v ≠ 0`!
  have hE₁_avoids_torus : ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D →
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 → v ≠ 0 →
      S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∉ E₁.Ψ '' C₁.zeroSection := by
    intro θφ v hθφ hdist hv hvn ⟨y, ⟨hy_surf, hy_w⟩, hy_eq⟩
    rcases y with ⟨b, w⟩; dsimp only at hy_w; subst hy_w
    rcases C₁.mem_surface_iff.mp hy_surf with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, ⟨k₁, rfl⟩, q₁, hq₁, rfl⟩
    · exact hE₁_base_disj z₁ hz₁ θφ v hθφ hdist hv hvn hy_eq
    · by_cases hseam : q₁ ∈ diskInTorus '' unitCircleSet
      · obtain ⟨u, hu, rfl⟩ := hseam
        have hu1 : ‖u‖ = 1 := mem_unitCircleSet.mp hu
        have hinv1 : ‖sphereInversion u‖ = 1 := by rw [norm_inversion, hu1, inv_one]
        have hopen : sphereInversion u ∈ openSeamAnnulus := ⟨by linarith, by linarith⟩
        have hpd : (oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) k₁).parametrize (sphereInversion u) ∈ C₁.puncturedDisk :=
          C₁.circle_mem_puncturedDisk ⟨k₁, rfl⟩ (mem_unitCircleSet.mpr hinv1)
        have hglue := C₁.seam_identification ⟨k₁, rfl⟩ hopen
        rw [inversion_inversion] at hglue
        rw [← hglue] at hy_eq
        exact hE₁_base_disj _ hpd θφ v hθφ hdist hv hvn hy_eq
      · obtain ⟨θφ₁, v₁, hθφ₁, _, hv₁, hcond, hEq₁⟩ := E₁.zeroSection_torus_or_seam k₁ q₁ hq₁ hseam
        rw [hEq₁] at hy_eq
        have hmem_t : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
          ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩
        have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
          ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθφ₁, mem_univ _⟩, rfl⟩
        by_cases hkj : k₁ = j
        · subst hkj
          have htt := S₁.injOn_torus k₁ hmem_t₁ hmem_t hy_eq
          have hr₁ := torusThickInv_recover_ST (θ := θφ₁.1.1) (φ := θφ₁.2.1) (v := v₁)
            (mem_sphere_zero_iff_norm.mp θφ₁.1.2)
            (mem_sphere_zero_iff_norm.mp θφ₁.2.2) (by linarith)
          have hr := torusThickInv_recover_ST (θ := θφ.1.1) (φ := θφ.2.1) (v := v)
            (mem_sphere_zero_iff_norm.mp θφ.1.2)
            (mem_sphere_zero_iff_norm.mp θφ.2.2) (by linarith)
          have hθ_eq : θφ₁.1.1 = θφ.1.1 := by
            have := congrArg torusThickInvTheta htt; rwa [hr₁.2.1, hr.2.1] at this
          have hφ_eq : θφ₁.2.1 = θφ.2.1 := by
            have := congrArg torusThickInvPhi htt; rwa [hr₁.2.2.1, hr.2.2.1] at this
          have hv_eq : v₁ = v := by
            have := congrArg torusThickInvV htt; rwa [hr₁.2.2.2, hr.2.2.2] at this
          rcases hcond with hv0 | hdist_le
          · exact hvn (hv_eq ▸ hv0)
          · rw [hθ_eq, hφ_eq] at hdist_le; linarith
        · exact Set.disjoint_left.mp (S₁.torus_pw_disjoint hkj)
            ⟨_, hmem_t₁, rfl⟩ ⟨_, hmem_t, hy_eq.symm⟩
  -- Deduce `Disjoint (E₁.Ψ '' C₁.zeroSection) S₂.toThickened.thickening`!
  have hE₁_disj_all_S₂ : Disjoint (E₁.Ψ '' C₁.zeroSection) S₂.toThickened.thickening := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hb : x ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map
    · obtain ⟨qa, rfl⟩ := hb
      rw [torusBasis_eq_ST S₁ j f qa] at hx1
      obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := torusBasisMap_ST_torus_prop f qa
      rw [h5] at hx1
      exact hE₁_avoids_torus θφ v h1 h2 h3 h4 hx1
    · exact Set.disjoint_left.mp hE₁_disj_S₂ hx1 ⟨hx2, hb⟩
  -- Interior classification lemma for `x ∈ C₂.interior ×ˢ {0}`:
  have hInt_class : ∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
      E₂.Ψ x ∈ S₂.toThickened.thickening ∨
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
        E₂.Ψ x = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    rintro ⟨a, w⟩ ⟨ha_int, hw⟩
    rw [mem_singleton_iff] at hw; subst hw
    have ha : a ∈ C₂.surface := ha_int.1
    by_cases h1 : ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a
    · obtain ⟨z, hz, hlo, rfl⟩ := h1
      have hz_lt1 : ‖z‖ < 1 := (C₂.planeInclusion_mem_interior_iff (C₂.puncturedDisk_subset_chart hz)).mp ha_int
      by_cases hhi : ‖z‖ ≤ 15 / 16
      · dsimp only [E₂]
        rw [hΨ₂_plane_mid_all z (C₂.puncturedDisk_subset_chart hz) hlo hhi 0 (by simp [hRw_pos.le])]
        by_cases h34 : ‖z‖ < 3 / 4
        · left
          obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hFg_in_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; linarith)
            (by have h := hLsc_symm_norm2 (z, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
          rw [← hq'eq]; exact (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
        · push Not at h34
          right
          obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hFg_out_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
            (by rw [hLsc_symm_norm2]; simp)
          rw [← hq'eq]
          exact hF_out_torus_prop q' hq'lo (by dsimp [r_hi_glue] at hq'hi; linarith) hq'v
      · push Not at hhi
        right
        change ∃ θφ v, _ ∧ _ ∧ _ ∧ _ ∧ Ψ₂ (C₂.planeInclusion z, 0) = _
        rw [hΨ₂_plane_outer z (C₂.puncturedDisk_subset_chart hz) (hr_cut_hi_lt.trans hhi) 0]
        have hfo : F_out (L_sc_cle.symm (z, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, 0)) := by
          dsimp only [F_out]; rw [show L_sc (L_sc_cle.symm (z, 0)) = (z, 0) by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]]
        rw [← hfo]
        exact hF_out_torus_prop (L_sc_cle.symm (z, 0))
          (by rw [hLsc_symm_norm1]; linarith)
          (by rw [hLsc_symm_norm1]; linarith)
          (by rw [hLsc_symm_norm2]; simp)
    · left
      obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a ha h1
      change Ψ₂ (a, 0) ∈ S₂.toThickened.thickening
      rwa [hΨ1]
  -- Assemble all 4 conclusions of `exists_stage2_atlas_with_base_sector_ST`!
  refine ⟨E₂, ?_, ?_, ?_, hInt_class, ?_⟩
  · -- 1. Outer germ match: `E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart p_j f 1`
    have h1 := atlas_outletChart_eventuallyEq_collarH_ST E₁ j f
    have hU_open : IsOpen ((C₂.planeChartSource ∩ {z : ℂ | r_cut_hi < ‖z‖}) ×ˢ (univ : Set ℂ)) :=
      (C₂.open_planeChartSource.inter (isOpen_lt continuous_const continuous_norm)).prod isOpen_univ
    have hU_sub : attachingCircle ⊆ (C₂.planeChartSource ∩ {z : ℂ | r_cut_hi < ‖z‖}) ×ˢ (univ : Set ℂ) := by
      rintro ⟨z, w⟩ hp
      rw [attachingCircle_iff] at hp
      refine ⟨⟨C₂.puncturedDisk_subset_chart (C₂.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hp.1)), ?_⟩, trivial⟩
      change r_cut_hi < ‖z‖; linarith
    have h2 : (E₂.Ψ ∘ C₂.thickenedBase) =ᶠ[𝓝ˢ attachingCircle]
        (S₁.torusMap j ∘ stage2CollarH_ST side ori s_im₁) :=
      Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hU_sub) fun p hp =>
        hΨ₂_plane_outer p.1 hp.1.1 hp.1.2 p.2
    exact h2.trans h1.symm
  · -- 2. `E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D`
    rintro _ ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
    by_cases h1 : ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a
    · obtain ⟨z, hz, hlo, rfl⟩ := h1
      by_cases hhi : ‖z‖ ≤ 15 / 16
      · change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_mid_all z (C₂.puncturedDisk_subset_chart hz) hlo hhi 0 (by simp [hRw_pos.le])]
        by_cases h34 : ‖z‖ < 3 / 4
        · left
          obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hFg_in_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; linarith)
            (by have h := hLsc_symm_norm2 (z, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
          rw [← hq'eq]; exact (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
        · push Not at h34
          right
          obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hFg_out_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
            (by rw [hLsc_symm_norm2]; simp)
          rw [← hq'eq]
          exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
            (by rw [hLsc_norm1 q']; linarith)
            (by rw [hLsc_norm1 q']; dsimp [r_hi_glue] at hq'hi; linarith)
            ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q']; nlinarith))
            ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q']; nlinarith)), rfl⟩
      · push Not at hhi
        right
        change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_outer z (C₂.puncturedDisk_subset_chart hz) (hr_cut_hi_lt.trans hhi) 0]
        exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
          (by linarith) (by linarith [mem_closedUnitDisk_iff.mp hz.1]) (by simp) (by simp), rfl⟩
    · left
      obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a ha h1
      change Ψ₂ (a, 0) ∈ S₂.toThickened.thickening
      rwa [hΨ1]
  · -- 3. `Disjoint (E₂.Ψ '' (C₂.interior ×ˢ {0})) (E₁.Ψ '' C₁.zeroSection)`
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx1
    rcases hInt_class x hx with hS₂ | ⟨θφ, v, hθφ, hdist, hv, hsign, hEq⟩
    · exact Set.disjoint_left.mp hE₁_disj_all_S₂ hx1 hS₂
    · have hvn : v ≠ 0 := by
        intro h0; rw [h0] at hsign
        simp only [PiLp.zero_apply] at hsign
        split_ifs at hsign <;> linarith
      exact hE₁_avoids_torus θφ v hθφ hdist hv hvn (hEq ▸ hx1)


  · intro z hz
    by_cases hlo : 45 / 64 ≤ ‖z‖
    · by_cases hhi : ‖z‖ ≤ 15 / 16
      · change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_mid_all z (C₂.puncturedDisk_subset_chart hz) hlo hhi 0 (by simp [hRw_pos.le])]
        by_cases h34 : ‖z‖ < 3 / 4
        · left
          obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hFg_in_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; linarith)
            (by have h := hLsc_symm_norm2 (z, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
          rw [← hq'eq]; exact hF_in_mem_base q' hq'lo hq'lt hq'v
        · push Not at h34
          right
          obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hFg_out_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
            (by rw [hLsc_symm_norm2]; simp)
          rw [← hq'eq]
          exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
            (by rw [hLsc_norm1 q']; linarith)
            (by rw [hLsc_norm1 q']; dsimp [r_hi_glue] at hq'hi; linarith)
            ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q']; nlinarith))
            ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q']; nlinarith)), rfl⟩
      · push Not at hhi
        right
        change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_outer z (C₂.puncturedDisk_subset_chart hz) (hr_cut_hi_lt.trans hhi) 0]
        exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
          (by linarith) (by linarith [mem_closedUnitDisk_iff.mp hz.1]) (by simp) (by simp), rfl⟩
    · push Not at hlo
      left
      obtain ⟨hrm_pd, _⟩ := hrad_mem_pd z hz hlo
      change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
      rw [hΨ₂_plane_lo z (C₂.puncturedDisk_subset_chart hz) (by linarith) 0]
      exact E₂_in.zeroSection_base_sub _ hrm_pd


#print axioms exists_stage2_atlas_with_base_sector_ST
end Poincare4DModern.Core
