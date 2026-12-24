/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02A_NormalReflPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Arbitrary `(b_q, b_w : Bool)` Handle Splice (`SwRSplice_02B`)
Compact (`<19 KB`) extension of `SwRSplice_01B.swRSplice_glue_annulus_onto_thinDonor_torusMap`
to arbitrary normal-fiber reflection `b_w : Bool` via a smooth radial `π`-twist on `[9/8, 11/8]`
(`swRSpliceTwistMap b_w`) interpolating between `swRSpliceReflY2D b_w` (near `‖q‖ = 1`, matching
`swRSpliceNormalRefl b_w` which preserves both `torusBasisAMap` & `torusBasisBMap`) and
`tgReflX2D b_w` (at `‖q‖ = 3/2`, cancelling `hOut` verbatim!), while keeping UNREFLECTED
`hseam_glue` and `hInward` for `SwRSplice_01C` and `Sub24_08B`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Smooth radial `SO(2)` twist angle: `0` for `‖q‖ ≤ 9/8` (entire inner collar), `π` for `‖q‖ ≥ 11/8` (outer rim) when `b_w = false`. -/
def swRSpliceTwistAngle (b_w : Bool) (z : Euc4) : ℝ :=
  if b_w then 0 else Real.pi * Real.smoothTransition (4 * (‖euc4FstCLM z‖ - 9 / 8))

/-- Smooth fiber-preserving annulus diffeomorphism on `{euc4FstCLM z ≠ 0}`:
`(q, v) ↦ (q, rotAngle2D (θ(‖q‖)) (swRSpliceReflY2D b_w v))`. -/
def swRSpliceTwistMap (b_w : Bool) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, rotAngle2D (swRSpliceTwistAngle b_w z) (swRSpliceReflY2D b_w (euc4SndCLM z)))

/-- Explicit smooth inverse of `swRSpliceTwistMap b_w`. -/
def swRSpliceTwistInv (b_w : Bool) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, swRSpliceReflY2D b_w (rotAngle2D (-(swRSpliceTwistAngle b_w z)) (euc4SndCLM z)))

private lemma swRSpliceTwistMap_fst (b_w : Bool) (z : Euc4) :
    (euc4ToEuc2Prod (swRSpliceTwistMap b_w z)).1 = (euc4ToEuc2Prod z).1 := by
  rw [swRSpliceTwistMap, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

private lemma swRSpliceTwistMap_snd_norm (b_w : Bool) (z : Euc4) :
    ‖(euc4ToEuc2Prod (swRSpliceTwistMap b_w z)).2‖ = ‖(euc4ToEuc2Prod z).2‖ := by
  rw [swRSpliceTwistMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D, swRSpliceReflY2D_norm]; rfl

private lemma swRSpliceTwistInv_left (b_w : Bool) (z : Euc4) :
    swRSpliceTwistInv b_w (swRSpliceTwistMap b_w z) = z := by
  have hfst : euc4FstCLM (swRSpliceTwistMap b_w z) = euc4FstCLM z := by
    ext i; fin_cases i <;> rfl
  have hsnd : euc4SndCLM (swRSpliceTwistMap b_w z) =
      rotAngle2D (swRSpliceTwistAngle b_w z) (swRSpliceReflY2D b_w (euc4SndCLM z)) := by
    ext i; fin_cases i <;> rfl
  have hang : swRSpliceTwistAngle b_w (swRSpliceTwistMap b_w z) = swRSpliceTwistAngle b_w z := by
    unfold swRSpliceTwistAngle; rw [hfst]
  rw [swRSpliceTwistInv, hfst, hsnd, hang, swRSplice_rotAngle2D_neg_cancel, swRSpliceReflY2D_invol]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma swRSplice_rotAngle2D_contDiffOn {U : Set Euc4}
    {θ : Euc4 → ℝ} {v : Euc4 → Euc 2}
    (hθ : ContDiffOn ℝ ∞ θ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun z => rotAngle2D (θ z) (v z)) U := by
  have hv0 : ContDiffOn ℝ ∞ (fun z => (v z) 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun z => (v z) 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  have hc := Real.contDiff_cos.comp_contDiffOn hθ
  have hs := Real.contDiff_sin.comp_contDiffOn hθ
  have hpi : ContDiffOn ℝ ∞ (fun z => ![Real.cos (θ z) * (v z) 0 - Real.sin (θ z) * (v z) 1,
      Real.sin (θ z) * (v z) 0 + Real.cos (θ z) * (v z) 1]) U :=
    contDiffOn_pi.mpr fun i => by
      fin_cases i
      · exact (hc.mul hv0).sub (hs.mul hv1)
      · exact (hs.mul hv0).add (hc.mul hv1)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

private lemma swRSpliceTwistAngle_contDiffOn (b_w : Bool) :
    ContDiffOn ℝ ∞ (swRSpliceTwistAngle b_w) {z : Euc4 | euc4FstCLM z ≠ 0} := by
  cases b_w
  · intro w hw
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) w :=
      (contDiffAt_norm ℝ hw).comp w euc4FstCLM.contDiff.contDiffAt
    exact (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp w
      (contDiffAt_const.mul (hnorm.sub contDiffAt_const)))).contDiffWithinAt
  · exact contDiffOn_const

private lemma swRSpliceTwistMap_regular (b_w : Bool) :
    let U_nz : Set Euc4 := {z : Euc4 | euc4FstCLM z ≠ 0}
    IsOpen U_nz ∧
    ContDiffOn ℝ ∞ (swRSpliceTwistMap b_w) U_nz ∧
    (∀ z ∈ U_nz, Function.Bijective (fderiv ℝ (swRSpliceTwistMap b_w) z)) := by
  intro U_nz
  have hUo : IsOpen U_nz := isOpen_ne.preimage euc4FstCLM.continuous
  have hAng := swRSpliceTwistAngle_contDiffOn b_w
  have hMapCD : ContDiffOn ℝ ∞ (swRSpliceTwistMap b_w) U_nz :=
    contDiff_euc2ProdToEuc4.comp_contDiffOn (euc4FstCLM.contDiff.contDiffOn.prodMk
      (swRSplice_rotAngle2D_contDiffOn hAng ((swRSpliceReflY2D b_w).contDiff.comp_contDiffOn euc4SndCLM.contDiff.contDiffOn)))
  have hInvCD : ContDiffOn ℝ ∞ (swRSpliceTwistInv b_w) U_nz :=
    contDiff_euc2ProdToEuc4.comp_contDiffOn (euc4FstCLM.contDiff.contDiffOn.prodMk
      ((swRSpliceReflY2D b_w).contDiff.comp_contDiffOn
        (swRSplice_rotAngle2D_contDiffOn hAng.neg euc4SndCLM.contDiff.contDiffOn)))
  refine ⟨hUo, hMapCD, fun z hz => ?_⟩
  have hTz : swRSpliceTwistMap b_w z ∈ U_nz := by
    change euc4FstCLM (swRSpliceTwistMap b_w z) ≠ 0
    have : euc4FstCLM (swRSpliceTwistMap b_w z) = euc4FstCLM z := by ext i; fin_cases i <;> rfl
    rw [this]; exact hz
  have hcomp : swRSpliceTwistInv b_w ∘ swRSpliceTwistMap b_w = id := funext (swRSpliceTwistInv_left b_w)
  have hfd : (fderiv ℝ (swRSpliceTwistInv b_w) (swRSpliceTwistMap b_w z)).comp
      (fderiv ℝ (swRSpliceTwistMap b_w) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((hInvCD.contDiffAt (hUo.mem_nhds hTz)).differentiableAt (by simp))
        ((hMapCD.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)),
      hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swRSpliceTwistMap b_w) z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = (fderiv ℝ (swRSpliceTwistInv b_w) (swRSpliceTwistMap b_w z)) ((fderiv ℝ (swRSpliceTwistMap b_w) z) x) := by
            simpa using hx.symm
      _ = (fderiv ℝ (swRSpliceTwistInv b_w) (swRSpliceTwistMap b_w z)) ((fderiv ℝ (swRSpliceTwistMap b_w) z) y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swRSpliceTwistMap_eq_inner (b_w : Bool) {q v : Euc 2} (hq : ‖q‖ ≤ 9 / 8) :
    swRSpliceTwistMap b_w (euc2ProdToEuc4 (q, v)) = euc2ProdToEuc4 (q, swRSpliceReflY2D b_w v) := by
  have h1 : euc4FstCLM (euc2ProdToEuc4 (q, v)) = q := by ext i; fin_cases i <;> rfl
  have h2 : euc4SndCLM (euc2ProdToEuc4 (q, v)) = v := by ext i; fin_cases i <;> rfl
  have hang : swRSpliceTwistAngle b_w (euc2ProdToEuc4 (q, v)) = 0 := by
    unfold swRSpliceTwistAngle; rw [h1]
    cases b_w
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (‖q‖ - 9 / 8) ≤ 0), mul_zero]
    · simp
  rw [swRSpliceTwistMap, h1, h2, hang, rotAngle2D_zero]

private lemma swRSpliceTwistMap_eq_outer (b_w : Bool) {q v : Euc 2} (hq : 11 / 8 ≤ ‖q‖) :
    swRSpliceTwistMap b_w (euc2ProdToEuc4 (q, v)) = euc2ProdToEuc4 (q, tgReflX2D b_w v) := by
  have h1 : euc4FstCLM (euc2ProdToEuc4 (q, v)) = q := by ext i; fin_cases i <;> rfl
  have h2 : euc4SndCLM (euc2ProdToEuc4 (q, v)) = v := by ext i; fin_cases i <;> rfl
  have hang : swRSpliceTwistAngle b_w (euc2ProdToEuc4 (q, v)) = if b_w then 0 else Real.pi := by
    unfold swRSpliceTwistAngle; rw [h1]
    cases b_w
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * (‖q‖ - 9 / 8)), mul_one]
    · simp
  rw [swRSpliceTwistMap, h1, h2, hang, swRSplice_rotAngle2D_pi_reflY]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Full `(b_q, b_w : Bool)` Handle Splice (`swRSplice_glue_annulus_onto_thinDonor_torusMap_bw`)**:
Extends `SwRSplice_01B.swRSplice_glue_annulus_onto_thinDonor_torusMap` to arbitrary normal-fiber
reflection `b_w : Bool`, keeping UNREFLECTED `hseam_glue` and `hInward` for `SwRSplice_01C`,
and preserving BOTH `torusBasisAMap` and `torusBasisBMap` under `swRSpliceReflAttach b_w`! -/
theorem swRSplice_glue_annulus_onto_thinDonor_torusMap_bw
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ32)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (b_q b_w : Bool) (A : Cdx25B2RegularAnnulus M)
    (hOut : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_w q.1.2.1)))
    (hDisj_donor : Disjoint (A.F '' cdx25B_openAnnulus)
      ((T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D))
    {V_seam : Set M} (hV_open : IsOpen V_seam)
    (hV_rim : ∀ q : attachingRegion,
      ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam) :
    let F_donor := T.torusMap ∘ torusNormalScale d
    let D_thin := F_donor '' modelPuncturedTorus4D
    ∃ (torusMap : Euc4 → M) (torusOpenDom : Set Euc4),
      IsOpen torusOpenDom ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
      Set.InjOn torusMap modelPuncturedTorus4D ∧
      (∀ p : attachingRegion,
        A.F (handleToEuc4 p.1) =
          torusMap (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1
            p.1.2.1)) ∧
      (∃ ε_in : ℝ, 0 < ε_in ∧ ε_in ≤ 1 / 64 ∧
        ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
          euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A.U →
          torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
          torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
            A.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v))) ∧
      (∀ p : attachingRegion, torusMap (torusBasisAMap p) = F_donor (torusBasisAMap (swRSpliceReflAttach b_w p))) ∧
      (∀ p : attachingRegion, torusMap (torusBasisBMap p) = F_donor (torusBasisBMap (swRSpliceReflAttach b_w p))) ∧
      torusMap '' modelPuncturedTorus4D ⊆ A.F '' cdx25B_annulus ∪ V_seam ∪ D_thin ∧
      torusMap '' (modelPuncturedTorus4D \
        (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ⊆
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_seam ∪ D_thin := by
  intro F_donor D_thin
  obtain ⟨hUnz_open, hTw_cd, hTw_bij⟩ := swRSpliceTwistMap_regular b_w
  obtain ⟨hUr, hFr_cd, hFr_bij⟩ := cdx25B2_precomp_regular hUnz_open A.hU A.hcd A.hbij hTw_cd hTw_bij
  have hTw_ann : ∀ {z}, z ∈ cdx25B_annulus → swRSpliceTwistMap b_w z ∈ cdx25B_annulus := fun hz =>
    ⟨by rw [swRSpliceTwistMap_fst]; exact hz.1, by rw [swRSpliceTwistMap_fst]; exact hz.2.1,
     by rw [swRSpliceTwistMap_snd_norm]; exact hz.2.2⟩
  have hTw_openAnn : ∀ {z}, z ∈ cdx25B_openAnnulus → swRSpliceTwistMap b_w z ∈ cdx25B_openAnnulus := fun hz =>
    ⟨by rw [swRSpliceTwistMap_fst]; exact hz.1, by rw [swRSpliceTwistMap_fst]; exact hz.2.1,
     by rw [swRSpliceTwistMap_snd_norm]; exact hz.2.2⟩
  let A_r : Cdx25B2RegularAnnulus M :=
    { U := {z : Euc4 | euc4FstCLM z ≠ 0} ∩ swRSpliceTwistMap b_w ⁻¹' A.U
      F := A.F ∘ swRSpliceTwistMap b_w
      hU := hUr
      hSub := fun x hz => ⟨norm_pos_iff.mp (by have h1 : (1 : ℝ) ≤ ‖euc4FstCLM x‖ := hz.1; linarith),
        A.hSub (hTw_ann hz)⟩
      hcd := hFr_cd
      hbij := hFr_bij
      hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
        (Function.LeftInverse.injective (swRSpliceTwistInv_left b_w))
          (A.hinj (hTw_ann hz₁) (hTw_ann hz₂) hEq) }
  have hAr_out : ∀ q : attachingRegion,
      A_r.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (F_donor ∘ torusChordMap) (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1)) := fun q => by
    have hnorm32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    change A.F (swRSpliceTwistMap b_w (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [swRSpliceTwistMap_eq_outer b_w (by linarith)]
    let qx : attachingRegion := ⟨(q.1.1, ⟨tgReflX2D b_w q.1.2.1, mem_closedBall_zero_iff.mpr
      (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have hq := hOut qx
    change A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, tgReflX2D b_w q.1.2.1)) =
      (F_donor ∘ torusChordMap) (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1,
        tgReflX2D b_w (tgReflX2D b_w q.1.2.1))) at hq
    rw [tgReflX2D_invol] at hq; exact hq
  have hAr_open_sub : A_r.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨swRSpliceTwistMap b_w z, hTw_openAnn hz, rfl⟩
  have hAr_ann_sub : A_r.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨swRSpliceTwistMap b_w z, hTw_ann hz, rfl⟩
  obtain ⟨tMap₀, tDom₀, htDom₀_o, hMod₀, htCD₀, htBij₀, htInj₀, hSeam₀,
      ⟨ε_in, hε0, hε64, hCol₀⟩, hBasA₀, hBasB₀, hImg₀, hNonBdry₀⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap T hd0 hd1 b_q A_r hAr_out
      (hDisj_donor.mono_left hAr_open_sub) hV_open hV_rim
  let torusOpenDom : Set Euc4 := torusThickOpenDom ∩ swRSpliceNormalRefl b_w ⁻¹' tDom₀
  let torusMap : Euc4 → M := tMap₀ ∘ swRSpliceNormalRefl b_w
  obtain ⟨hTor_open, hTor_cd, hTor_bij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom htDom₀_o
    htCD₀ htBij₀ (swRSpliceNormalRefl_contDiffOn b_w) (fun _ hz => swRSpliceNormalRefl_bijective_fderiv b_w hz)
  refine ⟨torusMap, torusOpenDom, hTor_open,
    fun z hz => ⟨modelPuncturedTorus4D_subset_openDom hz, hMod₀ (swRSpliceNormalRefl_mem_model b_w hz)⟩,
    hTor_cd, hTor_bij,
    fun z₁ hz₁ z₂ hz₂ hEq => by
      have hΨeq := htInj₀ (swRSpliceNormalRefl_mem_model b_w hz₁) (swRSpliceNormalRefl_mem_model b_w hz₂) hEq
      rw [← (swRSpliceNormalRefl_mem_and_invol b_w (modelPuncturedTorus4D_subset_openDom hz₁)).2,
          ← (swRSpliceNormalRefl_mem_and_invol b_w (modelPuncturedTorus4D_subset_openDom hz₂)).2, hΨeq],
    ?_, ⟨ε_in, hε0, hε64, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    let p' := swRSpliceReflAttach b_w p
    have hTw_p' : swRSpliceTwistMap b_w (handleToEuc4 p'.1) = handleToEuc4 p.1 := by
      change swRSpliceTwistMap b_w (euc2ProdToEuc4 (p.1.1.1, swRSpliceReflY2D b_w p.1.2.1)) =
        euc2ProdToEuc4 (p.1.1.1, p.1.2.1)
      rw [swRSpliceTwistMap_eq_inner b_w (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num),
        swRSpliceReflY2D_invol]
    have hsp := hSeam₀ p'
    change A.F (swRSpliceTwistMap b_w (handleToEuc4 p'.1)) = _ at hsp
    rw [hTw_p'] at hsp
    have hΨ := swRSpliceNormalRefl_torusThickMap b_w
      (mem_sphere_zero_iff_norm.mp (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.2)
      (mem_closedBall_zero_iff.mp p.1.2.2)
    change A.F (handleToEuc4 p.1) = tMap₀ (swRSpliceNormalRefl b_w _)
    rw [hΨ]; exact hsp
  · intro q v h1 h2 hv hAU
    have hq_pos : 0 < ‖q‖ := by linarith
    have hnorm_sc : ‖((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q‖ = 2 * ‖q‖ + 1 / 2 := by
      rw [norm_smul, tgReflX2D_norm, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
    have hTw_in : swRSpliceTwistMap b_w
        (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, swRSpliceReflY2D b_w v)) =
        euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) := by
      rw [swRSpliceTwistMap_eq_inner b_w (by rw [hnorm_sc]; linarith), swRSpliceReflY2D_invol]
    have hAr_U : euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, swRSpliceReflY2D b_w v) ∈ A_r.U := by
      refine ⟨?_, ?_⟩
      · change euc4FstCLM (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, swRSpliceReflY2D b_w v)) ≠ 0
        have hf : euc4FstCLM (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, swRSpliceReflY2D b_w v)) =
            ((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q := by ext i; fin_cases i <;> rfl
        rw [hf]; exact norm_pos_iff.mp (by rw [hnorm_sc]; linarith)
      · change swRSpliceTwistMap b_w _ ∈ A.U; rw [hTw_in]; exact hAU
    have hc := hCol₀ q (swRSpliceReflY2D b_w v) h1 h2 (by rw [swRSpliceReflY2D_norm]; exact hv) hAr_U
    have hΨ_ch := swRSpliceNormalRefl_torusChordMap b_w (by linarith : ‖q‖ < 2) hv.le
    have hch_dom : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusThickOpenDom :=
      (SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)).1.1
    refine ⟨⟨hch_dom, by change swRSpliceNormalRefl b_w _ ∈ tDom₀; rw [hΨ_ch]; exact hc.1⟩, ?_⟩
    change tMap₀ (swRSpliceNormalRefl b_w _) = _; rw [hΨ_ch, hc.2]
    change A.F (swRSpliceTwistMap b_w _) = _; rw [hTw_in]
  · intro p; change tMap₀ (swRSpliceNormalRefl b_w (torusBasisAMap p)) = _
    rw [swRSpliceNormalRefl_torusBasisA]; exact hBasA₀ (swRSpliceReflAttach b_w p)
  · intro p; change tMap₀ (swRSpliceNormalRefl b_w (torusBasisBMap p)) = _
    rw [swRSpliceNormalRefl_torusBasisB]; exact hBasB₀ (swRSpliceReflAttach b_w p)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hImg₀ ⟨swRSpliceNormalRefl b_w z, swRSpliceNormalRefl_mem_model b_w hz, rfl⟩).elim
      (fun h => h.elim (fun hA => Or.inl (Or.inl (hAr_ann_sub hA))) (fun hV => Or.inl (Or.inr hV))) Or.inr
  · rintro _ ⟨z, ⟨hz, hnb⟩, rfl⟩
    have hΨ_nb : swRSpliceNormalRefl b_w z ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry} := by
      rintro ⟨⟨θ, φ, v⟩, hbd, hEq⟩
      apply hnb
      refine ⟨(θ, φ, ⟨swRSpliceReflY2D b_w v.1, mem_closedBall_zero_iff.mpr
        (by rw [swRSpliceReflY2D_norm]; exact mem_closedBall_zero_iff.mp v.2)⟩), hbd, ?_⟩
      have h1 := congrArg (swRSpliceNormalRefl b_w) hEq
      rw [(swRSpliceNormalRefl_mem_and_invol b_w (modelPuncturedTorus4D_subset_openDom hz)).2,
        swRSpliceNormalRefl_torusThickMap b_w (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)] at h1
      exact h1
    rcases hNonBdry₀ ⟨swRSpliceNormalRefl b_w z, ⟨swRSpliceNormalRefl_mem_model b_w hz, hΨ_nb⟩, rfl⟩ with
      (⟨w, ⟨hwA, hw1⟩, hFw⟩ | hV) | hD
    · exact Or.inl (Or.inl ⟨swRSpliceTwistMap b_w w, ⟨hTw_ann hwA,
        by rw [swRSpliceTwistMap_fst]; exact hw1⟩, hFw⟩)
    · exact Or.inl (Or.inr hV)
    · exact Or.inr hD

#print axioms swRSplice_glue_annulus_onto_thinDonor_torusMap_bw

end Poincare4DModern.Core
