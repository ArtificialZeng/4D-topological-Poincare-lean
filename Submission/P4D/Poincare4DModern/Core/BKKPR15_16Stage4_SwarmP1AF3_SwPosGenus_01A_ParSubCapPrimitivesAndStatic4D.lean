/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha (`SwPosGenus_01A`): Parallel-Subcap Primitives, Static Obstacle, V3B Donor Clearance, Double-Point Transport & Multi-Donor Control Diameter

Compact self-contained foundation built strictly on ALREADY-COMPILED `.olean`s (`Sub25BInj_08B`,
`CdxUltra25B_85`, `CdxUltra25_41`, `Sub24_06B`):

1. **Section 1**: Parallel-subcap framing/outer-injectivity/inner-double-point-finiteness and
   outer-collar `swarmRound2ModelExactNeckAndSlab` clearance primitives (fast, `maxHeartbeats`-safe).
2. **Section 2**: Canonical closed static obstacle `swPosGenus_staticObs Qv S1` (Stage-1 thickenings
   ∪ `s24cLocalFillUnion S1` ∪ all outer collars), unconditionally cleared by `sep.M_A1` and `sep.M_B1`,
   plus V3B thinned-donor `hTor_clear` certificate (`swPosGenus_thinDonor_disj_v6KbB`).
3. **Section 3**: Double-point finiteness & `CdxUltra25TopCapGood` transport toolkit (`mapDiffeoRel`,
   injective ambient maps, `swarmGuideCapCastBoundary`, `Extra05EBranchChildrenMatch` for both
   `.punctured` and `.embedded` branches).
4. **Section 4**: Multi-crossing, multi-donor control-diameter certificates (`stage4TwoRoundEta_v4`
   → `extra05_r1PreSlabRadius` → `extra05E_r1BodyRadius` → `SwarmV5.swarmGuidePieceRadius`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Parallel-Subcap & Outer-Collar Primitives -/

section ParSubCapPrimitives

private lemma swPosGenus_parSubCap_norm_snd (sgn : Bool) {offset ρ : ℝ} (hρ0 : 0 < ρ)
    (w : ClosedD2) :
    ‖(WithLp.toLp 2 ![ρ * (w : Euc2) 0, offset + (if sgn then -ρ else ρ) * (w : Euc2) 1] : Euc2)‖ ≤
      |offset| + ρ := by
  let v1 : Euc2 := WithLp.toLp 2 ![(0 : ℝ), offset]
  let v2 : Euc2 := WithLp.toLp 2 ![ρ * (w : Euc2) 0, (if sgn then -ρ else ρ) * (w : Euc2) 1]
  have hadd : (WithLp.toLp 2 ![ρ * (w : Euc2) 0, offset + (if sgn then -ρ else ρ) * (w : Euc2) 1] : Euc2) =
      v1 + v2 := by ext i; fin_cases i <;> simp [v1, v2]
  have hv1 : ‖v1‖ = |offset| := by
    have hsq : ‖v1‖ ^ 2 = |offset| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v1, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg v1, abs_nonneg offset]
  have hv2 : ‖v2‖ ≤ ρ := by
    have hw : ‖(w : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hsq : ‖v2‖ ^ 2 = ρ ^ 2 * ‖(w : Euc2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      cases sgn <;> simp [v2, Real.norm_eq_abs, mul_pow, sq_abs] <;> ring
    have hw2 : ‖(w : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w : Euc2)]
    have hle : ‖v2‖ ^ 2 ≤ ρ ^ 2 := by rw [hsq]; nlinarith [sq_nonneg ρ]
    nlinarith [norm_nonneg v2, hρ0]
  rw [hadd]; exact (norm_add_le v1 v2).trans (by linarith)

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swPosGenus_parSubCap_framing_mem
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (sgn : Bool) {offset ρ : ℝ} (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : StandardHandle) :
    ∃ (u' w' : ClosedD2),
      u'.1 = swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∧
      w'.1 = WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, offset + (if sgn then -ρ else ρ) * (p.2 : Euc2) 1] ∧
      ‖(u' : Euc2)‖ = ‖(p.1 : Euc2)‖ ∧
      ‖(w' : Euc2)‖ ≤ |offset| + ρ ∧
      (C.swarmParSubCap sgn hoff hρ0 hρ).disc.framing p = C.disc.framing (u', w') := by
  let u' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv p.1.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp p.1.2⟩
  let w' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0,
      offset + (if sgn then -ρ else ρ) * (p.2 : Euc2) 1],
    mem_closedBall_zero_iff.mpr ((swPosGenus_parSubCap_norm_snd sgn hρ0 p.2).trans (by linarith))⟩
  refine ⟨u', w', rfl, rfl, norm_swarmPuncDiskDiffeo2D p.1.1, swPosGenus_parSubCap_norm_snd sgn hρ0 p.2, ?_⟩
  rw [← (C.swarmParSubCap sgn hoff hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (u', w')]
  unfold SmoothCap4D.swarmParSubCap; dsimp only [Function.comp_apply]
  rw [euc4ToEuc2Prod_handleToEuc4]; rfl

private lemma swPosGenus_injOn_outer_of_framing_mem
    {K₁ K_sub : Set M} {b₁ : FramedDiskBoundary M K₁} {b_sub : FramedDiskBoundary M K_sub}
    (C : SmoothCap4D b₁) (C_sub : SmoothCap4D b_sub)
    {δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.2 : Euc2)‖ ≤ δ_inj})
    (sgn : Bool) {offset ρ : ℝ} (hρ0 : 0 < ρ)
    (hBound : |offset| + ρ ≤ δ_inj)
    (hMem : ∀ p : StandardHandle,
      ∃ (u' w' : ClosedD2),
        u'.1 = swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∧
        w'.1 = WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, offset + (if sgn then -ρ else ρ) * (p.2 : Euc2) 1] ∧
        ‖(u' : Euc2)‖ = ‖(p.1 : Euc2)‖ ∧
        ‖(w' : Euc2)‖ ≤ |offset| + ρ ∧
        C_sub.disc.framing p = C.disc.framing (u', w')) :
    Set.InjOn C_sub.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let p₁ : StandardHandle :=
    (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.2.1⟩,
     ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩)
  let p₂ : StandardHandle :=
    (⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.2.1⟩,
     ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2.2⟩)
  obtain ⟨u₁', w₁', hu₁, hw₁, hn₁, hwn₁, hF₁⟩ := hMem p₁
  obtain ⟨u₂', w₂', hu₂, hw₂, hn₂, hwn₂, hF₂⟩ := hMem p₂
  have hp₁1 : (p₁.1 : Euc2) = (euc4ToEuc2Prod z₁).1 := rfl
  have hp₂1 : (p₂.1 : Euc2) = (euc4ToEuc2Prod z₂).1 := rfl
  have hp₁2 : (p₁.2 : Euc2) = (euc4ToEuc2Prod z₁).2 := rfl
  have hp₂2 : (p₂.2 : Euc2) = (euc4ToEuc2Prod z₂).2 := rfl
  rw [hp₁1] at hu₁ hn₁
  rw [hp₂1] at hu₂ hn₂
  rw [hp₁2] at hw₁
  rw [hp₂2] at hw₂
  have hlo₁ : 1 / 2 ≤ ‖(u₁' : Euc2)‖ := by rw [hn₁]; exact hz₁.1
  have hlo₂ : 1 / 2 ≤ ‖(u₂' : Euc2)‖ := by rw [hn₂]; exact hz₂.1
  have hpz₁ : handleToEuc4 p₁ = z₁ := by
    dsimp only [p₁, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z₁
  have hpz₂ : handleToEuc4 p₂ = z₂ := by
    dsimp only [p₂, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z₂
  have hE₁ : C_sub.disc.extMap z₁ = C.disc.framing (u₁', w₁') :=
    (congrArg C_sub.disc.extMap hpz₁.symm).trans ((C_sub.disc.extMap_eq p₁).trans hF₁)
  have hE₂ : C_sub.disc.extMap z₂ = C.disc.framing (u₂', w₂') :=
    (congrArg C_sub.disc.extMap hpz₂.symm).trans ((C_sub.disc.extMap_eq p₂).trans hF₂)
  have hpeq : (u₁', w₁') = (u₂', w₂') :=
    @hInj (u₁', w₁') ⟨hlo₁, hwn₁.trans hBound⟩ (u₂', w₂') ⟨hlo₂, hwn₂.trans hBound⟩
      (hE₁.symm.trans (hEq.trans hE₂))
  have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
    swarmPuncDiskDiffeo2D.toEquiv.injective
      (hu₁.symm.trans ((congrArg (fun q : StandardHandle => (q.1 : Euc2)) hpeq).trans hu₂))
  have hw_eq :
      (WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z₁).2 0,
        offset + (if sgn then -ρ else ρ) * (euc4ToEuc2Prod z₁).2 1] : Euc2) =
      WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z₂).2 0,
        offset + (if sgn then -ρ else ρ) * (euc4ToEuc2Prod z₂).2 1] :=
    hw₁.symm.trans ((congrArg (fun q : StandardHandle => (q.2 : Euc2)) hpeq).trans hw₂)
  have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
    have h0 : ρ * (euc4ToEuc2Prod z₁).2 0 = ρ * (euc4ToEuc2Prod z₂).2 0 := by
      have h := congrArg (fun v : Euc2 => v 0) hw_eq
      simp only [Matrix.cons_val_zero] at h
      exact h
    have h1' : offset + (if sgn then -ρ else ρ) * (euc4ToEuc2Prod z₁).2 1 =
        offset + (if sgn then -ρ else ρ) * (euc4ToEuc2Prod z₂).2 1 := by
      have h := congrArg (fun v : Euc2 => v 1) hw_eq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      exact h
    have hsgn : (if sgn then -ρ else ρ) ≠ 0 := by cases sgn <;> simp [hρ0.ne']
    ext i; fin_cases i
    · exact mul_left_cancel₀ hρ0.ne' h0
    · exact mul_left_cancel₀ hsgn (add_left_cancel h1')
  exact (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm.trans
    ((congrArg euc2ProdToEuc4 (Prod.ext h1 h2)).trans (euc2ProdToEuc4_euc4ToEuc2Prod z₂))

lemma swPosGenus_parSubCap_injOn_outer
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    {δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.2 : Euc2)‖ ≤ δ_inj})
    (sgn : Bool) {offset ρ : ℝ} (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hBound : |offset| + ρ ≤ δ_inj) :
    Set.InjOn (C.swarmParSubCap sgn hoff hρ0 hρ).disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
  swPosGenus_injOn_outer_of_framing_mem C (C.swarmParSubCap sgn hoff hρ0 hρ) hInj sgn hρ0 hBound
    (swPosGenus_parSubCap_framing_mem C sgn hoff hρ0 hρ)

lemma swPosGenus_parSubCap_dp_inner_and_fin
    (orient : SmoothOrientation4D M)
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (hInner : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hTransv : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1)
    (hFin : C.disc.doublePoints.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < ε →
        (∀ x y : ClosedD2, x ≠ y →
          (C.swarmParSubCap sgn ho hρ0 hρ).disc.core x = (C.swarmParSubCap sgn ho hρ0 hρ).disc.core y →
            ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2) ∧
        (C.swarmParSubCap sgn ho hρ0 hρ).disc.doublePoints.Finite := by
  obtain ⟨ε_in, hεin0, hεin_le, hin⟩ := sub25BInj_sameOffset_inner_thresh C hInner
  have hTransv_nz : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (hEq.trans (C.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y hxy hEq)
  obtain ⟨ε_fin, hεf0, _, hfin_eq⟩ := SwarmV5.swarm_self_disc_parallelOffset_signs_close orient 1 zero_lt_one
    C.disc (fun x y hxy hEq => by obtain ⟨h1, h2⟩ := hInner x y hxy hEq; exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
    hTransv_nz hFin
  refine ⟨min ε_in ε_fin, lt_min hεin0 hεf0, (min_le_left _ _).trans hεin_le, fun sgn o ρ ho hρ0 hρ ho_lt => ?_⟩
  let v : Euc2 := SwarmV5.swarmCapOffset o
  have hv_norm : ‖v‖ = |o| := SwarmV5.swarmCapOffset_norm o
  let vv : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv_norm]; exact ho.trans (by norm_num))⟩
  let φ (x : ClosedD2) : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv x.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp x.2⟩
  have hCore (x : ClosedD2) : (C.swarmParSubCap sgn ho hρ0 hρ).disc.core x = C.disc.framing (φ x, vv) := by
    change (C.swarmParSubCap sgn ho hρ0 hρ).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap sgn ho hρ0 hρ).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 sgn ho hρ0 hρ x.1).trans (C.disc.extMap_eq (φ x, vv))
  have hDP_in : ∀ x y : ClosedD2, x ≠ y →
      (C.swarmParSubCap sgn ho hρ0 hρ).disc.core x = (C.swarmParSubCap sgn ho hρ0 hρ).disc.core y →
        ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := fun x y hxy hEq => by
    rw [hCore x, hCore y] at hEq
    have hφne : φ x ≠ φ y := fun h => hxy (Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg Subtype.val h)))
    obtain ⟨h1, h2⟩ := hin vv (hv_norm ▸ ho_lt.trans_le (min_le_left _ _)) (φ x) (φ y) hφne hEq
    change ‖swarmPuncDiskDiffeo2D.toEquiv x.1‖ < 1 / 2 at h1
    change ‖swarmPuncDiskDiffeo2D.toEquiv y.1‖ < 1 / 2 at h2
    rw [norm_swarmPuncDiskDiffeo2D] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨hDP_in, ?_⟩
  obtain ⟨e, -, -⟩ := hfin_eq v v (hv_norm ▸ ho_lt.trans_le (min_le_right _ _)) (hv_norm ▸ ho_lt.trans_le (min_le_right _ _))
  have hS_fin : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ v) ∧
      discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1}.Finite := by
    let _ : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2} :=
      hFin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  refine hS_fin.subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hEq⟩
  obtain ⟨hx, hy⟩ := hDP_in x y hxy hEq
  refine ⟨Or.inl hxy, ?_⟩
  rw [hCore x, hCore y] at hEq
  have hφx : φ x = x := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hx.le)
  have hφy : φ y = y := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le)
  rw [hφx, hφy] at hEq
  exact (C.disc.extMap_eq (x, vv)).trans (hEq.trans (C.disc.extMap_eq (y, vv)).symm)

end ParSubCapPrimitives

section OuterNeckSlabClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

lemma swPosGenus_neckSlab_sub_imgBall (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro _ (⟨u, hu, rfl⟩ | ⟨_, ⟨p, _, rfl⟩, rfl⟩)
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨u, hu, rfl⟩))), rfl⟩
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

lemma swPosGenus_exactNeck_sub_body_union_punc (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    (Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck ⊆
      (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have h1 := v0ModelExactNeck_fst_snd hz
  have hr1b := swarmR1_bounds (z.1 2)
  have hrho : SwarmV5Geom.cliffRhoSq (swarmBlendNeckShifted (1 / 16) (z.1, 0)) ≤ SwarmV5Geom.cliffR0 ^ 2 := by
    unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0
    rw [h1.2.1, h1.2.2.1]
    have hA : (1 - swarmR1 (z.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
    have hB : (1 - (1 - swarmBeta (z.1 2) * (1 - swarmG (z.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
      nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hLift.body_thickening_eq l]
  rcases SwarmV5Geom.cliffRhoSq_le_mem_stage_union_puncture hrho with hB | ⟨q, hq⟩
  · exact Or.inl ⟨_, hB, rfl⟩
  · exact Or.inr ⟨q, by rw [hLift.puncture_framing_eq l q, hq]⟩

lemma swPosGenus_MB_par_outer_clear_neckSlab
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8) :
    let hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half (extra05_abs_le_16_of_le hα0 hα200)
    Disjoint (((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).disc.core ''
      {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  intro hB8
  have hρ32 : ρ ≤ 1 / 32 := extra05_rho_le_32_of_le hα200 hρ8
  rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
  let u' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
  let w' : ClosedD2 := ⟨SwarmV5.swarmCapOffset (-(8 * α)), mem_closedBall_zero_iff.mpr (by
    rw [SwarmV5.swarmCapOffset_norm]; linarith)⟩
  have hCore : ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.core u =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing (u', w')) := by
    change ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact ((sep.M_B1 l).swarm_parallel_coreMap_eq_v5 sgn hB8 hρ0 hρ32 u.1).trans
      (((sep.M_B1 l).disc.extMap_eq (u', w')).trans
        (sep.validMB1.hCollar l (u', w') (by change 1 / 2 ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu)))
  rw [hCore] at hm
  by_cases hlm : l = m
  · subst hlm
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hB4 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨(u', w'), rfl⟩))
    rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
    · have hmod := hInj4
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelExactNeck_fst_snd hz).2.2.2.2.2)) hB4 hzEq
      have h1 : 63 / 64 ≤ ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ := by
        rw [(v0ModelExactNeck_fst_snd hz).2.2.1]; exact (v0ModelExactNeck_fst_snd hz).2.2.2.1
      have hcs : 1 < Real.cos α + Real.sin α := by
        have hc := Real.one_sub_sq_div_two_le_cos (x := α)
        have hs := Real.sin_gt_sub_cube hα0
        have hα2 : α ^ 2 ≤ α / 200 := by nlinarith
        have hα3 : α ^ 3 ≤ α / 40000 := by nlinarith
        linarith
      have hcs_le : Real.cos α + Real.sin α ≤ 2 := by linarith [Real.cos_le_one α, Real.sin_le_one α]
      have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing (u', w'))‖ < 63 / 64 := by
        change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 (u', w')))‖ < _
        unfold swarmMeridianBExt
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4, w', SwarmV5.swarmCapOffset, WithLp.ofLp_toLp,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have hdiv : -(8 * α) / 8 = -α := by ring
        rw [hdiv, Real.cos_neg, Real.sin_neg, sub_neg_eq_add, norm_smul,
          Real.norm_of_nonneg (by linarith), norm_swarmDiskShift2D, norm_neg]
        have hu1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
        nlinarith [norm_nonneg (u' : Euc2)]
      rw [hmod] at h1; linarith
    · have hmod := hInj4
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) hB4 hpEq
      have hpeq := swarmMeridianB_handle_injective hmod
      have hw1 := congrArg (fun q : StandardHandle => (q.2 : Euc2) 1) hpeq
      rw [hp.2] at hw1
      simp only [w', SwarmV5.swarmCapOffset, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at hw1
      linarith
  · exact disjoint_left.mp (hCorner_pw hlm)
      ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(u', w'), rfl⟩)), rfl⟩)
      (swPosGenus_neckSlab_sub_imgBall m hm)

lemma swPosGenus_MA_par_outer_clear_neckSlab
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)) :
    let hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half (extra05_abs_le_16_of_le hα0 hα200)
    Disjoint (((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).disc.core ''
      {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  intro hA8
  have hρ32 : ρ ≤ 1 / 32 := extra05_rho_le_32_of_le hα200 hρ8
  rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
  by_cases hopen : (u : Euc2) ∈ OpenD2
  · let u' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
      rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
    let w' : ClosedD2 := ⟨SwarmV5.swarmCapOffset (8 * α), mem_closedBall_zero_iff.mpr (by
      rw [SwarmV5.swarmCapOffset_norm]; linarith)⟩
    have hu'_ge : 1 / 2 ≤ ‖(u' : Euc2)‖ := by change 1 / 2 ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu
    have hu'_open : (u' : Euc2) ∈ OpenD2 := by
      change swarmPuncDiskDiffeo2D.toEquiv u.1 ∈ OpenD2
      rw [mem_ball_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_ball_zero_iff.mp hopen
    have hCore : ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.core u =
        (outCaps.toF3S2.clean.capA l).disc.framing (u', w') := by
      change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact ((sep.M_A1 l).swarm_parallel_coreMap_eq_v5 sgn hA8 hρ0 hρ32 u.1).trans
        (((sep.M_A1 l).disc.extMap_eq (u', w')).trans (sep.hMA1_collar l (u', w') hu'_ge))
    rw [hCore] at hm
    by_cases hlm : l = m
    · subst hlm
      rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
      · rcases swPosGenus_exactNeck_sub_body_union_punc hLift l ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ with hB | hP
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) ⟨(u', w'), hu'_open, rfl⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨(u', w'), rfl⟩ hP
      · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
          ⟨(u', w'), hu'_ge, rfl⟩ ⟨p, (outCaps.toF3S2.clean.capB_outer_eq l p hp.1).trans hpEq⟩
    · exact disjoint_left.mp (hCorner_pw hlm)
        (outCaps.toF3S2.capA_outer_mem_imgBall l (u', w') hu'_ge)
        (swPosGenus_neckSlab_sub_imgBall m hm)
  · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
      (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hEqT : ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.core u = T.torusMap (torusBasisAMap q) := by
      change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing q.1 = _
      rw [((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.agrees_boundary q, T.basisA_eq q]
      exact (((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ32).disc.agrees_boundary q).symm
    rw [hEqT] at hm
    have hd := SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l
      (sep.M_B1 m) (sep.validMB1.hCollar m) sgn hα0 hα200 hρ0 hρ8
      (sep.validMB1.hCoreDisjPar m l sgn hα0 hα200 hρ0 hρ8).symm
    have hTeq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).torusMap := funext T.torusMap_eq
    rw [← hTeq] at hd
    exact disjoint_left.mp hd
      ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩
      (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m) hm)

end OuterNeckSlabClear

/-! ## Section 2: Static Stage-1 / `.localFill` / Outer-Collar Obstacle & V3B Thinned-Donor `hTor_clear` -/

section StaticObstacleAndV3BDonorClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical static closed obstacle combining all Stage-1 thickenings, all closed `.localFill`
4D puncture balls, and all full outer collars. -/
def swPosGenus_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) ∪
    s24cLocalFillUnion S1 ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap)

lemma swPosGenus_staticObs_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (swPosGenus_staticObs Qv S1) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hS1_cl : IsClosed (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  exact (hS1_cl.union (s24cLocalFillUnion_isClosed S1)).union hCol_cl

lemma swPosGenus_stage1_sub_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    (S1.T k).stage.toThickened.thickening ⊆ swPosGenus_staticObs Qv S1 :=
  (Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
    (subset_union_left.trans subset_union_left)

lemma swPosGenus_outerCollar_sub_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (m : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.outerCollar m).collarMap ⊆ swPosGenus_staticObs Qv S1 :=
  (Set.subset_iUnion (fun l => Set.range (Qv.Q.S.outerCollar l).collarMap) m).trans
    subset_union_right

lemma swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s2bLocalFillGropeUnion S1 ⊆ s24cLocalFillUnion S1 := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨⟨k, j⟩, hkj⟩
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
  cases hk : S1.kind k j with
  | parallelTorus =>
    simp only [hk] at hkj
    exact hkj.elim
  | localFill _ fill _ _ _ _ _ _ =>
    simp only [hk] at hkj ⊢
    have hmem : y ∈ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (union_subset fill.hGA_sub fill.hGB_sub) hkj
    rcases hmem with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨handleToEuc4 p, ⟨p, hp.1.le, rfl⟩, rfl⟩

lemma swPosGenus_s2bLocalFillGropeUnion_sub_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s2bLocalFillGropeUnion S1 ⊆ swPosGenus_staticObs Qv S1 :=
  (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1).trans
    (subset_union_right.trans subset_union_left)

/-- Both `sep.M_A1 l` and `sep.M_B1 l` cores unconditionally clear `swPosGenus_staticObs Qv S1`. -/
theorem swPosGenus_M1_clear_staticObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sep.M_A1 l).disc.core) (swPosGenus_staticObs Qv S1) ∧
    Disjoint (Set.range (sep.M_B1 l).disc.core) (swPosGenus_staticObs Qv S1) := by
  have hS1_disj (k : Qv.Q.S.κ) :
      Disjoint (S1.T k).stage.toThickened.thickening
        (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase l k).union_left
      (disjoint_iUnion_left.mpr fun j =>
        (sep.hM1_clear_stage1Tor l k j).mono_right fun _ h => h.imp_right Or.inr)
  have hLoc_disj : Disjoint (s24cLocalFillUnion S1)
      (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) := by
    refine disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun j => ?_
    cases hk : S1.kind k j with
    | parallelTorus => exact empty_disjoint _
    | localFill =>
      have hnp : ¬ S1.isParTorus k j := by
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      exact (sep.hM1_clear_localFill_closed l k j hnp).mono_right fun _ h => h.imp_right Or.inr
  constructor
  · refine ((disjoint_iUnion_right.mpr fun k =>
        ((hS1_disj k).mono_right subset_union_left).symm).union_right
      ((hLoc_disj.mono_right subset_union_left).symm)).union_right
      (disjoint_iUnion_right.mpr fun m => sep.hMA1_outerCollar l m)
  · refine ((disjoint_iUnion_right.mpr fun k =>
        ((hS1_disj k).mono_right subset_union_right).symm).union_right
      ((hLoc_disj.mono_right subset_union_right).symm)).union_right
      (disjoint_iUnion_right.mpr fun m => sep.validMB1.hOuterCollarCore l m)

/-- Full-width B-cap attaching regions `v6StepDKbB Qv` sit inside `v0AllCapBdy Qv`. -/
lemma swPosGenus_v6KbB_sub_v0AllCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
  exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩

/-- **V3B Thinned-Donor `hTor_clear` Certificate (`swPosGenus_thinDonor_disj_v6KbB`)**:
Every normal-thinned reserved donor `D_thin = (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D`
with `0 < d ≤ 1 / 2` unconditionally avoids ALL full-width cap boundaries `v0AllCapBdy Qv` and hence
ALL full-width `v6StepDKbB Qv` (directly discharging `V3B.hTor_clear` on every donor torus!). -/
theorem swPosGenus_thinDonor_disj_v6KbB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
    {d : ℝ} (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) :
    let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
    Disjoint D_thin (v0AllCapBdy Qv) ∧ Disjoint D_thin (v6StepDKbB Qv) := by
  obtain ⟨_, _, _, _, _, _, _, hWall, _⟩ :=
    cdxUltra25_transfer_thinLiteral_regular_clear hFull hα0 hα200 hρ8 T hd0 hd2
  exact ⟨hWall, hWall.mono_right (swPosGenus_v6KbB_sub_v0AllCapBdy Qv)⟩

end StaticObstacleAndV3BDonorClear

/-! ## Section 3: Double-Point Finiteness & `CdxUltra25TopCapGood` Transport Toolkit -/

section TopCapAndDoublePointToolkit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Equal core maps have identical double-point sets (hence identical finiteness). -/
lemma swPosGenus_doublePoints_eq_of_eq_core {K₁ K₂ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hCore : C₁.disc.core = C₂.disc.core) :
    C₁.disc.doublePoints = C₂.disc.doublePoints := by
  ext p
  change (p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2) ↔
    (p.1 ≠ p.2 ∧ C₂.disc.core p.1 = C₂.disc.core p.2)
  rw [hCore]

omit [SecondCountableTopology M] in
/-- Equal framing maps preserve `doublePoints.Finite`. -/
lemma swPosGenus_doublePoints_finite_of_eq_framing {K₁ K₂ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hFram : C₁.disc.framing = C₂.disc.framing)
    (hFin : C₁.disc.doublePoints.Finite) :
    C₂.disc.doublePoints.Finite := by
  have hCore : C₁.disc.core = C₂.disc.core := by
    ext u; change C₁.disc.framing (u, _) = C₂.disc.framing (u, _); rw [hFram]
  rwa [← swPosGenus_doublePoints_eq_of_eq_core C₁ C₂ hCore]

omit [SecondCountableTopology M] in
/-- Any injective ambient map post-composing a cap core preserves double points verbatim. -/
lemma swPosGenus_doublePoints_eq_of_comp_injective {K₁ K₂ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    {φ : M → M} (hφ : Function.Injective φ)
    (hCore : ∀ u : ClosedD2, C₂.disc.core u = φ (C₁.disc.core u)) :
    C₂.disc.doublePoints = C₁.disc.doublePoints := by
  ext ⟨x, y⟩
  change (x ≠ y ∧ C₂.disc.core x = C₂.disc.core y) ↔ (x ≠ y ∧ C₁.disc.core x = C₁.disc.core y)
  rw [hCore x, hCore y]
  exact and_congr_right fun _ => ⟨fun h => hφ h, congrArg φ⟩

omit [SecondCountableTopology M] in
/-- Ambient diffeomorphism `SmoothCap4D.mapDiffeoRel` preserves double points verbatim (hence finiteness). -/
lemma swPosGenus_doublePoints_mapDiffeoRel {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (φ : SmoothDiffeo4D M)
    (hK : Disjoint (φ '' Set.range C.disc.framing) K_obs)
    (hb : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    (SmoothCap4D.mapDiffeoRel φ C hK hb).disc.doublePoints = C.disc.doublePoints :=
  swPosGenus_doublePoints_eq_of_comp_injective C (SmoothCap4D.mapDiffeoRel φ C hK hb)
    φ.injective (fun _ => rfl)

omit [SecondCountableTopology M] in
lemma swPosGenus_doublePoints_finite_mapDiffeoRel {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (φ : SmoothDiffeo4D M)
    (hK : Disjoint (φ '' Set.range C.disc.framing) K_obs)
    (hb : ∀ p : attachingRegion, φ (b.map p) = b.map p)
    (hFin : C.disc.doublePoints.Finite) :
    (SmoothCap4D.mapDiffeoRel φ C hK hb).disc.doublePoints.Finite := by
  rwa [swPosGenus_doublePoints_mapDiffeoRel C φ hK hb]

/-- `CdxUltra25TopCapGood` transfers identically across any two caps with matching `framing` and
`extMap` (e.g. `SwarmV5.swarmGuideCapCastBoundary` or `Extra05EBranchChildrenMatch`). -/
theorem swPosGenus_topCapGood_of_eq_framing_extMap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C₁ : SmoothCap4D b₁} {C₂ : SmoothCap4D b₂}
    (hFram : C₂.disc.framing = C₁.disc.framing)
    (hExt : C₂.disc.extMap = C₁.disc.extMap)
    (hGood : CdxUltra25TopCapGood (sep := sep) C₁) :
    CdxUltra25TopCapGood (sep := sep) C₂ := by
  have hCore : C₂.disc.core = C₁.disc.core := by
    ext u; change C₂.disc.framing (u, _) = C₁.disc.framing (u, _); rw [hFram]
  have hCoreMap : discCoreMap4D C₂.disc = discCoreMap4D C₁.disc := by
    funext z; exact congrArg (fun f : Euc4 → M => f (euc2ProdToEuc4 (z, 0))) hExt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFram]; exact hGood.1
  · intro m; rw [hCore]; exact hGood.2.1 m
  · intro m; rw [hCore]; exact hGood.2.2.1 m
  · intro m u v hEq; rw [hCore] at hEq; exact hGood.2.2.2.1 m u v hEq
  · intro m u v hEq; rw [hCore] at hEq; rw [hCoreMap]; exact hGood.2.2.2.2.1 m u v hEq
  · intro m
    obtain ⟨pair⟩ := hGood.2.2.2.2.2 m
    exact ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient (extra05_r1CapRadius η_fill)
      (v0Stage4Obs Qv) C₁ C₂ (sep.M_B1 m) hFram hExt pair⟩

/-- 1-line transport of `CdxUltra25TopCapGood` across `SwarmV5.swarmGuideCapCastBoundary`. -/
theorem swPosGenus_topCapGood_castBoundary
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁)
    (hGood : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) (SwarmV5.swarmGuideCapCastBoundary h C) := by
  subst h; exact hGood

/-- 1-line `Extra05EBranchChildrenMatch` bridge for `.punctured` branches: transfers
`CdxUltra25TopCapGood` from donor top caps `(CA, CB)` straight to `(G_br.childA, G_br.childB)`. -/
theorem swPosGenus_topCapGood_of_punctured_childrenMatch
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {C : SmoothCap4D b} {g : ℕ} {hg : 0 < g} {u : Fin g → Euc2} {δ : Fin g → ℝ}
    {hδ0 h_in h_disj hC_inj torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj
      htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open bA bB hbA hbB}
    {CA : ∀ j : Fin g, SmoothCap4D (bA j)} {CB : ∀ j : Fin g, SmoothCap4D (bB j)}
    {hCA hCB hfA hfB hC_punc htor_low}
    (G_br : SmoothModelGrope4D b 1)
    (hCh : Extra05EBranchChildrenMatch
      (SwarmV5.SwarmOblig2BPushedCapBranchData.punctured C g hg u δ hδ0 h_in h_disj hC_inj
        torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
        seamParam hseam_glue hbase_inter hseam_open bA bB hbA hbB CA CB hCA hCB hfA hfB
        hC_punc htor_low : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower) G_br)
    (hGoodA : ∀ j : Fin g, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hGoodB : ∀ j : Fin g, CdxUltra25TopCapGood (sep := sep) (CB j)) :
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i)) := by
  rcases hCh with ⟨hG, hA, hB⟩
  exact ⟨fun i => swPosGenus_topCapGood_of_eq_framing_extMap (hA i).1 (hA i).2 (hGoodA (i.cast hG)),
    fun i => swPosGenus_topCapGood_of_eq_framing_extMap (hB i).1 (hB i).2 (hGoodB (i.cast hG))⟩

/-- 1-line `Extra05EBranchChildrenMatch` bridge for `.embedded` branches (`C` disjoint from `M_B1`,
`exactNeckAndSlab`, and open framing disjoint from `v0AllCapBdy`). -/
theorem swPosGenus_topCapGood_of_embedded_childrenMatch
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {C : SmoothCap4D b} {hInj hOpen}
    (G_br : SmoothModelGrope4D b 1)
    (hCh : Extra05EBranchChildrenMatch
      (SwarmV5.SwarmOblig2BPushedCapBranchData.embedded C hInj hOpen :
        SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower) G_br)
    (hOpenSub : G_br.openCapsCarrier ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (hSmall : HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C.disc.framing))
    (hOpenBdy : ∀ m : Qv.Q.S.κ,
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hNeckSlab : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C.disc.framing) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hMB : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C.disc.framing) (Set.range (sep.M_B1 m).disc.core)) :
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i)) := by
  have hCarSub : G_br.carrier ⊆ Set.range C.disc.framing := hCh
  have hBuildOne : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C' : SmoothCap4D b'),
      Set.range C'.disc.framing ⊆ G_br.carrier →
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ⊆ G_br.openCapsCarrier →
      CdxUltra25TopCapGood (sep := sep) C' := by
    intro b' C' hFsub hOsub
    have hFramC : Set.range C'.disc.framing ⊆ Set.range C.disc.framing := hFsub.trans hCarSub
    have hCoreC : Set.range C'.disc.core ⊆ Set.range C.disc.framing := C'.disc.range_core_subset.trans hFramC
    have hInnerO : C'.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hOpenSub (hOsub ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩)
    have hDisjMB (m : Qv.Q.S.κ) : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core) :=
      (hMB m).mono_left hCoreC
    have hNe (m : Qv.Q.S.κ) (u v : ClosedD2) : C'.disc.core u ≠ (sep.M_B1 m).disc.core v :=
      fun hEq => Set.disjoint_left.mp (hDisjMB m) ⟨u, rfl⟩ ⟨v, hEq.symm⟩
    exact ⟨hSmall.mono hFramC,
      fun m => (hOpenBdy m).mono_left hInnerO,
      fun m => (hNeckSlab m).mono_left hCoreC,
      fun m u v hEq => (hNe m u v hEq).elim,
      fun m u v hEq => (hNe m u v hEq).elim,
      fun m => ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
        (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) (hDisjMB m)).choose⟩⟩
  refine ⟨fun i => hBuildOne (G_br.childA i)
      (fun _ hx => Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)))
      (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)),
    fun i => hBuildOne (G_br.childB i)
      (fun _ hx => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩)))
      (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))⟩

end TopCapAndDoublePointToolkit

/-! ## Section 4: Multi-Donor Control-Diameter Verification -/

section MultiDonorControlDiameter

/-- Exact arithmetic identity: `extra05_r1PreSlabRadius η_fill = (1/216) * chain3 (extra05E_r1BodyRadius η_fill)`. -/
lemma swPosGenus_r1PreSlab_eq_div_chain3_body (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1PreSlabRadius η_fill t =
      (1 / 216 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t := by
  have htop_1lip : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hPre : extra05_r1PreSlabRadius η_fill t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 ^ 5) := by
    unfold extra05_r1PreSlabRadius extra05_r1SlabClearRadius extra05_r1WhitRadius
      extra05_r1CapRadius extra05_r2WhitRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
    norm_num; ring
  rw [hPre, extra05E_chain3_r1BodyRadius_eq_div]
  ring

/-- Any star union `S ∪ ⋃ a, D a` of `stage4TwoRoundEta_v4 η_fill` pieces (e.g., Stage-1 torus +
exterior shell tube + 2 thinned donors `D_{p,+}, D_{p,-}` + receiving annuli `A_{p,+}, A_{p,-}`)
fits inside `extra05_r1PreSlabRadius η_fill`. -/
theorem swPosGenus_stage4TwoRoundEta_starUnion_preSlab
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {ι_d : Type*} {S : Set M} {D : ι_d → Set M}
    (hS : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) S)
    (hD : ∀ a, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (D a))
    (hSD : ∀ a, (S ∩ D a).Nonempty) :
    HasControlDiameter r (extra05_r1PreSlabRadius η_fill) (S ∪ ⋃ a, D a) :=
  hasControlDiameter_star_union
    (hasControlDiameter_mono_radius (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill) hS)
    (fun a => hasControlDiameter_mono_radius (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill) (hD a))
    hSD

/-- **Multi-Crossing, Multi-Donor Stage-2 Body Control-Diameter Certificate
(`swPosGenus_multiDonor_bodyCarrier_small`)**:
Every punctured Stage-2 body `B ⊆ C_center ∪ ⋃ p, (T_arm p ∪ (S_shell p ∪ ⋃ a, D_fam p a))`
unconditionally satisfies `HasControlDiameter r (extra05E_r1BodyRadius η_fill) B`
(`V0Round1WitnessV2.hBody_small`)! -/
theorem swPosGenus_multiDonor_bodyCarrier_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {ι_p : Type*} {ι_d : ι_p → Type*}
    {C_center : Set M} {T_arm S_shell : ι_p → Set M} {D_fam : ∀ p, ι_d p → Set M}
    (hC : HasControlDiameter r (extra05_r1WhitRadius η_fill) C_center)
    (hT : ∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill) (T_arm p))
    (hS : ∀ p, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S_shell p))
    (hD : ∀ p a, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (D_fam p a))
    (hCT : ∀ p, (C_center ∩ T_arm p).Nonempty)
    (hTS : ∀ p, (T_arm p ∩ S_shell p).Nonempty)
    (hSD : ∀ p a, (S_shell p ∩ D_fam p a).Nonempty)
    {B : Set M} (hB_sub : B ⊆ C_center ∪ ⋃ p, (T_arm p ∪ (S_shell p ∪ ⋃ a, D_fam p a))) :
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) B := by
  let R_sub : ControlRadius := chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)
  have hRsub_lip : ∀ x y : HalfLine, |R_sub x - R_sub y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hC_sub : HasControlDiameter r R_sub C_center :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
      linarith [R_sub.pos t]) hC
  have hArm_sub : ∀ p, HasControlDiameter r R_sub (T_arm p ∪ (S_shell p ∪ ⋃ a, D_fam p a)) := fun p =>
    extra05E_hasControlDiameter_union_weighted hRsub_lip (c₁ := 2 / 3) (c₂ := 1 / 216)
      (by norm_num) (by norm_num)
      (fun t => le_of_eq (extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t))
      (fun t => le_of_eq (swPosGenus_r1PreSlab_eq_div_chain3_body η_fill t))
      (by norm_num) (hT p)
      (swPosGenus_stage4TwoRoundEta_starUnion_preSlab η_fill (hS p) (hD p) (hSD p))
      (by rcases hTS p with ⟨z, hzT, hzS⟩; exact ⟨z, hzT, Or.inl hzS⟩)
  exact (hasControlDiameter_star_union hC_sub hArm_sub fun p => by
    rcases hCT p with ⟨z, hzC, hzT⟩
    exact ⟨z, hzC, Or.inl hzT⟩).mono hB_sub

/-- **Full Multi-Donor Stage-2 Branch Control-Diameter Certificate (`swPosGenus_multiDonor_fullBranch_small`)**:
Discharges BOTH `SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)` AND
`SwarmV5.swarmGuidePieceRadius η_fill` (`CdxUltra25CarrierBranchResolution.parSmall`). -/
theorem swPosGenus_multiDonor_fullBranch_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {ι_c : Type*} {B : Set M} {C_top : ι_c → Set M}
    (hB : HasControlDiameter r (extra05E_r1BodyRadius η_fill) B)
    (hC : ∀ j, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top j))
    (hBC : ∀ j, (B ∩ C_top j).Nonempty) :
    HasControlDiameter r
      (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      (B ∪ ⋃ j, C_top j) ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (B ∪ ⋃ j, C_top j) :=
  extra05E_sub25_fullBranch_small η_fill hB hC hBC

end MultiDonorControlDiameter

#print axioms swPosGenus_parSubCap_framing_mem
#print axioms swPosGenus_parSubCap_injOn_outer
#print axioms swPosGenus_parSubCap_dp_inner_and_fin
#print axioms swPosGenus_MB_par_outer_clear_neckSlab
#print axioms swPosGenus_MA_par_outer_clear_neckSlab
#print axioms swPosGenus_staticObs_isClosed
#print axioms swPosGenus_M1_clear_staticObs
#print axioms swPosGenus_s2bLocalFillGropeUnion_sub_staticObs
#print axioms swPosGenus_thinDonor_disj_v6KbB
#print axioms swPosGenus_doublePoints_eq_of_comp_injective
#print axioms swPosGenus_doublePoints_finite_mapDiffeoRel
#print axioms swPosGenus_topCapGood_of_eq_framing_extMap
#print axioms swPosGenus_topCapGood_of_punctured_childrenMatch
#print axioms swPosGenus_topCapGood_of_embedded_childrenMatch
#print axioms swPosGenus_multiDonor_bodyCarrier_small
#print axioms swPosGenus_multiDonor_fullBranch_small

end Poincare4DModern.Core
