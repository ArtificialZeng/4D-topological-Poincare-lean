import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub25BInj_08C1`: Parallel-Subcap Framing, Outer-Collar & Neck/Slab Primitives

Provides the modular primitives feeding `Sub25BInj_08C2` and `Sub25BInj_08D`:
- `sub25BInj_parSubCap_framing_mem`: exact framing representation `C.disc.framing (u', w')`
  of `C.swarmParSubCap` with `‖u'.1‖ = ‖p.1‖` and `‖w'.1‖ ≤ |offset| + ρ`,
- `sub25BInj_parSubCap_injOn_outer`: outer-collar injectivity on `{1/2 ≤ ‖z.1‖ ≤ 1, ‖z.2‖ ≤ 1}`,
- `sub25BInj_parSubCap_dp_inner_and_fin`: simultaneous inner double-point localization `< 1/2`
  and `doublePoints.Finite` via `sub25BInj_sameOffset_inner_thresh` +
  `SwarmV5.swarm_self_disc_parallelOffset_signs_close`,
- `sub25BInj_MB_par_outer_clear_neckSlab` & `sub25BInj_MA_par_outer_clear_neckSlab`: unconditional
  outer-half-collar (`1/2 ≤ ‖u‖ ≤ 1`) clearance from every `swarmRound2ModelExactNeckAndSlab Qv m`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ParSubCapPrimitives

/-- Coordinatewise normal norm bound for `SmoothCap4D.swarmParSubCap`. -/
private lemma sub25BInj_parSubCap_norm_snd (sgn : Bool) {offset ρ : ℝ} (hρ0 : 0 < ρ)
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

/-- Exact framing representation of `C.swarmParSubCap` as `C.disc.framing (u', w')`. -/
lemma sub25BInj_parSubCap_framing_mem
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
    mem_closedBall_zero_iff.mpr ((sub25BInj_parSubCap_norm_snd sgn hρ0 p.2).trans (by linarith))⟩
  refine ⟨u', w', rfl, rfl, norm_swarmPuncDiskDiffeo2D p.1.1, sub25BInj_parSubCap_norm_snd sgn hρ0 p.2, ?_⟩
  rw [← (C.swarmParSubCap sgn hoff hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (u', w')]
  unfold SmoothCap4D.swarmParSubCap; dsimp only [Function.comp_apply]
  rw [euc4ToEuc2Prod_handleToEuc4]; rfl

/-- Opaque-cap helper for outer-collar injectivity (prevents kernel `whnf` unfolding of `swarmParSubCap`). -/
private lemma sub25BInj_parSubCap_injOn_outer_aux
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C : SmoothCap4D b₁) (C' : SmoothCap4D b₂)
    {δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.2 : Euc2)‖ ≤ δ_inj})
    (sgn : Bool) {offset ρ : ℝ} (hρ0 : 0 < ρ)
    (hBound : |offset| + ρ ≤ δ_inj)
    (hMem : ∀ p : StandardHandle, ∃ (u' w' : ClosedD2),
      u'.1 = swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∧
      w'.1 = WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, offset + (if sgn then -ρ else ρ) * (p.2 : Euc2) 1] ∧
      ‖(u' : Euc2)‖ = ‖(p.1 : Euc2)‖ ∧
      ‖(w' : Euc2)‖ ≤ |offset| + ρ ∧
      C'.disc.framing p = C.disc.framing (u', w')) :
    Set.InjOn C'.disc.extMap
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
  have hE₁ : C'.disc.extMap z₁ = C.disc.framing (u₁', w₁') :=
    (congrArg C'.disc.extMap hpz₁.symm).trans ((C'.disc.extMap_eq p₁).trans hF₁)
  have hE₂ : C'.disc.extMap z₂ = C.disc.framing (u₂', w₂') :=
    (congrArg C'.disc.extMap hpz₂.symm).trans ((C'.disc.extMap_eq p₂).trans hF₂)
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

/-- Outer-collar injectivity of `(C.swarmParSubCap ...).disc.extMap` on `{1/2 ≤ ‖z.1‖ ≤ 1, ‖z.2‖ ≤ 1}`. -/
lemma sub25BInj_parSubCap_injOn_outer
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    {δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.2 : Euc2)‖ ≤ δ_inj})
    (sgn : Bool) {offset ρ : ℝ} (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hBound : |offset| + ρ ≤ δ_inj) :
    Set.InjOn (C.swarmParSubCap sgn hoff hρ0 hρ).disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
  sub25BInj_parSubCap_injOn_outer_aux C (C.swarmParSubCap sgn hoff hρ0 hρ) hInj sgn hρ0 hBound
    (sub25BInj_parSubCap_framing_mem C sgn hoff hρ0 hρ)

/-- Simultaneous inner double-point containment and finiteness for `C.swarmParSubCap` at small `|o|`. -/
lemma sub25BInj_parSubCap_dp_inner_and_fin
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
      discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1}.Finite :=
    Set.finite_coe_iff.mp (@Finite.of_equiv _ _ hFin.to_subtype e)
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

lemma sub25BInj_neckSlab_sub_imgBall (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro _ (⟨u, hu, rfl⟩ | ⟨_, ⟨p, _, rfl⟩, rfl⟩)
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨u, hu, rfl⟩))), rfl⟩
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

lemma sub25BInj_exactNeck_sub_body_union_punc (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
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

/-- Outer half-collar (`1/2 ≤ ‖u‖ ≤ 1`) of `(sep.M_B1 l).swarmParSubCap` at negative offset `-(8 * α)`
is UNCONDITIONALLY disjoint from every `swarmRound2ModelExactNeckAndSlab Qv m`. -/
lemma sub25BInj_MB_par_outer_clear_neckSlab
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
      (sub25BInj_neckSlab_sub_imgBall m hm)

/-- Outer half-collar (`1/2 ≤ ‖u‖ ≤ 1`) of `(sep.M_A1 l).swarmParSubCap` is UNCONDITIONALLY disjoint
from every `swarmRound2ModelExactNeckAndSlab Qv m`. -/
lemma sub25BInj_MA_par_outer_clear_neckSlab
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
      · rcases sub25BInj_exactNeck_sub_body_union_punc hLift l ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ with hB | hP
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) ⟨(u', w'), hu'_open, rfl⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨(u', w'), rfl⟩ hP
      · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
          ⟨(u', w'), hu'_ge, rfl⟩ ⟨p, (outCaps.toF3S2.clean.capB_outer_eq l p hp.1).trans hpEq⟩
    · exact disjoint_left.mp (hCorner_pw hlm)
        (outCaps.toF3S2.capA_outer_mem_imgBall l (u', w') hu'_ge)
        (sub25BInj_neckSlab_sub_imgBall m hm)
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

#print axioms sub25BInj_parSubCap_framing_mem
#print axioms sub25BInj_parSubCap_injOn_outer
#print axioms sub25BInj_parSubCap_dp_inner_and_fin
#print axioms sub25BInj_MB_par_outer_clear_neckSlab
#print axioms sub25BInj_MA_par_outer_clear_neckSlab

end Poincare4DModern.Core
