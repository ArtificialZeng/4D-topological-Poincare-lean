import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_09_LongitudeSweepObstruction4D

/-!
A chart-local winding obstruction that allows arbitrary mixing of the two
sweep directions. The winding matrix is represented by a continuous linear
equivalence on the covering plane; continuity and integer-translation
equivariance supply the bounded perturbation automatically. In particular
one need not assume small angular motion or even an identity winding matrix.

This theorem is restricted to sweeps with such a filled-in lift and the
stated chart and puncture hypotheses; it is not a global embedded-body
obstruction.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The integer lattice vector in the real parameter plane. -/
def cdxUltra25_intVec (n : Fin 2 → ℤ) : Euc 2 :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

/-- Equivariance gives a uniform error bound from the linear winding map,
without imposing any smallness on a lift. -/
theorem cdxUltra25_windingLift_bounded_error
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x, ‖F x - L x‖ ≤ E := by
  obtain ⟨E,hE⟩ := (isCompact_closedBall (0 : Euc 2) 2).exists_bound_of_continuousOn
    (hF.sub L.continuous).continuousOn
  refine ⟨E, ?_, ?_⟩
  · exact (norm_nonneg _).trans (hE 0 (by simp))
  · intro x
    let n : Fin 2 → ℤ := fun i => ⌊x i⌋
    let y : Euc 2 := x - cdxUltra25_intVec n
    have hyn : ∀ i, 0 ≤ y i ∧ y i < 1 := by
      intro i
      change 0 ≤ x i - (⌊x i⌋ : ℤ) ∧ x i - (⌊x i⌋ : ℤ) < 1
      constructor
      · linarith [Int.floor_le (x i)]
      · linarith [Int.lt_floor_add_one (x i)]
    have hy : y ∈ closedBall (0 : Euc 2) 2 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖y‖ ^ 2 = (y 0)^2 + (y 1)^2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have h0 : (y 0)^2 ≤ 1 := by
        have hh := mul_nonneg (hyn 0).1 (sub_nonneg.mpr (hyn 0).2.le)
        nlinarith [(hyn 0).1,(hyn 0).2]
      have h1 : (y 1)^2 ≤ 1 := by
        have hh := mul_nonneg (hyn 1).1 (sub_nonneg.mpr (hyn 1).2.le)
        nlinarith [(hyn 1).1,(hyn 1).2]
      nlinarith [norm_nonneg y]
    have hxy : y + cdxUltra25_intVec n = x := by
      dsimp [y]; abel
    calc
      ‖F x - L x‖ = ‖F y - L y‖ := by
        have heq : F (y + cdxUltra25_intVec n) - L (y + cdxUltra25_intVec n) = F y - L y := by
          rw [hshift, map_add]
          abel
        rw [hxy] at heq
        rw [heq]
      _ ≤ E := hE y hy

/-- An arbitrary nonsingular winding map forces a simultaneous antipodal
longitude and negative-strip wall root. The radial function may depend on
both parameters with no further restrictions beyond continuity and R>1. -/
theorem cdxUltra25_windingLift_simultaneous_wall
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x) :
    ∃ x, F x 0 = 0 ∧
      let v := R x • rotAngle2D (F x 1) torusBaseE0
      v 0 * stripDeriv (v 1) = -1 := by
  obtain ⟨E,hE0,hE⟩ := cdxUltra25_windingLift_bounded_error F hF L hshift
  let G : Euc 2 → Euc 2 := F ∘ L.symm
  have hG : Continuous G := hF.comp L.symm.continuous
  have hGerr (x : Euc 2) (i : Fin 2) : |G x i - x i| ≤ E := by
    have hb := hE (L.symm x)
    rw [L.apply_symm_apply] at hb
    exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (G x-x) i)).trans hb
  obtain ⟨z,hz0,hz1⟩ := cdxUltra25_bounded_lift_sweep_simultaneous_wall
    (fun x => G x 0) (fun x => G x 1) (R ∘ L.symm)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hG)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hG)
    (hR.comp L.symm.continuous) (fun x => hR_gt (L.symm x))
    E hE0 (fun x => hGerr x 0) (fun x => hGerr x 1)
  exact ⟨L.symm z,hz0,hz1⟩

section ActualChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Every exterior sweep with a nonsingular winding matrix and a
puncture whose filling cannot contain an exterior strip root hits the full
B wall in its retained region. The radial upper bound and the agreeing
chart margin need hold only on the retained region, not on its filling. -/
theorem cdxUltra25_windingLift_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (φ : Euc 2 → BoundaryS1) (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (D : Set (Euc 2)) (hR_bd : ∀ x ∈ D, R x ≤ 5/4)
    (hRemoved : ∀ x ∉ D, F x 0 ≠ 0 ∨ |(R x • rotAngle2D (F x 1) torusBaseE0) 1| ≤ 1/2)
    (hExt_margin : ∃ ε_ext : ℝ,
      (∀ x ∈ D, R x < 1+ε_ext) ∧
      (∀ (θ φ : BoundaryS1) (w : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖w‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 w ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 w) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 w))) :
    ∃ x ∈ D, F x 0 = 0 ∧ (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (F x 0) torusAntiE0) (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  obtain ⟨x,hx0,hw⟩ := cdxUltra25_windingLift_simultaneous_wall F hF L hshift R hR hR_gt
  let v := R x • rotAngle2D (F x 1) torusBaseE0
  have hvn : ‖v‖ = R x := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hR_gt x]), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  have hx : x ∈ D := by
    by_contra! hh
    rcases hRemoved x hh with h | h
    · exact h hx0
    · have hvgt : 1 < ‖v‖ := hvn.symm ▸ hR_gt x
      exact (not_lt_of_ge h) (cdxUltra25_strip_root_abs_one_gt_half hvgt hw)
  obtain ⟨ε_ext, hvext, hEq⟩ := hExt_margin
  obtain ⟨t,ht,hmem⟩ := cdxUltra25_angular_window_crossing_hits_bB Qv hLift S1 hk hKind
    (fun _ => F x 0) (fun _ => φ x) (fun _ => v) continuousOn_const
    (fun _ _ => by rw [hx0, abs_zero]; norm_num)
    (fun _ _ => by rw [hvn]; exact hR_bd x hx)
    ⟨ε_ext, fun _ _ => by rw [hvn]; exact hvext x hx, hEq⟩ hw.le hw.ge
  exact ⟨x,hx,hx0,hmem⟩

end ActualChart

#print axioms cdxUltra25_windingLift_bounded_error
#print axioms cdxUltra25_windingLift_simultaneous_wall
#print axioms cdxUltra25_windingLift_hits_full_bB

end Poincare4DModern.Core
