import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D

/-!
An angular-variable crossing obstruction. Both torus angles may vary, not
just the two meridian coordinates. The restriction is that the first torus
angle remains in the narrow antipodal window and the normal coordinates
remain in the agreement collar. This does not exclude leaving either window.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section AngularWindow

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)

/-- Even allowing both angular coordinates to vary, crossing the negative
normal-strip wall within the indicated angular window forces a full-bB hit.
The hypotheses on the normal endpoints are inequalities of the explicit
wall function, so no assumption of a round normal circle is required. -/
theorem cdxUltra25_angular_window_crossing_hits_bB
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (a : ℝ → ℝ) (b : ℝ → BoundaryS1) (v : ℝ → Euc 2)
    (hvcont : ContinuousOn v (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, |a t| ≤ 1/16)
    (hvbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ 5/4)
    (hExt_margin : ∃ ε_ext : ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ < 1+ε_ext) ∧
      (∀ (θ φ : BoundaryS1) (w : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖w‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 w ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 w) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 w)))
    (hstart : (v 0) 0 * stripDeriv ((v 0) 1) ≤ -1)
    (hend : -1 ≤ (v 1) 0 * stripDeriv ((v 1) 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (a t) torusAntiE0) (b t).1 (v t)) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hαsmall,hρsmall,_,_⟩ := hKd
  obtain ⟨ε_ext,hvext,hEq⟩ := hExt_margin
  let g : ℝ → ℝ := fun t => (v t) 0 * stripDeriv ((v t) 1)
  have hv0 : ContinuousOn (fun t => v t 0) (Icc (0:ℝ) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hvcont
  have hv1 : ContinuousOn (fun t => v t 1) (Icc (0:ℝ) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hvcont
  have hg : ContinuousOn g (Icc 0 1) :=
    hv0.mul (contDiff_stripDeriv.continuous.comp_continuousOn hv1)
  obtain ⟨t,ht,hgt⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hg ⟨hstart,hend⟩
  let vf := swarmParFlipV1 sgnV1 (v t)
  have hvf : ‖vf‖ ≤ 5/4 := (norm_swarmParFlipV1 _ _).trans_le (hvbd t ht)
  have h0 : vf 0 = v t 0 := swarmParFlipV1_apply0 _ _
  have hsd : stripDeriv (vf 1) = stripDeriv (v t 1) := by
    have hsq : (vf 1)^2 = (v t 1)^2 := by
      dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> ring
    unfold stripDeriv; rw [hsq]
  have hprod : vf 0 * stripDeriv (vf 1) = -1 := by rw [h0,hsd]; exact hgt
  have hs2 : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hx : vf 0 ≤ -(1/2 : ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < stripDeriv (vf 1) by
      linarith [(stripDeriv_bounds (vf 1)).1])
    rw [hprod] at hh
    linarith [(stripDeriv_bounds (vf 1)).2]
  have hyv : |vf 1| ≤ 5/4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1).trans hvf
  have hang : |stripAngle (vf 1)| < 2 := by
    have h := abs_stripAngle_le (vf 1)
    nlinarith [mul_le_mul_of_nonneg_left hyv (Real.sqrt_nonneg 2)]
  let Θ := rotAngle2D (a t) torusAntiE0
  let Φ := (b t).1
  have hΘ : ‖Θ‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hΦ : ‖Φ‖ = 1 := mem_sphere_zero_iff_norm.mp (b t).2
  have hΘdist : 1 ≤ ‖Θ-torusBaseE0‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Θ,PiLp.sub_apply,rotAngle2D_torusAntiE0,torusBaseE0,Matrix.cons_val_zero,
      Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
    have hc := Real.cos_pos_of_mem_Ioo
      (show a t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [(abs_le.mp (ha t ht)).1,Real.two_le_pi],
         by linarith [(abs_le.mp (ha t ht)).2,Real.two_le_pi]⟩)
    nlinarith [Real.cos_sq_add_sin_sq (a t)]
  have hQ : (7/16 : ℝ)^2 < ‖Θ-torusBaseE0‖^2+‖Φ-torusBaseE0‖^2 := by
    nlinarith [sq_nonneg ‖Φ-torusBaseE0‖]
  let u := swarmPuncDiskDiffeo2D.toEquiv Φ
  let w₀ := 8*(ρ*a t)
  let w₁ := -8*(α+ρ*stripAngle (vf 1))
  have hu : ‖u‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D,hΦ]
  have hw₀ : |w₀| ≤ 1/2 := by
    dsimp only [w₀]; rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos hρ0]
    nlinarith [mul_le_mul_of_nonneg_left (ha t ht) hρ0.le]
  have hw₁ : |w₁| ≤ 1/2 := by
    dsimp only [w₁]; rw [abs_mul,abs_of_neg (by norm_num : (-8:ℝ)<0),neg_neg]
    have hs := abs_add_le α (ρ*stripAngle (vf 1))
    rw [abs_of_pos hα0,abs_mul,abs_of_pos hρ0] at hs
    nlinarith [mul_le_mul_of_nonneg_left hang.le hρ0.le]
  refine ⟨t,ht,?_⟩
  change (S1.t k).torusMap j (torusThickMap Θ Φ (v t)) ∈ _
  rw [(hEq ⟨Θ,mem_sphere_zero_iff_norm.mpr hΘ⟩
    ⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩ _ hQ (hvext t ht)).2,
    (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
  have heq := cdx25p1_par_map_at_negative_chord sgnV1 (α:=α) (ρ:=ρ) (τ:=a t) (φ:=Φ) (v:=v t)
    (ha t ht) hΦ (show ‖v t‖ < 2 from (hvbd t ht).trans_lt (by norm_num)) hprod hx
  change (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmParTorusMap sgnV1 α ρ (torusThickMap Θ Φ (v t))) ∈ _
  rw [heq]
  exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu hw₀ hw₁

end AngularWindow

#print axioms cdxUltra25_angular_window_crossing_hits_bB

end Poincare4DModern.Core
