import ActualBoundaryPsi

/-!
# E1, first exact equations: the actual coface-edge phase and the gauge coorientation (CL-ACTUAL-BOUNDARY-PSI)

Dispatch `74a9db1b9`, continuation `85ab3f9f6`, checkpoint note `c02ddb6f7` (`E1-CHECKPOINT.md`). The conventions are the
original ones: the actual tube `ExplicitPeriodicTube.tube`, read through the original circle pasting
`BoundaryPeriodicFamily.periodicFamily` (local family on loop angles `[0, 1/2]`, the outside family REVERSED on
`[1/2, 1]`); the actual coface `sourceCoface` of CP1; the packet target `target s rL rN`.

## Source, in the plumbing outside chart

* `outsidePoint_normal`: the actual tube normal at transverse parameter `(u, v)` is
  `normalRadius · e^{i·normalAngle(t,u,0)} · e^{i v}`. The first factor is the tube's REFERENCE phase; relative to it the
  tube point has phase exactly `v = Im w`.
* `outsidePoint_normal_surfacePhase`: on the library's own narrow ribbon, `|u| ≤ GeneratorOutsideRibbon.radius`, the
  reference phase IS the library Seifert phase `surfacePhase`.
* `periodicFamily_first_quarter`, `periodicFamily_last_quarter`: on the cut phases `t ≤ 1/4` and `t > 3/4` the loop
  angle `3/4 + t` is read at outside times `1/2 - 2t` and `5/2 - 2t`.
* `sourceCoface_edge_first_quarter`, `sourceCoface_edge_last_quarter` with `coface_edge_normal`: **the E1
  phase/cap-incidence equation.** On the coface edge `‖a.2‖ = 2` the actual coface point is the actual outside plumbing
  point over the base `γ(time, r cos u)` with normal `normalRadius · e^{i·normalAngle(time, r cos u, 0)} · e^{i r sin u}`.
  So the relative Seifert phase of the coface collar is `r sin u`: it vanishes exactly on the two caps `u = 0, π`
  (`w = ±r`), and has derivative `+r` at `u = 0` and `-r` at `u = π`.

## Target

* `target_capZero_normal`, `target_capPi_normal` (longitude gauge `rL = true`): the packet target's normal angle is
  `π - 3/4 + 4v` at `u = v`, and `π + 3/4 - 4v` at `u = π + v`.
* `target_capZero_normal_false`, `target_capPi_normal_false` (`rL = false`): `π - 3/4 - 4v` and `π + 3/4 + 4v`.
* `tubeChart_capZero_snd`, `tubeChart_capPi_snd`, `target_base`: the base coordinates at both caps, i.e.
  `-lq - wtr · conj ζ` (cap zero, arc III) and `lq + wtr · ζ` (cap π, arc I).

## Gauge coorientation

`coorient_true` and `coorient_false`: with `rL = true` the source phase `r sin u` and the target angle offset from the flat
cap level have the same sign at BOTH caps; with `rL = false` they have opposite signs at both caps. This is the exact
local content behind the longitude bit. It is not a slab map, an exterior homeomorphism or a proof of the gauge table.

Not claimed: a Seifert phase on the whole tube footprint (the library `surfacePhase` is only known to equal the reference
phase for `|u| ≤ GeneratorOutsideRibbon.radius`, an independent `choose` with no proved relation to `tubeRadius`), the
local (port) quarters, rN, the slab maps, E2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary

/-- `3 < π`, from `sin (π/6) = 1/2 < π/6` (the Mathlib bound module is not in the object bank). -/
theorem pi_gt_three' : 3 < Real.pi := by
  have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

variable (s : Bool)

/-! ### Source: the actual tube normal is its reference phase times `exp(i v)` -/

theorem normalAngle_split (t u v : ℝ) :
    BoundaryPeriodicFamily.normalAngle s t u v = BoundaryPeriodicFamily.normalAngle s t u 0 + v := by
  unfold BoundaryPeriodicFamily.normalAngle
  ring

theorem outsidePoint_base (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    ((BoundaryPeriodicFamily.outsidePoint s t q).1 : ℂ) = BoundaryPeriodicOutside.gamma t q.1 := rfl

/-- **The actual tube normal.** Reference phase `e^{i·normalAngle(t,u,0)}` times `e^{i v}`. -/
theorem outsidePoint_normal (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    ((BoundaryPeriodicFamily.outsidePoint s t q).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (BoundaryPeriodicFamily.normalAngle s t q.1 0) : ℂ) * (Circle.exp q.2 : ℂ)) := by
  change GlobalSelfPlumbing.normalRadius •
    (Circle.exp (BoundaryPeriodicFamily.normalAngle s t q.1 q.2) : ℂ) = _
  rw [normalAngle_split, Circle.exp_add, Circle.coe_mul]

/-- On the library's own narrow ribbon the reference phase is the library Seifert phase `surfacePhase`. -/
theorem outsidePoint_normal_surfacePhase (t : I) (q : BoundaryPeriodicFamily.Transverse)
    (hu : |(q.1 : ℝ)| ≤ CoreFramedTubeBridge.GeneratorOutsideRibbon.radius)
    (hz : BoundaryPeriodicOutside.gamma t q.1 ∈ GlobalSelfPlumbing.outsideBase) :
    ((BoundaryPeriodicFamily.outsidePoint s t q).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((CoreFramedTubeBridge.GeneratorOutsideSurface.surfacePhase s ⟨_, hz⟩ : ℂ) * (Circle.exp q.2 : ℂ)) := by
  have hp : CoreFramedTubeBridge.GeneratorOutsideSurface.surfacePhase s ⟨_, hz⟩ =
      Circle.exp (BoundaryPeriodicFamily.normalAngle s t q.1 0) :=
    CoreFramedTubeBridge.GeneratorOutsideSurface.surfacePhase_ribbon s
      (t, ⟨(q.1 : ℝ), mem_closedBall_zero_iff.2 (by rw [Real.norm_eq_abs]; exact hu)⟩) hz
  rw [outsidePoint_normal, hp]

/-! ### Source: the original circle pasting on the two outside quarters -/

/-- Loop angle `3/4 + t`, `t ≤ 1/4`: the outside family at time `1/2 - 2t`. -/
theorem periodicFamily_first_quarter (t : I) (ht : (t : ℝ) ≤ 1/4) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), q) =
      BoundaryPeriodicFamily.outsideFamily s (⟨1/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, q) := by
  have h := BoundaryPeriodicFamily.periodicFamily_interval s
    ⟨3/4 + (t : ℝ), by constructor <;> linarith [t.2.1]⟩ q
  refine h.trans ?_
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply]
  split_ifs with hle
  · exfalso
    change 3/4 + (t : ℝ) ≤ 1/2 at hle
    linarith [t.2.1]
  · unfold ParametricCirclePasting.returnPath
    rw [Path.cast_coe, Path.symm_apply]
    change BoundaryPeriodicFamily.outsideFamily s (unitInterval.symm _, q) = _
    congr 2
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - (2 * (3/4 + (t : ℝ)) - 1) = 1/2 - 2 * (t : ℝ)
    ring

/-- Loop angle `3/4 + t`, `t > 3/4`: the outside family at time `5/2 - 2t`. -/
theorem periodicFamily_last_quarter (t : I) (ht : 3/4 < (t : ℝ)) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), q) =
      BoundaryPeriodicFamily.outsideFamily s (⟨5/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩, q) := by
  have hc : ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) = (((((t : ℝ) - 1/4) : ℝ) : loopCircle)) := by
    rw [show (3/4 + (t : ℝ)) = ((t : ℝ) - 1/4) + 1 by ring]
    exact AddCircle.coe_add_period 1 _
  rw [hc]
  have h := BoundaryPeriodicFamily.periodicFamily_interval s
    ⟨(t : ℝ) - 1/4, by constructor <;> linarith [t.2.2]⟩ q
  refine h.trans ?_
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply]
  split_ifs with hle
  · exfalso
    change (t : ℝ) - 1/4 ≤ 1/2 at hle
    linarith
  · unfold ParametricCirclePasting.returnPath
    rw [Path.cast_coe, Path.symm_apply]
    change BoundaryPeriodicFamily.outsideFamily s (unitInterval.symm _, q) = _
    congr 2
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - (2 * ((t : ℝ) - 1/4) - 1) = 5/2 - 2 * (t : ℝ)
    ring

theorem ballFold_ballTube_first_quarter (t : I) (ht : (t : ℝ) ≤ 1/4) (w : CutGeneratorLift.NormalDisk s) :
    CutParentBall.ballFold s (CutParentBall.ballTube s (t, w)) =
      (BoundaryPeriodicFamily.outsideFamily s (⟨1/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩,
        ActualCutGeneratorBallTube.tq s w) : GlobalSelfPlumbing.Space s) := by
  rw [CutParentBall.ballFold_ballTube]
  change ((BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle),
    ActualCutGeneratorBallTube.tq s w)) : GlobalSelfPlumbing.Space s) = _
  rw [periodicFamily_first_quarter s t ht]

theorem ballFold_ballTube_last_quarter (t : I) (ht : 3/4 < (t : ℝ)) (w : CutGeneratorLift.NormalDisk s) :
    CutParentBall.ballFold s (CutParentBall.ballTube s (t, w)) =
      (BoundaryPeriodicFamily.outsideFamily s (⟨5/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩,
        ActualCutGeneratorBallTube.tq s w) : GlobalSelfPlumbing.Space s) := by
  rw [CutParentBall.ballFold_ballTube]
  change ((BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle),
    ActualCutGeneratorBallTube.tq s w)) : GlobalSelfPlumbing.Space s) = _
  rw [periodicFamily_last_quarter s t ht]

/-! ### Source: the actual coface edge -/

/-- The coface edge point over ANY cut phase `t` reading `a.2 / 2` (the CP1 corner seam, without the `∃`). -/
theorem sourceCoface_eq_lowerPoint (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) (t : I)
    (hph : FiniteOuterTorusTwist.phaseCoordinate ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) =
      circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha)) :
    (sourceCoface s a : RFs s) = lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s))
      (CutParentBall.ballTube s (t, ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)) := by
  rw [sourceCoface_val, lowerPoint_ballTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)) t _
    (mem_closedBall_zero_iff.1 (coface_cell_mem_normal s a))]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 2 : ℝ) • (a.2 : ℂ) =
      ((FiniteOuterTorusTwist.phaseCoordinate ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) : Circle) : ℂ)
    rw [hph]
    rfl
  · rfl

/-- **E1 phase/cap incidence, first quarter.** -/
theorem sourceCoface_edge_first_quarter (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) (t : I) (ht : (t : ℝ) ≤ 1/4)
    (hph : FiniteOuterTorusTwist.phaseCoordinate ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) =
      circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha)) :
    (sourceCoface s a : RFs s) = adjunctionLower (i := ReferenceCancellation.attachingInclusion (rad s))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
      ((BoundaryPeriodicFamily.outsideFamily s (⟨1/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩,
        ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)) :
          GlobalSelfPlumbing.Space s) := by
  rw [sourceCoface_eq_lowerPoint s a ha t hph]
  unfold lowerPoint
  rw [ballFold_ballTube_first_quarter s t ht]

/-- **E1 phase/cap incidence, last quarter.** -/
theorem sourceCoface_edge_last_quarter (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) (t : I) (ht : 3/4 < (t : ℝ))
    (hph : FiniteOuterTorusTwist.phaseCoordinate ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) =
      circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha)) :
    (sourceCoface s a : RFs s) = adjunctionLower (i := ReferenceCancellation.attachingInclusion (rad s))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
      ((BoundaryPeriodicFamily.outsideFamily s (⟨5/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩,
        ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)) :
          GlobalSelfPlumbing.Space s) := by
  rw [sourceCoface_eq_lowerPoint s a ha t hph]
  unfold lowerPoint
  rw [ballFold_ballTube_last_quarter s t ht]

/-- The transverse parameter of the coface edge is `(r cos u, r sin u)`. -/
theorem coface_tq (a : Parameters) :
    ((ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩).1 : ℝ) =
        rad s * Real.Angle.cos a.1 ∧
      (ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩).2 =
        rad s * Real.Angle.sin a.1 := by
  constructor
  · change ((rad s) • (a.1.toCircle : ℂ)).re = _
    rw [Complex.smul_re, Real.Angle.coe_toCircle]
    simp
  · change ((rad s) • (a.1.toCircle : ℂ)).im = _
    rw [Complex.smul_im, Real.Angle.coe_toCircle]
    simp

/-- **The coface-edge normal**: reference phase at `r cos u`, times `e^{i r sin u}`. -/
theorem coface_edge_normal (a : Parameters) (t : I) :
    ((BoundaryPeriodicFamily.outsidePoint s t
        (ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius •
        ((Circle.exp (BoundaryPeriodicFamily.normalAngle s t (rad s * Real.Angle.cos a.1) 0) : ℂ) *
          (Circle.exp (rad s * Real.Angle.sin a.1) : ℂ)) := by
  rw [outsidePoint_normal, (coface_tq s a).1, (coface_tq s a).2]

theorem coface_edge_base (a : Parameters) (t : I) :
    ((BoundaryPeriodicFamily.outsidePoint s t
        (ActualCutGeneratorBallTube.tq s ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)).1 : ℂ) =
      BoundaryPeriodicOutside.gamma t (rad s * Real.Angle.cos a.1) := by
  rw [outsidePoint_base, (coface_tq s a).1]

/-! ### Target: the packet target at the two caps -/

section Target

open Poincare4D.BingShrinking.Whitehead

theorem angle_neg_eq (v : ℝ) : -((v : ℝ) : Real.Angle) = (((2 * Real.pi - v) : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub]

theorem angle_neg_pi_add (v : ℝ) :
    -(((Real.pi + v) : ℝ) : Real.Angle) = (((Real.pi - v) : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, show -(Real.pi + v) = (Real.pi - v) - 2 * Real.pi by ring, Real.Angle.coe_sub,
    Real.Angle.coe_two_pi, sub_zero]

theorem angle_two_pi_add (v : ℝ) : ((v : ℝ) : Real.Angle) = (((2 * Real.pi + v) : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]

/-- The packet target's normal coordinate is read from the chart angle of the gauged parameter. -/
theorem target_normal (rL rN : Bool) (a : Parameters) :
    ((target s rL rN a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      (((tubeChart ((parameterGauge rL rN a).1, ((parameterGauge rL rN a).1.toCircle : ℂ) ^ 2 *
        ((parameterGauge rL rN a).2 : ℂ))).1.toCircle : ℂ)) := rfl

/-- **Target, cap zero, `rL = true`.** Normal angle `π - 3/4 + 4v` at `u = v`. -/
theorem target_capZero_normal (rN : Bool) (v : ℝ) (hv : |v| < 1/2) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN ((v : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp (Real.pi - 3/4 + 4 * v) : ℂ) := by
  rw [target_normal]
  have hg : (parameterGauge true rN ((v : Real.Angle), z)).1 = (((2 * Real.pi - v) : ℝ) : Real.Angle) := by
    change -((v : Real.Angle)) = _
    exact angle_neg_eq v
  rw [hg]
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rw [tubeChart_arcIII (show sW2 < 2 * Real.pi - v by unfold sW2; linarith [pi_gt_three'])
    (show 2 * Real.pi - v < sW3 by unfold sW3; linarith [pi_gt_three'])]
  change GlobalSelfPlumbing.normalRadius • ((((ΘIII (2 * Real.pi - v) : ℝ) : Real.Angle).toCircle : ℂ)) = _
  rw [Real.Angle.toCircle_coe]
  congr 3
  unfold ΘIII
  ring

/-- **Target, cap π, `rL = true`.** Normal angle `π + 3/4 - 4v` at `u = π + v`. -/
theorem target_capPi_normal (rN : Bool) (v : ℝ) (hv : |v| < 1/2) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp (Real.pi + 3/4 - 4 * v) : ℂ) := by
  rw [target_normal]
  have hg : (parameterGauge true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).1 =
      (((Real.pi - v) : ℝ) : Real.Angle) := by
    change -(((Real.pi + v) : ℝ) : Real.Angle) = _
    exact angle_neg_pi_add v
  rw [hg]
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rw [tubeChart_arcI (show sW4 < Real.pi - v by unfold sW4; linarith [pi_gt_three'])
    (show Real.pi - v < sW1 by unfold sW1; linarith [pi_gt_three'])]
  change GlobalSelfPlumbing.normalRadius • ((((ΘI (Real.pi - v) : ℝ) : Real.Angle).toCircle : ℂ)) = _
  rw [Real.Angle.toCircle_coe]
  congr 3
  unfold ΘI
  ring

/-- **Target, cap zero, `rL = false`.** Normal angle `π - 3/4 - 4v` at `u = v`. -/
theorem target_capZero_normal_false (rN : Bool) (v : ℝ) (hv : |v| < 1/2) (z : closedBall (0 : ℂ) 2) :
    ((target s false rN ((v : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp (Real.pi - 3/4 - 4 * v) : ℂ) := by
  rw [target_normal]
  have hg : (parameterGauge false rN ((v : Real.Angle), z)).1 = (((2 * Real.pi + v) : ℝ) : Real.Angle) := by
    change ((v : Real.Angle)) = _
    exact angle_two_pi_add v
  rw [hg]
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rw [tubeChart_arcIII (show sW2 < 2 * Real.pi + v by unfold sW2; linarith [pi_gt_three'])
    (show 2 * Real.pi + v < sW3 by unfold sW3; linarith [pi_gt_three'])]
  change GlobalSelfPlumbing.normalRadius • ((((ΘIII (2 * Real.pi + v) : ℝ) : Real.Angle).toCircle : ℂ)) = _
  rw [Real.Angle.toCircle_coe]
  congr 3
  unfold ΘIII
  ring

/-- **Target, cap π, `rL = false`.** Normal angle `π + 3/4 + 4v` at `u = π + v`. -/
theorem target_capPi_normal_false (rN : Bool) (v : ℝ) (hv : |v| < 1/2) (z : closedBall (0 : ℂ) 2) :
    ((target s false rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp (Real.pi + 3/4 + 4 * v) : ℂ) := by
  rw [target_normal]
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  change GlobalSelfPlumbing.normalRadius • (((tubeChart ((((Real.pi + v) : ℝ) : Real.Angle), _)).1.toCircle : ℂ)) = _
  rw [tubeChart_arcI (show sW4 < Real.pi + v by unfold sW4; linarith [pi_gt_three'])
    (show Real.pi + v < sW1 by unfold sW1; linarith [pi_gt_three'])]
  change GlobalSelfPlumbing.normalRadius • ((((ΘI (Real.pi + v) : ℝ) : Real.Angle).toCircle : ℂ)) = _
  rw [Real.Angle.toCircle_coe]
  congr 3
  unfold ΘI
  ring

/-- Chart base at cap zero (arc III, flat): `-lq - wtr · conj ζ`. -/
theorem tubeChart_capZero_snd (v : ℝ) (hv : |v| ≤ 1/4) (ζ : ℂ) :
    (tubeChart ((((2 * Real.pi - v) : ℝ) : Real.Angle), ζ)).2 = -lq - (wtr : ℂ) * (starRingEnd ℂ) ζ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [tubeChart_arcIII (show sW2 < 2 * Real.pi - v by unfold sW2; linarith [pi_gt_three'])
    (show 2 * Real.pi - v < sW3 by unfold sW3; linarith [pi_gt_three'])]
  change WIII (ΘIII (2 * Real.pi - v)) + (wtr : ℂ) * frameMap (AIII (ΘIII (2 * Real.pi - v))) true ζ = _
  have hθ : ΘIII (2 * Real.pi - v) = Real.pi - 3/4 + 4 * v := by unfold ΘIII; ring
  rw [hθ]
  unfold WIII AIII
  rw [WI_of_ge (by linarith [pi_gt_three']), AI_of_ge (by linarith [pi_gt_three']), add_zero,
    frameMap_pi_true]
  ring

/-- Chart base at cap π (arc I, flat): `lq + wtr · ζ`. -/
theorem tubeChart_capPi_snd (v : ℝ) (hv : |v| ≤ 1/4) (ζ : ℂ) :
    (tubeChart ((((Real.pi - v) : ℝ) : Real.Angle), ζ)).2 = lq + (wtr : ℂ) * ζ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [tubeChart_arcI (show sW4 < Real.pi - v by unfold sW4; linarith [pi_gt_three'])
    (show Real.pi - v < sW1 by unfold sW1; linarith [pi_gt_three'])]
  change WI (ΘI (Real.pi - v)) + (wtr : ℂ) * frameMap (AI (ΘI (Real.pi - v))) false ζ = _
  have hθ : ΘI (Real.pi - v) = Real.pi + 3/4 - 4 * v := by unfold ΘI; ring
  rw [hθ, WI_of_ge (by linarith [pi_gt_three']), AI_of_ge (by linarith [pi_gt_three']),
    frameMap_zero_false]

/-- The packet target's base coordinate, read from the chart base of the gauged parameter. -/
theorem target_base (rL rN : Bool) (a : Parameters) :
    ((target s rL rN a).1 : ℂ) = (FiniteKinkPorts.outerRadius 1 / 2) •
      (if xor s true then
        (starRingEnd ℂ) (tubeChart ((parameterGauge rL rN a).1, ((parameterGauge rL rN a).1.toCircle : ℂ) ^ 2 *
          ((parameterGauge rL rN a).2 : ℂ))).2
      else (tubeChart ((parameterGauge rL rN a).1, ((parameterGauge rL rN a).1.toCircle : ℂ) ^ 2 *
          ((parameterGauge rL rN a).2 : ℂ))).2) := by
  unfold target signedTubeParam₀ cofaceParam
  cases xor s true <;> rfl

end Target

/-! ### The exact gauge coorientation -/

theorem sin_mul_self_nonneg {v : ℝ} (hv : |v| ≤ 1/4) : 0 ≤ Real.sin v * v := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rcases le_total 0 v with h | h
  · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [pi_gt_three'])) h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [pi_gt_three'])) h

/-- **Gauge coorientation, `rL = true`.** At cap zero (`u = v`) and cap π (`u = π + v`) the actual relative Seifert phase
`r sin u` of the coface (`coface_edge_normal`) and the target's angle offset from its flat cap level
(`target_capZero_normal`, `target_capPi_normal`) have the same sign. -/
theorem coorient_true (v : ℝ) (hv : |v| ≤ 1/4) :
    0 ≤ (rad s * Real.Angle.sin ((v : Real.Angle))) * ((Real.pi - 3/4 + 4 * v) - (Real.pi - 3/4)) ∧
      0 ≤ (rad s * Real.Angle.sin ((((Real.pi + v) : ℝ) : Real.Angle))) *
        ((Real.pi + 3/4 - 4 * v) - (Real.pi + 3/4)) := by
  have hr := (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le
  have hs := sin_mul_self_nonneg hv
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, add_comm Real.pi v, Real.sin_add_pi]
  constructor
  · nlinarith
  · nlinarith

/-- **Gauge coorientation, `rL = false`.** The same two products are `≤ 0`: the reversed longitude gauge reverses the
target coorientation at both caps. -/
theorem coorient_false (v : ℝ) (hv : |v| ≤ 1/4) :
    (rad s * Real.Angle.sin ((v : Real.Angle))) * ((Real.pi - 3/4 - 4 * v) - (Real.pi - 3/4)) ≤ 0 ∧
      (rad s * Real.Angle.sin ((((Real.pi + v) : ℝ) : Real.Angle))) *
        ((Real.pi + 3/4 + 4 * v) - (Real.pi + 3/4)) ≤ 0 := by
  have hr := (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le
  have hs := sin_mul_self_nonneg hv
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, add_comm Real.pi v, Real.sin_add_pi]
  constructor
  · nlinarith
  · nlinarith

end Poincare4D.ActualBoundaryPsi
