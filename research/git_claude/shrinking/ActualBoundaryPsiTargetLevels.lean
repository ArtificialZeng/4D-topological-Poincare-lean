import ActualBoundaryPsiTilted

/-!
# E1.3, target side: the exact flat target levels of the big slab

Same task. On a flat target level `θ ∈ levelRange = [1/4, 2π - 1/4]` the corrected target coface (gauge `rL = true`)
meets the level in exactly two cross-section disks:
* arc I, coface longitude `π - vL θ`, chart parameter `sigI θ = (θ + 3π - 3/4)/4`, centre `4·C(WI θ)`;
* arc III, coface longitude `vR θ`, chart parameter `sigIII θ = (9π - 3/4 - θ)/4`, centre `-4·C(WI θ)`.

Both disks have radius `4·wtr·‖z‖ ≤ 1/32`, and `C` is the target conjugation `xor s true`. These are exactly the
meridian angles of the tilted source slab (`ActualBoundaryPsiTilted`).

* `target_level_classify`: a coface point on the level has one of the two longitudes.
* `target_normal_arcI`, `target_normal_arcIII`: the two longitudes ARE on the level.
* `target_base_arcI`, `target_base_arcIII`: the exact base formulas, with the frame and the source twist
  `(g.1.toCircle)^2`.
* `target_hole_arcI`, `target_hole_arcIII`: the distance from the hole centre is `4·wtr·‖z‖`.

Not claimed: the level normalization, the planar disk map, the slab map, rN, E2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

section TargetLevels

open Poincare4D.BingShrinking.Whitehead

/-- The arc I chart parameter of the level `θ`. -/
def sigI (θ : ℝ) : ℝ := (θ + 3 * Real.pi - 3 / 4) / 4

/-- The arc III chart parameter of the level `θ`. -/
def sigIII (θ : ℝ) : ℝ := (9 * Real.pi - 3 / 4 - θ) / 4

theorem sigI_mem {θ : ℝ} (h : θ ∈ levelRange) : sW4 < sigI θ ∧ sigI θ < sW1 := by
  obtain ⟨h1, h2⟩ := h
  have hπ := pi_gt_three'
  unfold sigI sW4 sW1
  constructor <;> linarith

theorem sigIII_mem {θ : ℝ} (h : θ ∈ levelRange) : sW2 < sigIII θ ∧ sigIII θ < sW3 := by
  obtain ⟨h1, h2⟩ := h
  have hπ := pi_gt_three'
  unfold sigIII sW2 sW3
  constructor <;> linarith

theorem ΘI_sigI (θ : ℝ) : ΘI (sigI θ) = θ := by unfold ΘI sigI; ring

theorem ΘIII_sigIII (θ : ℝ) : ΘIII (sigIII θ) = θ := by unfold ΘIII sigIII; ring

/-- The arc I coface longitude of level `θ`: `π - vL θ`. -/
theorem neg_arcI (θ : ℝ) : -(((Real.pi - vL θ : ℝ)) : Real.Angle) = ((sigI θ : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, show -(Real.pi - vL θ) = sigI θ - 2 * Real.pi by unfold vL sigI; ring,
    Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

/-- The arc III coface longitude of level `θ`: `vR θ`. -/
theorem neg_arcIII (θ : ℝ) : -(((vR θ : ℝ)) : Real.Angle) = ((sigIII θ : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, show -(vR θ) = sigIII θ - 2 * Real.pi by unfold vR sigIII; ring,
    Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

theorem gauge_arcI (rN : Bool) (θ : ℝ) (z : closedBall (0 : ℂ) 2) :
    (parameterGauge true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 = ((sigI θ : ℝ) : Real.Angle) :=
  neg_arcI θ

theorem gauge_arcIII (rN : Bool) (θ : ℝ) (z : closedBall (0 : ℂ) 2) :
    (parameterGauge true rN (((vR θ : ℝ) : Real.Angle), z)).1 = ((sigIII θ : ℝ) : Real.Angle) :=
  neg_arcIII θ

/-- The target conjugation `xor s true`. -/
def baseConj (w : ℂ) : ℂ := if xor s true then (starRingEnd ℂ) w else w

theorem norm_baseConj (w : ℂ) : ‖baseConj s w‖ = ‖w‖ := by
  unfold baseConj; split_ifs <;> simp

theorem baseConj_sub (w w' : ℂ) : baseConj s (w - w') = baseConj s w - baseConj s w' := by
  unfold baseConj; split_ifs <;> simp [map_sub]

/-- The target base in terms of the chart value. -/
theorem target_base_baseConj (rL rN : Bool) (a : Parameters) :
    ((target s rL rN a).1 : ℂ) = (4 : ℝ) • baseConj s
      (tubeChart ((parameterGauge rL rN a).1, ((parameterGauge rL rN a).1.toCircle : ℂ) ^ 2 *
        ((parameterGauge rL rN a).2 : ℂ))).2 := by
  rw [target_base]
  have h4 : FiniteKinkPorts.outerRadius 1 / 2 = 4 := by norm_num [FiniteKinkPorts.outerRadius]
  rw [h4]
  unfold baseConj
  rfl

/-- **Arc I on the level.** -/
theorem tubeChart_arcI_level {θ : ℝ} (hθ : θ ∈ levelRange) (ζ : ℂ) :
    tubeChart (((sigI θ : ℝ) : Real.Angle), ζ) = ((θ : Real.Angle), WI θ + (wtr : ℂ) * frameMap (AI θ) false ζ) := by
  obtain ⟨h1, h2⟩ := sigI_mem hθ
  rw [tubeChart_arcI h1 h2]
  unfold arcMap
  rw [ΘI_sigI]

/-- **Arc III on the level.** -/
theorem tubeChart_arcIII_level {θ : ℝ} (hθ : θ ∈ levelRange) (ζ : ℂ) :
    tubeChart (((sigIII θ : ℝ) : Real.Angle), ζ) =
      ((θ : Real.Angle), WIII θ + (wtr : ℂ) * frameMap (AIII θ) true ζ) := by
  obtain ⟨h1, h2⟩ := sigIII_mem hθ
  rw [tubeChart_arcIII h1 h2]
  unfold arcMap
  rw [ΘIII_sigIII]

/-- The arc I coface point is on the level `θ`. -/
theorem target_normal_arcI (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp θ : ℂ) := by
  rw [target_normal, gauge_arcI, tubeChart_arcI_level hθ, Real.Angle.toCircle_coe]

/-- The arc III coface point is on the level `θ`. -/
theorem target_normal_arcIII (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • (Circle.exp θ : ℂ) := by
  rw [target_normal, gauge_arcIII, tubeChart_arcIII_level hθ, Real.Angle.toCircle_coe]

/-- The gauge normal parameter `conj^{rN} z`. -/
def gaugeNormal (rN : Bool) (z : closedBall (0 : ℂ) 2) : ℂ := if rN then (starRingEnd ℂ) (z : ℂ) else (z : ℂ)

theorem norm_gaugeNormal (rN : Bool) (z : closedBall (0 : ℂ) 2) : ‖gaugeNormal rN z‖ = ‖(z : ℂ)‖ := by
  unfold gaugeNormal; split_ifs <;> simp

/-- **The arc I base formula.** -/
theorem target_base_arcI (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) = (4 : ℝ) • baseConj s
      (WI θ + (wtr : ℂ) * frameMap (AI θ) false
        (((((sigI θ : ℝ) : Real.Angle).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal rN z)) := by
  rw [target_base_baseConj, gauge_arcI, tubeChart_arcI_level hθ]
  rfl

/-- **The arc III base formula.** -/
theorem target_base_arcIII (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) = (4 : ℝ) • baseConj s
      (WIII θ + (wtr : ℂ) * frameMap (AIII θ) true
        (((((sigIII θ : ℝ) : Real.Angle).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal rN z)) := by
  rw [target_base_baseConj, gauge_arcIII, tubeChart_arcIII_level hθ]
  rfl

/-- The arc I hole centre `4·C(WI θ)`. -/
def holeI (θ : ℝ) : ℂ := (4 : ℝ) • baseConj s (WI θ)

/-- The arc III hole centre `-4·C(WI θ)`. -/
def holeIII (θ : ℝ) : ℂ := (4 : ℝ) • baseConj s (WIII θ)

theorem holeIII_eq (θ : ℝ) : holeIII s θ = -holeI s θ := by
  unfold holeIII holeI WIII baseConj
  split_ifs <;> simp [map_neg]

/-- **The arc I cross-section is the disk of radius `4·wtr·‖z‖` about `holeI θ`.** -/
theorem target_hole_arcI (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ‖((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) - holeI s θ‖ = 4 * wtr * ‖(z : ℂ)‖ := by
  rw [target_base_arcI s rN hθ, holeI, ← smul_sub, ← baseConj_sub, add_sub_cancel_left, norm_smul,
    norm_baseConj, norm_mul, Complex.norm_real, norm_frameMap, norm_twist, norm_gaugeNormal,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.norm_of_nonneg wtr_pos.le]
  ring

/-- **The arc III cross-section is the disk of radius `4·wtr·‖z‖` about `holeIII θ`.** -/
theorem target_hole_arcIII (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    ‖((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) - holeIII s θ‖ = 4 * wtr * ‖(z : ℂ)‖ := by
  rw [target_base_arcIII s rN hθ, holeIII, ← smul_sub, ← baseConj_sub, add_sub_cancel_left, norm_smul,
    norm_baseConj, norm_mul, Complex.norm_real, norm_frameMap, norm_twist, norm_gaugeNormal,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.norm_of_nonneg wtr_pos.le]
  ring

/-- **Classification of the level.** A corrected target coface point on the flat level `θ` has longitude `π - vL θ`
(arc I) or `vR θ` (arc III). -/
theorem target_level_classify (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (a : Parameters)
    (h : ((target s true rN a).2 : ℂ) = GlobalSelfPlumbing.normalRadius • (Circle.exp θ : ℂ)) :
    a.1 = (((Real.pi - vL θ : ℝ)) : Real.Angle) ∨ a.1 = (((vR θ : ℝ)) : Real.Angle) := by
  set g := parameterGauge true rN a with hg
  set ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ) with hζdef
  have hζ : ‖ζ‖ ≤ 2 := by rw [hζdef, norm_twist]; exact mem_closedBall_zero_iff.1 g.2.2
  obtain ⟨h1, h2⟩ := hθ
  have hπ := pi_gt_three'
  have hy1 : (tubeChart (g.1, ζ)).1 = ((θ : ℝ) : Real.Angle) := by
    rw [target_normal] at h
    have hnr : (GlobalSelfPlumbing.normalRadius : ℝ) ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
    have h' : (((tubeChart (g.1, ζ)).1.toCircle : Circle) : ℂ) = ((((θ : ℝ) : Real.Angle).toCircle : Circle) : ℂ) := by
      rw [Real.Angle.toCircle_coe]
      exact smul_right_injective ℂ hnr h
    exact toCircle_inj' (Subtype.ext h')
  have hg1 : 15 / 128 + 33 / 4096 < θ := by linarith
  have hg2 : θ < 2 * Real.pi - 15 / 128 - 33 / 4096 := by linarith
  have hgu : a.1 = -g.1 := by rw [hg]; change a.1 = -(-a.1); rw [neg_neg]
  rcases tubeChart_generic hζ hg1 hg2 hy1 with hI | hIII
  · left
    rw [hgu, hI]
    change -((sigI θ : ℝ) : Real.Angle) = _
    rw [← neg_arcI θ, neg_neg]
  · right
    rw [hgu, hIII]
    change -((sigIII θ : ℝ) : Real.Angle) = _
    rw [← neg_arcIII θ, neg_neg]

end TargetLevels

end Poincare4D.ActualBoundaryPsi
