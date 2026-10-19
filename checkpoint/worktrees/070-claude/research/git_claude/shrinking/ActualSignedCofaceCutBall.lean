import Poincare4D.CutParentBall
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation

/-!
# The actual parent attaching torus in the explicit cut ball (cut-ball positive route, step 1)

Claim `e3512ea7`; part of CL-ACTUAL-SIGNED-COFACE's actual-geometry scope. Root's brief `ff18a400` asked to preserve
this cut-collar calculation.

`CutParentBall.homeomorph` is the explicit cut-ball model of the actual one-kink parent: its chain `CutParentCross`,
`ClosedCrossBall`, `HalfOutsideCollar` contains no `choose`. This file computes, with no `choose`, where the
parent's WHOLE outer (attaching) solid torus `GlobalSelfPlumbing.outerMark (q, v)`, `|q| = 3`, sits on the cut-ball
sphere:
```
ballPoint b q v = ‖coordinates p‖⁻¹ • coordinates p,
p = (dir, v)                    (b = false, right half, centre 1),
p = signedSwap (dir, v)         (b = true,  left half,  centre -1),
dir = (q - centre) / ‖q - centre‖.
```
The two halves of the torus therefore lie on the two Hopf-circle solid tori `{|z₁| = 1}` and `{|z₂| = 1}` of the
sphere, as arc tubes ending on the folded feet.

* `roof_outer`: the collar ray from the hole centre leaves the half-disk exactly at `q`, so `roof = ‖q - c‖ / portRadius`
  (reverse triangle inequality).
* `collarTime_outer`: the collar time is exactly `1`.
* `homeomorph_outer`: the exact cut-ball image.
* `ballFold_outer`: fold consistency.
* `ballFold_actualCorrected`: the ACTUAL corrected mark, transported by the explicit `SingleKink.homeomorph`.

Step 1b (claim `3dfab92b`): the two feet of the 1-handle, i.e. the cut-segment part `Re q = 0` of the same roof.
* `roof_of_exit`: the roof formula `roof = ‖q - c‖ / portRadius` at any point from which the collar ray exits;
  `exit_cut`: on the cut segment the ray exits through the side condition.
* `homeomorph_of_time_one`, `collarTime_foot`: the feet also have collar time `1`.
* `ballCocore_eq`: the library's feet `CutParentBall.ballCocore negative b (y, v)` ARE the explicit sphere points
  `ballPoint negative b (i y) v` (`norm_ballCocore`: unit vectors).
* `feet_fold`, `ballFold_feet_explicit`: the fold glues `ballPoint false (i y) v` to `ballPoint true (i y) v`.

Not claimed: the child coface in this picture, the dumbbell cancellation, a corrected CP2, or linking.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualCofaceCutBall

open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar

/-- The unit direction from the hole centre `center b` to `q`. -/
def hubDir (b : Bool) (q : ℂ) : ℂ := (‖q - center b‖)⁻¹ • (q - center b)

/-- The explicit extended-cross point of an outer torus point on side `b`. -/
def crossPoint (negative b : Bool) (q v : ℂ) : KinkyPlumbing.Ambient :=
  if b then KinkyPlumbing.signedSwap negative (hubDir b q, v) else (hubDir b q, v)

/-- The explicit cut-ball sphere point. -/
def ballPoint (negative b : Bool) (q v : ℂ) : StandardKirbyReference.E4 :=
  (‖ClosedCrossBall.coordinates (crossPoint negative b q v)‖)⁻¹ • ClosedCrossBall.coordinates (crossPoint negative b q v)

theorem dist_center_ge {q : ℂ} (hq : ‖q‖ = 3) (b : Bool) : 2 ≤ ‖q - center b‖ := by
  have h := norm_sub_norm_le q (center b)
  rw [hq, norm_center] at h
  linarith

theorem norm_hubDir {q : ℂ} (hq : ‖q‖ = 3) (b : Bool) : ‖hubDir b q‖ = 1 := by
  have h := dist_center_ge hq b
  unfold hubDir
  rw [norm_smul, norm_inv, norm_norm]
  field_simp

/-- **The roof of an outer point.** The collar ray from the hole centre leaves the half-disk exactly at `q`. -/
theorem roof_outer (b : Bool) {q : ℂ} (hq : ‖q‖ = 3) (hside : sideCondition b q)
    (z : sphere (0 : ℂ) portRadius) (hz : (z : ℂ) = (portRadius / ‖q - center b‖) • (q - center b)) :
    roof b z = ‖q - center b‖ / portRadius := by
  have hd := dist_center_ge hq b
  have hp : (0 : ℝ) < portRadius := by norm_num [portRadius]
  set a₀ := ‖q - center b‖ / portRadius with ha₀
  have ha₀pos : 0 < a₀ := div_pos (by linarith) hp
  have hscale : a₀ • (z : ℂ) = q - center b := by
    rw [hz, smul_smul, ha₀]
    rw [show ‖q - center b‖ / portRadius * (portRadius / ‖q - center b‖) = 1 by
      field_simp]
    rw [one_smul]
  apply le_antisymm
  · by_contra hc
    push Not at hc
    have hmem := (ray_mem_shiftedHalf_iff b z (roof b z) (roof_pos b z).le).2 le_rfl
    have hn := ((mem_shiftedHalf b _).1 hmem).1
    set lam := roof b z / a₀ with hlam
    have hlam1 : 1 < lam := by rw [hlam, lt_div_iff₀ ha₀pos]; linarith
    have heq : center b + roof b z • (z : ℂ) = lam • q + (1 - lam) • center b := by
      have : roof b z • (z : ℂ) = lam • (q - center b) := by
        rw [← hscale, smul_smul, hlam, div_mul_cancel₀ _ ha₀pos.ne']
      rw [this, smul_sub, sub_smul, one_smul]
      abel
    rw [heq] at hn
    have htri := norm_sub_le (lam • q + (1 - lam) • center b) ((1 - lam) • center b)
    rw [add_sub_cancel_right, norm_smul, norm_smul, hq, norm_center, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < lam), abs_of_neg (by linarith : 1 - lam < 0)] at htri
    linarith
  · have hmem : a₀ • (z : ℂ) ∈ shiftedHalf b := by
      rw [hscale, mem_shiftedHalf]
      refine ⟨?_, ?_⟩
      · rw [add_sub_cancel, hq]
      · rw [add_sub_cancel]
        exact hside
    exact (ray_mem_shiftedHalf_iff b z a₀ ha₀pos.le).1 hmem

/-- The half-outside point of an outer torus point on side `b`. -/
def outerHalf (b : Bool) (q : sphere (0 : ℂ) 3) (v : closedBall (0 : ℂ) normalRadius)
    (hside : sideCondition b (q : ℂ)) : halfOutside b :=
  ⟨outerMarkOutside (q, v), hside⟩

/-- **The collar time of an outer point is exactly `1`.** -/
theorem collarTime_outer (b : Bool) (q : sphere (0 : ℂ) 3) (v : closedBall (0 : ℂ) normalRadius)
    (hside : sideCondition b (q : ℂ)) :
    (((halfCollarHomeomorph b).symm (outerHalf b q v hside)).2 : ℝ) = 1 := by
  have hq : ‖(q : ℂ)‖ = 3 := mem_sphere_zero_iff_norm.1 q.2
  have hd := dist_center_ge hq b
  rw [halfCollarHomeomorph_symm_time]
  have hroof := roof_outer b hq hside ((halfCollarHomeomorph b).symm (outerHalf b q v hside)).1.1
    (halfCollarHomeomorph_symm_base b (outerHalf b q v hside))
  change (‖(q : ℂ) - center b‖ / portRadius - 1) /
    (roof b ((halfCollarHomeomorph b).symm (outerHalf b q v hside)).1.1 - 1) = 1
  rw [hroof]
  have hne : ‖(q : ℂ) - center b‖ / portRadius - 1 ≠ 0 := by
    have : (8 : ℝ) ≤ ‖(q : ℂ) - center b‖ / portRadius := by
      rw [le_div_iff₀ (by norm_num [portRadius])]
      norm_num [portRadius]
      linarith
    linarith
  exact div_self hne

/-- The extended-cross image of an outer point. -/
theorem cutCross_outer (negative b : Bool) (q : sphere (0 : ℂ) 3) (v : closedBall (0 : ℂ) normalRadius)
    (hside : sideCondition b (q : ℂ)) :
    (CutParentCross.cutCrossHomeomorph negative (cutLower negative ⟨b, outerHalf b q v hside⟩) : KinkyPlumbing.Ambient) =
      crossPoint negative b (q : ℂ) (v : ℂ) := by
  set P := (halfCollarHomeomorph b).symm (outerHalf b q v hside) with hP
  have hy : outerHalf b q v hside = halfCollarHomeomorph b P := by
    rw [hP, Homeomorph.apply_symm_apply]
  have hq : ‖(q : ℂ)‖ = 3 := mem_sphere_zero_iff_norm.1 q.2
  have hd := dist_center_ge hq b
  have ht : (P.2 : ℝ) = 1 := collarTime_outer b q v hside
  have hbase : (P.1.1 : ℂ) = (portRadius / ‖(q : ℂ) - center b‖) • ((q : ℂ) - center b) :=
    halfCollarHomeomorph_symm_base b (outerHalf b q v hside)
  have hnormal : P.1.2 = v := halfCollarHomeomorph_symm_normal b (outerHalf b q v hside)
  have h4 : (1 + 3 * (P.2 : ℝ)) • (P.1.1 : ℂ) = hubDir b (q : ℂ) := by
    rw [ht, hbase, smul_smul]
    unfold hubDir
    congr 1
    norm_num [portRadius]
    field_simp
  rw [hy, CutParentCross.cutCrossHomeomorph_collar_coordinates]
  unfold crossPoint
  rw [h4, hnormal]

theorem crossGauge_crossPoint (negative b : Bool) {q v : ℂ} (hq : ‖q‖ = 3) (hv : ‖v‖ ≤ normalRadius) :
    ClosedCrossBall.crossGauge normalRadius 1 (crossPoint negative b q v) = 1 := by
  have hu := norm_hubDir hq b
  have hv8 : 8 * ‖v‖ ≤ 1 := by norm_num [normalRadius] at hv; linarith
  have hv0 := norm_nonneg v
  unfold crossPoint ClosedCrossBall.crossGauge
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hu, div_one]
    rw [show ‖v‖ / normalRadius = 8 * ‖v‖ by norm_num [normalRadius]; ring,
      show (1 : ℝ) / normalRadius = 8 by norm_num [normalRadius],
      max_eq_left hv8, max_eq_left (by linarith), min_eq_left (by norm_num)]
  · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist, hu, div_one]
    rw [show ‖v‖ / normalRadius = 8 * ‖v‖ by norm_num [normalRadius]; ring,
      show (1 : ℝ) / normalRadius = 8 by norm_num [normalRadius],
      max_eq_right (by linarith), max_eq_right hv8, min_eq_right (by norm_num)]

/-- **The exact cut-ball image of the actual parent's outer torus.** -/
theorem homeomorph_outer (negative b : Bool) (q : sphere (0 : ℂ) 3) (v : closedBall (0 : ℂ) normalRadius)
    (hside : sideCondition b (q : ℂ)) :
    ((CutParentBall.homeomorph negative (cutLower negative ⟨b, outerHalf b q v hside⟩)) : StandardKirbyReference.E4) =
      ballPoint negative b (q : ℂ) (v : ℂ) := by
  have hq : ‖(q : ℂ)‖ = 3 := mem_sphere_zero_iff_norm.1 q.2
  have hv : ‖(v : ℂ)‖ ≤ normalRadius := mem_closedBall_zero_iff.1 v.2
  rw [CutParentBall.homeomorph_apply, cutCross_outer, ClosedCrossBall.radialMap, crossGauge_crossPoint negative b hq hv]
  unfold ballPoint
  rw [one_div]

theorem norm_ballPoint (negative b : Bool) {q v : ℂ} (hq : ‖q‖ = 3) : ‖ballPoint negative b q v‖ = 1 := by
  have hu := norm_hubDir hq b
  have hne : crossPoint negative b q v ≠ 0 := by
    intro h
    unfold crossPoint at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk_eq_zero] at h
      rw [h.1, norm_zero] at hu
      norm_num at hu
    · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, Prod.mk_eq_zero] at h
      have h2 := congrArg norm h.2
      rw [KinkyPlumbing.norm_planeTwist, hu, norm_zero] at h2
      norm_num at h2
  unfold ballPoint
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (ClosedCrossBall.norm_coordinates_pos hne).ne'

theorem ballPoint_mem (negative b : Bool) {q v : ℂ} (hq : ‖q‖ = 3) :
    ballPoint negative b q v ∈ closedBall (0 : StandardKirbyReference.E4) 1 := by
  rw [mem_closedBall_zero_iff, norm_ballPoint negative b hq]

/-- **Fold consistency.** Folding the explicit sphere point returns the actual outer mark. -/
theorem ballFold_outer (negative b : Bool) (q : sphere (0 : ℂ) 3) (v : closedBall (0 : ℂ) normalRadius)
    (hside : sideCondition b (q : ℂ)) :
    CutParentBall.ballFold negative ⟨ballPoint negative b (q : ℂ) (v : ℂ),
      ballPoint_mem negative b (mem_sphere_zero_iff_norm.1 q.2)⟩ = outerMark negative (q, v) := by
  have hx : (⟨ballPoint negative b (q : ℂ) (v : ℂ),
      ballPoint_mem negative b (mem_sphere_zero_iff_norm.1 q.2)⟩ : closedBall (0 : StandardKirbyReference.E4) 1) =
      CutParentBall.homeomorph negative (cutLower negative ⟨b, outerHalf b q v hside⟩) :=
    Subtype.ext (homeomorph_outer negative b q v hside).symm
  rw [hx]
  change fold negative ((CutParentBall.homeomorph negative).symm
    (CutParentBall.homeomorph negative (cutLower negative ⟨b, outerHalf b q v hside⟩))) = _
  rw [Homeomorph.symm_apply_apply, fold_lower]
  rfl

/-- The side of a point: `false` when `0 ≤ Re q`. -/
def sideOf (q : ℂ) : Bool := if 0 ≤ q.re then false else true

theorem sideCondition_sideOf (q : ℂ) : sideCondition (sideOf q) q := by
  unfold sideOf sideCondition
  by_cases h : 0 ≤ q.re
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    exact h.le

/-- **The ACTUAL corrected parent attaching torus in the cut ball.** For the actual one-kink parent of
`ArbitraryFinite`, the corrected outer mark at `a` (the points pinned by `finitePair_outer`) is carried by the explicit
`SingleKink.homeomorph` to the fold of the explicit sphere point. -/
theorem ballFold_actualCorrected (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    let qv := FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign a)
    CutParentBall.ballFold (sign 0) ⟨ballPoint (sign 0) (sideOf (qv.1 : ℂ)) (qv.1 : ℂ) (qv.2 : ℂ),
        ballPoint_mem (sign 0) _ (mem_sphere_zero_iff_norm.1 qv.1.2)⟩ =
      CoreFramedTubeBridge.SingleKink.homeomorph sign (FiniteCorrectedOuterMark.correctedMark sign a) := by
  intro qv
  rw [FiniteSingleCancellation.homeomorph_correctedMark,
    ballFold_outer (sign 0) (sideOf (qv.1 : ℂ)) qv.1 qv.2 (sideCondition_sideOf _)]

/-! ### Step 1b: the whole roof, including the two feet of the 1-handle

The feet are the cut-segment part `Re q = 0` of the same roof. The collar ray from the hole centre leaves the half
region there too, because beyond `q` the side condition fails. So the library's feet `CutParentBall.ballCocore` are
explicit sphere points, and the fold glues `ballPoint false (iy) v` to `ballPoint true (iy) v`. -/

/-- The roof of a point from which the collar ray exits the half region. -/
theorem roof_of_exit (b : Bool) {q : ℂ} (hd : 0 < ‖q - center b‖) (hq3 : ‖q‖ ≤ 3) (hside : sideCondition b q)
    (hexit : ∀ lam : ℝ, 1 < lam →
      ¬ (‖lam • q + (1 - lam) • center b‖ ≤ 3 ∧ sideCondition b (lam • q + (1 - lam) • center b)))
    (z : sphere (0 : ℂ) portRadius) (hz : (z : ℂ) = (portRadius / ‖q - center b‖) • (q - center b)) :
    roof b z = ‖q - center b‖ / portRadius := by
  have hp : (0 : ℝ) < portRadius := by norm_num [portRadius]
  set a₀ := ‖q - center b‖ / portRadius with ha₀
  have ha₀pos : 0 < a₀ := div_pos hd hp
  have hscale : a₀ • (z : ℂ) = q - center b := by
    rw [hz, smul_smul, ha₀]
    rw [show ‖q - center b‖ / portRadius * (portRadius / ‖q - center b‖) = 1 by field_simp]
    rw [one_smul]
  apply le_antisymm
  · by_contra hc
    push Not at hc
    have hmem := (ray_mem_shiftedHalf_iff b z (roof b z) (roof_pos b z).le).2 le_rfl
    set lam := roof b z / a₀ with hlam
    have hlam1 : 1 < lam := by rw [hlam, lt_div_iff₀ ha₀pos]; linarith
    have heq : center b + roof b z • (z : ℂ) = lam • q + (1 - lam) • center b := by
      have : roof b z • (z : ℂ) = lam • (q - center b) := by
        rw [← hscale, smul_smul, hlam, div_mul_cancel₀ _ ha₀pos.ne']
      rw [this, smul_sub, sub_smul, one_smul]
      abel
    have h2 := (mem_shiftedHalf b _).1 hmem
    rw [heq] at h2
    exact hexit lam hlam1 h2
  · have hmem : a₀ • (z : ℂ) ∈ shiftedHalf b := by
      rw [hscale, mem_shiftedHalf]
      refine ⟨?_, ?_⟩
      · rw [add_sub_cancel]
        exact hq3
      · rw [add_sub_cancel]
        exact hside
    exact (ray_mem_shiftedHalf_iff b z a₀ ha₀pos.le).1 hmem

theorem center_re (b : Bool) : (GlobalSelfPlumbing.center b).re = if b then -1 else 1 := by
  cases b <;> simp [GlobalSelfPlumbing.center]

theorem dist_center_ge_one_of_re {q : ℂ} (hre : q.re = 0) (b : Bool) : 1 ≤ ‖q - center b‖ := by
  have h := Complex.abs_re_le_norm (q - GlobalSelfPlumbing.center b)
  rw [Complex.sub_re, hre, center_re] at h
  cases b <;> simp at h <;> linarith

/-- On the cut segment the collar ray exits through the side condition. -/
theorem exit_cut (b : Bool) {q : ℂ} (hre : q.re = 0) (lam : ℝ) (hl : 1 < lam) :
    ¬ (‖lam • q + (1 - lam) • center b‖ ≤ 3 ∧ sideCondition b (lam • q + (1 - lam) • center b)) := by
  rintro ⟨-, hs⟩
  have hre' : (lam • q + (1 - lam) • GlobalSelfPlumbing.center b).re =
      (1 - lam) * (GlobalSelfPlumbing.center b).re := by
    simp [Complex.add_re, hre]
  unfold sideCondition at hs
  rw [hre', center_re] at hs
  cases b <;> simp at hs <;> linarith

theorem norm_hubDir' (b : Bool) {q : ℂ} (hd : 0 < ‖q - center b‖) : ‖hubDir b q‖ = 1 := by
  unfold hubDir
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ hd.ne'

theorem crossGauge_crossPoint' (negative b : Bool) {q v : ℂ} (hu : ‖hubDir b q‖ = 1) (hv : ‖v‖ ≤ normalRadius) :
    ClosedCrossBall.crossGauge normalRadius 1 (crossPoint negative b q v) = 1 := by
  have hv8 : 8 * ‖v‖ ≤ 1 := by norm_num [normalRadius] at hv; linarith
  have hv0 := norm_nonneg v
  unfold crossPoint ClosedCrossBall.crossGauge
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hu, div_one]
    rw [show ‖v‖ / normalRadius = 8 * ‖v‖ by norm_num [normalRadius]; ring,
      show (1 : ℝ) / normalRadius = 8 by norm_num [normalRadius],
      max_eq_left hv8, max_eq_left (by linarith), min_eq_left (by norm_num)]
  · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist, hu, div_one]
    rw [show ‖v‖ / normalRadius = 8 * ‖v‖ by norm_num [normalRadius]; ring,
      show (1 : ℝ) / normalRadius = 8 by norm_num [normalRadius],
      max_eq_right (by linarith), max_eq_right hv8, min_eq_right (by norm_num)]

theorem norm_ballPoint' (negative b : Bool) {q v : ℂ} (hd : 0 < ‖q - center b‖) :
    ‖ballPoint negative b q v‖ = 1 := by
  have hu := norm_hubDir' b hd
  have hne : crossPoint negative b q v ≠ 0 := by
    intro h
    unfold crossPoint at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk_eq_zero] at h
      rw [h.1, norm_zero] at hu
      norm_num at hu
    · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, Prod.mk_eq_zero] at h
      have h2 := congrArg norm h.2
      rw [KinkyPlumbing.norm_planeTwist, hu, norm_zero] at h2
      norm_num at h2
  unfold ballPoint
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (ClosedCrossBall.norm_coordinates_pos hne).ne'

/-- The cut-ball image of any half-outside point whose collar time is `1`. -/
theorem homeomorph_of_time_one (negative b : Bool) (y : halfOutside b) (hd : 1 ≤ ‖(y.val.1 : ℂ) - center b‖)
    (ht : (((halfCollarHomeomorph b).symm y).2 : ℝ) = 1) :
    ((CutParentBall.homeomorph negative (cutLower negative ⟨b, y⟩)) : StandardKirbyReference.E4) =
      ballPoint negative b (y.val.1 : ℂ) (y.val.2 : ℂ) := by
  set P := (halfCollarHomeomorph b).symm y with hP
  have hy : y = halfCollarHomeomorph b P := by rw [hP, Homeomorph.apply_symm_apply]
  have hbase : (P.1.1 : ℂ) = (portRadius / ‖(y.val.1 : ℂ) - center b‖) • ((y.val.1 : ℂ) - center b) :=
    halfCollarHomeomorph_symm_base b y
  have hnormal : P.1.2 = y.val.2 := halfCollarHomeomorph_symm_normal b y
  have h4 : (1 + 3 * (P.2 : ℝ)) • (P.1.1 : ℂ) = hubDir b (y.val.1 : ℂ) := by
    rw [ht, hbase, smul_smul]
    unfold hubDir
    congr 1
    norm_num [portRadius]
    field_simp
  have hcross : (CutParentCross.cutCrossHomeomorph negative (cutLower negative ⟨b, y⟩) : KinkyPlumbing.Ambient) =
      crossPoint negative b (y.val.1 : ℂ) (y.val.2 : ℂ) := by
    conv_lhs => rw [hy]
    rw [CutParentCross.cutCrossHomeomorph_collar_coordinates]
    unfold crossPoint
    rw [h4, hnormal]
  have hu := norm_hubDir' b (lt_of_lt_of_le one_pos hd)
  have hv : ‖(y.val.2 : ℂ)‖ ≤ normalRadius := mem_closedBall_zero_iff.1 y.val.2.2
  rw [CutParentBall.homeomorph_apply, hcross, ClosedCrossBall.radialMap,
    crossGauge_crossPoint' negative b hu hv]
  unfold ballPoint
  rw [one_div]

/-- The half-outside point of a foot parameter `p = (y, v)`, i.e. the outside point `(i·y, v)` on side `b`. -/
def footHalf (b : Bool) (p : Cocore) : halfOutside b := ((cocoreHalf b p).2)

theorem footHalf_base (b : Bool) (p : Cocore) : (((footHalf b p).val.1 : ℂ)) = imaginaryPoint p.1 := rfl
theorem footHalf_normal (b : Bool) (p : Cocore) : (footHalf b p).val.2 = p.2 := rfl

theorem imaginaryPoint_re' (y : ℝ) : (imaginaryPoint y).re = 0 := by simp [imaginaryPoint]

theorem collarTime_foot (b : Bool) (p : Cocore) :
    (((halfCollarHomeomorph b).symm (footHalf b p)).2 : ℝ) = 1 := by
  have hre := imaginaryPoint_re' p.1
  have hd := dist_center_ge_one_of_re hre b
  have hq3 : ‖imaginaryPoint p.1‖ ≤ 3 := by
    simp only [imaginaryPoint, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨p.1.2.1, p.1.2.2⟩
  have hside : sideCondition b (imaginaryPoint p.1) := by
    cases b <;> simp [sideCondition, hre]
  rw [halfCollarHomeomorph_symm_time]
  have hroof := roof_of_exit b (lt_of_lt_of_le one_pos hd) hq3 hside (exit_cut b hre)
    ((halfCollarHomeomorph b).symm (footHalf b p)).1.1 (halfCollarHomeomorph_symm_base b (footHalf b p))
  change (‖imaginaryPoint p.1 - center b‖ / portRadius - 1) /
    (roof b ((halfCollarHomeomorph b).symm (footHalf b p)).1.1 - 1) = 1
  rw [hroof]
  have hne : ‖imaginaryPoint p.1 - center b‖ / portRadius - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ ‖imaginaryPoint p.1 - center b‖ / portRadius := by
      rw [le_div_iff₀ (by norm_num [portRadius])]
      norm_num [portRadius]
      linarith
    linarith
  exact div_self hne

/-- **The library's feet, explicitly.** -/
theorem ballCocore_eq (negative b : Bool) (p : Cocore) :
    (CutParentBall.ballCocore negative b p : StandardKirbyReference.E4) =
      ballPoint negative b (imaginaryPoint p.1) (p.2 : ℂ) := by
  have hd := dist_center_ge_one_of_re (imaginaryPoint_re' p.1) b
  have h := homeomorph_of_time_one negative b (footHalf b p) hd (collarTime_foot b p)
  exact h

/-- **The fold glues the two explicit feet pointwise.** -/
theorem feet_fold (negative : Bool) (p : Cocore) :
    CutParentBall.ballFold negative (CutParentBall.ballCocore negative false p) =
      CutParentBall.ballFold negative (CutParentBall.ballCocore negative true p) := by
  rw [CutParentBall.ballFold_ballCocore, CutParentBall.ballFold_ballCocore]

theorem norm_ballCocore (negative b : Bool) (p : Cocore) :
    ‖(CutParentBall.ballCocore negative b p : StandardKirbyReference.E4)‖ = 1 := by
  rw [ballCocore_eq]
  exact norm_ballPoint' negative b (lt_of_lt_of_le one_pos (dist_center_ge_one_of_re (imaginaryPoint_re' p.1) b))

theorem ballPoint_mem' (negative b : Bool) {q v : ℂ} (hd : 0 < ‖q - center b‖) :
    ballPoint negative b q v ∈ closedBall (0 : StandardKirbyReference.E4) 1 := by
  rw [mem_closedBall_zero_iff, norm_ballPoint' negative b hd]

theorem foot_pos (b : Bool) (y : ℝ) : 0 < ‖imaginaryPoint y - center b‖ :=
  lt_of_lt_of_le one_pos (dist_center_ge_one_of_re (imaginaryPoint_re' y) b)

/-- **Explicit foot fold.** The explicit sphere point over a foot parameter folds to the actual co-core point. -/
theorem ballFold_footPoint (negative b : Bool) (p : Cocore) :
    CutParentBall.ballFold negative ⟨ballPoint negative b (imaginaryPoint p.1) (p.2 : ℂ),
      ballPoint_mem' negative b (foot_pos b p.1)⟩ = CutParentBall.ballFold negative (CutParentBall.ballCocore negative b p) := by
  have e : (⟨ballPoint negative b (imaginaryPoint p.1) (p.2 : ℂ), ballPoint_mem' negative b (foot_pos b p.1)⟩ :
      closedBall (0 : StandardKirbyReference.E4) 1) = CutParentBall.ballCocore negative b p :=
    Subtype.ext (ballCocore_eq negative b p).symm
  rw [e]

/-- **The explicit fold identification of the feet**: `ballPoint false (i y) v ~ ballPoint true (i y) v`. -/
theorem ballFold_feet_explicit (negative : Bool) (p : Cocore) :
    CutParentBall.ballFold negative ⟨ballPoint negative false (imaginaryPoint p.1) (p.2 : ℂ),
      ballPoint_mem' negative false (foot_pos false p.1)⟩ =
    CutParentBall.ballFold negative ⟨ballPoint negative true (imaginaryPoint p.1) (p.2 : ℂ),
      ballPoint_mem' negative true (foot_pos true p.1)⟩ := by
  rw [ballFold_footPoint, ballFold_footPoint, feet_fold]

end Poincare4D.ActualCofaceCutBall

#print axioms Poincare4D.ActualCofaceCutBall.homeomorph_outer
#print axioms Poincare4D.ActualCofaceCutBall.ballFold_outer
#print axioms Poincare4D.ActualCofaceCutBall.ballFold_actualCorrected
#print axioms Poincare4D.ActualCofaceCutBall.ballCocore_eq
#print axioms Poincare4D.ActualCofaceCutBall.feet_fold
#print axioms Poincare4D.ActualCofaceCutBall.norm_ballCocore
#print axioms Poincare4D.ActualCofaceCutBall.ballFold_feet_explicit
