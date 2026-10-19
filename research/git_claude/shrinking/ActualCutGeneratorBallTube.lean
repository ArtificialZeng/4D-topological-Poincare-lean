import ActualSignedCofaceCutBall
import Poincare4D.CutTubeBoundary
import Poincare4D.CutTubeQuarterRead

/-!
# The whole actual cut generator tube in explicit ball coordinates (CL-ACTUAL-CUT-GENERATOR-TUBE)

Dispatch `911eca168`, reuse correction `ecdb8c24a`; ACK `4f49f1c3f`. Continues the cut-ball positive route after
`7ab8d85b` (receipt 42).

For EVERY parameter `(t, w) : I × CutGeneratorLift.NormalDisk negative` (both signs, the whole closed normal disk,
all four quarters, no `ha`/`hy` domain hypotheses), the existing `CutParentBall.ballTube negative (t, w)` is the
radial image of a raw ambient point `tubeCross negative t w`. The definitions of `tubeCross` and
`explicitTubePoint` mention no `ballTube`, `cutTube`, `homeomorph`, `cutCrossHomeomorph`, inverse homeomorphism or
quotient fold.

* `collarTime`: the arithmetic collar time from the explicit radial inverse; it is `1` only on the roof, `0` at the
  ports, and is not assumed constant.
* CP1 `cutCross_lower_explicit`: the lower/collar point is `outsideCrossPoint`, whose long-arm coordinate is
  `portRadius (1 + 3 collarTime) • hubDir` and whose normal coordinate is the ORIGINAL physical normal (on the tube:
  `normalRadius • exp (normalAngle …)`, not `w`).
* CP1 `cutCross_localLift_explicit`: the local arc is `polarMap (localCoordinates negative …)`; the sign and phase
  are those already in `localCoordinates`, with no extra `signedSwap`.
* CP2 `ballTube_explicit`: the four original quarters, with outside physical times `1/2 - 2t` and `5/2 - 2t`.
* CP3: unit norm on the whole closed disk (reusing `CutTubeBoundary.ballTube_mem_sphere`), the two whole endpoint
  disks equal to step 1b's `ballPoint` at the actual `tubeCutDisk`, and the original folded phase `3/4 + t`.

Reused, not reproved: `CutTubeBoundary.ballTube_mem_sphere`, `CutTubeSeamRead.cutFamily_first_quarter`,
`cutFamily_last_quarter`. Only the two middle-quarter readings, private in `CutGeneratorFold`, are re-exposed here by
the same two `Path.trans_apply` unfoldings. No new `choose`; `ExplicitPeriodicTube.radius` stays the library's.

Not claimed: the filled dumbbell boundary, cancellation, framing, linking, DET or CP2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualCutGeneratorBallTube

open Set Metric Topology unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar BoundaryPeriodicFamily

/-- The transverse parameter of the original tube formula, `(⟨w.re, _⟩, w.im)`. -/
abbrev tq (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) : Transverse :=
  ExplicitPeriodicTube.transverseCoordinates (ExplicitPeriodicTube.radius_lt_width negative) w

/-! ### CP1a: the lower collar, with the actual arithmetic collar time -/

/-- The actual collar time of a half-outside point, from the explicit radial inverse (not a homeomorphism). -/
def collarTime (b : Bool) (p : halfOutside b) : ℝ :=
  ((radialTime b (halfToShell b p).1 : unitInterval) : ℝ)

/-- The collar time, unfolded: `ρ = ‖q - c‖`, `z = (portRadius / ρ) • (q - c)`, time `(ρ / portRadius - 1) / (roof z - 1)`. -/
theorem collarTime_formula (b : Bool) (p : halfOutside b) :
    collarTime b p = (‖(p.val.1 : ℂ) - GlobalSelfPlumbing.center b‖ / portRadius - 1) /
      (roof b (direction b (halfToShell b p).1) - 1) := rfl

theorem direction_halfToShell (b : Bool) (p : halfOutside b) :
    ((direction b (halfToShell b p).1 : sphere (0 : Plane) portRadius) : ℂ) =
      (portRadius / ‖(p.val.1 : ℂ) - GlobalSelfPlumbing.center b‖) •
        ((p.val.1 : ℂ) - GlobalSelfPlumbing.center b) := rfl

theorem collarTime_mem (b : Bool) (p : halfOutside b) : collarTime b p ∈ Icc (0 : ℝ) 1 :=
  (radialTime b (halfToShell b p).1).property

/-- The same number is the time coordinate of the existing collar inverse (an identity, used only in proofs). -/
theorem collarTime_eq_symm_time (b : Bool) (p : halfOutside b) :
    collarTime b p = (((halfCollarHomeomorph b).symm p).2 : ℝ) := rfl

/-- The long-arm vector of a lower collar point. -/
def armVector (b : Bool) (p : halfOutside b) : ℂ :=
  (portRadius * (1 + 3 * collarTime b p)) • ActualCofaceCutBall.hubDir b (p.val.1 : ℂ)

/-- The raw lower-collar ambient point. No homeomorphism is evaluated. -/
def outsideCrossPoint (negative b : Bool) (p : halfOutside b) : KinkyPlumbing.Ambient :=
  if b then KinkyPlumbing.signedSwap negative (armVector b p, (p.val.2 : ℂ))
  else (armVector b p, (p.val.2 : ℂ))

/-- **CP1, lower collar.** -/
theorem cutCross_lower_explicit (negative b : Bool) (p : halfOutside b) :
    (CutParentCross.cutCrossHomeomorph negative (cutLower negative ⟨b, p⟩) : KinkyPlumbing.Ambient) =
      outsideCrossPoint negative b p := by
  have hy : cutLower negative ⟨b, p⟩ =
      cutLower negative ⟨b, halfCollarHomeomorph b ((halfCollarHomeomorph b).symm p)⟩ := by
    rw [Homeomorph.apply_symm_apply]
  rw [hy, CutParentCross.cutCrossHomeomorph_collar_coordinates, ← collarTime_eq_symm_time,
    halfCollarHomeomorph_symm_base, halfCollarHomeomorph_symm_normal]
  have hu : (1 + 3 * collarTime b p) • ((portRadius / ‖(p.val.1 : ℂ) - GlobalSelfPlumbing.center b‖) •
      ((p.val.1 : ℂ) - GlobalSelfPlumbing.center b)) = armVector b p := by
    unfold armVector ActualCofaceCutBall.hubDir
    rw [smul_smul, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  unfold outsideCrossPoint
  rw [hu]

/-! ### CP1b: the local arc, in the existing physical coordinates -/

/-- The raw local tube point. The sign and phase are those of `localCoordinates negative`. -/
def localTubeCross (negative : Bool) (s : I) (w : CutGeneratorLift.NormalDisk negative) : KinkyPlumbing.Ambient :=
  BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
    (BoundaryPeriodicLocal.longitudinal negative s, (w : ℂ).re, (w : ℂ).im))

/-- **CP1, local arc.** -/
theorem cutCross_localLift_explicit (negative : Bool) (s : I) (w : CutGeneratorLift.NormalDisk negative) :
    (CutParentCross.cutCrossHomeomorph negative (CutGeneratorLift.localLift negative (s, tq negative w)) :
      KinkyPlumbing.Ambient) = localTubeCross negative s w := by
  have h : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (BoundaryPeriodicLocal.physicalPoint (BoundaryPeriodicLocal.localCoordinates negative
          (BoundaryPeriodicLocal.longitudinal negative s, (w : ℂ).re, (w : ℂ).im))
          (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
            (BoundaryPeriodicLocal.longitudinal_mem negative s)
            (abs_lt.mpr (localTransverse (tq negative w)).1.property)))) =
      localTubeCross negative s w :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
  rw [← h, show CutGeneratorLift.localLift negative (s, tq negative w) =
      cutLocal negative (CutGeneratorLift.localPatchPoint negative s (tq negative w)) from rfl,
    CutParentCross.cutCrossHomeomorph_local]
  rfl

/-! ### The two middle quarters (the `CutGeneratorFold` readings are private) -/

theorem cutFamily_second_quarter (negative : Bool) (q : Transverse) (t : I)
    (hl : 1/4 < (t : ℝ)) (hr : (t : ℝ) ≤ 1/2) :
    CutGeneratorLift.cutFamily negative (t, q) =
      CutGeneratorLift.localLift negative (⟨2 * (t : ℝ) - 1/2, by constructor <;> linarith⟩, q) := by
  change CutGeneratorLift.cutPath negative q t = _
  unfold CutGeneratorLift.cutPath
  rw [Path.trans_apply, dite_eq_left hr]
  rw [Path.trans_apply, dite_eq_right (show ¬ 2 * (t : ℝ) ≤ 1/2 by linarith)]
  change CutGeneratorLift.localLift negative (CutGeneratorLift.firstLocalTime ⟨2 * (2 * (t : ℝ)) - 1, _⟩, q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp [CutGeneratorLift.firstLocalTime]; ring
  · rfl

theorem cutFamily_third_quarter (negative : Bool) (q : Transverse) (t : I)
    (hl : 1/2 < (t : ℝ)) (hr : (t : ℝ) ≤ 3/4) :
    CutGeneratorLift.cutFamily negative (t, q) =
      CutGeneratorLift.localLift negative (⟨2 * (t : ℝ) - 1/2, by constructor <;> linarith⟩, q) := by
  change CutGeneratorLift.cutPath negative q t = _
  unfold CutGeneratorLift.cutPath
  rw [Path.trans_apply, dite_eq_right (not_le.mpr hl)]
  rw [Path.trans_apply, dite_eq_left (show 2 * (t : ℝ) - 1 ≤ 1/2 by linarith)]
  change CutGeneratorLift.localLift negative (CutGeneratorLift.lastLocalTime ⟨2 * (2 * (t : ℝ) - 1), _⟩, q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp [CutGeneratorLift.lastLocalTime]; ring
  · rfl

/-! ### CP2: the whole tube -/

/-- The first-quarter half-outside point (right half), at physical outside time `1/2 - 2t`. -/
def firstHalfPoint (negative : Bool) (t : I) (ht : (t : ℝ) ≤ 1/4) (w : CutGeneratorLift.NormalDisk negative) :
    halfOutside false :=
  ⟨outsidePoint negative (CutGeneratorLift.firstTime ⟨4 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩)
      (tq negative w),
    CutGeneratorLift.firstTime_side negative _ _⟩

/-- The last-quarter half-outside point (left half), at physical outside time `5/2 - 2t`. -/
def lastHalfPoint (negative : Bool) (t : I) (ht : 3/4 < (t : ℝ)) (w : CutGeneratorLift.NormalDisk negative) :
    halfOutside true :=
  ⟨outsidePoint negative (CutGeneratorLift.lastTime ⟨4 * (t : ℝ) - 3, by constructor <;> linarith [t.2.2]⟩)
      (tq negative w),
    CutGeneratorLift.lastTime_side negative _ _⟩

/-- The raw ambient tube, branch by branch on the four original quarters. -/
def tubeCross (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) : KinkyPlumbing.Ambient :=
  if h1 : (t : ℝ) ≤ 1/4 then outsideCrossPoint negative false (firstHalfPoint negative t h1 w)
  else if h2 : (t : ℝ) ≤ 1/2 then localTubeCross negative ⟨2 * (t : ℝ) - 1/2, by constructor <;> linarith⟩ w
  else if h3 : (t : ℝ) ≤ 3/4 then localTubeCross negative ⟨2 * (t : ℝ) - 1/2, by constructor <;> linarith⟩ w
  else outsideCrossPoint negative true (lastHalfPoint negative t (lt_of_not_ge h3) w)

/-- The raw ball-coordinate tube point: the existing explicit radial arithmetic applied to `tubeCross`. -/
def explicitTubePoint (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    StandardKirbyReference.E4 :=
  ClosedCrossBall.radialMap normalRadius 1 (tubeCross negative t w)

theorem cutCross_cutTube_explicit (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    (CutParentCross.cutCrossHomeomorph negative (CutGeneratorLift.cutTube negative (t, w)) :
      KinkyPlumbing.Ambient) = tubeCross negative t w := by
  change (CutParentCross.cutCrossHomeomorph negative (CutGeneratorLift.cutFamily negative (t, tq negative w)) :
    KinkyPlumbing.Ambient) = _
  unfold tubeCross
  by_cases h1 : (t : ℝ) ≤ 1/4
  · rw [dite_eq_left h1, CutTubeSeamRead.cutFamily_first_quarter negative _ t h1]
    exact cutCross_lower_explicit negative false (firstHalfPoint negative t h1 w)
  · rw [dite_eq_right h1]
    by_cases h2 : (t : ℝ) ≤ 1/2
    · rw [dite_eq_left h2, cutFamily_second_quarter negative _ t (lt_of_not_ge h1) h2]
      exact cutCross_localLift_explicit negative _ w
    · rw [dite_eq_right h2]
      by_cases h3 : (t : ℝ) ≤ 3/4
      · rw [dite_eq_left h3, cutFamily_third_quarter negative _ t (lt_of_not_ge h2) h3]
        exact cutCross_localLift_explicit negative _ w
      · rw [dite_eq_right h3, CutTubeSeamRead.cutFamily_last_quarter negative _ t (lt_of_not_ge h3)]
        exact cutCross_lower_explicit negative true (lastHalfPoint negative t (lt_of_not_ge h3) w)

/-- **CP2. The whole actual cut generator tube, explicitly.** -/
theorem ballTube_explicit (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    (CutParentBall.ballTube negative (t, w) : StandardKirbyReference.E4) = explicitTubePoint negative t w := by
  change (CutParentBall.homeomorph negative (CutGeneratorLift.cutTube negative (t, w)) :
    StandardKirbyReference.E4) = _
  rw [CutParentBall.homeomorph_apply, cutCross_cutTube_explicit]
  rfl

/-! ### The outside branches, fully expanded -/

theorem firstHalfPoint_base (negative : Bool) (t : I) (ht : (t : ℝ) ≤ 1/4) (w : CutGeneratorLift.NormalDisk negative) :
    ((firstHalfPoint negative t ht w).val.1 : ℂ) = BoundaryPeriodicOutside.gamma (1/2 - 2 * (t : ℝ)) (w : ℂ).re := by
  change BoundaryPeriodicOutside.gamma ((1 - 4 * (t : ℝ)) / 2) (w : ℂ).re = _
  rw [show (1 - 4 * (t : ℝ)) / 2 = 1/2 - 2 * (t : ℝ) by ring]

/-- The physical normal of the outside branch is the original rotating normal, not the parameter `w`. -/
theorem firstHalfPoint_normal (negative : Bool) (t : I) (ht : (t : ℝ) ≤ 1/4)
    (w : CutGeneratorLift.NormalDisk negative) :
    ((firstHalfPoint negative t ht w).val.2 : ℂ) = normalRadius •
      (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (1/2 - 2 * (t : ℝ)) (w : ℂ).re (w : ℂ).im) : ℂ) := by
  change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative ((1 - 4 * (t : ℝ)) / 2)
    (w : ℂ).re (w : ℂ).im) : ℂ) = _
  rw [show (1 - 4 * (t : ℝ)) / 2 = 1/2 - 2 * (t : ℝ) by ring]

theorem lastHalfPoint_base (negative : Bool) (t : I) (ht : 3/4 < (t : ℝ)) (w : CutGeneratorLift.NormalDisk negative) :
    ((lastHalfPoint negative t ht w).val.1 : ℂ) = BoundaryPeriodicOutside.gamma (5/2 - 2 * (t : ℝ)) (w : ℂ).re := by
  change BoundaryPeriodicOutside.gamma (1 - (4 * (t : ℝ) - 3) / 2) (w : ℂ).re = _
  rw [show 1 - (4 * (t : ℝ) - 3) / 2 = 5/2 - 2 * (t : ℝ) by ring]

theorem lastHalfPoint_normal (negative : Bool) (t : I) (ht : 3/4 < (t : ℝ))
    (w : CutGeneratorLift.NormalDisk negative) :
    ((lastHalfPoint negative t ht w).val.2 : ℂ) = normalRadius •
      (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (5/2 - 2 * (t : ℝ)) (w : ℂ).re (w : ℂ).im) : ℂ) := by
  change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (1 - (4 * (t : ℝ) - 3) / 2)
    (w : ℂ).re (w : ℂ).im) : ℂ) = _
  rw [show 1 - (4 * (t : ℝ) - 3) / 2 = 5/2 - 2 * (t : ℝ) by ring]

/-! ### CP3: boundary placement, whole endpoint disks, folded phase -/

/-- The whole closed transverse disk lies on the unit sphere (reusing `CutTubeBoundary.ballTube_mem_sphere`). -/
theorem norm_explicitTubePoint (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    ‖explicitTubePoint negative t w‖ = 1 := by
  rw [← ballTube_explicit]
  exact mem_sphere_zero_iff_norm.mp (CutTubeBoundary.ballTube_mem_sphere negative (t, w))

theorem explicitTubePoint_mem (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    explicitTubePoint negative t w ∈ closedBall (0 : StandardKirbyReference.E4) 1 := by
  rw [mem_closedBall_zero_iff, norm_explicitTubePoint]

/-- The whole start disk is step 1b's explicit foot point at the actual `tubeCutDisk`. -/
theorem explicitTubePoint_zero (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    explicitTubePoint negative 0 w = ActualCofaceCutBall.ballPoint negative false
      (imaginaryPoint (tubeCutDisk negative w).1) ((tubeCutDisk negative w).2 : ℂ) := by
  rw [← ballTube_explicit, CutParentBall.ballTube_zero, ActualCofaceCutBall.ballCocore_eq]

/-- The whole end disk is the explicit foot point on the other side. -/
theorem explicitTubePoint_one (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    explicitTubePoint negative 1 w = ActualCofaceCutBall.ballPoint negative true
      (imaginaryPoint (tubeCutDisk negative w).1) ((tubeCutDisk negative w).2 : ℂ) := by
  rw [← ballTube_explicit, CutParentBall.ballTube_one, ActualCofaceCutBall.ballCocore_eq]

/-- Folding the raw point gives the original tube at the original phase `3/4 + t` and the original `w`. -/
theorem ballFold_explicitTubePoint (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    CutParentBall.ballFold negative ⟨explicitTubePoint negative t w, explicitTubePoint_mem negative t w⟩ =
      (ExplicitPeriodicTube.tube negative ((((3/4 + (t : ℝ)) : ℝ) : DifferentialGeometry.Topology.loopCircle), w) : Space negative) := by
  have e : (⟨explicitTubePoint negative t w, explicitTubePoint_mem negative t w⟩ :
      closedBall (0 : StandardKirbyReference.E4) 1) = CutParentBall.ballTube negative (t, w) :=
    Subtype.ext (ballTube_explicit negative t w).symm
  rw [e, CutParentBall.ballFold_ballTube]

/-- The raw image is exactly the image of the existing ball tube. -/
theorem range_explicitTubePoint (negative : Bool) :
    range (fun p : I × CutGeneratorLift.NormalDisk negative => explicitTubePoint negative p.1 p.2) =
      (fun x : closedBall (0 : StandardKirbyReference.E4) 1 => (x : StandardKirbyReference.E4)) ''
        range (CutParentBall.ballTube negative) := by
  rw [← range_comp]
  congr 1
  funext p
  exact (ballTube_explicit negative p.1 p.2).symm

/-- The explicit map is a closed embedding of the whole parameter cylinder into `E4`. -/
theorem isClosedEmbedding_explicitTubePoint (negative : Bool) :
    IsClosedEmbedding (fun p : I × CutGeneratorLift.NormalDisk negative => explicitTubePoint negative p.1 p.2) := by
  have hf : (fun p : I × CutGeneratorLift.NormalDisk negative => explicitTubePoint negative p.1 p.2) =
      (fun x : closedBall (0 : StandardKirbyReference.E4) 1 => (x : StandardKirbyReference.E4)) ∘
        CutParentBall.ballTube negative := by
    funext p
    exact (ballTube_explicit negative p.1 p.2).symm
  rw [hf]
  exact (isClosed_closedBall.isClosedEmbedding_subtypeVal).comp (CutParentBall.isClosedEmbedding_ballTube negative)

end Poincare4D.ActualCutGeneratorBallTube

#print axioms Poincare4D.ActualCutGeneratorBallTube.cutCross_lower_explicit
#print axioms Poincare4D.ActualCutGeneratorBallTube.cutCross_localLift_explicit
#print axioms Poincare4D.ActualCutGeneratorBallTube.ballTube_explicit
#print axioms Poincare4D.ActualCutGeneratorBallTube.norm_explicitTubePoint
#print axioms Poincare4D.ActualCutGeneratorBallTube.explicitTubePoint_zero
#print axioms Poincare4D.ActualCutGeneratorBallTube.explicitTubePoint_one
#print axioms Poincare4D.ActualCutGeneratorBallTube.ballFold_explicitTubePoint
#print axioms Poincare4D.ActualCutGeneratorBallTube.isClosedEmbedding_explicitTubePoint
