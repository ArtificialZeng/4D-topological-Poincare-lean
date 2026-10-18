import Poincare4D.Freedman.Casson.FiniteCancellation.ReferenceCancellation
import Poincare4D.ActualStandardFold
import Poincare4D.Freedman.Casson.FiniteCancellation.CoreExplicitCancellation

/-! Cancellation of the actual single-kink parent, using its complete
explicit periodic tube. The constant angular calibration extends over the
whole attached disk and leaves the entire normal disk unchanged. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SingleKinkCancellation

open Set Metric Topology
open DifferentialGeometry.Topology FiniteOuterTorusTwist
open ReferenceCancellation

def angleShift : loopCircle ≃ₜ loopCircle :=
  Homeomorph.addRight (-((3 / 4 : ℝ) : loopCircle))

theorem angleShift_apply (θ : loopCircle) :
    angleShift θ = θ - ((3 / 4 : ℝ) : loopCircle) := by
  change θ + -((3 / 4 : ℝ) : loopCircle) = _
  rw [sub_eq_add_neg]

def circleShift : Circle ≃ₜ Circle :=
  (phaseCoordinate.symm.trans angleShift).trans phaseCoordinate

def diskShift : Disk ≃ₜ Disk := closedBallHomeomorphExtension circleShift

theorem diskShift_boundary (θ : loopCircle) :
    diskShift (diskBoundary (phaseCoordinate θ)) =
      diskBoundary (phaseCoordinate (angleShift θ)) := by
  have he := closedBallHomeomorphExtension_apply_sphere (E := ℂ) (F := ℂ)
    circleShift (phaseCoordinate θ)
  apply he.trans
  apply Subtype.ext
  change (phaseCoordinate (angleShift (phaseCoordinate.symm (phaseCoordinate θ))) : ℂ) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

def actualTube (negative : Bool) :
    loopCircle × NormalDisk (ExplicitPeriodicTube.radius negative) →
      GlobalSelfPlumbing.Space negative :=
  fun p => (ExplicitPeriodicTube.tube negative p : GlobalSelfPlumbing.Space negative)

/-- This is the existing geometric parent, with a standard two-handle
attached along its actual complete periodic solid torus. -/
abbrev Filled (negative : Bool) :=
  AdjunctionSpace (attachingInclusion (ExplicitPeriodicTube.radius negative))
    (actualTube negative)

theorem radius_lt_eighth (negative : Bool) : ExplicitPeriodicTube.radius negative < 1 / 8 := by
  have h := (ExplicitPeriodicTube.radius_lt_width negative).trans
    BoundaryPeriodicFamily.width_lt_local
  norm_num [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius,
    GlobalSelfPlumbing.normalRadius] at h
  exact h

theorem radius_lt_one (negative : Bool) : ExplicitPeriodicTube.radius negative < 1 :=
  (radius_lt_eighth negative).trans (by norm_num)

theorem reference_margin (negative : Bool) :
    (1 / 2 : ℝ) ^ 2 + ExplicitPeriodicTube.radius negative ^ 2 < 1 := by
  have hr := ExplicitPeriodicTube.radius_pos negative
  have hb := radius_lt_eighth negative
  nlinarith

abbrev FoldFilled (negative : Bool) :=
  AdjunctionSpace (attachingInclusion (ExplicitPeriodicTube.radius negative))
    (StandardFoldComparison.modelCircleTube (ExplicitPeriodicTube.radius_pos negative))

/-- Descent for the actual filled single-kink parent. The calibrated shift
is extended over the whole two-handle; both gluing equations are proved
from the actual parent comparison and the whole boundary extension. -/
def filledToFold (negative : Bool) : Filled negative ≃ₜ FoldFilled negative :=
  adjunctionHomeomorph
    (attachingInclusion (ExplicitPeriodicTube.radius negative)) (actualTube negative)
    (attachingInclusion (ExplicitPeriodicTube.radius negative))
    (StandardFoldComparison.modelCircleTube (ExplicitPeriodicTube.radius_pos negative))
    (angleShift.toEquiv.prodCongr (Equiv.refl _))
    (diskShift.prodCongr (Homeomorph.refl _))
    (StandardFoldComparison.actualHomeomorph negative)
    (fun p => Prod.ext (diskShift_boundary p.1) rfl)
    (by
      intro p
      change StandardFoldComparison.actualHomeomorph negative
        (ExplicitPeriodicTube.tube negative p : GlobalSelfPlumbing.Space negative) = _
      rw [StandardFoldComparison.actualHomeomorph_periodicTube]
      change StandardFoldComparison.modelCircleTube _ (p.1 - _, p.2) =
        StandardFoldComparison.modelCircleTube _ (angleShift p.1, p.2)
      rw [angleShift_apply])

theorem filledToFold_cell (negative : Bool)
    (z : Disk) (w : NormalDisk (ExplicitPeriodicTube.radius negative)) :
    filledToFold negative (adjunctionCell
      (attachingInclusion (ExplicitPeriodicTube.radius negative)) (actualTube negative) (z, w)) =
      adjunctionCell (attachingInclusion (ExplicitPeriodicTube.radius negative))
        (StandardFoldComparison.modelCircleTube (ExplicitPeriodicTube.radius_pos negative))
        (diskShift z, w) := rfl

theorem filledToFold_parent (negative : Bool) (x : GlobalSelfPlumbing.Space negative) :
    filledToFold negative (adjunctionLower
      (i := attachingInclusion (ExplicitPeriodicTube.radius negative)) (actualTube negative) x) =
      adjunctionLower (i := attachingInclusion (ExplicitPeriodicTube.radius negative))
        (StandardFoldComparison.modelCircleTube (ExplicitPeriodicTube.radius_pos negative))
        (StandardFoldComparison.actualHomeomorph negative x) := rfl

/-- The same actual tube restricted to a smaller complete normal disk.
This is the radius restriction used by the finite tower's explicit tubes. -/
def restrictedTube (negative : Bool) {r : ℝ}
    (hr : r ≤ ExplicitPeriodicTube.radius negative) :
    loopCircle × NormalDisk r → GlobalSelfPlumbing.Space negative :=
  fun p => actualTube negative
    (p.1, Set.inclusion (closedBall_subset_closedBall hr) p.2)

abbrev RestrictedFilled (negative : Bool) {r : ℝ}
    (hr : r ≤ ExplicitPeriodicTube.radius negative) :=
  AdjunctionSpace (attachingInclusion r) (restrictedTube negative hr)

theorem restricted_reference_margin (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) : (1 / 2 : ℝ) ^ 2 + r ^ 2 < 1 := by
  have hb := radius_lt_eighth negative
  nlinarith

def parentComparison (negative : Bool) :
    GlobalSelfPlumbing.Space negative ≃ₜ StandardDottedComplement.Space (1 / 2) :=
  CoreExplicitCancellation.parentHomeomorph negative
    (by norm_num) (by norm_num) (reference_margin negative)

theorem parentComparison_restrictedTube (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) (p : loopCircle × NormalDisk r) :
    parentComparison negative (restrictedTube negative hle p) =
      StandardDottedComplement.referenceTube (by norm_num : (0 : ℝ) < 1 / 2)
        hr (hle.trans_lt (radius_lt_one negative))
        (restricted_reference_margin negative hr hle).le (angleShift p.1, p.2) := by
  change CoreExplicitCancellation.parentHomeomorph negative _ _ _
    (ExplicitPeriodicTube.tube negative
      (p.1, Set.inclusion (closedBall_subset_closedBall hle) p.2) :
        GlobalSelfPlumbing.Space negative) = _
  rw [CoreExplicitCancellation.parentHomeomorph_periodicTube]
  apply Subtype.ext
  rw [StandardDottedComplement.referenceTube_value,
    StandardDottedComplement.referenceTube_value, angleShift_apply]

/-- Every full gluing parameter is matched by actual constructed maps. -/
def filledToReference (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) :
    RestrictedFilled negative hle ≃ₜ
      ReferenceCancellation.Filled (by norm_num : (0 : ℝ) < 1 / 2)
        hr (hle.trans_lt (radius_lt_one negative))
        (restricted_reference_margin negative hr hle) :=
  adjunctionHomeomorph (attachingInclusion r) (restrictedTube negative hle)
    (attachingInclusion r)
    (StandardDottedComplement.referenceTube (by norm_num : (0 : ℝ) < 1 / 2)
      hr (hle.trans_lt (radius_lt_one negative))
      (restricted_reference_margin negative hr hle).le)
    (angleShift.toEquiv.prodCongr (Equiv.refl _))
    (diskShift.prodCongr (Homeomorph.refl _)) (parentComparison negative)
    (fun p => Prod.ext (diskShift_boundary p.1) rfl)
    (parentComparison_restrictedTube negative hr hle)

/-- The ACTUAL single-kink parent filled along its explicit complete
generator tube is a bidisk. This also covers all smaller positive radii used
by the finite tower, and has no geometric recognition hypothesis. -/
def cancellation (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) :
    RestrictedFilled negative hle ≃ₜ LargeDisk × NormalDisk r :=
  (filledToReference negative hr hle).trans
    (ReferenceCancellation.referenceCancellation
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hr
      (hle.trans_lt (radius_lt_one negative))
      (restricted_reference_margin negative hr hle))

/-- The same actual filled space is the closed Euclidean four-ball. -/
def cancellationBall (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) :
    RestrictedFilled negative hle ≃ₜ closedBall (0 : StandardKirbyReference.E4) 1 :=
  (cancellation negative hr hle).trans (bidiskBall hr)

theorem cancellation_cell (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) (z : Disk) (w : NormalDisk r) :
    ((cancellation negative hr hle (adjunctionCell (attachingInclusion r)
      (restrictedTube negative hle) (z, w))).1 : ℂ) = (diskShift z : ℂ) := rfl

theorem cancellation_cell_normal (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) (z : Disk) (w : NormalDisk r) :
    (cancellation negative hr hle (adjunctionCell (attachingInclusion r)
      (restrictedTube negative hle) (z, w))).2 = w := rfl

theorem cancellation_parent (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) (x : GlobalSelfPlumbing.Space negative) :
    cancellation negative hr hle (adjunctionLower (i := attachingInclusion r)
      (restrictedTube negative hle) x) =
      ReferenceCancellation.referenceCancellation
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hr
        (hle.trans_lt (radius_lt_one negative))
        (restricted_reference_margin negative hr hle)
        (adjunctionLower (i := attachingInclusion r)
          (StandardDottedComplement.referenceTube (by norm_num : (0 : ℝ) < 1 / 2)
            hr (hle.trans_lt (radius_lt_one negative))
            (restricted_reference_margin negative hr hle).le) (parentComparison negative x)) := rfl

end Poincare4D.SingleKinkCancellation
