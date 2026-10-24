import ThirdCoreGenerator

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ThreeStageMeridian

def crossingLocalTime (negative : Bool) : ℝ :=
  (crossingLongitudinal negative - BoundaryPeriodicLocal.leftParameter negative) /
    (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative)

theorem crossingLocalTime_mem (negative : Bool) : crossingLocalTime negative ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)
  have hb : BoundaryPeriodicLocal.leftParameter negative ≤ crossingLongitudinal negative ∧
      crossingLongitudinal negative ≤ BoundaryPeriodicLocal.rightParameter negative := by
    cases negative <;> simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter,
      crossingLongitudinal, Bool.false_eq_true, ↓reduceIte] <;>
      norm_num [BoundaryPeriodicLocal.gap, normalRadius, portRadius]; linarith [Real.pi_pos]
  exact ⟨div_nonneg (sub_nonneg.mpr hb.1) hd.le,
    (div_le_one hd).mpr (by linarith)⟩

theorem longitudinal_crossingTime (negative : Bool) :
    BoundaryPeriodicLocal.longitudinal negative ⟨crossingLocalTime negative, crossingLocalTime_mem negative⟩ =
      crossingLongitudinal negative := by
  have hd := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)).ne'
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring', crossingLocalTime]
  field_simp
  ring

def crossingTheta (negative : Bool) : loopCircle :=
  ((crossingLocalTime negative / 2 : ℝ) : loopCircle)

theorem original_coreCircle_at_crossing (negative : Bool) :
    (BoundaryPeriodicFamily.coreCircle negative (crossingTheta negative) : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (boundaryPatch negative (crossingAngles negative)) := by
  have ht : crossingLocalTime negative / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [(crossingLocalTime_mem negative).1, (crossingLocalTime_mem negative).2]
  rw [show crossingTheta negative = (((⟨crossingLocalTime negative / 2, ht⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left (show ((⟨crossingLocalTime negative / 2, ht⟩ : I) : ℝ) ≤ 1 / 2 by
    change crossingLocalTime negative / 2 ≤ 1 / 2
    linarith [(crossingLocalTime_mem negative).2])]
  have heq : (⟨2 * ((⟨crossingLocalTime negative / 2, ht⟩ : I) : ℝ), by
      constructor <;> linarith [(crossingLocalTime_mem negative).1, (crossingLocalTime_mem negative).2]⟩ : I) =
      ⟨crossingLocalTime negative, crossingLocalTime_mem negative⟩ := Subtype.ext (by
    change 2 * (crossingLocalTime negative / 2) = crossingLocalTime negative
    ring)
  rw [heq]
  apply congrArg (GlobalSelfPlumbing.localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective
  dsimp only [GlobalPlumbingBoundaryLoop.localBoundaryPoint]
  rw [Homeomorph.apply_symm_apply]
  unfold boundaryPatch
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
    (BoundaryPeriodicLocal.longitudinal negative
      ⟨crossingLocalTime negative, crossingLocalTime_mem negative⟩, 0, 0)) = _
  rw [longitudinal_crossingTime, localCoordinates_crossing]
  exact polarMap_crossing negative

/-- A concrete original child-circle parameter; existence is not a target hypothesis. -/
def crossingSource (m : ℕ) (negative : Bool) :
    sphere (0 : Plane) (FiniteKinkPorts.outerRadius m) :=
  (FiniteOuterCoordinates.circleCoordinate m).symm (crossingTheta negative)

theorem original_attach_at_crossing {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
      (crossingSource m (sign k), GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (boundaryPatch (sign k) (crossingAngles (sign k))) := by
  rw [explicitAttach_core_eq_block]
  simp only [crossingSource, Homeomorph.apply_symm_apply]
  rw [original_coreCircle_at_crossing]
  rfl

end Poincare4D.ActualThirdCoreTrack
