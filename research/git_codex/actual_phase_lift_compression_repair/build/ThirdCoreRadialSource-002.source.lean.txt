import ThirdCoreRadialTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ThreeStageMeridian

def movingAmbient (negative : Bool) (r : ℝ) : KinkyPlumbing.Ambient :=
  (normalRadius • ((crossingAngles negative).1 : ℂ), r • ((crossingAngles negative).2 : ℂ))

theorem movingAmbient_mem (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    movingAmbient negative r ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · simp [movingAmbient, normalRadius]
  · simpa [movingAmbient, portRadius, abs_of_pos (by linarith : 0 < r)] using hr'.le

def movingPatch (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨movingAmbient negative r, movingAmbient_mem negative r hr hr'⟩

theorem moving_realization (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (movingPatch negative r hr hr') = movingAmbient negative r := by
  exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

theorem radialLocalTime_mem (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    radialLocalTime negative r ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)
  have hb : BoundaryPeriodicLocal.leftParameter negative ≤ radialLongitudinal negative r ∧
      radialLongitudinal negative r ≤ BoundaryPeriodicLocal.rightParameter negative := by
    cases negative <;> simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter,
      radialLongitudinal, Bool.false_eq_true, ↓reduceIte] <;>
      norm_num [BoundaryPeriodicLocal.gap, normalRadius, portRadius] <;> constructor <;>
      linarith [Real.pi_pos]
  exact ⟨div_nonneg (sub_nonneg.mpr hb.1) hd.le,
    (div_le_one hd).mpr (by linarith)⟩

theorem longitudinal_radialTime (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    BoundaryPeriodicLocal.longitudinal negative ⟨radialLocalTime negative r, radialLocalTime_mem negative r hr hr'⟩ =
      radialLongitudinal negative r := by
  have hd := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)).ne'
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring', radialLocalTime]
  field_simp
  ring

theorem localCoordinates_radial (negative : Bool) (r : ℝ) (hr : 1/8 < r) :
    BoundaryPeriodicLocal.localCoordinates negative (radialLongitudinal negative r, 0, 0) =
      (1/8-r, (facePuncture negative).1, (facePuncture negative).2) := by
  cases negative
  · change BoundaryPeriodicLocal.angleMap false (-(0+r-1/8), Real.pi/2+0/2, 0) = _
    ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture]; ring
  · have hr0 : 3*Real.pi/2 ≤ 3*Real.pi/2+r-1/8 := by linarith
    change BoundaryPeriodicLocal.angleMap true
      ((BoundaryLocalFlowbox.graph (3*Real.pi/2+r-1/8+0/2) -
        (3*Real.pi/2+r-1/8)+0/2)/2,
       (BoundaryLocalFlowbox.graph (3*Real.pi/2+r-1/8+0/2) +
        (3*Real.pi/2+r-1/8)+3*0/2)/2,0) = _
    simp only [zero_div, add_zero, mul_zero]
    rw [BoundaryLocalFlowbox.graph_right hr0]
    ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture]; ring

theorem polarMap_radial (negative : Bool) (r : ℝ) (hr : 1/8 < r) :
    BoundaryPeriodicLocal.polarMap (1/8-r, (facePuncture negative).1,
      (facePuncture negative).2) = movingAmbient negative r := by
  have hneg : 1/8-r ≤ 0 := by linarith
  have hpos : 0 ≤ -(1/8-r) := by linarith
  simp only [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
    LocalPlumbingBoundary.secondRadius, max_eq_right hneg, max_eq_left hpos,
    movingAmbient, crossingAngles]
  congr 1 <;> norm_num [normalRadius]

/-- The moving parameter is on the ORIGINAL periodic core, throughout a genuine open interval. -/
theorem original_coreCircle_radial (negative : Bool) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    (BoundaryPeriodicFamily.coreCircle negative
      ((radialLocalTime negative r / 2 : ℝ) : loopCircle) : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (movingPatch negative r hr hr') := by
  have ht : radialLocalTime negative r / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [(radialLocalTime_mem negative r hr hr').1,
      (radialLocalTime_mem negative r hr hr').2]
  rw [show ((radialLocalTime negative r / 2 : ℝ) : loopCircle) =
      (((⟨radialLocalTime negative r / 2, ht⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left (show ((⟨radialLocalTime negative r / 2, ht⟩ : I) : ℝ) ≤ 1/2 by
    change radialLocalTime negative r / 2 ≤ 1/2
    linarith [(radialLocalTime_mem negative r hr hr').2])]
  have heq : (⟨2 * ((⟨radialLocalTime negative r / 2, ht⟩ : I) : ℝ), by
      constructor <;> linarith [(radialLocalTime_mem negative r hr hr').1,
        (radialLocalTime_mem negative r hr hr').2]⟩ : I) =
      ⟨radialLocalTime negative r, radialLocalTime_mem negative r hr hr'⟩ :=
    Subtype.ext (by change 2*(radialLocalTime negative r/2)=radialLocalTime negative r; ring)
  rw [heq]
  apply congrArg (GlobalSelfPlumbing.localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective
  dsimp only [GlobalPlumbingBoundaryLoop.localBoundaryPoint]
  rw [Homeomorph.apply_symm_apply]
  unfold movingPatch
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
    (BoundaryPeriodicLocal.longitudinal negative
      ⟨radialLocalTime negative r, radialLocalTime_mem negative r hr hr'⟩,0,0)) = _
  rw [longitudinal_radialTime negative r hr hr', localCoordinates_radial negative r hr]
  exact polarMap_radial negative r hr

theorem original_attach_radial {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
      (radialSource m (sign k) r, GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (movingPatch (sign k) r hr hr') := by
  rw [explicitAttach_core_eq_block]
  simp only [radialSource, Homeomorph.apply_symm_apply]
  rw [original_coreCircle_radial (sign k) r hr hr']
  rfl

theorem radialSource_at_crossing (m : ℕ) (negative : Bool) :
    radialSource m negative (7/36) = crossingSource m negative := by
  have he : radialLongitudinal negative (7/36) = crossingLongitudinal negative := by
    cases negative <;> simp [radialLongitudinal,crossingLongitudinal] <;> ring
  simp [radialSource, crossingSource, crossingTheta, radialLocalTime, crossingLocalTime, he]

end Poincare4D.ActualThirdCoreTrack
