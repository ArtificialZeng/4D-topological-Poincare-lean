import Poincare4D.ActualPeripheralHomotopy
import Poincare4D.RegularPushOffInvariance
import Poincare4D.CorrectedBoundaryTwist

/-! Read the actual normal field on the entire outer circle. Equality of its
native winding with the corrected peripheral class supplies an actual
nonvanishing boundary homotopy and hence zero signed intersection count.
The conclusion remains in the specified single-kink normal-graph class. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.BoundaryWindingCount
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingPushOff RegularNormalPushOff
open FramingInvariant ChildNormalLoop CorrectedBoundaryTwist
open DifferentialGeometry.Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

def boundaryMap (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) :
    C(loopCircle, PuncturedDisk normalRadius) where
  toFun z := ⟨boundedSection f hf hb (outerSource (BoundaryTubeMarking.circleCoordinate.symm z)),
    hn _ (BoundaryTubeMarking.circleCoordinate.symm z).property⟩
  continuous_toFun := ((boundedSection f hf hb).continuous.comp
    (continuous_outerSource.comp BoundaryTubeMarking.circleCoordinate.symm.continuous)).subtype_mk _

theorem boundaryMap_apply (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (z : loopCircle) :
    ((boundaryMap f hf hb hn z).val : Plane) =
      f (BoundaryTubeMarking.circleCoordinate.symm z) := rfl

theorem boundaryMap_canonical (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (z : sphere (0 : Plane) 3) :
    ((boundaryMap f hf hb hn (BoundaryTubeMarking.circleCoordinate z)).val : Plane) = f z := by
  rw [boundaryMap_apply, Homeomorph.symm_apply_apply]

/-- The peripheral curve above is the actual pushed disk's boundary at
every source-circle parameter, in the original quotient manifold. -/
theorem actual_push_boundary (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (θ : loopCircle) :
    push negative f hf hb (outerSource (BoundaryTubeMarking.circleCoordinate.symm θ)) =
      (peripheralParallel negative (boundaryMap f hf hb hn) θ : Space negative) :=
  VariablePlumbingPushOff.sectionPush_outerCircle negative (boundedSection f hf hb)
    (BoundaryTubeMarking.circleCoordinate.symm θ)

theorem loopOfMap_corrected (negative : Bool) (w : PuncturedDisk normalRadius) :
    loopOfMap (boundaryNormalPunctured negative w) (boundaryNormalPunctured_zero negative w) =
      boundaryNormalLoop negative w := by
  apply Path.ext
  funext t
  change boundaryNormalPunctured negative w ((t : ℝ) : loopCircle) =
    boundaryNormalPunctured negative w (baseCircleLoop t)
  rw [baseCircleLoop_apply]

theorem corrected_boundary_actualNormal (negative : Bool) (w : PuncturedDisk normalRadius)
    (z : sphere (0 : Plane) 3) :
    ((boundaryNormalPunctured negative w (BoundaryTubeMarking.circleCoordinate z)).val : Plane) =
      CorrectedPushOffGerms.actualNormal negative (w.val : Plane) z := by
  change (NormalSectionConstruction.normalSection negative w.val
    (outerSource (BoundaryTubeMarking.circleCoordinate.symm
      (BoundaryTubeMarking.circleCoordinate z))) : Plane) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The same integer condition identifies the actual boundary curve up to
homotopy through parallels disjoint from the actual immersed core. -/
theorem peripheralParallel_homotopic_corrected (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0)
    (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius)
    (hbase : boundaryMap f hf hb hn 0 = positivePoint normalRadius a ha har)
    (hwind : normalWinding (loopOfMap (boundaryMap f hf hb hn) hbase) = exponent negative) :
    (peripheralParallel negative (boundaryMap f hf hb hn)).Homotopic
      (peripheralParallel negative
        (boundaryNormalPunctured negative (positivePoint normalRadius a ha har))) := by
  apply peripheralParallels_homotopic_of_winding_eq negative _ _ hbase
    (boundaryNormalPunctured_zero negative (positivePoint normalRadius a ha har))
  rw [loopOfMap_corrected, normalWinding_boundaryNormalLoop]
  exact hwind

/-- The loop integer of the literal outer normal coordinate is enough to
produce the boundary homotopy; that homotopy is not an input assumption. -/
theorem signedCount_eq_of_boundary_winding_eq (negative : Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hg : ContinuousOn g (closedBall (0 : Plane) 3))
    (hbf : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) 3, ‖g z‖ ≤ normalRadius)
    (hnf : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0)
    (hng : ∀ z ∈ sphere (0 : Plane) 3, g z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hhf : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → g z = (w : Plane))
    (hfinitef : (zeroSet f).Finite) (hfiniteg : (zeroSet g).Finite)
    (hdf : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (v : PuncturedDisk normalRadius)
    (hα : boundaryMap f hf hbf hnf 0 = v) (hβ : boundaryMap g hg hbg hng 0 = v)
    (hwind : normalWinding (loopOfMap (boundaryMap f hf hbf hnf) hα) =
      normalWinding (loopOfMap (boundaryMap g hg hbg hng) hβ)) :
    RegularPushOffCount.signedCount negative f w = RegularPushOffCount.signedCount negative g w := by
  obtain ⟨H, hH, h₀, h₁⟩ := exists_outer_boundary_homotopy_of_winding_eq
    (boundaryMap f hf hbf hnf) (boundaryMap g hg hbg hng) hα hβ hwind
  apply RegularPushOffInvariance.signedCount_eq_of_boundaryHomotopy negative f g
    hf hg hbf hbg w hw hhf hhg hfinitef hfiniteg hnf hng hdf hdg hdetf hdetg H hH
  · intro z
    exact (h₀ z).trans (boundaryMap_canonical f hf hbf hnf z)
  · intro z
    exact (h₁ z).trans (boundaryMap_canonical g hg hbg hng z)

/-- In the positive complex normal convention, the actual corrected
boundary class gives zero count for every admissible regular field in that
class. No preferred-longitude label or zero-count field is postulated. -/
theorem signedCount_eq_zero_of_boundary_winding (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0)
    (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (a : Plane))
    (hfinite : (zeroSet f).Finite)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hbase : boundaryMap f hf hb hn 0 = positivePoint normalRadius a ha har)
    (hwind : normalWinding (loopOfMap (boundaryMap f hf hb hn) hbase) = exponent negative) :
    RegularPushOffCount.signedCount negative f (positivePoint normalRadius a ha har).val = 0 := by
  let w := positivePoint normalRadius a ha har
  have hw : (w.val : Plane) ≠ 0 := w.property
  have he : normalWinding (loopOfMap (boundaryMap f hf hb hn) hbase) =
      normalWinding (loopOfMap (boundaryNormalPunctured negative w)
        (boundaryNormalPunctured_zero negative w)) := by
    rw [loopOfMap_corrected, normalWinding_boundaryNormalLoop]
    exact hwind
  obtain ⟨H, hH, h₀, h₁⟩ := exists_outer_boundary_homotopy_of_winding_eq
    (boundaryMap f hf hb hn) (boundaryNormalPunctured negative w) hbase
    (boundaryNormalPunctured_zero negative w) he
  have hi : ComplexNormalIndex.normalIndex 3 f =
      ComplexNormalIndex.normalIndex 3 (CorrectedPushOffGerms.actualNormal negative (w.val : Plane)) := by
    apply ComplexNormalIndex.normalIndex_eq_of_boundaryHomotopy (by norm_num)
      hf (CorrectedNormalIndex.continuous_actualNormal negative (w.val : Plane)).continuousOn
      hfinite (CorrectedNormalIndex.finite_zeroSet negative (w.val : Plane) hw)
      hn (CorrectedNormalIndex.boundary_nonzero negative (w.val : Plane) hw)
      hd (CorrectedNormalIndex.actualNormal_differentiableAt_zeros negative (w.val : Plane) hw)
      hdet (CorrectedNormalIndex.det_actualNormal_zeros_ne negative (w.val : Plane) hw) H hH
    · intro z
      exact (h₀ z).trans (boundaryMap_canonical f hf hb hn z)
    · intro z
      exact (h₁ z).trans (corrected_boundary_actualNormal negative w z)
  rw [RegularPushOffInvariance.signedCount_eq_normalIndex negative f hf hb w.val hw hh hfinite,
    hi, CorrectedNormalIndex.normalIndex_actualNormal negative (w.val : Plane) hw]
  cases negative <;> norm_num

end Poincare4D.BoundaryWindingCount
