import R11FBoundaryPhase

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

def seamOnAnnulus {r : ℝ} (hr : 0 < r) (z : GaugeCircle r) : annulus r :=
  ⟨z.val,by
    change r ≤ ‖z.val‖ ∧ ‖z.val‖ ≤ 2*r
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact ⟨le_rfl,by linarith⟩⟩

def rimOnAnnulus {r : ℝ} (hr : 0 < r) (z : GaugeCircle r) : annulus r :=
  ⟨2*z.val,by
    change r ≤ ‖2*z.val‖ ∧ ‖2*z.val‖ ≤ 2*r
    have hz : ‖(2:ℂ)*z.val‖ = 2*r := by
      rw [norm_mul,mem_sphere_zero_iff_norm.mp z.property]
      norm_num
    rw [hz]
    exact ⟨by linarith,le_rfl⟩⟩

/-- The phase is constant on neither rim by definition. Its endpoint
values are the measured two gauges on the same radial angle. -/
structure AnnularCalibration {r : ℝ} (hr : 0 < r) (a b : C(GaugeCircle r,Circle)) where
  angle : C(annulus r,Circle)
  seam : ∀ z, angle (seamOnAnnulus hr z) = a z
  rim : ∀ z, angle (rimOnAnnulus hr z) = b z

theorem AnnularCalibration.nonempty_of_extension {r : ℝ} (hr : 0 < r)
    {a b : C(GaugeCircle r,Circle)} (H : RelativeGaugeExtension hr a b) :
    Nonempty (AnnularCalibration hr a b) := by
  obtain ⟨E,ha,hb⟩ := H
  refine ⟨⟨E,?_,?_⟩⟩
  · intro z
    convert ha z using 2
    apply Subtype.ext
    change z.val = ((1 + (0 : unitInterval).val : ℝ) : ℂ)*z.val
    norm_num
  · intro z
    convert hb z using 2
    apply Subtype.ext
    change (2:ℂ)*z.val = ((1 + (1 : unitInterval).val : ℝ) : ℂ)*z.val
    norm_num

section Atlas

variable {S : Type} [TopologicalSpace S] {r n : ℝ} {ret : C(disk r × disk n,S)}
    {g : C(disk (2*r),S)} {D A : Set S} {p q : S}

/-- The corrected phase acts on the full normal coordinate, including
nonzero points. This comparison prevents a second unrelated atlas from
satisfying the calibrated handover. -/
def ChartReadsCalibration (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)
    (T : RelativeProductAtlas r n ret g D A p q) : Prop :=
  ∀ (z : annulus r) (w : disk n),
    let x := T.adapted.chart (T.param (z.val,w.val))
    x ∈ K.tube.target ∧ K.tube.symm x = (z.val,((E.angle z : Circle) : ℂ)*w.val)

/-- This is the remaining geometric atlas input. It must implement an
extension of the prescribed phase on the actual four-dimensional patches.
A phase extension alone carries no assertion of such a geometric atlas. -/
def CalibratedAtlasInput (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (p q : S) : Prop :=
  Nonempty (AnnularCalibration hr K.seamGauge K.outerGauge) →
    ∃ (E : AnnularCalibration hr K.seamGauge K.outerGauge)
      (T : RelativeProductAtlas r n ret g D A p q), ChartReadsCalibration K hr E T

theorem relativeAtlas_of_defect_zero (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (h : K.defect hr = 0) (geometry : CalibratedAtlasInput K hr p q) :
    ∃ (E : AnnularCalibration hr K.seamGauge K.outerGauge)
      (T : RelativeProductAtlas r n ret g D A p q), ChartReadsCalibration K hr E T :=
  geometry (AnnularCalibration.nonempty_of_extension hr ((K.defect_zero_iff_extensions hr).mp h))

end Atlas
end Poincare4D.R11F
