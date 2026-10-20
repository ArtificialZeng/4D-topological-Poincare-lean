import ActualHalfhandleCubePacking

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped unitInterval

namespace Poincare4D.ActualStandardRelativeHalfhandle
open RegularEmbeddedArcTube ActualWholeCalibratedHalfhandle

/-- Standard TOP index-one relative (5,4) handle model, with the axial
interval retained. UpperBall is an actual Euclidean closed D4 half-ball. -/
abbrev StandardRelativeHalfhandle := I × UpperBall

/-- Entire actual original source, normalized to the genuine Euclidean
half-ball model. This is a TOP homeomorphism, not a smooth rounding. -/
def actualStandardHomeomorph {r : ℝ} (hr : 0<r) :
    WholeHalfHandleDomain r ≃ₜ StandardRelativeHalfhandle :=
  (Homeomorph.prodAssoc I (Metric.closedBall (0:Normal3) r) I).trans
    ((Homeomorph.refl I).prodCongr (prismHalfBallHomeomorph hr))

/-- Original axial parameter is preserved POINTWISE, so both entire whole
feet retain their original labels. -/
@[simp] theorem actualStandardHomeomorph_axis {r : ℝ} (hr : 0<r)
    (z : WholeHalfHandleDomain r) : (actualStandardHomeomorph hr z).1 = z.1.1 := rfl

/-- Entire base/normal/clock formula: no square-root roof compression or
side-fibre collapse is used. In particular the original radius is explicit. -/
theorem actualStandardHomeomorph_normal_formula {r : ℝ} (hr : 0<r)
    (z : WholeHalfHandleDomain r) :
    (actualStandardHomeomorph hr z).2.val =
      normChange4 (Fin.cons z.2.val (fun j => z.1.2.val j / r)) := rfl

/-- Physical zero-clock face corresponds EXACTLY to the full equatorial D3
face of the Euclidean upper half-ball. -/
theorem actualStandardHomeomorph_physical_iff {r : ℝ} (hr : 0<r)
    (z : WholeHalfHandleDomain r) :
    (actualStandardHomeomorph hr z).2.val 0 = 0 ↔ z.2.val=0 :=
  prismHalfBallHomeomorph_physical_iff hr (z.1.2,z.2)

theorem actualStandardHomeomorph_feet_iff {r : ℝ} (hr : 0<r)
    (z : WholeHalfHandleDomain r) :
    ((actualStandardHomeomorph hr z).1.val=0 ∨
      (actualStandardHomeomorph hr z).1.val=1) ↔
    (z.1.1.val=0 ∨ z.1.1.val=1) := Iff.rfl

/-- Genuine whole physical-face restriction; the inverse is inherited from
the already proved true whole homeomorphism. -/
def actualPhysicalFaceHomeomorph {r : ℝ} (hr : 0<r) :
    {z : WholeHalfHandleDomain r // z.2.val=0} ≃ₜ
    {y : StandardRelativeHalfhandle // y.2.val 0=0} :=
  (actualStandardHomeomorph hr).subtype
    (fun z => (actualStandardHomeomorph_physical_iff hr z).symm)

/-- Both full feet, not just their cores, retain separate labelled
homeomorphisms to the standard model's corresponding actual axial face. -/
def actualFootHomeomorph {r : ℝ} (hr : 0<r) (t : I) :
    {z : WholeHalfHandleDomain r // z.1.1=t} ≃ₜ
    {y : StandardRelativeHalfhandle // y.1=t} :=
  (actualStandardHomeomorph hr).subtype (fun _ => Iff.rfl)

/-- The full corner pair (one labelled foot intersected with the entire
physical disk) is preserved as a true restricted homeomorphism. -/
def actualFootPhysicalHomeomorph {r : ℝ} (hr : 0<r) (t : I) :
    {z : WholeHalfHandleDomain r // z.1.1=t ∧ z.2.val=0} ≃ₜ
    {y : StandardRelativeHalfhandle // y.1=t ∧ y.2.val 0=0} :=
  (actualStandardHomeomorph hr).subtype
    (fun z => and_congr Iff.rfl (actualStandardHomeomorph_physical_iff hr z).symm)

/-- The original four-dimensional base is genuinely the whole zero-clock
face of its original five-dimensional source, with ALL labels retained. -/
def baseIntoPhysicalSource {r : ℝ} : ClosedArcTubeDomain r ≃ₜ
    {z : WholeHalfHandleDomain r // z.2.val=0} where
  toFun z := ⟨(z,(0:I)),rfl⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact z.property.symm
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- Standard normalization of the ENTIRE original base to the ENTIRE
physical disk, not a core-only or boundary-only claim. -/
def actualBaseToStandardPhysical {r : ℝ} (hr : 0<r) :
    ClosedArcTubeDomain r ≃ₜ {y : StandardRelativeHalfhandle // y.2.val 0=0} :=
  baseIntoPhysicalSource.trans (actualPhysicalFaceHomeomorph hr)

@[simp] theorem actualBaseToStandardPhysical_axis {r : ℝ} (hr : 0<r)
    (z : ClosedArcTubeDomain r) : (actualBaseToStandardPhysical hr z).val.1=z.1 := rfl

theorem actualBaseToStandardPhysical_formula {r : ℝ} (hr : 0<r)
    (z : ClosedArcTubeDomain r) :
    (actualBaseToStandardPhysical hr z).val.2.val =
      normChange4 (Fin.cons (0:ℝ) (fun j => z.2.val j / r)) := rfl

end Poincare4D.ActualStandardRelativeHalfhandle
