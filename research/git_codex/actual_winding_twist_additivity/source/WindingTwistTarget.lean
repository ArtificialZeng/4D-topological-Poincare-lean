import WindingTwists
import IntegerFramingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWindingTwistAdditivity
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

/-- Literal pointwise multiplication of the original nonzero complex loops. -/
def loopProduct (c₁ c₂ : C(Circle,Punctured)) : C(Circle,Punctured) :=
  ⟨fun u=>⟨(c₁ u).val*(c₂ u).val,mul_ne_zero (c₁ u).property (c₂ u).property⟩,
    ((continuous_subtype_val.comp c₁.continuous).mul
      (continuous_subtype_val.comp c₂.continuous)).subtype_mk _⟩

/-- The EXISTING chosen-lift winding, for arbitrary original loops. -/
def windingProductTarget : Prop :=
  (∀ c₁ c₂ : C(Circle,Punctured),
    integerWinding (loopProduct c₁ c₂)=integerWinding c₁+integerWinding c₂) ∧
  (∀ (c : C(Circle,Punctured)) (n : ℤ),
    integerWinding (loopProduct c (standardTwist n))=integerWinding c+n)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

/-- Pull back the literal coordinate product through the SAME actual LINEAR
trivialization. This changes the section; it is not a geometric disk move. -/
def twistedBoundaryValue (D : ActualIntegerFramingData d hd S E sigma)
    (n : ℤ) (u : Circle) : DiskNormalQuotient d (boundaryBase E u) := by
  letI := D.disk_linear
  have hu : boundaryBase E u ∈ D.diskCoordinates.baseSet := by
    rw [D.disk_baseSet];trivial
  exact (D.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) hu).symm
    ((D.loop u).val * (u : ℂ)^n)

/-- Original raw data and independently prescribed sigma. All coordinates
are produced internally, and the SAME coordinate system measures the change. -/
def actualBoundaryCoordinateTwistTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ActualBoundarySection d S E) (n : ℤ),
    ∃ D : ActualIntegerFramingData d hd S E sigma,
      ∃ sigmaN : ActualBoundarySection d S E,
        (∀ u, sigmaN.value u=twistedBoundaryValue D n u) ∧
        (∀ u, (D.diskCoordinates ⟨boundaryBase E u,sigmaN.value u⟩).2=
          (D.loop u).val*(u : ℂ)^n) ∧
        integerWinding (loopProduct D.loop (standardTwist n))=integerWinding D.loop+n ∧
        (HasNonzeroExtension sigmaN ↔ integerWinding D.loop+n=0)

end Poincare4D.ActualWindingTwistAdditivity
