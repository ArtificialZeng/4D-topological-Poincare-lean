import ActualIntegerFraming
import ActualSmoothBoundaryGerm
import WholeBoundaryParameter
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Conditional ZERO-obstruction intermediate theorem, not a producer of zero.
The supplied native smooth germ extends over the SAME full physical lens.
Equality is explicitly QUOTIENT equality on a PRODUCED OPEN whole-frontier
subroom; no equality of arbitrary tangential native representatives is required.
No existing whole-disk extension is an input; integer zero must produce it. -/
def smoothZeroExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (e : Lens ≃ₜ ClosedDisk) (_he : BoundaryComparison e)
    (sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e))
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (U : Set ℂ) (_hU : IsOpen U)
    (_hfront : ∀ p : Frontier,(frontierBase p : ℂ)∈U)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,u z⟩ : TangentBundle JFour X)) U)
    (_hn : ∀ z∈U,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0)
    (_hb : ∀ w : Circle,
      (Submodule.Quotient.mk (u (boundaryBase (sameSourceDiskHomeo e) w)) :
        DiskNormalQuotient d (boundaryBase (sameSourceDiskHomeo e) w))=sigma.value w)
    (_hz : integerWinding D.loop=0),
    ∃ Ω : Set ℂ,IsOpen Ω ∧ complexLens⊆Ω ∧
      ∃ v : ∀ z : ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z∈Ω,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃ V : Set ℂ,IsOpen V ∧
          (∀ p : Frontier,(frontierBase p : ℂ)∈V) ∧ V⊆U∩Ω ∧
          ∀ z∈V,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)=
            Submodule.Quotient.mk (u z)

end Poincare4D.ActualSmoothZeroExtension
