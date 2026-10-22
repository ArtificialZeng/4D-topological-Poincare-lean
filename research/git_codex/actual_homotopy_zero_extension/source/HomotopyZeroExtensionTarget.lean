import ActualSmoothZeroExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualHomotopyZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualSmoothZeroExtension

/-- Original zero and a REAL same-base nonzero boundary homotopy produce a
smooth native nonzero full-lens extension. No zero for the new germ section,
extension success, or smoothness of e/circleFrontier is a raw input. -/
def homotopyZeroExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e))
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (U : Set ℂ) (_hU : IsOpen U)
    (_hfront : ∀ p : Frontier,(frontierBase p : ℂ)∈U)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,u z⟩ : TangentBundle JFour X)) U)
    (_hn : ∀ z∈U,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0)
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (_hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (_hHn : ∀ t p,H t p≠0)
    (_h0 : ∀ w : Circle,H 0 (circleFrontier e he w)=sigma.value w)
    (_h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p)))
    (_hz : integerWinding D.loop=0),
    ∃ Ω : Set ℂ,IsOpen Ω ∧ complexLens⊆Ω ∧
      ∃ v : ∀ z : ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z∈Ω,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃ V : Set ℂ,IsOpen V ∧
          (∀ p : Frontier,(frontierBase p : ℂ)∈V) ∧ V⊆U∩Ω ∧
          (∀ z∈V,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)=
            Submodule.Quotient.mk (u z))

/-- Additional exact raw consumer retaining ANY supplied stationary anchor set,
including the original corner/middle anchors. H 0 p is the ORIGINAL class. -/
def anchoredHomotopyZeroExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e))
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (U : Set ℂ) (_hU : IsOpen U)
    (_hfront : ∀ p : Frontier,(frontierBase p : ℂ)∈U)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,u z⟩ : TangentBundle JFour X)) U)
    (_hn : ∀ z∈U,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0)
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (_hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (_hHn : ∀ t p,H t p≠0)
    (_h0 : ∀ w : Circle,H 0 (circleFrontier e he w)=sigma.value w)
    (_h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p)))
    (_hz : integerWinding D.loop=0),
    ∀ (A : Set Frontier) (_hA : ∀ p∈A,∀ t : unitInterval,H t p=H 0 p),
    ∃ Ω : Set ℂ,IsOpen Ω ∧ complexLens⊆Ω ∧
      ∃ v : ∀ z : ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z∈Ω,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0) ∧
        ∃ V : Set ℂ,IsOpen V ∧
          (∀ p : Frontier,(frontierBase p : ℂ)∈V) ∧ V⊆U∩Ω ∧
          (∀ z∈V,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)=
            Submodule.Quotient.mk (u z)) ∧
          ∀ p∈A,(Submodule.Quotient.mk (v (frontierBase p)) :
            DiskNormalQuotient d (frontierBase p))=H 0 p

end Poincare4D.ActualHomotopyZeroExtension
