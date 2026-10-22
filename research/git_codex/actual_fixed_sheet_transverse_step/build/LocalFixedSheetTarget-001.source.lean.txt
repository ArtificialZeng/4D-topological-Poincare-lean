import FixedSheetTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
/-- From an actual original coincidence with a fixed smooth sphere, select real
chart/bump and relative local transverse perturbations of ONLY the disk. -/
def localFixedSheetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (U : Set ℂ), IsOpen U → ∀ (x : ℂ) (y : CellBoundary 3), x∈U →
    d x=g y → JFour.IsInteriorPoint (d x) →
    let e:=nativeInteriorChart (d x)
    ∃ (ρ : ℂ → ℝ) (V : Set MixedSpace) (η : ℝ),
      ContMDiff IPlane 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z,ρ z∈Icc (0:ℝ) 1) ∧ tsupport ρ⊆U∩d ⁻¹' e.source ∧
      IsOpen V ∧ (x,y)∈V ∧
      (∀ q∈V,ρ q.1=1 ∧ d q.1∈e.source ∧ g q.2∈e.source) ∧
      0<η ∧ ContMDiffOn (ICoord.prod IPlane) JFour ∞
        (fun q : Ambient × ℂ=>e.patchMap d (fun z=>e (d z)-ρ z • q.1) q.2)
        (ball 0 η ×ˢ univ) ∧
      ∀ ε>0,∃ (v : Ambient) (β : ℂ → X), ‖v‖<min ε η ∧
        β=e.patchMap d (fun z=>e (d z)-ρ z • v) ∧
        ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
        (∀ z,d z∈e.source → β z∈e.source ∧
          e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
        NativeMixedSurjectiveOn β g V ∧
        (∀ q∈V,∀ h:g q.2=β q.1,IsCompl (mfderiv IPlane JFour β q.1).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv SphereModel JFour g q.2)).range))
end Poincare4D.ActualFixedSheetTransverseStep
