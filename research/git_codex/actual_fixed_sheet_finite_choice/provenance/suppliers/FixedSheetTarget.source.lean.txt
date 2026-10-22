import RankTransverseStep
import CanonicalCellSphere

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology (CellBoundary)
abbrev SphereModel := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
abbrev MixedModel := IPlane.prod SphereModel
abbrev MixedSpace := ℂ × CellBoundary 3
abbrev MixedVector := ℂ × EuclideanSpace ℝ (Fin 2)

/-- The second map is the fixed original sheet, not a second copy of the perturbed disk. -/
def NativeMixedSurjectiveOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (d : ℂ → X)
    (g : CellBoundary 3 → X) (V : Set MixedSpace) : Prop :=
  ∀ q∈V, d q.1=g q.2 → Surjective
    ((show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
       mfderiv MixedModel JFour (d ∘ Prod.fst) q) -
     (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
       mfderiv MixedModel JFour (g ∘ Prod.snd) q))

/-- Local fixed-bump step for the original fixed sphere. All chart/support data
are actual inputs for a local step; no transverse output or successful parameter
is assumed. This alone does not assert the full finite original preparation. -/
def fixedSheetPatchTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedModel (𝓘(ℝ,MixedVector)) MixedSpace MixedVector ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (ρ : ℂ → ℝ), ContMDiff IPlane 𝓘(ℝ) ∞ ρ → HasCompactSupport ρ →
    tsupport ρ ⊆ d ⁻¹' e.source → (∀ z, ‖ρ z‖≤1) →
    ∀ (V : Set MixedSpace), IsOpen V →
    (∀ q∈V, d q.1∈e.source ∧ g q.2∈e.source) →
    (∀ q∈V, ρ q.1=1) → ∀ ε>0,
    ∃ (v : Ambient) (β : ℂ → X), ‖v‖<ε ∧
      β=e.patchMap d (fun z=>e (d z)-ρ z • v) ∧
      ContMDiff IPlane JFour ∞ β ∧
      (∀ z, z∉tsupport ρ → β z=d z) ∧
      (∀ z, d z∈e.source → β z∈e.source ∧
        e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
      NativeMixedSurjectiveOn β g (V∩a.source)
end Poincare4D.ActualFixedSheetTransverseStep
