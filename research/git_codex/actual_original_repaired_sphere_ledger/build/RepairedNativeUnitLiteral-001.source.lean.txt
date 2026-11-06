import RepairedNativeUnitTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold

namespace Poincare4D.ActualOriginalRepairedSphereLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (MixedSpace MixedModel MixedVector)

def repairedNativeUnitLiteralTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ),
    S' =ᶠ[𝓝 p] S →
    (∀ q ∈ ({(y,p)} : Set MixedSpace), g q.1 = S q.2 → Surjective
      ((show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (g ∘ Prod.fst) q) -
       (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (S ∘ Prod.snd) q))) →
    ∀ q ∈ ({(y,p)} : Set MixedSpace), g q.1 = S' q.2 → Surjective
      ((show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (g ∘ Prod.fst) q) -
       (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (S' ∘ Prod.snd) q))

theorem repairedNativeUnit_exact :
    repairedNativeUnitTarget ↔ repairedNativeUnitLiteralTarget := Iff.rfl

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedNativeUnit_exact
