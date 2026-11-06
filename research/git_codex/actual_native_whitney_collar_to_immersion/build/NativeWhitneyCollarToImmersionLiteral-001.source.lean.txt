import NativeWhitneyCollarToImmersionTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCollarToImmersion
open ManifoldRelativeImmersion (JFour)
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper diam upper planeModel)

theorem nativeWhitneyCollarToImmersion_literal :
    nativeWhitneyCollarToImmersionTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (F : C(Lens,X)) (U : Set Plane) (C : Plane → X),
    IsOpen U → frontier lens ⊆ U → ContMDiffOn planeModel JFour ∞ C U →
    (∀ z ∈ U, Injective (mfderiv planeModel JFour C z)) →
    IsEmbedding (fun z : U => C z.val) →
    (∀ z : Lens, JFour.IsInteriorPoint (F z)) →
    (∀ z : Lens, z.val ∈ frontier lens → C z.val = F z) →
    ∃ (d : Plane → X) (W : Set Plane),
      ContMDiff planeModel JFour ∞ d ∧ (∀ z, JFour.IsInteriorPoint (d z)) ∧
      (∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)) ∧
      IsOpen W ∧ frontier lens ⊆ W ∧ W ⊆ U ∧ EqOn d C W ∧
      IsEmbedding (fun z : W => d z.val) ∧
      (∀ t : unitInterval, d (diam t) = F (lensDiam t)) ∧
      (∀ t : unitInterval, d (upper t) = F (lensUpper t)) ∧
      ∃ H : C(unitInterval × Lens,X),
        (∀ z : Lens, H (0,z) = F z ∧ H (1,z) = d z.val) ∧
        (∀ p, JFour.IsInteriorPoint (H p)) ∧
        ∀ t (z : Lens), z.val ∈ frontier lens → H (t,z) = F z) := Iff.rfl

end Poincare4D.ActualNativeWhitneyCollarToImmersion
#print axioms Poincare4D.ActualNativeWhitneyCollarToImmersion.nativeWhitneyCollarToImmersion_literal
