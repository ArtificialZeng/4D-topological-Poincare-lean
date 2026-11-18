import H3OriginalCircleNullityRaw
import RetainedWhitneyLensFillingTarget

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.WholeWhitneyCollar (Lens lensDiam lensUpper BoundaryComparison)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

/-- A filling in N7 of the very same circle, with both literal lens-edge reads. -/
def originalLensFillingTarget (B : BSystem T i) (p : SheetPair B.signs) : Prop :=
  ∃ (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7)),
    BoundaryComparison χ ∧
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
      physicalCircle p (retainedWhitneyCircleRead z)) ∧
    (∀ z : Lens, F z = D (χ z)) ∧
    (∀ t : unitInterval, F (lensDiam t) = B.d p.k (p.dArc t)) ∧
    (∀ t : unitInterval, F (lensUpper t) = B.a p.j (p.aArc (unitInterval.symm t)))

end Poincare4D.H3.OriginalSheetPair
