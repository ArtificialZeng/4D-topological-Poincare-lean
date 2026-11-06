import NativeWhitneyOriginalPairCollarGeometry
import MixedCornerFrame

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalCornerColumn
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerAlpha originalPairCornerBeta originalPairCornerMap)
open MixedCornerFrame (quarterTurn)

/-- The prescribed first column, using the actual inverse derivative at the
coordinate point of the unchanged original corner map. -/
def originalNativeCornerColumn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (C : OriginalPairCornerData S g R Γ Δ rev) (p : Plane) :
    TangentSpace JFour (originalPairCornerMap S g Γ Δ rev C.chart p) :=
  let α := originalPairCornerAlpha S Γ rev C.chart
  let β := originalPairCornerBeta g Δ rev C.chart
  mfderiv CornerModel JFour C.chart.symm (β p.2,α p.1)
    (0,quarterTurn (fderiv ℝ α p.1 (1 : ℝ)))

/-- The literal old corner column is continuous and nonzero in the native
corner quotient everywhere on the same original square. -/
def nativeWhitneyOriginalCornerColumnTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (C : OriginalPairCornerData S g R Γ Δ rev),
    let α := originalPairCornerAlpha S Γ rev C.chart
    let β := originalPairCornerBeta g Δ rev C.chart
    let H := originalPairCornerMap S g Γ Δ rev C.chart
    let B := ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius
    ContinuousOn (fun p : Plane => (⟨H p,originalNativeCornerColumn C p⟩ : TangentBundle JFour X)) B ∧
    ∀ p ∈ B,
      let D := mfderiv planeModel JFour H p
      let A := mfderiv JFour CornerModel C.chart (H p)
      A (originalNativeCornerColumn C p) =
        (0,quarterTurn (fderiv ℝ α p.1 (1 : ℝ))) ∧
      (∀ w : Plane, A (D w) =
        (w.2 • fderiv ℝ β p.2 (1 : ℝ),w.1 • fderiv ℝ α p.1 (1 : ℝ))) ∧
      (Submodule.Quotient.mk (originalNativeCornerColumn C p) :
        TangentSpace JFour (H p) ⧸ D.range) ≠ 0

/-- On the lower axis the same column lies in the actual immersed sphere
tangent plane. On the upper axis it is transverse to the actual disk sheet
at every source point interior to the original source disk. -/
def nativeWhitneyOriginalCornerSheetColumnTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (C : OriginalPairCornerData S g R Γ Δ rev),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    ∀ t ∈ ball (0 : ℝ) C.radius,
      originalNativeCornerColumn C (t,0) ∈
        (mfderiv SphereModel JFour S (Γ (seamTime rev t))).range ∧
      (Δ (seamTime rev t) ∈ ball (0 : ℂ) R →
        originalNativeCornerColumn C (0,t) ∉
          (mfderiv IPlane JFour g (Δ (seamTime rev t))).range)

end Poincare4D.ActualNativeWhitneyOriginalCornerColumn
#print axioms Poincare4D.ActualNativeWhitneyOriginalCornerColumn.nativeWhitneyOriginalCornerColumnTarget
#print axioms Poincare4D.ActualNativeWhitneyOriginalCornerColumn.nativeWhitneyOriginalCornerSheetColumnTarget
