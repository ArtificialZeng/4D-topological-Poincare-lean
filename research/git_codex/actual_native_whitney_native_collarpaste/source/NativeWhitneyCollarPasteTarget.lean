import NativeWhitneyLensSeamCoordinatesCore
import CompleteEdgeRibbons
import CompactEmbeddingBuffer

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCollarPaste
open WholeWhitneyCollar PrescribedLocalCornerPatch
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLensSeamCoordinates

def nativeCornerPatch (rev : Bool) (η : ℝ) : Set Plane :=
  seamCornerHomeo rev '' openSquare (η/2)

def nativeEdgeStrip (η δ : ℝ) : Set Plane :=
  Ioo (η/2) (1-η/2) ×ˢ Ioo (-δ) δ

def nativeEdgePatch (diskSide : Bool) (η δ : ℝ) : Set Plane :=
  seamEdgeChart diskSide '' nativeEdgeStrip η δ

/-- Paste two literal original corners and two true completed edges, deriving the embedded whole collar. -/
def nativeWhitneyCollarPasteTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (η δ : ℝ) (L R : ℝ → X) (H₀ H₁ P Q : Plane → X),
    0 < η → η ≤ 1/8 → 0 < δ → δ ≤ η/8 →
    InjOn L (Icc 0 1) → InjOn R (Icc 0 1) →
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      L s = R t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) →
    let W := openSquare (η/2)
    let B := nativeEdgeStrip η δ
    ContMDiffOn planeModel JFour ∞ H₀ W → ContMDiffOn planeModel JFour ∞ H₁ W →
    ContMDiffOn planeModel JFour ∞ P B → ContMDiffOn planeModel JFour ∞ Q B →
    (∀ z ∈ W, Injective (mfderiv planeModel JFour H₀ z) ∧ JFour.IsInteriorPoint (H₀ z)) →
    (∀ z ∈ W, Injective (mfderiv planeModel JFour H₁ z) ∧ JFour.IsInteriorPoint (H₁ z)) →
    (∀ z ∈ B, Injective (mfderiv planeModel JFour P z) ∧ JFour.IsInteriorPoint (P z)) →
    (∀ z ∈ B, Injective (mfderiv planeModel JFour Q z) ∧ JFour.IsInteriorPoint (Q z)) →
    (∀ t ∈ Ioo (-η) η, H₀ (t,0) = L t ∧ H₀ (0,t) = R t ∧
      H₁ (t,0) = L (1-t) ∧ H₁ (0,t) = R (1-t)) →
    (∀ t ∈ Ioo (η/2) (1-η/2), P (t,0) = L t ∧ Q (t,0) = R t) →
    let U₀ := nativeCornerPatch false η
    let U₁ := nativeCornerPatch true η
    let Uₗ := nativeEdgePatch false η δ
    let Uᵣ := nativeEdgePatch true η δ
    let f₀ := H₀ ∘ sourceCornerHomeoZero.symm
    let f₁ := H₁ ∘ sourceCornerHomeoOne.symm
    let fₗ := P ∘ seamEdgeChart false
    let fᵣ := Q ∘ seamEdgeChart true
    EqOn f₀ fₗ (U₀∩Uₗ) → EqOn f₀ fᵣ (U₀∩Uᵣ) →
    EqOn f₁ fₗ (U₁∩Uₗ) → EqOn f₁ fᵣ (U₁∩Uᵣ) →
    let U := (U₀∪U₁)∪(Uₗ∪Uᵣ)
    ∃ H : Plane → X, IsOpen U ∧ frontier lens ⊆ U ∧
      ContMDiffOn planeModel JFour ∞ H U ∧
      (∀ z ∈ U, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      EqOn H f₀ U₀ ∧ EqOn H f₁ U₁ ∧ EqOn H fₗ Uₗ ∧ EqOn H fᵣ Uᵣ ∧
      (∀ t ∈ Icc (0:ℝ) 1, H (diam t) = L t ∧ H (upper t) = R t) ∧
      ∃ V : Set Plane, IsOpen V ∧ frontier lens ⊆ V ∧
        IsCompact (closure V) ∧ closure V ⊆ U ∧
        IsClosedEmbedding (fun z : closure V => H z.val) ∧
        IsEmbedding (fun z : V => H z.val)

end Poincare4D.ActualNativeWhitneyCollarPaste
#print axioms Poincare4D.ActualNativeWhitneyCollarPaste.nativeWhitneyCollarPasteTarget
