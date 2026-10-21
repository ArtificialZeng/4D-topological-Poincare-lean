import ActualDETLevelComponent
import ActualFullLevelSmoothFactor
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.SmoothComponentLift

section Generic
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

def componentOpens (x₀ : M) (ho : IsOpen (connectedComponent x₀)) : Opens M :=
  ⟨connectedComponent x₀,ho⟩

/-- The canonical Opens atlas, on the original component subtype and topology. -/
@[reducible] def componentChartedSpace (x₀ : M) (ho : IsOpen (connectedComponent x₀)) :
    ChartedSpace H (connectedComponent x₀) :=
  TopologicalSpace.Opens.instChartedSpace (s := componentOpens x₀ ho)
end Generic

/-- Frozen generic target: smoothness through the canonical component atlas is
exactly original-map smoothness. Component membership comes from connectedness. -/
def smoothComponentLiftTarget : Prop :=
  ∀ (E H M F G X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (J : ModelWithCorners ℝ F G) [TopologicalSpace X] [ChartedSpace G X]
    [PreconnectedSpace X] (f : C(X,M)) (x₀ : X)
    (ho : IsOpen (connectedComponent (f x₀))),
    let _ := componentChartedSpace (H := H) (f x₀) ho
    ContMDiff J I ∞ (ActualDETLevelComponent.componentLift f x₀) ↔ ContMDiff J I ∞ f

section Native
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth ActualDETLevelComponent
open DifferentialGeometry.Topology.Morse
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

/-- One specified atlas, canonically restricted from the specified full-level atlas. -/
@[reducible] def actualComponentChartedSpace (v₀ : FullLevel U g c) :
    ChartedSpace (EuclideanHalfSpace 4) (LevelComponent U g c v₀) :=
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  componentChartedSpace v₀ (actual_level_component_isOpen U g hg c hrI hrB hrT v₀)
end Native

open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary

/-- Frozen actual target: smoothness is measured in the original W and the same
specified full-level atlas, not in an unrelated existential component structure. -/
def actualSmoothComponentFactorTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ),
    let _ := CappedBoundary.cappedChartedSpace (E := Euclidean4) U
    ∀ (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
      (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
        ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g w.val)
      (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
        ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
          (fun x : P => g (bottom (U : Set P) x)) p)
      (hrT : ∀ p : U, g (top (U : Set P) p)=c →
        ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
          (fun x : U => g (top (U : Set P) x)) p)
      (F G X : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
      [TopologicalSpace X] [ChartedSpace G X] (v₀ : FullLevel U g c)
      (f : X → ActualDETLevelComponent.LevelComponent U g c v₀),
      let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
      ContMDiff J (𝓡∂ 4) ∞ f ↔
        ContMDiff J nativeModel ∞ (fun x => (f x).val.val)

end Poincare4D.SmoothComponentLift

#print Poincare4D.SmoothComponentLift.smoothComponentLiftTarget
#print Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget
