import TransverseCoordinateTarget
import CleanSphereSheetArcs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.TransverseSphereFiniteness
universe u
open CleanSphereArcs ActualWhitneyCircle

/-- Coordinate expression in genuine source and target charts. All point maps
are the original full sheet maps, evaluated on the inverse source chart. -/
def chartSheet {V : Type u} [TopologicalSpace V] (f : C(SphereTwo,V))
    (A : OpenPartialHomeomorph SphereTwo Plane) (T : V → Euclidean4) :
    Plane → Euclidean4 := fun z => T (f (A.symm z))

/-- Raw chart transversality, expressed by an invertible strict derivative of
the actual difference map. No isolatedness or finite-set input appears here. -/
def ChartTransverse {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V)) : Prop :=
  ∀ a b, f a = g b →
    ∃ (A B : OpenPartialHomeomorph SphereTwo Plane)
      (T : OpenPartialHomeomorph V Euclidean4),
      a ∈ A.source ∧ b ∈ B.source ∧ f a ∈ T.source ∧
      ∃ L : (Plane × Plane) ≃L[ℝ] Euclidean4,
        HasStrictFDerivAt (sheetDifference (chartSheet f A T) (chartSheet g B T))
          (L : (Plane × Plane) →L[ℝ] Euclidean4) (A a,B b)

/-- The exact original coincidence subset of the compact product of spheres. -/
def coincidencePairs {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V)) :
    Set (SphereTwo × SphereTwo) := {p | f p.1 = g p.2}

def chartTransverseSphereTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V)),
    ChartTransverse f g → (coincidencePairs f g).Finite ∧ (range f ∩ range g).Finite

def chartTransverseCleanArcsTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V)),
    Injective f → Injective g → ChartTransverse f g →
    ∀ x y, x ∈ range f ∩ range g → y ∈ range f ∩ range g → x ≠ y →
    ∃ A : CleanArcPair V, SphereSheetArcConclusion f g x y A

/-- The linear condition lives in the actual common tangent space. The equality
transport identifies only the two names of the SAME image point. -/
def TangentTransverse {V : Type u} [TopologicalSpace V] [ChartedSpace Euclidean4 V]
    (f g : C(SphereTwo,V)) : Prop :=
  ∀ (a b : SphereTwo) (h : f a = g b),
    ∃ L : (TangentSpace (𝓡 2) a × TangentSpace (𝓡 2) b) ≃L[ℝ]
      TangentSpace 𝓘(ℝ,Euclidean4) (f a),
      ∀ v w, L (v,w) = mfderiv (𝓡 2) 𝓘(ℝ,Euclidean4) f a v -
        (h.symm ▸ mfderiv (𝓡 2) 𝓘(ℝ,Euclidean4) g b w)

/-- The same genuine tangent-space condition for any four-dimensional model
with corners. In particular this includes the ACTUAL level's half-space model.
There is no Boundaryless assumption on the target or the five-dimensional W. -/
def ManifoldTangentTransverse {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V]
    [ChartedSpace H V] (f g : C(SphereTwo,V)) : Prop :=
  ∀ (a b : SphereTwo) (h : f a = g b),
    ∃ L : (TangentSpace (𝓡 2) a × TangentSpace (𝓡 2) b) ≃L[ℝ] TangentSpace J (f a),
      ∀ v w, L (v,w) = mfderiv (𝓡 2) J f a v - (h.symm ▸ mfderiv (𝓡 2) J g b w)

/-- Strict chart data in the original preferred EXTENDED target chart.
Its target need not be open in ℝ⁴. Both source charts are genuine open charts
on the original boundaryless two-sphere. -/
def ExtendedChartTransverse {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V]
    [ChartedSpace H V] (f g : C(SphereTwo,V)) : Prop :=
  ∀ a b, f a = g b →
    ∃ A B : OpenPartialHomeomorph SphereTwo Plane,
      a ∈ A.source ∧ b ∈ B.source ∧
      ∃ L : (Plane × Plane) ≃L[ℝ] Euclidean4,
        HasStrictFDerivAt
          (sheetDifference (chartSheet f A (extChartAt J (f a)))
            (chartSheet g B (extChartAt J (f a))))
          (L : (Plane × Plane) →L[ℝ] Euclidean4) (A a,B b)

def manifoldTransverseSphereTarget : Prop :=
  ∀ (H : Type) [TopologicalSpace H] (J : ModelWithCorners ℝ Euclidean4 H)
    (V : Type u) [TopologicalSpace V] [T2Space V] [ChartedSpace H V]
    [IsManifold J ∞ V] (f g : C(SphereTwo,V)),
    ContMDiff (𝓡 2) J ∞ f → ContMDiff (𝓡 2) J ∞ g →
    Injective f → Injective g → ManifoldTangentTransverse J f g →
    (coincidencePairs f g).Finite ∧ (range f ∩ range g).Finite ∧
    ∀ x y, x ∈ range f ∩ range g → y ∈ range f ∩ range g → x ≠ y →
    ∃ A : CleanArcPair V, SphereSheetArcConclusion f g x y A

/-- Frozen smooth four-manifold consumer, on the original sphere model and the
literal ambient V. Proving its chart adapter is a separate obligation. -/
def smoothTransverseSphereTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] [ChartedSpace Euclidean4 V]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ V] (f g : C(SphereTwo,V)),
    ContMDiff (𝓡 2) 𝓘(ℝ,Euclidean4) ∞ f →
    ContMDiff (𝓡 2) 𝓘(ℝ,Euclidean4) ∞ g →
    Injective f → Injective g → TangentTransverse f g →
    (range f ∩ range g).Finite ∧
    ∀ x y, x ∈ range f ∩ range g → y ∈ range f ∩ range g → x ≠ y →
    ∃ A : CleanArcPair V, SphereSheetArcConclusion f g x y A

end Poincare4D.TransverseSphereFiniteness
