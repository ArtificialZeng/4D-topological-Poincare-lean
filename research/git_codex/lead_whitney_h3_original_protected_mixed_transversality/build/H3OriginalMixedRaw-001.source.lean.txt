import H3OriginalProtectedNoSelfTriples
import CrossFiniteOpenFamily
import MixedDerivativeAlgebra

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates)
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.WholeWhitneyCollar (Plane Lens lens)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

def selectedOriginalSheet (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) (aSide : Bool) : Sphere2 → T.N i 7 :=
  if aSide then B.a j else B.d k

/-- Actual full-sphere smooth data in the N7 atlas. The BSystem itself
specifies continuous maps, and the previously admitted disks cover arcs. -/
def SelectedSphereAdmission (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) : Prop :=
  letI := (T.Nsmooth i 7).charts
  (∀ b, ContMDiff SphereModel JFour ∞ (selectedOriginalSheet B k j b)) ∧
  (∀ b y, JFour.IsInteriorPoint (selectedOriginalSheet B k j b y))

def interiorLensCoordinates : Set ℂ := planeCoordinates ⁻¹' interior lens

def originalInteriorMixedPairs {X : Type} (β : ℂ → X) (f : Sphere2 → X) : Set (ℂ × Sphere2) :=
  {p | p.1 ∈ interiorLensCoordinates ∧ β p.1 = f p.2}

def OriginalInteriorMixedRead {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (β : ℂ → X) (f : Sphere2 → X) : Prop :=
  (∀ x ∈ interiorLensCoordinates, ∀ y : Sphere2, ∀ h : f y = β x,
    IsCompl (mfderiv IPlane JFour β x).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv SphereModel JFour f y)).range)) ∧
  (originalInteriorMixedPairs β f).Finite ∧
  (β '' (Prod.fst '' originalInteriorMixedPairs β f)).Finite

end Poincare4D.H3.OriginalImmersedLens
