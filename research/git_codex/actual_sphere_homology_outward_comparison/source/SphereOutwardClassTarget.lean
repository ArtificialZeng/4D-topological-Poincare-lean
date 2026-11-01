import NativeHomologyCoefficientTarget
import PinnedSphereOutwardOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := CleanSphereArcs.SphereTwo
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Actual original Euclidean generator transported by the TRUE coefficient map. -/
def integralOriginGenerator : integralLocalHomology 2 (0 : E) :=
  (integerRelativeIso (TopCat.of E) ({0}ᶜ : Set E) 2).hom (euclideanLocalGenerator 1)

/-- Actual outward orientation from the real ambient standard volume form, not an assigned label. -/
def actualSphereOutwardOrientation (x : Sphere) :
    Orientation ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 2) :=
  DifferentialGeometry.Topology.sphereOutwardOrientation 2
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation x

def outwardChartSign (p x : Sphere) (hx : x∈(chartAt E p).source) : ℤ :=
  if Orientation.map (Fin 2)
      ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
      (actualSphereOutwardOrientation x) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  then 1 else -1

def integralCenteredChart (c : OpenPartialHomeomorph Sphere E) (x : Sphere) (hx : x∈c.source) :
    integralLocalHomology 2 x →ₗ[ℤ] integralLocalHomology 2 (0 : E) :=
  (integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.subRight (c x)))
    (show MapsTo (Homeomorph.subRight (c x)) ({c x}ᶜ : Set E) ({0}ᶜ : Set E)
      from fun _ hz=>sub_ne_zero.mpr hz)).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 c x hx).hom.hom

/-- REAL outward fundamental class with the specified genuine local generator.
All actual sphere points and all original canonical charts share this ONE class.
No successful fundamental class, orientation locality or sign identity is an input. -/
def sphereOutwardClassTarget : Prop :=
  ∃ a : integralSingularHomology 2 Sphere,
    Function.Bijective (fun k : ℤ=>k • a) ∧
    (∀ (p x : Sphere) (hx : x∈(chartAt E p).source),
      integralCenteredChart (chartAt E p) x hx
        (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere) a)=
      outwardChartSign p x hx • integralOriginGenerator) ∧
    ∀ x : Sphere,Function.Bijective (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere))

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardClassTarget
