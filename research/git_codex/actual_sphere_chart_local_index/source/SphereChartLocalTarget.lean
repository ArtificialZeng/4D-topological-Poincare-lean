import OriginalBandFiniteMain
import DifferentialGeometry.Topology.Homology.Local.Chart
import DifferentialGeometry.Topology.Homology.Local.Translation
import DifferentialGeometry.Topology.LocalDegree.Determinant
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev EuclideanPointH2 (x : E) := relativeHomology (TopCat.of E) ({x}ᶜ : Set E) coeff 2

/-- Genuine Euclidean local-generator read, through actual translation and radial homology isomorphisms. -/
def euclideanPointRead (x : E) : EuclideanPointH2 x ≃+ ℤ :=
  (localTranslationHomologyIso E x coeff 2).toLinearEquiv.toAddEquiv.trans
    ((localEuclideanSphereHomologyIso coeff 2 1).toLinearEquiv.toAddEquiv.trans
      (euclideanSphereTopReducedHomologyEquiv 1))

/-- Transport the genuine sphere local class through the actual chart homology isomorphism. -/
def sphereChartRead (c : OpenPartialHomeomorph Sphere E) (p : Sphere) (hp : p∈c.source) :
    PunctureH2 {p} ≃+ ℤ :=
  (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).toLinearEquiv.toAddEquiv.trans
    (euclideanPointRead (c p))

def sphereChartFactor (c : OpenPartialHomeomorph Sphere E) (p : Sphere) (hp : p∈c.source) : ℤ :=
  sphereChartRead c p hp (sphereLocalGenerator p)

/-- The literal map in the SAME actual source/target charts, centered at the actual image. -/
def sphereCoordinateMap (F : C(Sphere,Sphere)) (c d : OpenPartialHomeomorph Sphere E) : E→E :=
  fun z=>d (F (c.symm z))

def sphereCoordinateCentered (F : C(Sphere,Sphere)) (c d : OpenPartialHomeomorph Sphere E)
    (p : Sphere) : E→E := fun z=>sphereCoordinateMap F c d z-d (F p)

/-- Actual finite-fibre chart localization and derivative comparison. Neither a favourable
local generator nor a successful sign equation, local count or vanishing is an input. -/
def sphereChartLocalIndexTarget : Prop :=
  (∀ (x : E) (a : EuclideanPointH2 x),
    euclideanPointRead x a • euclideanLocalGeneratorAt x=a) ∧
  (∀ (c : OpenPartialHomeomorph Sphere E) (p : Sphere) (hp : p∈c.source),
    (sphereChartFactor c p hp=1 ∨ sphereChartFactor c p hp= -1) ∧
    (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
      (sphereLocalGenerator p)=sphereChartFactor c p hp • euclideanLocalGeneratorAt (c p)) ∧
  ∀ (F : C(Sphere,Sphere)) (y : Sphere) (hZ : (sphereFibre F y).Finite)
    (p : sphereFibre F y) (c d : OpenPartialHomeomorph Sphere E)
    (hpc : p.val∈c.source) (hyd : y∈d.source),
    ∃ (U : Opens Sphere) (hpu : p.val∈U),
      (U:Set Sphere) ⊆ c.source ∧ MapsTo F U d.source ∧
      (∀ z∈U,F z=y ↔ z=p.val) ∧
      let k := c.restrOpen U U.isOpen
      let hpk : p.val∈k.source := ⟨hpc,hpu⟩
      let f := sphereCoordinateCentered F k d p.val
      ContinuousOn f k.target ∧
      ∃ hi : isolatedZero f (k p.val),
        actualSphereLocalIndex F y hZ p =
          sphereChartFactor k p.val hpk * sphereChartFactor d y hyd *
            euclideanLocalDegree f (k p.val) hi ∧
        ∀ (_hf : DifferentiableAt ℝ f (k p.val)),
          LinearMap.det (fderiv ℝ f (k p.val)).toLinearMap≠0 →
          actualSphereLocalIndex F y hZ p =
            sphereChartFactor k p.val hpk * sphereChartFactor d y hyd *
              (SignType.sign (LinearMap.det (fderiv ℝ f (k p.val)).toLinearMap) : ℤ)

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget
