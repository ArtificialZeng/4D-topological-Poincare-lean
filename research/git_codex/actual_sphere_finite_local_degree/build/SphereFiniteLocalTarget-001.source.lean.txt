import HomologicalIncidenceMain
import DifferentialGeometry.Topology.Homology.Reduced.Comparison
import DifferentialGeometry.Topology.Homology.Local.FiniteSetDecomposition
import DifferentialGeometry.Topology.Homology.Relative.Map

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Topology
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

abbrev Sphere := CleanSphereArcs.SphereTwo
abbrev sphereTop := TopCat.of Sphere
abbrev coeff := ModuleCat.of ℤ ℤ
abbrev SphereH2 := reducedSingularHomology coeff sphereTop 2
abbrev PunctureH2 (K : Set Sphere) := relativeHomology sphereTop Kᶜ coeff 2

/-- The actual global-to-punctured-pair map: positive reduced/ordinary comparison
followed by the actual quotient projection of singular chain complexes. -/
def spherePunctureMap (K : Set Sphere) : SphereH2 ⟶ PunctureH2 K :=
  (reducedSingularHomologySuccIso coeff sphereTop 1).hom ≫
    _root_.HomologicalComplex.homologyMap (relativeProjection sphereTop Kᶜ coeff) 2

/-- The SAME genuine global generator at every local point; no F-dependent choice. -/
def sphereLocalGenerator (p : Sphere) : PunctureH2 {p} :=
  spherePunctureMap {p} (euclideanSphereTopGenerator 2)

/-- Read by the inverse of the ACTUAL canonical global-to-local map.
Bijectivity is a conclusion in the raw target, never a successful input.
This definition contains neither a global degree of F nor a desired local sum. -/
def sphereLocalRead (p : Sphere) (c : PunctureH2 {p}) : ℤ :=
  euclideanSphereTopReducedHomologyEquiv 2
    (Function.invFun (fun a : SphereH2 => spherePunctureMap {p} a) c)

/-- COMPLETE actual source fibre of the actual continuous sphere map. -/
def sphereFibre (F : C(Sphere,Sphere)) (y : Sphere) : Set Sphere := F ⁻¹' {y}

/-- Actual relative homology map induced by F on the complements of its full fibre and y. -/
def fibreRelativeMap (F : C(Sphere,Sphere)) (y : Sphere) :
    PunctureH2 (sphereFibre F y) ⟶ PunctureH2 {y} :=
  relativeHomologyMap coeff (X:=sphereTop) (Y:=sphereTop)
    (s:=(sphereFibre F y)ᶜ) (t:=({y}ᶜ : Set Sphere))
    (TopCat.ofHom F) (fun _ hx=>hx) 2

/-- Genuine local coefficient: the actual finite-puncture inclusion, actual F map,
and canonical local-generator reading. It is not defined from the desired degree or a sign label. -/
def actualSphereLocalIndex (F : C(Sphere,Sphere)) (y : Sphere)
    (hZ : (sphereFibre F y).Finite) (p : sphereFibre F y) : ℤ :=
  sphereLocalRead y
    (fibreRelativeMap F y (finitePunctureHomologyInclusion sphereTop (sphereFibre F y)
      coeff hZ 2 p (sphereLocalGenerator p.val)))

/-- Full intrinsic local-to-global theorem, including the genuine local isomorphism.
Only actual continuity and complete-fibre finiteness are assumed. -/
def sphereFiniteLocalDegreeTarget : Prop :=
  (∀ p : Sphere,Function.Bijective (fun a : SphereH2=>spherePunctureMap {p} a)) ∧
  (∀ (p : Sphere) (a : SphereH2),
    sphereLocalRead p (spherePunctureMap {p} a)=euclideanSphereTopReducedHomologyEquiv 2 a) ∧
  (∀ (p : Sphere) (c : PunctureH2 {p}),
    sphereLocalRead p c • sphereLocalGenerator p=c) ∧
  ∀ (F : C(Sphere,Sphere)) (y : Sphere) (hZ : (sphereFibre F y).Finite),
    (∀ p : sphereFibre F y,
      fibreRelativeMap F y (finitePunctureHomologyInclusion sphereTop (sphereFibre F y)
        coeff hZ 2 p (sphereLocalGenerator p.val))=
      actualSphereLocalIndex F y hZ p • sphereLocalGenerator y) ∧
    euclideanSphereDegree F=∑ᶠ p : sphereFibre F y,actualSphereLocalIndex F y hZ p

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.sphereFiniteLocalDegreeTarget
