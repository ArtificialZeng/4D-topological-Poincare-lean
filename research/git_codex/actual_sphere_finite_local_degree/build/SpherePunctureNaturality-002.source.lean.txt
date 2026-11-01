import SphereLocalIsomorphism

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Topology AlgebraicTopology
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

/-- Naturality uses the SAME actual reduced/ordinary comparison and quotient projection. -/
theorem spherePunctureMap_naturality (F : C(Sphere,Sphere)) (K L : Set Sphere)
    (hf : MapsTo F Kᶜ Lᶜ) :
    spherePunctureMap K ≫ relativeHomologyMap coeff (TopCat.ofHom F) hf 2=
      reducedSingularHomologyMap coeff (TopCat.ofHom F) 2 ≫ spherePunctureMap L := by
  have hn := reducedSingularHomologySuccIso_naturality coeff (TopCat.ofHom F) 1
  unfold spherePunctureMap relativeHomologyMap
  rw [Category.assoc,← _root_.HomologicalComplex.homologyMap_comp,
    relativeProjection_chainMap,_root_.HomologicalComplex.homologyMap_comp]
  erw [← Category.assoc,← hn,Category.assoc]

/-- Every finite-point projection of the actual global class is its canonical local class. -/
theorem spherePunctureMap_projection (K : Set Sphere) (p : K) (a : SphereH2) :
    finitePunctureProjection sphereTop K coeff p 2 (spherePunctureMap K a)=
      spherePunctureMap {p.val} a := by
  have hm : MapsTo (ContinuousMap.id Sphere) Kᶜ ({p.val}ᶜ : Set Sphere) := by
    intro x hx he
    change x=p.val at he
    exact hx (he.symm ▸ p.property)
  have hn := spherePunctureMap_naturality (ContinuousMap.id Sphere) K {p.val} hm
  have he : spherePunctureMap K ≫ finitePunctureProjection sphereTop K coeff p 2=
      spherePunctureMap {p.val} := by
    simpa only [show TopCat.ofHom (ContinuousMap.id Sphere)=𝟙 sphereTop from rfl,
      reducedSingularHomologyMap_id,Category.id_comp,finitePunctureProjection] using hn
  exact congrArg (fun f=>f a) he

/-- The TRUE finite-puncture decomposition of the SAME global generator, including the empty set. -/
theorem spherePunctureMap_finite_decomposition (K : Set Sphere) (hK : K.Finite) :
    (∑ᶠ p : K,finitePunctureHomologyInclusion sphereTop K coeff hK 2 p
      (sphereLocalGenerator p.val))=spherePunctureMap K (euclideanSphereTopGenerator 2) := by
  have h := finsum_finitePunctureHomologyInclusion_projection sphereTop K coeff hK 2
    (spherePunctureMap K (euclideanSphereTopGenerator 2))
  have hp (p : K) := spherePunctureMap_projection K p (euclideanSphereTopGenerator 2)
  exact (finsum_congr (fun p=>congrArg
    (fun c=>finitePunctureHomologyInclusion sphereTop K coeff hK 2 p c) (hp p).symm)).trans h

/-- Actual F on the full fibre pair carries the original global class to its TRUE degree class. -/
theorem fibreRelativeMap_global (F : C(Sphere,Sphere)) (y : Sphere) :
    fibreRelativeMap F y (spherePunctureMap (sphereFibre F y) (euclideanSphereTopGenerator 2))=
      euclideanSphereDegree F • sphereLocalGenerator y := by
  have hn := spherePunctureMap_naturality F (sphereFibre F y) {y} (fun _ hx=>hx)
  have h := congrArg (fun f=>f (euclideanSphereTopGenerator 2)) hn
  change fibreRelativeMap F y (spherePunctureMap (sphereFibre F y) (euclideanSphereTopGenerator 2))=
    spherePunctureMap {y} (reducedSingularHomologyMap coeff (TopCat.ofHom F) 2
      (euclideanSphereTopGenerator 2)) at h
  rw [euclideanSphereDegree_generator,map_zsmul] at h
  exact h

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_naturality
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.fibreRelativeMap_global
