import SphereChartIndexMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex

/-- Keep the INPUT source chart and its canonical factor, not an F-dependent new convention.
The real chart homology maps themselves agree under literal open restriction. -/
def originalSphereChartTarget : Prop :=
  (∀ (c : OpenPartialHomeomorph Sphere E) (U : Opens Sphere) (p : Sphere)
    (hp : p∈c.source) (hu : p∈U),
    let k := c.restrOpen U U.isOpen
    let hk : p∈k.source := ⟨hp,hu⟩
    (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) k p hk coeff 2).hom=
      (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom ∧
    sphereChartFactor k p hk=sphereChartFactor c p hp ∧
    ∀ (F : C(Sphere,Sphere)) (d : OpenPartialHomeomorph Sphere E),
      sphereCoordinateCentered F k d p=sphereCoordinateCentered F c d p) ∧
  ∀ (F : C(Sphere,Sphere)) (y : Sphere) (hZ : (sphereFibre F y).Finite)
    (p : sphereFibre F y) (c d : OpenPartialHomeomorph Sphere E)
    (hpc : p.val∈c.source) (hyd : y∈d.source),
    ∃ hi : isolatedZero (sphereCoordinateCentered F c d p.val) (c p.val),
      actualSphereLocalIndex F y hZ p=sphereChartFactor c p.val hpc * sphereChartFactor d y hyd *
        euclideanLocalDegree (sphereCoordinateCentered F c d p.val) (c p.val) hi ∧
      ∀ (_hf : DifferentiableAt ℝ (sphereCoordinateCentered F c d p.val) (c p.val)),
        LinearMap.det (fderiv ℝ (sphereCoordinateCentered F c d p.val) (c p.val)).toLinearMap≠0 →
        actualSphereLocalIndex F y hZ p=sphereChartFactor c p.val hpc * sphereChartFactor d y hyd *
          (SignType.sign (LinearMap.det
            (fderiv ℝ (sphereCoordinateCentered F c d p.val) (c p.val)).toLinearMap) : ℤ)

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.originalSphereChartTarget
