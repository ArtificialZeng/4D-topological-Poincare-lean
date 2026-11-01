import SphereChartNaturality
import SphereCoordinateDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

/-- The independent intrinsic index equals the actual coordinate local degree,
with BOTH genuine chart-generator factors retained. -/
theorem sphere_local_index_eq_chart_degree (F : C(Sphere,Sphere))
    (c d : OpenPartialHomeomorph Sphere E) (hm : MapsTo F c.source d.source)
    (p : Sphere) (hp : p∈c.source) (honly : ∀ z∈c.source,F z=F p → z=p)
    (hZ : (sphereFibre F (F p)).Finite)
    (hi : isolatedZero (sphereCoordinateCentered F c d p) (c p)) :
    actualSphereLocalIndex F (F p) hZ ⟨p,rfl⟩=
      sphereChartFactor c p hp * sphereChartFactor d (F p) (hm hp) *
        euclideanLocalDegree (sphereCoordinateCentered F c d p) (c p) hi := by
  have he := congrArg (fun q=>q (sphereLocalGenerator p))
    (sphere_chart_local_square F c d hm p hp honly hZ)
  change (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2).hom
      (fibreRelativeMap F (F p) (finitePunctureHomologyInclusion sphereTop (sphereFibre F (F p))
        coeff hZ 2 ⟨p,rfl⟩ (sphereLocalGenerator p)))=
    coordinateLocalMap F c d hm p hp honly
      ((chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
        (sphereLocalGenerator p)) at he
  rw [actualSphereLocalIndex_characterization,map_zsmul,sphereChartFactor_generator,
    sphereChartFactor_generator,map_zsmul,coordinateLocalMap_generator F c d hm p hp honly hi] at he
  have hnum : actualSphereLocalIndex F (F p) hZ ⟨p,rfl⟩ * sphereChartFactor d (F p) (hm hp)=
      sphereChartFactor c p hp * euclideanLocalDegree (sphereCoordinateCentered F c d p) (c p) hi := by
    have h := congrArg (euclideanPointRead (d (F p))) he
    simpa only [map_zsmul,euclideanPointRead_generator,smul_eq_mul,mul_one] using h
  have hunit : sphereChartFactor d (F p) (hm hp)*sphereChartFactor d (F p) (hm hp)=1 := by
    rcases sphereChartFactor_unit d (F p) (hm hp) with h|h <;> rw [h] <;> norm_num
  calc
    _ = (actualSphereLocalIndex F (F p) hZ ⟨p,rfl⟩ * sphereChartFactor d (F p) (hm hp)) *
        sphereChartFactor d (F p) (hm hp) := by rw [mul_assoc,hunit,mul_one]
    _ = (sphereChartFactor c p hp *
        euclideanLocalDegree (sphereCoordinateCentered F c d p) (c p) hi) *
        sphereChartFactor d (F p) (hm hp) := congrArg (fun z=>z*sphereChartFactor d (F p) (hm hp)) hnum
    _ = _ := by ring

/-- Full frozen target: isolating open, actual coordinate degree and derivative sign are supplied internally. -/
theorem sphereChartLocalIndexTarget_holds : sphereChartLocalIndexTarget := by
  refine ⟨euclideanPointRead_coefficient,fun c p hp=>⟨sphereChartFactor_unit c p hp,
    sphereChartFactor_generator c p hp⟩,?_⟩
  rintro F y hZ ⟨p,hpF⟩ c d hpc hyd
  change F p=y at hpF
  subst y
  obtain ⟨U,hpu,hUc,hmU,honly⟩ := exists_actual_isolating_chart_open F (F p) hZ ⟨p,rfl⟩ c d hpc hyd
  refine ⟨U,hpu,hUc,hmU,honly,?_⟩
  let k := c.restrOpen U U.isOpen
  have hpk : p∈k.source := ⟨hpc,hpu⟩
  have hm : MapsTo F k.source d.source := fun _ hz=>hmU hz.2
  have h0 : ∀ z∈k.source,F z=F p → z=p := fun z hz=>(honly z hz.2).mp
  refine ⟨sphereCoordinateCentered_continuousOn F k d hm p,?_⟩
  let hi := sphereCoordinateCentered_isolated F k d hm p hpk h0
  refine ⟨hi,sphere_local_index_eq_chart_degree F k d hm p hpk h0 hZ hi,?_⟩
  intro hf hdet
  rw [sphere_local_index_eq_chart_degree F k d hm p hpk h0 hZ hi,
    euclideanLocalDegree_eq_sign_det_fderiv hi hf hdet]

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget_holds
