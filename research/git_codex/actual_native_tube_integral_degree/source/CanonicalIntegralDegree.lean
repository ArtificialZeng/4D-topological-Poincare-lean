import NativeTubeIntegralDegreeTarget
import DifferentialGeometry.Topology.Homology.Reduced.Comparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeIntegralDegree
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart ActualWhitneyMeetingEndpointSignComparison
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence
open ActualSphereHomologyOutwardComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- True ordinary coefficient naturality, obtained from the actual original
singular-chain coefficient square; neither coefficient nor scalar is assumed. -/
theorem integer_absolute_homology_naturality {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map f) coeff n ≫ (integerAbsoluteIso Y n).hom=
      (integerAbsoluteIso X n).hom ≫ ModuleCat.ofHom (integralSingularHomologyMap n f.hom) := by
  change HomologicalComplex.homologyMap
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f)) n ≫
        HomologicalComplex.homologyMap (integerChainIso Y).hom n=
    HomologicalComplex.homologyMap (integerChainIso X).hom n ≫
      HomologicalComplex.homologyMap (integralSingularChainMap f.hom) n
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
    integer_chain_naturality]

/-- Pointwise direction of the true coefficient naturality square. -/
theorem integer_absolute_homology_naturality_apply
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj coeff).obj (TopCat.of X))) :
    integralSingularHomologyMap n f ((integerAbsoluteIso (TopCat.of X) n).hom z)=
      (integerAbsoluteIso (TopCat.of Y) n).hom
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) coeff n z) := by
  have h:=congrArg ModuleCat.Hom.hom (integer_absolute_homology_naturality (TopCat.ofHom f) n)
  have hp:=LinearMap.congr_fun h z
  simpa only [ModuleCat.hom_comp,ModuleCat.hom_ofHom,TopCat.hom_ofHom,LinearMap.comp_apply,ModuleCat.Hom.hom] using! hp.symm

/-- SAME reduced generator through BOTH actual natural isomorphisms, giving
the ordinary action of every actual continuous sphere self-map. -/
theorem canonical_integral_sphere_degree_action
    (h : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo)) :
    integralSingularHomologyMap 2 h integralCanonicalSphereClass=
      euclideanSphereDegree h • integralCanonicalSphereClass := by
  let z:=euclideanSphereTopGenerator 2
  let R:=reducedSingularHomologySuccIso coeff (TopCat.of Sphere) 1
  let E:=integerAbsoluteIso (TopCat.of Sphere) 2
  have hn:=congrArg (fun k=>k z)
    (reducedSingularHomologySuccIso_naturality coeff (TopCat.ofHom h) 1)
  simp only [ModuleCat.comp_apply] at hn
  change integralSingularHomologyMap 2 h (E.hom (R.hom z))=
    euclideanSphereDegree h • E.hom (R.hom z)
  calc
    _=E.hom (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom h)) coeff 2 (R.hom z)) :=
      integer_absolute_homology_naturality_apply h 2 (R.hom z)
    _=E.hom (R.hom (reducedSingularHomologyMap coeff (TopCat.ofHom h) 2 z)) :=
      congrArg E.hom hn.symm
    _=E.hom (R.hom (euclideanSphereDegree h • z)) :=
      congrArg (fun w=>E.hom (R.hom w)) (euclideanSphereDegree_generator h)
    _=_ := by simp only [map_zsmul]

/-- Existing canonical primitivity supplies the zero criterion; it is reused,
not redefined and not introduced as an input. -/
theorem canonical_integral_sphere_degree_zero
    (h : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo)) :
    integralSingularHomologyMap 2 h integralCanonicalSphereClass=0 ↔ euclideanSphereDegree h=0 := by
  rw [canonical_integral_sphere_degree_action]
  constructor
  · intro hz
    apply integral_canonical_sphere_primitive.1
    change euclideanSphereDegree h • integralCanonicalSphereClass=(0:ℤ) • integralCanonicalSphereClass
    simpa only [zero_smul] using hz
  · intro hz
    rw [hz,zero_smul]

theorem canonicalIntegralSphereDegreeTarget_holds : canonicalIntegralSphereDegreeTarget :=
  fun h=>⟨canonical_integral_sphere_degree_action h,canonical_integral_sphere_degree_zero h⟩

#print axioms integer_absolute_homology_naturality
#print axioms canonical_integral_sphere_degree_action
#print axioms canonicalIntegralSphereDegreeTarget_holds
end Poincare4D.ActualNativeTubeIntegralDegree
