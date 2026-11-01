import SphereFibreLocalization
import SphereChartGenerators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

variable (F : C(Sphere,Sphere)) (c d : OpenPartialHomeomorph Sphere E)
  (hm : MapsTo F c.source d.source)

def physicalChartMap : TopCat.of c.source ⟶ TopCat.of d.source :=
  TopCat.ofHom ⟨fun z=>⟨F z,hm z.property⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The actual coordinate map is induced by the SAME physical F and the actual chart homeomorphisms. -/
def coordinateChartMap : TopCat.of c.target ⟶ TopCat.of d.target :=
  TopCat.ofHom ⟨c.toHomeomorphSourceTarget.symm,c.toHomeomorphSourceTarget.symm.continuous⟩ ≫
    physicalChartMap F c d hm ≫
      TopCat.ofHom ⟨d.toHomeomorphSourceTarget,d.toHomeomorphSourceTarget.continuous⟩

theorem coordinateChartMap_value (z : c.target) :
    (coordinateChartMap F c d hm z).val=sphereCoordinateMap F c d z := rfl

variable (p : Sphere) (hp : p∈c.source)
  (honly : ∀ z∈c.source,F z=F p → z=p)

include honly in
theorem physicalChartMap_puncture :
    MapsTo (physicalChartMap F c d hm) ({(⟨p,hp⟩ : c.source)}ᶜ : Set c.source)
      ({(⟨F p,hm hp⟩ : d.source)}ᶜ : Set d.source) := by
  intro z hz he
  exact hz (Subtype.ext (honly z z.property (congrArg Subtype.val he)))

include honly in
theorem coordinateChartMap_puncture :
    MapsTo (coordinateChartMap F c d hm)
      ({(⟨c p,c.map_source hp⟩ : c.target)}ᶜ : Set c.target)
      ({(⟨d (F p),d.map_source (hm hp)⟩ : d.target)}ᶜ : Set d.target) := by
  intro z hz he
  apply hz
  apply Subtype.ext
  have he' : d (F (c.symm z))=d (F p) := congrArg Subtype.val he
  have h0 : F (c.symm z)=F p := d.injOn (hm (c.map_target z.property)) (hm hp) he'
  exact (c.right_inv z.property).symm.trans (congrArg c (honly _ (c.map_target z.property) h0))

/-- Genuine local Euclidean pair map, including both real open-neighbourhood excision maps. -/
def coordinateLocalMap : EuclideanPointH2 (c p) ⟶ EuclideanPointH2 (d (F p)) :=
  (puncturedNeighborhoodHomologyIso (TopCat.of E) c.target (c p) (c.map_source hp)
    coeff c.open_target 2).inv ≫
    relativeHomologyMap coeff (coordinateChartMap F c d hm)
      (coordinateChartMap_puncture F c d hm p hp honly) 2 ≫
    (puncturedNeighborhoodHomologyIso (TopCat.of E) d.target (d (F p)) (d.map_source (hm hp))
      coeff d.open_target 2).hom

include hm in
theorem sphereCoordinateMap_continuousOn : ContinuousOn (sphereCoordinateMap F c d) c.target :=
  d.continuousOn.comp (F.continuous.comp_continuousOn c.symm.continuousOn)
    (fun _ hz=>hm (c.map_target hz))

include hm in
theorem sphereCoordinateCentered_continuousOn :
    ContinuousOn (sphereCoordinateCentered F c d p) c.target :=
  (sphereCoordinateMap_continuousOn F c d hm).sub continuousOn_const

include hp in
theorem sphereCoordinateCentered_zero : sphereCoordinateCentered F c d p (c p)=0 := by
  change d (F (c.symm (c p)))-d (F p)=0
  rw [c.left_inv hp,sub_self]

include hp in
include hm hp honly in
theorem sphereCoordinateCentered_zero_iff (z : E) (hz : z∈c.target) :
    sphereCoordinateCentered F c d p z=0 ↔ z=c p := by
  constructor
  · intro he
    have he' : d (F (c.symm z))=d (F p) := sub_eq_zero.mp he
    have h0 := d.injOn (hm (c.map_target hz)) (hm hp) he'
    exact (c.right_inv hz).symm.trans (congrArg c (honly _ (c.map_target hz) h0))
  · intro he
    rw [he,sphereCoordinateCentered_zero F c d p hp]

include hm hp honly in
/-- Isolating radius is produced internally from the TRUE chart domain and unique original fibre point. -/
theorem sphereCoordinateCentered_isolated : isolatedZero (sphereCoordinateCentered F c d p) (c p) := by
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source hp))
  exact ⟨r,hr,(sphereCoordinateCentered_continuousOn F c d hm p).mono hrU,
    fun z hz=>sphereCoordinateCentered_zero_iff F c d hm p hp honly z (hrU hz)⟩

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered_isolated
