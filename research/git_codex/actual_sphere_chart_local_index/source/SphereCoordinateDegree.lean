import SphereChartGeometry
import DifferentialGeometry.Topology.LocalDegree.Relative
import DifferentialGeometry.Topology.Homology.Local.NeighborhoodGenerator

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace Metric
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

/-- The actual chart-local pair map acts by the TRUE isolated-zero degree.
Only a real small ball inside the actual chart is used; no global continuity or local injectivity is assumed. -/
theorem coordinateLocalMap_generator (F : C(Sphere,Sphere)) (c d : OpenPartialHomeomorph Sphere E)
    (hm : MapsTo F c.source d.source) (p : Sphere) (hp : p∈c.source)
    (honly : ∀ z∈c.source,F z=F p → z=p)
    (hi : isolatedZero (sphereCoordinateCentered F c d p) (c p)) :
    coordinateLocalMap F c d hm p hp honly (euclideanLocalGeneratorAt (c p))=
      euclideanLocalDegree (sphereCoordinateCentered F c d p) (c p) hi •
        euclideanLocalGeneratorAt (d (F p)) := by
  let x := c p
  let q := d (F p)
  let Iu := puncturedNeighborhoodHomologyIso (TopCat.of E) c.target x (c.map_source hp)
    coeff c.open_target 2
  let Iv := puncturedNeighborhoodHomologyIso (TopCat.of E) d.target q (d.map_source (hm hp))
    coeff d.open_target 2
  let t := localTranslationHomologyIso E q coeff 2
  obtain ⟨ε,hε,hεU⟩ := nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds (c.map_source hp))
  let r := min hi.choose ε
  have hr : 0<r := lt_min hi.choose_spec.pos hε
  have hrU : closedBall x r ⊆ c.target := closedBall_subset_closedBall (min_le_right _ _) |>.trans hεU
  have hR := hi.choose_spec.mono hr (min_le_left _ _)
  let j : TopCat.of (ball x r) ⟶ TopCat.of c.target :=
    TopCat.ofHom ⟨fun z=>⟨z,hrU (ball_subset_closedBall z.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hj : MapsTo j ({(⟨x,mem_ball_self hr⟩ : ball x r)}ᶜ : Set (ball x r))
      ({(⟨x,c.map_source hp⟩ : c.target)}ᶜ : Set c.target) := by
    intro z hz he
    have he' : z.val=x := congrArg (fun w : c.target=>w.val) he
    exact hz (Subtype.ext he')
  let Ib := puncturedNeighborhoodHomologyIso (TopCat.of E) (ball x r) x (mem_ball_self hr)
    coeff isOpen_ball 2
  have hjmap : relativeHomologyMap coeff j hj 2 ≫ Iu.hom=Ib.hom := by
    dsimp only [Iu,Ib]
    rw [puncturedNeighborhoodHomologyIso_hom,puncturedNeighborhoodHomologyIso_hom,
      ← relativeHomologyMap_comp]
    rfl
  have hjgen : relativeHomologyMap coeff j hj 2 (euclideanBallLocalGenerator x r hr)=
      Iu.inv (euclideanLocalGeneratorAt x) := by
    apply Iu.toLinearEquiv.injective
    change (relativeHomologyMap coeff j hj 2 ≫ Iu.hom) (euclideanBallLocalGenerator x r hr)=_
    rw [hjmap,euclideanBallLocalGenerator_inclusion]
    exact (Iu.toLinearEquiv.apply_symm_apply _).symm
  have hcomp : relativeHomologyMap coeff j hj 2 ≫
      relativeHomologyMap coeff (coordinateChartMap F c d hm)
        (coordinateChartMap_puncture F c d hm p hp honly) 2 ≫ Iv.hom ≫ t.hom=
      hR.relativeHomologyMap coeff 2 := by
    dsimp only [Iv,t]
    rw [puncturedNeighborhoodHomologyIso_hom,localTranslationHomologyIso_hom,
      ← relativeHomologyMap_comp,← relativeHomologyMap_comp,← relativeHomologyMap_comp,
      hR.relativeHomologyMap_eq]
    congr 1
  apply t.toLinearEquiv.injective
  change t.hom (coordinateLocalMap F c d hm p hp honly (euclideanLocalGeneratorAt x))=
    t.hom (euclideanLocalDegree (sphereCoordinateCentered F c d p) x hi • euclideanLocalGeneratorAt q)
  rw [map_zsmul]
  have htgen : t.hom (euclideanLocalGeneratorAt q)=euclideanLocalGenerator 1 :=
    euclideanLocalGeneratorAt_translate q
  rw [htgen]
  have he := congrArg (fun a=>a (euclideanBallLocalGenerator x r hr)) hcomp
  change t.hom (Iv.hom
    (relativeHomologyMap coeff (coordinateChartMap F c d hm)
      (coordinateChartMap_puncture F c d hm p hp honly) 2
        (relativeHomologyMap coeff j hj 2 (euclideanBallLocalGenerator x r hr))))=_ at he
  rw [hjgen,euclideanLocalDegree_relativeHomology] at he
  exact he

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.coordinateLocalMap_generator
