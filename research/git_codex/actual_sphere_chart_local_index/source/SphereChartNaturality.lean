import SphereChartGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

/-- Cancel the middle genuine isomorphism before instantiating the large geometric objects. -/
theorem chart_middle_iso_cancel {C : Type*} [Category C] {A B D T : C}
    (i : A ≅ B) (f : D ⟶ A) (g : A ⟶ T) :
    (f ≫ i.hom) ≫ (i.inv ≫ g)=f ≫ g := by
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

/-- The actual finite-fibre map and actual source/target-chart local maps commute.
Both excision maps and the full finite-puncture inclusion are the real ones. -/
theorem sphere_chart_local_square (F : C(Sphere,Sphere)) (c d : OpenPartialHomeomorph Sphere E)
    (hm : MapsTo F c.source d.source) (p : Sphere) (hp : p∈c.source)
    (honly : ∀ z∈c.source,F z=F p → z=p) (hZ : (sphereFibre F (F p)).Finite) :
    finitePunctureHomologyInclusion sphereTop (sphereFibre F (F p)) coeff hZ 2 ⟨p,rfl⟩ ≫
        fibreRelativeMap F (F p) ≫
          (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2).hom=
      (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom ≫
        coordinateLocalMap F c d hm p hp honly := by
  let U : Opens Sphere := ⟨c.source,c.open_source⟩
  let up := puncturedNeighborhoodHomologyIso sphereTop c.source p hp coeff c.open_source 2
  let vp := puncturedNeighborhoodHomologyIso sphereTop d.source (F p) (hm hp) coeff d.open_source 2
  let ch := chartSourceTargetHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2
  let dh := chartSourceTargetHomologyIso (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2
  let eu := puncturedNeighborhoodHomologyIso (TopCat.of E) c.target (c p)
    (c.map_source hp) coeff c.open_target 2
  let ev := puncturedNeighborhoodHomologyIso (TopCat.of E) d.target (d (F p))
    (d.map_source (hm hp)) coeff d.open_target 2
  let phys := relativeHomologyMap coeff (physicalChartMap F c d hm)
    (physicalChartMap_puncture F c d hm p hp honly) 2
  let coord := relativeHomologyMap coeff (coordinateChartMap F c d hm)
    (coordinateChartMap_puncture F c d hm p hp honly) 2
  let patch := fibrePatchHomologyMap F (F p) ⟨p,rfl⟩ U hp honly
  have hpatch : up.hom ≫
      finitePunctureHomologyInclusion sphereTop (sphereFibre F (F p)) coeff hZ 2 ⟨p,rfl⟩=patch :=
    (fibrePatchHomologyMap_eq_inclusion F (F p) hZ ⟨p,rfl⟩ U hp honly).symm
  have hphys : patch ≫ fibreRelativeMap F (F p)=phys ≫ vp.hom := by
    dsimp only [patch,phys,vp,fibrePatchHomologyMap,fibreRelativeMap]
    rw [puncturedNeighborhoodHomologyIso_hom,← relativeHomologyMap_comp,
      ← relativeHomologyMap_comp]
    rfl
  have hcoord : ch.hom ≫ coord=phys ≫ dh.hom := by
    dsimp only [ch,dh,coord,phys,chartSourceTargetHomologyIso]
    rw [relativeHomologyIso_hom,relativeHomologyIso_hom,← relativeHomologyMap_comp,
      ← relativeHomologyMap_comp]
    congr 1
    apply TopCat.ext
    intro z
    apply Subtype.ext
    change d (F (c.symm (c z.val)))=d (F z.val)
    rw [c.left_inv z.property]
  apply (cancel_epi up.hom).mp
  calc
    _ = (patch ≫ fibreRelativeMap F (F p)) ≫
        (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2).hom := by
      rw [← Category.assoc,← Category.assoc,hpatch]
    _ = phys ≫ vp.hom ≫
        (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2).hom := by
      rw [hphys,Category.assoc]
    _ = phys ≫ dh.hom ≫ ev.hom :=
      congrArg (fun m=>phys ≫ m)
        (chartLocalHomologyIso_inclusion (X:=sphereTop) (Y:=TopCat.of E) d (F p) (hm hp) coeff 2)
    _ = ch.hom ≫ coord ≫ ev.hom :=
      (Category.assoc phys dh.hom ev.hom).symm.trans
        ((congrArg (fun m=>m ≫ ev.hom) hcoord.symm).trans (Category.assoc ch.hom coord ev.hom))
    _ = _ := by
      have hc : up.hom ≫
          (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom=
          ch.hom ≫ eu.hom := chartLocalHomologyIso_inclusion
        (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2
      have hi : (ch.hom ≫ eu.hom) ≫ coordinateLocalMap F c d hm p hp honly=
          ch.hom ≫ coord ≫ ev.hom := chart_middle_iso_cancel eu ch.hom (coord ≫ ev.hom)
      exact ((Category.assoc up.hom
        (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
        (coordinateLocalMap F c d hm p hp honly)).symm.trans
          ((congrArg (fun m=>m ≫ coordinateLocalMap F c d hm p hp honly) hc).trans hi)).symm


end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphere_chart_local_square
