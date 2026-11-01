import SphereOriginalChartTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex

/-- Congruence of the actual pair map, with explicit topological objects for bounded elaboration. -/
theorem original_relative_map_congr {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {f g : X ⟶ Y} (hf : MapsTo f A B) (hg : MapsTo g A B) (hfg : f=g) :
    relativeHomologyMap coeff f hf 2=relativeHomologyMap coeff g hg 2 := by
  subst g
  rfl

/-- Actual open inclusions/excision prove that literal chart restriction preserves the entire local map. -/
theorem sphere_chart_homology_restrOpen (c : OpenPartialHomeomorph Sphere E) (U : Opens Sphere)
    (p : Sphere) (hp : p∈c.source) (hu : p∈U) :
    let k := c.restrOpen U U.isOpen
    let hk : p∈k.source := ⟨hp,hu⟩
    (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) k p hk coeff 2).hom=
      (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom := by
  let k := c.restrOpen U U.isOpen
  have hk : p∈k.source := ⟨hp,hu⟩
  let js : TopCat.of k.source ⟶ TopCat.of c.source :=
    TopCat.ofHom ⟨fun z=>⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let jt : TopCat.of k.target ⟶ TopCat.of c.target :=
    TopCat.ofHom ⟨fun z=>⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  have hjs : MapsTo js ({(⟨p,hk⟩ : k.source)}ᶜ : Set k.source)
      ({(⟨p,hp⟩ : c.source)}ᶜ : Set c.source) := by
    intro z hz he
    have he' : z.val=p := congrArg (fun w : c.source=>w.val) he
    exact hz (Subtype.ext he')
  have hjt : MapsTo jt ({(⟨k p,k.map_source hk⟩ : k.target)}ᶜ : Set k.target)
      ({(⟨c p,c.map_source hp⟩ : c.target)}ᶜ : Set c.target) := by
    intro z hz he
    have he' : z.val=c p := congrArg (fun w : c.target=>w.val) he
    exact hz (Subtype.ext he')
  let ms := relativeHomologyMap coeff js hjs 2
  let mt := relativeHomologyMap coeff jt hjt 2
  let Is := puncturedNeighborhoodHomologyIso sphereTop c.source p hp coeff c.open_source 2
  let Iks := puncturedNeighborhoodHomologyIso sphereTop k.source p hk coeff k.open_source 2
  let It := puncturedNeighborhoodHomologyIso (TopCat.of E) c.target (c p) (c.map_source hp)
    coeff c.open_target 2
  let Ikt := puncturedNeighborhoodHomologyIso (TopCat.of E) k.target (k p) (k.map_source hk)
    coeff k.open_target 2
  let Cs := chartSourceTargetHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2
  let Ks := chartSourceTargetHomologyIso (X:=sphereTop) (Y:=TopCat.of E) k p hk coeff 2
  have hs : ms ≫ Is.hom=Iks.hom := by
    dsimp only [ms,Is,Iks]
    rw [puncturedNeighborhoodHomologyIso_hom,puncturedNeighborhoodHomologyIso_hom,
      ← relativeHomologyMap_comp]
    rfl
  have ht : mt ≫ It.hom=Ikt.hom := by
    dsimp only [mt,It,Ikt]
    rw [puncturedNeighborhoodHomologyIso_hom,puncturedNeighborhoodHomologyIso_hom,
      ← relativeHomologyMap_comp]
    rfl
  have hsquare : ms ≫ Cs.hom=Ks.hom ≫ mt := by
    dsimp only [ms,mt,Cs,Ks,chartSourceTargetHomologyIso]
    rw [relativeHomologyIso_hom,relativeHomologyIso_hom,← relativeHomologyMap_comp,
      ← relativeHomologyMap_comp]
    apply original_relative_map_congr (X:=TopCat.of k.source) (Y:=TopCat.of c.target)
    apply TopCat.ext
    intro z
    apply Subtype.ext
    rfl
  have hC := chartLocalHomologyIso_inclusion (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2
  have hK := chartLocalHomologyIso_inclusion (X:=sphereTop) (Y:=TopCat.of E) k p hk coeff 2
  apply (cancel_epi Iks.hom).mp
  calc
    _ = Ks.hom ≫ Ikt.hom := hK
    _ = Ks.hom ≫ (mt ≫ It.hom) := congrArg (fun m=>Ks.hom ≫ m) ht.symm
    _ = (Ks.hom ≫ mt) ≫ It.hom := (Category.assoc _ _ _).symm
    _ = (ms ≫ Cs.hom) ≫ It.hom := congrArg (fun m=>m ≫ It.hom) hsquare.symm
    _ = ms ≫ (Cs.hom ≫ It.hom) := Category.assoc _ _ _
    _ = ms ≫ (Is.hom ≫
        (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom) :=
      congrArg (fun m=>ms ≫ m) hC.symm
    _ = (ms ≫ Is.hom) ≫
        (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m=>m ≫
      (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom) hs

/-- The original canonical direction factor is preserved, not merely an arbitrary sign. -/
theorem sphere_chart_factor_restrOpen (c : OpenPartialHomeomorph Sphere E) (U : Opens Sphere)
    (p : Sphere) (hp : p∈c.source) (hu : p∈U) :
    let k := c.restrOpen U U.isOpen
    let hk : p∈k.source := ⟨hp,hu⟩
    sphereChartFactor k p hk=sphereChartFactor c p hp := by
  let k := c.restrOpen U U.isOpen
  have hk : p∈k.source := ⟨hp,hu⟩
  change euclideanPointRead (c p)
      ((chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) k p hk coeff 2).hom
        (sphereLocalGenerator p))=euclideanPointRead (c p)
      ((chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
        (sphereLocalGenerator p))
  exact congrArg (fun (m : PunctureH2 {p} ⟶ EuclideanPointH2 (c p))=>
    euclideanPointRead (c p) (m (sphereLocalGenerator p)))
    (sphere_chart_homology_restrOpen c U p hp hu)

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.sphere_chart_homology_restrOpen
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.sphere_chart_factor_restrOpen
