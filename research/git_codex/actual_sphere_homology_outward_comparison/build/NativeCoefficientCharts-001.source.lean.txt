import NativeCoefficientCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology

theorem integer_iso_square_inverse {C : Type*} [Category C] {A B D E : C}
    (i : A ≅ B) (j : D ≅ E) (u : A ⟶ D) (v : B ⟶ E)
    (h : i.hom ≫ v=u ≫ j.hom) : i.inv ≫ u=v ≫ j.inv := by
  rw [Iso.inv_comp_eq,←Category.assoc,h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Coefficient transport preserves the ENTIRE original local chart isomorphism. -/
theorem integer_chart_homology_naturality (X Y : TopCat.{0}) [T1Space X] [T1Space Y]
    (c : OpenPartialHomeomorph X Y) (p : X) (hp : p∈c.source) (n : ℕ) :
    (chartLocalHomologyIso (X:=X) (Y:=Y) c p hp coeff n).hom ≫
      (integerRelativeIso Y ({c p}ᶜ : Set Y) n).hom =
    (integerRelativeIso X ({p}ᶜ : Set X) n).hom ≫
      (integralLocalHomologyOpenPartialHomeomorphIso n c p hp).hom := by
  let Is := puncturedNeighborhoodHomologyIso X c.source p hp coeff c.open_source n
  let It := puncturedNeighborhoodHomologyIso Y c.target (c p) (c.map_source hp) coeff c.open_target n
  let Cs := chartSourceTargetHomologyIso (X:=X) (Y:=Y) c p hp coeff n
  let Js := integralLocalHomologyNeighborhoodIso n p c.source c.open_source hp
  let Jt := integralLocalHomologyNeighborhoodIso n (c p) c.target c.open_target (c.map_source hp)
  let Ks := integralLocalHomologyHomeomorphIso n c.toHomeomorphSourceTarget (⟨p,hp⟩ : c.source)
  let qX := (integerRelativeIso X ({p}ᶜ : Set X) n).hom
  let qY := (integerRelativeIso Y ({c p}ᶜ : Set Y) n).hom
  let qS := (integerRelativeIso (TopCat.of c.source) ({(⟨p,hp⟩ : c.source)}ᶜ : Set c.source) n).hom
  let qT := (integerRelativeIso (TopCat.of c.target)
    ({(⟨c p,c.map_source hp⟩ : c.target)}ᶜ : Set c.target) n).hom
  have hs : Is.hom ≫ qX=qS ≫ Js.hom := by
    have h := integer_relative_homology_naturality (X:=TopCat.of c.source) (Y:=X)
      (A:=({(⟨p,hp⟩ : c.source)}ᶜ : Set c.source)) (B:=({p}ᶜ : Set X))
      (TopCat.ofHom (singularSubspaceInclusion c.source))
      (puncturedNeighborhood_mapsTo X c.source p hp) n
    exact h
  have ht : It.hom ≫ qY=qT ≫ Jt.hom := by
    have h := integer_relative_homology_naturality (X:=TopCat.of c.target) (Y:=Y)
      (A:=({(⟨c p,c.map_source hp⟩ : c.target)}ᶜ : Set c.target)) (B:=({c p}ᶜ : Set Y))
      (TopCat.ofHom (singularSubspaceInclusion c.target))
      (puncturedNeighborhood_mapsTo Y c.target (c p) (c.map_source hp)) n
    exact h
  have hc : Cs.hom ≫ qT=qS ≫ Ks.hom := by
    have h := integer_relative_homology_naturality (X:=TopCat.of c.source) (Y:=TopCat.of c.target)
      (A:=({(⟨p,hp⟩ : c.source)}ᶜ : Set c.source))
      (B:=({(⟨c p,c.map_source hp⟩ : c.target)}ᶜ : Set c.target))
      (TopCat.ofHom ⟨c.toHomeomorphSourceTarget,c.toHomeomorphSourceTarget.continuous⟩)
      (fun z hz=>(chart_puncture_iff c p hp z).mp hz) n
    exact h
  have hsi : Is.inv ≫ qS=qX ≫ Js.inv := integer_iso_square_inverse Is Js qS qX hs
  change (Is.inv ≫ Cs.hom ≫ It.hom) ≫ qY=qX ≫ (Js.inv ≫ Ks.hom ≫ Jt.hom)
  calc
    _ = Is.inv ≫ Cs.hom ≫ (It.hom ≫ qY) := by simp only [Category.assoc]
    _ = Is.inv ≫ Cs.hom ≫ (qT ≫ Jt.hom) := congrArg (fun z=>Is.inv ≫ Cs.hom ≫ z) ht
    _ = Is.inv ≫ (Cs.hom ≫ qT) ≫ Jt.hom := by simp only [Category.assoc]
    _ = Is.inv ≫ (qS ≫ Ks.hom) ≫ Jt.hom := congrArg (fun z=>Is.inv ≫ z ≫ Jt.hom) hc
    _ = (Is.inv ≫ qS) ≫ Ks.hom ≫ Jt.hom := by simp only [Category.assoc]
    _ = (qX ≫ Js.inv) ≫ Ks.hom ≫ Jt.hom := congrArg (fun z=>z ≫ Ks.hom ≫ Jt.hom) hsi
    _ = _ := by simp only [Category.assoc]

/-- All original coefficient and chart comparisons are conclusions, not new success inputs. -/
theorem nativeHomologyCoefficientTarget_holds : nativeHomologyCoefficientTarget :=
  ⟨integer_projection_homology,fun _ _ _ _ f hf n=>integer_relative_homology_naturality f hf n,
    integer_chart_homology_naturality⟩

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.integer_chart_homology_naturality
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.nativeHomologyCoefficientTarget_holds
