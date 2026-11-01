import SphereChartLocalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

/-- Real subtype inclusion from an actual isolated source neighbourhood into the COMPLETE fibre pair. -/
def fibrePatchHomologyMap (F : C(Sphere,Sphere)) (y : Sphere) (p : sphereFibre F y)
    (U : Opens Sphere) (hpu : p.val∈U)
    (honly : ∀ z∈U,F z=y → z=p.val) :
    relativeHomology (TopCat.of U) ({(⟨p.val,hpu⟩ : U)}ᶜ : Set U) coeff 2 ⟶
      PunctureH2 (sphereFibre F y) :=
  relativeHomologyMap coeff (X:=TopCat.of U) (Y:=sphereTop)
    (s:=({(⟨p.val,hpu⟩ : U)}ᶜ : Set U)) (t:=(sphereFibre F y)ᶜ)
    (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Sphere)))
    (fun z hz he=>hz (Subtype.ext (honly z z.property he))) 2

/-- Actual neighbourhood localization equals the canonical full finite-puncture inclusion.
The other fibre points are genuinely excluded; no Euclidean/global extension is assumed. -/
theorem fibrePatchHomologyMap_eq_inclusion (F : C(Sphere,Sphere)) (y : Sphere)
    (hZ : (sphereFibre F y).Finite) (p : sphereFibre F y)
    (U : Opens Sphere) (hpu : p.val∈U) (honly : ∀ z∈U,F z=y → z=p.val) :
    fibrePatchHomologyMap F y p U hpu honly=
      (puncturedNeighborhoodHomologyIso sphereTop U p.val hpu coeff U.isOpen 2).hom ≫
        finitePunctureHomologyInclusion sphereTop (sphereFibre F y) coeff hZ 2 p := by
  apply (cancel_mono (finitePunctureHomologyIso sphereTop (sphereFibre F y) coeff hZ 2).hom).mp
  apply Pi.hom_ext
  intro q
  simp only [Category.assoc]
  erw [finitePunctureHomologyIso_hom_π]
  by_cases hpq : p=q
  · subst q
    rw [finitePunctureHomologyInclusion_projection_self,Category.comp_id]
    erw [fibrePatchHomologyMap,finitePunctureProjection,← relativeHomologyMap_comp,
      puncturedNeighborhoodHomologyIso_hom]
    rfl
  · rw [finitePunctureHomologyInclusion_projection_ne _ _ _ _ _ _ _ hpq,comp_zero]
    erw [fibrePatchHomologyMap,finitePunctureProjection,← relativeHomologyMap_comp]
    apply relativeHomologyMap_eq_zero_of_range_subset
    rintro x ⟨z,rfl⟩ he
    change z.val=q.val at he
    have hqp : q.val=p.val :=
      he.symm.trans (honly z z.property (he.symm ▸ q.property))
    exact hpq (Subtype.ext hqp.symm)

/-- From the actual finite complete fibre, construct a genuine open inside BOTH given charts. -/
theorem exists_actual_isolating_chart_open (F : C(Sphere,Sphere)) (y : Sphere)
    (hZ : (sphereFibre F y).Finite) (p : sphereFibre F y)
    (c d : OpenPartialHomeomorph Sphere E) (hpc : p.val∈c.source) (hyd : y∈d.source) :
    ∃ (U : Opens Sphere) (_hpu : p.val∈U),
      (U:Set Sphere) ⊆ c.source ∧ MapsTo F U d.source ∧
        (∀ z∈U,F z=y ↔ z=p.val) := by
  let U : Opens Sphere := ⟨c.source ∩ F ⁻¹' d.source ∩ (sphereFibre F y \ {p.val})ᶜ,
    (c.open_source.inter (d.open_source.preimage F.continuous)).inter
      hZ.sdiff.isClosed.isOpen_compl⟩
  have hpF : F p.val=y := p.property
  have hpu : p.val∈U := ⟨⟨hpc,by change F p.val∈d.source; rw [hpF]; exact hyd⟩,
    fun h=>h.2 rfl⟩
  refine ⟨U,hpu,fun _ hz=>hz.1.1,fun _ hz=>hz.1.2,?_⟩
  intro z hz
  constructor
  · intro hzy
    by_contra hne
    exact hz.2 ⟨hzy,hne⟩
  · intro he
    exact he ▸ hpF

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.fibrePatchHomologyMap_eq_inclusion
#print axioms Poincare4D.ActualSphereChartLocalIndex.exists_actual_isolating_chart_open
