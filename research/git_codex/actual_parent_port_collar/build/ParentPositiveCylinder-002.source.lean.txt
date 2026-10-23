import ParentPortCollarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualReembeddingContract
open ActualKinkyBlockMappingCylinder
variable {n : ℕ}

/-- Equality to a positive-height original ray retains BOTH original parameters. -/
theorem blockRay_eq_of_positive (sign : Fin n → Bool)
    (p q : PositiveBoundary sign × I) (hq : 0<(q.2:ℝ))
    (h : blockRay sign p=blockRay sign q) : p=q := by
  let e := (blockPresentation sign).realization
  have he : mappingCylinderProduct (blockProjection sign) p=
      mappingCylinderProduct (blockProjection sign) q := e.injective h
  have ht : p.2=q.2 := congrArg (mappingCylinderHeight (blockProjection sign)) he
  have hp : 0<(p.2:ℝ) := ht ▸ hq
  obtain ⟨u,_,hu⟩ := blockRay_positive sign p.1 p.2
    (fun hz=>by rw [hz] at hp; exact (lt_irrefl _ hp))
  obtain ⟨v,_,hv⟩ := blockRay_positive sign q.1 q.2
    (fun hz=>by rw [hz] at hq; exact (lt_irrefl _ hq))
  have hpos := positiveRay_injective sign (hu.trans (h.trans hv.symm))
  have hfirst : p.1=q.1 := congrArg (fun z : PositiveBoundary sign × ActualPlumbingMappingCylinder.PositiveTime => z.1) hpos
  exact Prod.ext hfirst ht

/-- The actual original MC has open positive product strips, even though its
entire product map need not be an embedding at the collapsed height zero. -/
theorem isOpen_blockRay_upper_image (sign : Fin n → Bool)
    (U : Set (PositiveBoundary sign)) (hU : IsOpen U) (r : ℝ) (hr : 0≤r) :
    IsOpen (blockRay sign '' {p | p.1∈U ∧ r<(p.2:ℝ)}) := by
  let f := blockProjection sign
  let e := (blockPresentation sign).realization
  let P : Set (PositiveBoundary sign × I) := {p | p.1∈U ∧ r<(p.2:ℝ)}
  have hP : IsOpen P := (hU.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  have hpre : adjunctionMk (fun a : PositiveBoundary sign=>(a,(0:I))) f ⁻¹'
      (mappingCylinderProduct f '' P)=Sum.inl '' P := by
    ext w
    cases w with
    | inl p =>
      constructor
      · rintro ⟨q,hq,hqp⟩
        have hh : blockRay sign q=blockRay sign p := congrArg e hqp
        have hpq := blockRay_eq_of_positive sign p q (hr.trans_lt hq.2) hh.symm
        exact ⟨q,hq,congrArg Sum.inl hpq.symm⟩
      · rintro ⟨q,hq,hqp⟩
        have hpq : q=p := Sum.inl.inj hqp
        subst q
        exact ⟨p,hq,rfl⟩
    | inr x =>
      constructor
      · rintro ⟨q,hq,hqx⟩
        have hz := ((mappingCylinder_product_eq_original_iff f q x).mp hqx).1
        have hpos := hr.trans_lt hq.2
        rw [hz] at hpos
        exact (lt_irrefl _ hpos).elim
      · rintro ⟨_,_,h⟩
        cases h
  have hmc : IsOpen (mappingCylinderProduct f '' P) := by
    apply (isQuotientMap_adjunctionMk (fun a : PositiveBoundary sign=>(a,(0:I))) f).isOpen_preimage.mp
    rw [hpre]
    exact isOpenMap_inl _ hP
  have him : blockRay sign '' P=e '' (mappingCylinderProduct f '' P) := by
    ext x
    constructor
    · rintro ⟨p,hp,hpx⟩
      exact ⟨mappingCylinderProduct f p,⟨p,hp,rfl⟩,hpx⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,hpx⟩
      exact ⟨p,hp,hpx⟩
  change IsOpen (blockRay sign '' P)
  rw [him]
  exact e.isOpenMap _ hmc

#print axioms isOpen_blockRay_upper_image
end Poincare4D.ActualParentPortCollar
