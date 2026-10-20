import SublevelCollarExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment RegularLevelTransport DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  (C : ProductCollar g a b hab) (I : CompactLevelIsotopy (level g b))

/-- The actual old product is explicitly based at the LITERAL upper level,
through its proved reference-level homeomorphism. -/
def upperCollarRealization (q : level g b×times a b) : SublevelSpace g b :=
  ⟨(C.homeo ((upperReference C).symm q.1,q.2)).val,
    (C.homeo ((upperReference C).symm q.1,q.2)).property.2⟩

theorem continuous_upperCollarRealization : Continuous (upperCollarRealization C) :=
  (continuous_subtype_val.comp (C.homeo.continuous.comp
    (((upperReference C).symm.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _

/-- Genuine support is the image of ORIGINAL K times the ENTIRE closed band. -/
def sublevelSupport : Set (SublevelSpace g b) :=
  upperCollarRealization C '' (I.support×ˢ(univ : Set (times a b)))

theorem sublevelSupport_compact : IsCompact (sublevelSupport C I) := by
  let _ : CompactSpace (times a b) := isCompact_iff_compactSpace.mp (isCompact_Icc (a:=a) (b:=b))
  exact (I.compact_support.prod isCompact_univ).image (continuous_upperCollarRealization C)

variable {C} (E : CollarAttachment g a b hab C)

/-- Outside the ACTUAL compact image, the original sublevel map is identity. -/
theorem sublevelExtension_stationary (z : SublevelSpace g b) (hz : z∉sublevelSupport C I) :
    sublevelExtension E I z=z := by
  obtain ⟨w,rfl⟩ := E.homeo.surjective z
  obtain ⟨r,rfl⟩ := Quot.exists_rep w
  cases r with
  | inl q=>
    have hx : upperReference C q.1∉I.support := by
      intro h
      apply hz
      refine ⟨(upperReference C q.1,q.2),⟨h,mem_univ _⟩,?_⟩
      apply Subtype.ext
      change (C.homeo ((upperReference C).symm (upperReference C q.1),q.2)).val=
        (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val
      rw [Homeomorph.symm_apply_apply,E.collar_value]
    have hq : collarIsotopyHomeomorph C I q=q := by
      apply Prod.ext
      · change (upperReference C).symm (I.maps (collarTime q.2.val) (upperReference C q.1))=q.1
        rw [I.stationary _ _ hx,Homeomorph.symm_apply_apply]
      · rfl
    change sublevelExtension E I (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q))=_
    rw [sublevelExtension_source,collarSourceHomeomorph_collar,hq]
    rfl
  | inr x=>exact sublevelExtension_lower E I x

theorem sublevelExtension_inverse_stationary (z : SublevelSpace g b) (hz : z∉sublevelSupport C I) :
    (sublevelExtension E I).symm z=z := by
  apply (sublevelExtension E I).injective
  rw [Homeomorph.apply_symm_apply,sublevelExtension_stationary I E z hz]

/-- Both directions fix the ENTIRE old lower sublevel. -/
theorem sublevelExtension_inverse_fixed_below (z : SublevelSpace g b) (hz : g z.val≤a) :
    (sublevelExtension E I).symm z=z := by
  apply (sublevelExtension E I).injective
  rw [Homeomorph.apply_symm_apply,sublevelExtension_fixed_below E I z hz]

/-- Both directions preserve the SAME original function, at EVERY point. -/
theorem sublevelExtension_inverse_value (z : SublevelSpace g b) :
    g ((sublevelExtension E I).symm z).val=g z.val := by
  have h := sublevelExtension_value E I ((sublevelExtension E I).symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

end Poincare4D.ActualLevelIsotopySlabExtension
