import CollarIsotopyAutomorphism

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment RegularLevelTransport DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  {C : ProductCollar g a b hab} (E : CollarAttachment g a b hab C)
  (I : CompactLevelIsotopy (level g b))

/-- Actual self-homeomorphism of the ORIGINAL sublevel, transported through
its proved complete lower-face collar adjunction, not a redefined sublevel. -/
def sublevelExtension : SublevelSpace g b≃ₜSublevelSpace g b :=
  E.homeo.symm.trans ((collarSourceHomeomorph C I).trans E.homeo)

theorem sublevelExtension_source (z : source g a b hab) :
    sublevelExtension E I (E.homeo z)=E.homeo (collarSourceHomeomorph C I z) := by
  change E.homeo (collarSourceHomeomorph C I (E.homeo.symm (E.homeo z)))=_
  rw [Homeomorph.symm_apply_apply]

theorem sublevelExtension_lower (x : SublevelSpace g a) :
    sublevelExtension E I (E.homeo (adjunctionLower (attaching g a) x))=
      E.homeo (adjunctionLower (attaching g a) x) := by
  rw [sublevelExtension_source,collarSourceHomeomorph_lower]

/-- Exact WHOLE collar point formula in the ORIGINAL original-g realization. -/
theorem sublevelExtension_collar (q : collar g a b) :
    (sublevelExtension E I (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q))).val=
      (C.homeo (collarIsotopyHomeomorph C I q)).val := by
  rw [sublevelExtension_source,collarSourceHomeomorph_collar,E.collar_value]

/-- Every original point below a is fixed, not merely the seam sphere. -/
theorem sublevelExtension_fixed_below (z : SublevelSpace g b) (hz : g z.val≤a) :
    sublevelExtension E I z=z := by
  let x : SublevelSpace g a := ⟨z.val,hz⟩
  have heq : E.homeo (adjunctionLower (attaching g a) x)=z :=
    Subtype.ext (E.lower_value x)
  rw [←heq,sublevelExtension_lower]

/-- Actual g is preserved at EVERY point of the original whole sublevel. -/
theorem sublevelExtension_value (z : SublevelSpace g b) :
    g (sublevelExtension E I z).val=g z.val := by
  obtain ⟨w,rfl⟩ := E.homeo.surjective z
  obtain ⟨r,rfl⟩ := Quot.exists_rep w
  cases r with
  | inl q=>
    change g (sublevelExtension E I (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q))).val=
      g (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val
    rw [sublevelExtension_collar,E.collar_value,C.level_value,C.level_value]
    rfl
  | inr x=>
    change g (sublevelExtension E I (E.homeo (adjunctionLower (attaching g a) x))).val=
      g (E.homeo (adjunctionLower (attaching g a) x)).val
    rw [sublevelExtension_lower]

/-- The literal upper-level inclusion is taken to the SAME actual endpoint,
using the proved reference-to-upper identification, not an arbitrary fiber. -/
theorem sublevelExtension_upper (hlt : a<b) (x : level g b) :
    sublevelExtension E I ⟨x.val,x.property.le⟩=
      ⟨(I.maps 1 x).val,(I.maps 1 x).property.le⟩ := by
  let q : collar g a b := ((upperReference C).symm x,⟨b,hab,le_rfl⟩)
  have hpoint : (C.homeo q).val=x.val := by
    change (upperReference C ((upperReference C).symm x)).val=x.val
    exact congrArg Subtype.val ((upperReference C).apply_symm_apply x)
  have heq : E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)=
      (⟨x.val,x.property.le⟩ : SublevelSpace g b) :=
    Subtype.ext ((E.collar_value q).trans hpoint)
  rw [←heq]
  apply Subtype.ext
  rw [sublevelExtension_collar]
  change (upperReference C ((upperReference C).symm
    (I.maps (collarTime (a:=a) (b:=b) b) (upperReference C ((upperReference C).symm x))))).val=
      (I.maps 1 x).val
  rw [Homeomorph.apply_symm_apply,collarTime_upper hlt,Homeomorph.apply_symm_apply]

end Poincare4D.ActualLevelIsotopySlabExtension
