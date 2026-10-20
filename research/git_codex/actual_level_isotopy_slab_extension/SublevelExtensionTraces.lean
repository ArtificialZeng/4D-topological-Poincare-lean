import SublevelExtensionSupport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment RegularLevelTransport DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  {C : ProductCollar g a b hab} (E : CollarAttachment g a b hab C)
  (I : CompactLevelIsotopy (level g b)) (Q : Set X)

/-- Physical trace preservation uses BOTH genuine product-end formulas and
the true upper-level isotopy property. No original points are relabeled. -/
theorem collarIsotopy_preserves_trace
    (hQ : ∀q,(C.homeo q).val∈Q↔q.1.val∈Q)
    (hI : ∀τ x,(I.maps τ x).val∈Q↔x.val∈Q) (q : collar g a b) :
    (C.homeo (collarIsotopyHomeomorph C I q)).val∈Q↔(C.homeo q).val∈Q := by
  have href (x : level g a) : (upperReference C x).val∈Q↔x.val∈Q := hQ (x,⟨b,hab,le_rfl⟩)
  rw [hQ,hQ]
  change ((upperReference C).symm
    (I.maps (collarTime q.2.val) (upperReference C q.1))).val∈Q↔q.1.val∈Q
  calc
    _ ↔ (I.maps (collarTime q.2.val) (upperReference C q.1)).val∈Q := by
      simpa only [Homeomorph.apply_symm_apply] using
        (href ((upperReference C).symm (I.maps (collarTime q.2.val) (upperReference C q.1)))).symm
    _ ↔ (upperReference C q.1).val∈Q := hI _ _
    _ ↔ q.1.val∈Q := href q.1

/-- BOTH actual end membership equivalences hold at every old sublevel point
when instantiated with the two original physical end sets. -/
theorem sublevelExtension_trace_iff
    (hQ : ∀q,(C.homeo q).val∈Q↔q.1.val∈Q)
    (hI : ∀τ x,(I.maps τ x).val∈Q↔x.val∈Q) (z : SublevelSpace g b) :
    (sublevelExtension E I z).val∈Q↔z.val∈Q := by
  obtain ⟨w,rfl⟩ := E.homeo.surjective z
  obtain ⟨r,rfl⟩ := Quot.exists_rep w
  cases r with
  | inl q=>
    change (sublevelExtension E I (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q))).val∈Q↔
      (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val∈Q
    rw [sublevelExtension_collar,E.collar_value]
    exact collarIsotopy_preserves_trace I Q hQ hI q
  | inr x=>
    change (sublevelExtension E I (E.homeo (adjunctionLower (attaching g a) x))).val∈Q↔
      (E.homeo (adjunctionLower (attaching g a) x)).val∈Q
    rw [sublevelExtension_lower]

end Poincare4D.ActualLevelIsotopySlabExtension
