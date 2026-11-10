import QuotientChartTarget

/-!
# Charts through a closed quotient map (proof)

Proof of the frozen `quotientChartTarget`. An open subset `O` of `U` is saturated (the fibres through `U` are
singletons), so `q '' O` is the complement of the closed set `q '' Oᶜ` (`q` is closed: compact source, Hausdorff
target). The chart is `Set.InjOn.toPartialEquiv` with `OpenPartialHomeomorph.ofContinuousOpenRestrict`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.QuotientChart

open Set

/-- The image of an open set of singleton fibres is open. -/
theorem isOpen_image_of_singleton_fibres {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space Y] {q : X → Y} (hq : Continuous q) (hsurj : Function.Surjective q) {O : Set X} (hO : IsOpen O)
    (hfib : ∀ x ∈ O, ∀ x' : X, q x' = q x → x' = x) : IsOpen (q '' O) := by
  have hcl : IsClosed (q '' Oᶜ) := hq.isClosedMap _ hO.isClosed_compl
  have heq : q '' O = (q '' Oᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
      exact hx' (by rw [hfib x hx x' hxx']; exact hx)
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      by_contra hx
      exact hy ⟨x, fun hxO => hx ⟨x, hxO, rfl⟩, rfl⟩
  rw [heq]
  exact hcl.isOpen_compl

/-- **Charts through a closed quotient map.** -/
theorem quotientChart_holds : quotientChartTarget := by
  intro X Y _ _ _ _ q hq hsurj U hU hfib
  rcases isEmpty_or_nonempty X with hX | hX
  · have hY : IsEmpty Y := ⟨fun y => hX.false (hsurj y).choose⟩
    refine ⟨(Homeomorph.empty (X := X) (Y := Y)).toOpenPartialHomeomorph, ?_, ?_, fun x => (hX.false x).elim⟩
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  · have hinj : InjOn q U := fun x hx y _ hxy => (hfib x hx y hxy.symm).symm
    let e : PartialEquiv X Y := hinj.toPartialEquiv q U
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e hq.continuousOn ?_ hU, rfl, rfl, fun _ => rfl⟩
    intro W hW
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
    have himg : (e.source.domRestrict e) '' (Subtype.val ⁻¹' O) = q '' (O ∩ U) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, hxO, rfl⟩
        exact ⟨x, ⟨hxO, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxO, hxU⟩, rfl⟩
        exact ⟨⟨x, hxU⟩, hxO, rfl⟩
    rw [himg]
    exact isOpen_image_of_singleton_fibres hq hsurj (hO.inter hU) fun x hx => hfib x hx.2

end Poincare4D.QuotientChart
