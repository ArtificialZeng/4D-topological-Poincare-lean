import Poincare4D.RelativeSphereShrinking

/-!
# Removing a protected closed set from the actual approximants

Agreement over a target set, together with surjectivity of the original map,
also protects the complete preimage of that set. The relative sphere
approximants therefore restrict to actual complement homeomorphisms. In the
singleton case these are punctured-sphere homeomorphisms, with approximation
measured in the original sphere metric. No Euclidean-metric estimate or Casson
handle quotient construction is inferred from this restriction.
-/

noncomputable section

namespace Poincare4D

open Set Metric Topology

/-- Surjectivity prevents extra points from entering a protected target set
under an actual homeomorphism that agrees on its complete original preimage. -/
theorem preimage_eq_of_homeomorph_eqOn_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Function.Surjective f) (e : X ≃ₜ Y) (C : Set Y)
    (hfix : ∀ x, f x ∈ C → e x = f x) : e ⁻¹' C = f ⁻¹' C := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hf (e x)
    have hzC : f z ∈ C := hz.symm ▸ hx
    have hez : e z = e x := (hfix z hzC).trans hz
    have hzx : z = x := e.injective hez
    change f x ∈ C
    simpa only [hzx] using hzC
  · intro hx
    change e x ∈ C
    rw [hfix x hx]
    exact hx

/-- Restrict an actual homeomorphism after identifying the whole protected
preimage. This retains the actual underlying map of the homeomorphism. -/
def homeomorph_compl_of_preimage_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (e : X ≃ₜ Y) (C : Set Y) (hpre : e ⁻¹' C = f ⁻¹' C) :
    ((f ⁻¹' C)ᶜ : Set X) ≃ₜ (Cᶜ : Set Y) :=
  e.subtype (fun x => by
    change x ∉ f ⁻¹' C ↔ x ∉ e ⁻¹' C
    rw [hpre])

/-- The constructed relative sphere approximants give actual homeomorphisms
of the complements, with the same sphere-metric approximation bound. -/
theorem exists_homeomorph_complements_approximating_flat_singularValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfs : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f))
    {C : Set DiagramSphere} (hC : IsClosed C) (hregular : Disjoint C (SingularValues f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ((f ⁻¹' C)ᶜ : Set DiagramSphere) ≃ₜ (Cᶜ : Set DiagramSphere),
      ∀ x, dist (f x.1) (e x).1 < ε := by
  obtain ⟨e, hclose, hfix⟩ :=
    exists_homeomorph_approximating_flat_singularValues_fixing_closed
      f hf hfs hflat hND hC hregular hε
  have hpre := preimage_eq_of_homeomorph_eqOn_preimage f hfs e C hfix
  exact ⟨homeomorph_compl_of_preimage_eq f e C hpre, fun x => hclose x.1⟩

/-- Fixing a singleton fiber gives actual punctured-sphere approximants.
The singleton-fiber equality is an explicit input, not constructed from an
unrelated homotopy equivalence or an assumed Casson handle standardness. -/
theorem exists_homeomorph_punctures_approximating_flat_singularValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfs : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f))
    (p q : DiagramSphere) (hfiber : f ⁻¹' {q} = {p})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ({p}ᶜ : Set DiagramSphere) ≃ₜ ({q}ᶜ : Set DiagramSphere),
      ∀ x, dist (f x.1) (e x).1 < ε := by
  have hregular : Disjoint ({q} : Set DiagramSphere) (SingularValues f) := by
    apply disjoint_left.mpr
    rintro a ha ⟨x, x', hne, hx, hx'⟩
    have haq : a = q := ha
    have hxp : x = p := by
      have hm : x ∈ f ⁻¹' {q} := hx.trans haq
      rwa [hfiber] at hm
    have hxp' : x' = p := by
      have hm : x' ∈ f ⁻¹' {q} := hx'.trans haq
      rwa [hfiber] at hm
    exact hne (hxp.trans hxp'.symm)
  obtain ⟨e, he⟩ := exists_homeomorph_complements_approximating_flat_singularValues
    f hf hfs hflat hND (C := {q}) isClosed_singleton hregular hε
  let a : ({p}ᶜ : Set DiagramSphere) ≃ₜ ((f ⁻¹' {q})ᶜ : Set DiagramSphere) :=
    Homeomorph.setCongr (by rw [hfiber])
  exact ⟨a.trans e, fun x => he (a x)⟩

end Poincare4D
