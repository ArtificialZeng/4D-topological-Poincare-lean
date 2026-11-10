import ConeMapTarget

/-!
# The cone of a quotient (proof)

Proof of the frozen `coneMapTarget`: `G` is the lift of `(z, t) ↦ mk (g z, t)` to the quotient `Cone Z₀`; it is
continuous because `mk` is a quotient map, and the fibre law is `Cone.mk_eq_mk` on both sides.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ConeMap

open Set Topology
open Poincare4D.BingShrinking (Cone closedStar coneSetoid ConeRel)

section

variable {Z₀ Z : Type} (g : Z₀ → Z)

/-- The induced map of the cones. -/
def coneMap : Cone Z₀ → Cone Z :=
  Quotient.lift (fun p : Z₀ × ℝ => Cone.mk (g p.1, p.2)) (by
    rintro p p' (h | ⟨hp, hp'⟩)
    · rw [h]
    · exact Cone.mk_eq_mk_of_nonpos hp hp')

theorem coneMap_mk (z : Z₀) (t : ℝ) : coneMap g (Cone.mk (z, t)) = Cone.mk (g z, t) := rfl

theorem continuous_coneMap [TopologicalSpace Z₀] [TopologicalSpace Z] (hg : Continuous g) :
    Continuous (coneMap g) := by
  rw [Cone.isQuotientMap_mk.continuous_iff]
  exact Cone.continuous_mk.comp ((hg.comp continuous_fst).prodMk continuous_snd)

theorem surjective_coneMap (hg : Function.Surjective g) : Function.Surjective (coneMap g) := by
  intro w
  induction w using Cone.ind with
  | h p =>
    obtain ⟨z, hz⟩ := hg p.1
    exact ⟨Cone.mk (z, p.2), by rw [coneMap_mk, hz]⟩

theorem coneMap_eq_iff (z z' : Z₀) (t t' : ℝ) :
    coneMap g (Cone.mk (z, t)) = coneMap g (Cone.mk (z', t')) ↔ (g z = g z' ∧ t = t') ∨ (t ≤ 0 ∧ t' ≤ 0) := by
  rw [coneMap_mk, coneMap_mk, Cone.mk_eq_mk]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr h

theorem coneMap_image_closedStar (hg : Function.Surjective g) (q : Z → ℝ) :
    coneMap g '' closedStar (fun z => q (g z)) = closedStar q := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(g p.1, p.2), hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ := hg p.1
    have hp' : p.2 ≤ q p.1 := hp
    refine ⟨Cone.mk (z, p.2), ⟨(z, p.2), ?_, rfl⟩, ?_⟩
    · show p.2 ≤ q (g z)
      rw [hz]
      exact hp'
    · rw [coneMap_mk, hz]

end

/-- **The cone of a quotient.** -/
theorem coneMap_holds : coneMapTarget := by
  intro Z₀ Z _ _ g hg hgs
  exact ⟨coneMap g, continuous_coneMap g hg, surjective_coneMap g hgs, coneMap_mk g, coneMap_eq_iff g,
    coneMap_image_closedStar g hgs⟩

end Poincare4D.ConeMap
