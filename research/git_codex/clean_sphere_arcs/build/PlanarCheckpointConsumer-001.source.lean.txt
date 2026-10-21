import PlanarCleanArc

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.CleanSphereArcs
universe u

theorem planarRawConsumer : planarCleanArcTarget := planarCleanArcTarget_holds

/-- The exact chart edge used by the genuine punctured-sphere consumer:
transport the produced planar arc, not an assumed source arc. -/
theorem homeomorph_planar_arc {Y : Type u} [TopologicalSpace Y]
    (e : Y ≃ₜ Plane) (F : Set Y) (hF : F.Finite)
    (a b : Y) (hab : a ≠ b) (ha : a ∉ F) (hb : b ∉ F) :
    ∃ γ : C(unitInterval,Y), Injective γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ t, γ t ∉ F := by
  have ha' : e a ∉ e '' F := by rintro ⟨z,hz,he⟩; exact ha (e.injective he ▸ hz)
  have hb' : e b ∉ e '' F := by rintro ⟨z,hz,he⟩; exact hb (e.injective he ▸ hz)
  obtain ⟨_,γ,_,hinj,hzero,hone,havoid⟩ := planarRawConsumer (e '' F) (hF.image e)
    (e a) (e b) (fun h => hab (e.injective h)) ha' hb'
  let δ : C(unitInterval,Y) := (e.symm : C(Plane,Y)).comp γ
  refine ⟨δ,e.symm.injective.comp hinj,?_,?_,?_⟩
  · change e.symm (γ 0) = a
    rw [hzero,e.symm_apply_apply]
  · change e.symm (γ 1) = b
    rw [hone,e.symm_apply_apply]
  · intro t ht
    exact havoid t ⟨δ t,ht,e.apply_symm_apply (γ t)⟩

end Poincare4D.CleanSphereArcs
