import QuotientChartTarget

/-!
# A restriction of an embedding to a complement is an open map if its image is open (Mathlib level)

`weakOpenAwayTarget`, proposed in the placement contract revision 2 (`HANDOFF.md`, "Leaf lemmas for a weak prover").
-/

set_option autoImplicit false

namespace Poincare4D.WeakOpenAway

open Set Topology

def weakOpenAwayTarget : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (B : Set X),
    IsEmbedding e → IsOpen (e '' Bᶜ) →
      IsOpenMap (fun x : ↥Bᶜ => e x.val)

theorem weakOpenAway_holds : weakOpenAwayTarget := by
  intro X Y _ _ e B he hopen
  have hf : IsEmbedding (fun x : ↥Bᶜ => e x.val) :=
    he.comp Topology.IsEmbedding.subtypeVal
  have hr : Set.range (fun x : ↥Bᶜ => e x.val) = e '' Bᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have ho : IsOpenEmbedding (fun x : ↥Bᶜ => e x.val) :=
    ⟨hf, by rw [hr]; exact hopen⟩
  exact ho.isOpenMap

end Poincare4D.WeakOpenAway

#print axioms Poincare4D.WeakOpenAway.weakOpenAway_holds
