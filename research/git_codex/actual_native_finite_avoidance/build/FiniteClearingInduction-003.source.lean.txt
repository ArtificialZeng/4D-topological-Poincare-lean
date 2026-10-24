import NativeFiniteAvoidanceRaw

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualNativeFiniteAvoidance
open Set

/-- Actual isotopies with one common compact support and a fixed physical boundary. -/
def Controlled {X : Type u} [TopologicalSpace X] (U B : Set X)
    (H : ℝ → X ≃ₜ X) : Prop :=
  Continuous (fun p : ℝ × X => H p.1 p.2) ∧
  Continuous (fun p : ℝ × X => (H p.1).symm p.2) ∧
  H 0 = Homeomorph.refl X ∧ (∀ t, 1 ≤ t → H t = H 1) ∧
  ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
    (∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x) ∧
    (∀ t x, x ∈ B → H t x = x ∧ (H t).symm x = x)

theorem controlled_refl {X : Type u} [TopologicalSpace X] (U B : Set X) :
    Controlled U B (fun _ => Homeomorph.refl X) := by
  exact ⟨continuous_snd,continuous_snd,rfl,fun _ _ => rfl,
    ∅,isCompact_empty,empty_subset _,fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem controlled_trans {X : Type u} [TopologicalSpace X] {U B : Set X}
    {H G : ℝ → X ≃ₜ X} (hH : Controlled U B H) (hG : Controlled U B G) :
    Controlled U B (fun t => (H t).trans (G t)) := by
  obtain ⟨hHc,hHi,hH0,hHt,K,hK,hKU,hKfix,hBfix⟩ := hH
  obtain ⟨hGc,hGi,hG0,hGt,L,hL,hLU,hLfix,hBfix'⟩ := hG
  refine ⟨hGc.comp (continuous_fst.prodMk hHc), hHi.comp (continuous_fst.prodMk hGi),
    ?_,?_,K ∪ L,hK.union hL,union_subset hKU hLU,?_,?_⟩
  · change (H 0).trans (G 0) = Homeomorph.refl X
    rw [hH0,hG0]
    rfl
  · intro t ht
    change (H t).trans (G t) = (H 1).trans (G 1)
    rw [hHt t ht,hGt t ht]
  · intro t x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxL : x ∉ L := fun h => hx (Or.inr h)
    constructor
    · change G t (H t x) = x
      rw [(hKfix t x hxK).1,(hLfix t x hxL).1]
    · change (H t).symm ((G t).symm x) = x
      rw [(hLfix t x hxL).2,(hKfix t x hxK).2]
  · intro t x hx
    constructor
    · change G t (H t x) = x
      rw [(hBfix t x hx).1,(hBfix' t x hx).1]
    · change (H t).symm ((G t).symm x) = x
      rw [(hBfix' t x hx).2,(hBfix t x hx).2]

/-- Finite actual operations preserving a compact processed target set compose.
The final original theorem supplies `step` from the original target-core producer. -/
theorem finite_clearing {X : Type u} [TopologicalSpace X]
    {ι : Type v} [DecidableEq ι] (U boundary : Set X)
    (Q : Set X → Prop) (C : ι → Set X) (hC : ∀ j, IsCompact (C j))
    (step : ∀ j A T, Q A → IsCompact T → Disjoint A T →
      ∃ H : ℝ → X ≃ₜ X, Controlled U boundary H ∧ Q (H 1 '' A) ∧
        Disjoint (H 1 '' A) T ∧ Disjoint (H 1 '' A) (C j)) :
    ∀ (S : Finset ι) (A T : Set X), Q A → IsCompact T → Disjoint A T →
      ∃ H : ℝ → X ≃ₜ X, Controlled U boundary H ∧ Q (H 1 '' A) ∧
        Disjoint (H 1 '' A) T ∧ ∀ j ∈ S, Disjoint (H 1 '' A) (C j) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro A T hQ hT hAT
    refine ⟨fun _ => Homeomorph.refl X,controlled_refl U boundary,?_,?_,?_⟩
    · simpa using hQ
    · simpa using hAT
    · intro j hj
      simp at hj
  | @insert j S hj ih =>
    intro A T hQ hT hAT
    obtain ⟨L,hL,hQL,hLT,hLC⟩ := step j A T hQ hT hAT
    obtain ⟨G,hG,hQG,hGTC,hGS⟩ := ih (L 1 '' A) (T ∪ C j) hQL
      (hT.union (hC j)) (disjoint_union_right.mpr ⟨hLT,hLC⟩)
    have himage : (L 1).trans (G 1) '' A = G 1 '' (L 1 '' A) := by
      rw [Set.image_image]
      rfl
    refine ⟨fun t => (L t).trans (G t),controlled_trans hL hG,?_,?_,?_⟩
    · rw [himage]
      exact hQG
    · rw [himage]
      exact (disjoint_union_right.mp hGTC).1
    · intro l hl
      rw [himage]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact (disjoint_union_right.mp hGTC).2
      · exact hGS l hl

end Poincare4D.ActualNativeFiniteAvoidance
