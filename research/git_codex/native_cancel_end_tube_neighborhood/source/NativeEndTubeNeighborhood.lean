import NativeEndTubeNeighborhoodTarget

noncomputable section
set_option autoImplicit false
universe u
open Set Topology
namespace Poincare4D.NativeCancelEndTubeNeighborhood

/-- Compact time projection is closed. Its open complement contains the
invariant set and avoids A for the ENTIRE real compact time interval.
No separation assumption on X is needed. -/
theorem compactTimeAvoidanceTarget_holds : compactTimeAvoidanceTarget.{u} := by
  intro X _ Φ A S hA hdisj hinv L _hL
  let T := ↥(Icc (-L) L : Set ℝ)
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (-L) L : Set ℝ))
  let B : Set (T × X) := {p | Φ (p.1 : ℝ) p.2 ∈ A}
  have hc : Continuous (fun p : T × X => ((p.1 : ℝ),p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hB : IsClosed B := hA.preimage (Φ.cont'.comp hc)
  have hproj : IsClosed (Prod.snd '' B) := isClosedMap_snd_of_compactSpace _ hB
  refine ⟨(Prod.snd '' B)ᶜ,hproj.isOpen_compl,?_,?_⟩
  · rintro x hx ⟨⟨t,y⟩,hy,hxy⟩
    change y=x at hxy
    subst y
    have hxS : Φ (t:ℝ) x∈S := hinv (t:ℝ) hx
    exact Set.disjoint_left.mp hdisj hxS hy
  · intro y hy t ht hAy
    exact hy ⟨(⟨t,ht⟩,y),hAy,rfl⟩

/-- Expanded raw consumer, generic enough to instantiate at the original
capped W and its invariant physical-end set. -/
theorem compact_time_orbit_avoidance
    (X : Type u) [TopologicalSpace X] (Φ : Flow ℝ X) (A S : Set X)
    (hA : IsClosed A) (hdisj : Disjoint S A)
    (hinv : ∀ t : ℝ, MapsTo (Φ t) S S) (L : ℝ) (hL : 0≤L) :
    ∃ O : Set X, IsOpen O ∧ S⊆O ∧
      ∀ y∈O, ∀ t∈Icc (-L) L, Φ t y∉A :=
  compactTimeAvoidanceTarget_holds X Φ A S hA hdisj hinv L hL

end Poincare4D.NativeCancelEndTubeNeighborhood
