import I5XSideInvariants
import H1I2LocalNeat

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Component noncompactness is equivalent under the smaller-to-larger
inclusion when it identifies components and the change is bounded. -/
theorem noncompactComponents_iff_of_compact_change {Z : Type} [TopologicalSpace Z]
    {A C K : Set Z} [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace C]
    (h : A ⊆ C) (hA : IsClosed A) (hC : IsClosed C) (hK : IsCompact K) (hchange : C \ A ⊆ K)
    (hs : ∀ c : C, ∃ a : A, Joined (inc A C h a) c)
    (hi : ∀ a b : A, Joined (inc A C h a) (inc A C h b) → Joined a b) :
    (∀ a : A, ¬ IsCompact (connectedComponent a)) ↔
      (∀ c : C, ¬ IsCompact (connectedComponent c)) := by
  let f := inc A C h
  have hpre (a : A) : f ⁻¹' connectedComponent (f a) = connectedComponent a := by
    ext x
    rw [mem_preimage, ← pathComponent_eq_connectedComponent, ← pathComponent_eq_connectedComponent]
    exact ⟨hi a x, fun hp => hp.map f.continuous⟩
  constructor
  · intro hInv c hc
    obtain ⟨a, ha⟩ := hs c
    have he := (connectedComponent_eq_iff_joined (f a) c).mpr ha
    rw [← he] at hc
    have hf : IsClosedEmbedding f :=
      IsClosedEmbedding.inclusion h (hA.preimage continuous_subtype_val)
    exact hInv a (hpre a ▸ hf.isCompact_preimage hc)
  · intro hInv a ha
    apply hInv (f a)
    have hc : IsCompact ((Subtype.val : C → Z) ⁻¹' K) :=
      hC.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    apply ((ha.image f.continuous).union hc).of_isClosed_subset isClosed_connectedComponent
    intro z hz
    by_cases hzA : z.val ∈ A
    · left
      let x : A := ⟨z.val, hzA⟩
      have hx : f x = z := Subtype.ext rfl
      have hx' : x ∈ f ⁻¹' connectedComponent (f a) := by
        change f x ∈ connectedComponent (f a)
        rwa [hx]
      rw [hpre a] at hx'
      exact ⟨x, hx', hx⟩
    · exact Or.inr (hchange ⟨z.property, hzA⟩)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem inv123TradeTarget_holds : inv123TradeTarget U := by
  intro n B X hB N mode M Res hp hInv
  obtain ⟨h2, h3⟩ := inv23_of_tailTradePi1 M Res hp (hInv.2.1 (by decide))
    (hInv.2.2.1 (by decide))
  refine ⟨?_, h2, h3⟩
  letI := H1I2.neat_locallyPathConnected N
  letI := H1I2.neat_locallyPathConnected Res.neat
  have inside₁ : Res.tail \ X ⊆ closure B := by
    intro w hw
    apply subset_closure
    apply fun hO : w ∈ M.support => (M.within hO).1
    by_contra hO
    exact hw.2 (Set.ext_iff.mp Res.outside w |>.mp ⟨hw.1, hO⟩).1
  have inside₂ : X \ Res.tail ⊆ closure B := by
    intro w hw
    apply subset_closure
    apply fun hO : w ∈ M.support => (M.within hO).1
    by_contra hO
    exact hw.2 (Set.ext_iff.mp Res.outside w |>.mpr ⟨hw.1, hO⟩).1
  cases mode with
  | attach =>
    obtain ⟨h, hs⟩ := hp
    exact (noncompactComponents_iff_of_compact_change h (neat_isClosed N) Res.closed
      hB inside₁ hs.1 hs.2.1).mp (hInv.1 (by decide))
  | subtract =>
    obtain ⟨h, hs⟩ := hp
    exact (noncompactComponents_iff_of_compact_change h Res.closed (neat_isClosed N)
      hB inside₂ hs.1 hs.2.1).mpr (hInv.1 (by decide))

end Poincare4D.H1.Handle.I5X
