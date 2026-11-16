import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Connected.PathConnected
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v w
/-- Finite closed-cover gluing does not require interiors of the pieces to cover. -/
theorem glue_finite_closed {Z : Type u} {T : Type v}
    [TopologicalSpace Z] [TopologicalSpace T] {ι : Type w} [Finite ι]
    (C : ι → Set Z) (hC : ∀ i, IsClosed (C i)) (hcover : ⋃ i, C i = univ)
    (φ : ∀ i, C(C i, T))
    (hφ : ∀ i j z (hi : z ∈ C i) (hj : z ∈ C j), φ i ⟨z,hi⟩ = φ j ⟨z,hj⟩) :
    ∃ f : C(Z,T), ∀ i (z : C i), f z.val = φ i z := by
  let f : Z → T := Set.liftCover C (fun i => φ i) hφ hcover
  have heq (i : ι) (z : C i) : f z.val = φ i z := Set.liftCover_coe _
  have hf : Continuous f := (locallyFinite_of_finite C).continuous hcover hC (fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (φ i).continuous.congr (fun z => (heq i z).symm))
  exact ⟨⟨f,hf⟩, heq⟩

/-- A compact Hausdorff path-image can be sent continuously along another path
with the same prescribed endpoints, even if the first path is not injective. -/
theorem exists_endpoint_map {Z : Type u} {T : Type v}
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace T]
    {K : Set Z} (hK : IsCompact K) (a b : K) (hab : a ≠ b)
    {p q : T} (γ : Path p q) :
    ∃ f : C(K,T), f a = p ∧ f b = q ∧ range f ⊆ range γ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg0, hg1, hgb⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({a} : Set K))
    (isClosed_singleton : IsClosed ({b} : Set K)) (disjoint_singleton.mpr hab)
  let τ : C(K,unitInterval) := ⟨fun z => ⟨g z, hgb z⟩, g.continuous.subtype_mk _⟩
  refine ⟨γ.toContinuousMap.comp τ, ?_, ?_, ?_⟩
  · have hta : τ a = 0 := Subtype.ext (hg0 (by simp))
    change γ (τ a) = p
    rw [hta]
    exact γ.source
  · have htb : τ b = 1 := Subtype.ext (hg1 (by simp))
    change γ (τ b) = q
    rw [htb]
    exact γ.target
  · rintro z ⟨x, rfl⟩
    exact ⟨τ x, rfl⟩
end Poincare4D.H1.Handle.H1I2
