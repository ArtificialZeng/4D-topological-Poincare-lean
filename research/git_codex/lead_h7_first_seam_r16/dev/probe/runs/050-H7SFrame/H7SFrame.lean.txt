import H7SLeaves

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6
open OriginalCountableMorseDecomposition H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem localProducts_of_source {Q : H67Source U} (C : ExchangeFamily Q) :
    LocalProductsLeaf C :=
  ⟨fun i => (Q.products i (C i)).some⟩

/-- A cover witness on a nonempty ambient space rules out an all-empty
family. The contract still admits a finite support among the natural indices. -/
theorem noEmptyFamily_with_cover {Q : H67Source U} (C : ExchangeFamily Q) (x : W U)
    (empty : ∀ i, (exchangedTriads C i).carrier = ∅) : ¬ AmbientCoverLeaf C := by
  intro cover
  obtain ⟨i, hi⟩ := cover x
  rw [empty i] at hi
  exact hi

/-- Off-side intersections of same-parity distinct chunks violate the named
incidence leaf, even if the two carriers happen to be identical. -/
theorem noSameParityOffSide {Q : H67Source U} {C : ExchangeFamily Q}
    (inc : ExchangeIncidenceLeaf C) {i j : ℕ} (distinct : i ≠ j) (parity : i % 2 = j % 2)
    {x : W U} (hi : x ∈ (exchangedTriads C i).carrier) (hj : x ∈ (exchangedTriads C j).carrier)
    (offSide : x ∉ (exchangedTriads C i).side ∩ (exchangedTriads C j).side) : False :=
  (inc i j x distinct hi hj offSide).1 parity

variable [T2Space P]

/-- Having the accepted local products makes the compatibility leaf exactly a
request for one simultaneously usable product family and its itinerary data. -/
theorem productTrajectory_iff {Q : H67Source U} (C : ExchangeFamily Q)
    (inc : ExchangeIncidenceLeaf C) (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C) :
    ProductTrajectoryLeaf C inc cover finite ↔
      ∃ p : ProductFamily C, SeamPastingLeaf (exchangeSystem C p cover finite) inc :=
  ⟨fun h => h (localProducts_of_source C), fun h _ => h⟩

theorem itinerary_of_leaves {Q : H67Source U} (h : H67Leaves Q) :
    ∃ (C : ExchangeFamily Q) (p : ProductFamily C)
      (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C),
      ExchangeIncidenceLeaf C ∧ Nonempty (Itinerary (flowSystem (exchangeSystem C p cover finite))) := by
  obtain ⟨C, inc, cover, finite, traj⟩ := h
  obtain ⟨p, D, rem⟩ := traj (localProducts_of_source C)
  let S := exchangeSystem C p cover finite
  exact ⟨C, p, cover, finite, inc, ⟨itineraryOfSeams (chosenSeamReads S inc D) rem⟩⟩

section Actual

open H2R5Port H456.PortH6
variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {seed : OriginalRealization U}

theorem liveCertifiedIncidence_of_exchange (A : AnchoredH56 seed) (C : ExchangeFamily A.source)
    (inc : ExchangeIncidenceLeaf C) (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C) :
    LiveCertifiedIncidenceLeaf A :=
  ⟨⟨C, (localProducts_of_source C).some, cover, finite⟩, inc⟩

theorem liveAssembly_of_leaves (A : AnchoredH56 seed) (h : H67Leaves A.source) :
    ∃ Cc : CertifiedChunksR4 A.live,
      ExchangedSeamIncidence (fun i => (Cc.chunk i).triad) ∧
      Nonempty (Itinerary (Cc.orientedSystem flipEven)) := by
  obtain ⟨C, p, cover, finite, inc, hL⟩ := itinerary_of_leaves h
  exact ⟨⟨C, p, cover, finite⟩, inc, hL⟩

/-- H6–H7 at the single anchored realization selected by the earlier H1 step. -/
theorem h7Target_of_leaves (A : AnchoredH56 seed) :
    H67Leaves A.source → H7TargetR3 (anchoredOriginalRealization seed) := by
  intro h
  obtain ⟨Cc, _, ⟨L⟩⟩ := liveAssembly_of_leaves A h
  exact liveH7_of_orientedItinerary Cc L

theorem h7Target_of_anchoredLeaf (h : AnchoredH67Leaf seed) :
    H7TargetR3 (anchoredOriginalRealization seed) := by
  obtain ⟨A, h⟩ := h
  exact h7Target_of_leaves A h

end Actual
end Poincare4D.H7S
