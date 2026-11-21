import H7SFrameR3
import H345H6R2

/-! Suspect #4: `H7S.ItineraryRemainder` + `flipEven = true` forces `(S.Z i).upper ⊆ range bottom`
for every even `i`. This clashes with `H2FData`'s even orientation (`upperEnd = topFace`) and,
via `ExchangedChunkR4.side_chart_eq`, refutes `H67Leaves A.source` whenever ANY even pre-exchange
chunk `(A.blueprint.raw.z i)` has a side-upper point outside `range bottom`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H7SReviewR3

open Section10Skeleton Section10H6 ProperCobordism H7S
open OriginalCountableMorseDecomposition H456.PortH6

section Generic
variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

/-- On `flowSystem S` (`flipEven = true`), `ItineraryRemainder` forces every even chunk's
raw `upper` face into the physical bottom `range (bottom U)`. -/
theorem even_upper_subset_bottom_of_itineraryRemainder (S : ChunkSystem U)
    (M : LowerMarks (flowSystem S)) (stop : Stops (flowSystem S))
    (h : ItineraryRemainder (flowSystem S) M stop)
    {i : ℕ} (hi : i % 2 = 0) :
    (S.Z i).upper ⊆ range (bottom (U : Set P)) := by
  intro x hx
  have hflip : flipped flipEven i := by simp [flipped, flipEven, hi]
  have hxlow : x ∈ ((flowSystem S).Z i).lower := by
    simpa [flowSystem, orientSystem, orientedTriad, hflip, flipTriad] using hx
  let y : ((flowSystem S).Z i).lower := ⟨x, hxlow⟩
  have hstart : startOf M i y = 0 := h.first_start i y hi
  have hbot : y.val = bottom (U : Set P) (baseOf M i y) :=
    (h.physical_root i y (baseOf M i y)).mpr ⟨rfl, hstart⟩
  exact ⟨baseOf M i y, hbot.symm⟩

/-- Consequently, `SeamPastingLeaf S inc` is FALSE whenever any even chunk has a point in
`(S.Z i).upper` outside `range (bottom U)` (e.g. on `topFace` or an interior frontier). -/
theorem not_seamPastingLeaf_of_even_upper_off_bottom (S : ChunkSystem U)
    (inc : ExchangedSeamIncidence S.Z) {i : ℕ} (hi : i % 2 = 0)
    {x : W U} (hxU : x ∈ (S.Z i).upper) (hxB : x ∉ range (bottom (U : Set P))) :
    ¬ SeamPastingLeaf S inc := by
  rintro ⟨D, rem⟩
  exact hxB (even_upper_subset_bottom_of_itineraryRemainder S
    (chosenSeamReads S inc D).mark D.stop rem hi hxU)

/-- In particular, any point of `(S.Z i).upper ∩ range (top U)` for even `i` refutes `SeamPastingLeaf`. -/
theorem not_seamPastingLeaf_of_even_upper_meets_top (S : ChunkSystem U)
    (inc : ExchangedSeamIncidence S.Z) {i : ℕ} (hi : i % 2 = 0)
    {x : W U} (hxU : x ∈ (S.Z i).upper) (hxT : x ∈ range (top (U : Set P))) :
    ¬ SeamPastingLeaf S inc := by
  refine not_seamPastingLeaf_of_even_upper_off_bottom S inc hi hxU ?_
  rintro ⟨p, hp⟩
  obtain ⟨u, hu⟩ := hxT
  have hEq : bottom (U : Set P) p = top (U : Set P) u := hp.trans hu.symm
  have hsnd := congrArg (fun w : W U => (w.val.2 : ℝ)) hEq
  change (0 : ℝ) = 1 at hsnd
  norm_num at hsnd

end Generic

section Anchored
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- On an anchored H56 witness, `ExchangedChunkR4.side_chart_eq` transfers any side-upper point
of `(A.blueprint.raw.z i)` directly to `(C i).triad.upper`. -/
theorem side_upper_transferred_to_exchanged (A : AnchoredH56 seed)
    (C : ExchangeFamily A.source) (i : ℕ) {x : W U}
    (hS : x ∈ (A.blueprint.raw.z i).side) (hU : x ∈ (A.blueprint.raw.z i).upper) :
    x ∈ (exchangedTriads C i).upper := by
  have hS' : x ∈ (C i).triad.side := (C i).side_eq.symm ▸ hS
  have hcoord := (C i).side_chart_eq ⟨x, hS'⟩ hS
  have h1_old : ((A.blueprint.raw.z i).side_chart ⟨x, hS⟩).2 = 1 :=
    ((A.blueprint.raw.z i).side_upper ⟨x, hS⟩).mp hU
  have h1_new : ((C i).triad.side_chart ⟨x, hS'⟩).2 = 1 := by
    have h2 := congrArg Prod.snd hcoord
    exact h2.trans h1_old
  exact ((C i).triad.side_upper ⟨x, hS'⟩).mpr h1_new

/-- Live-port refutation: if ANY even pre-exchange chunk `(A.blueprint.raw.z i)` has a single
side-upper edge point outside `range (bottom U)` (for instance on `topFace U`, matching
`H2FData`'s `upperEnd` for even `i`), then `H67Leaves A.source` is UNSATISFIABLE. -/
theorem not_h67Leaves_of_even_preChunk_side_upper_off_bottom (A : AnchoredH56 seed)
    {i : ℕ} (hi : i % 2 = 0) {x : W U}
    (hS : x ∈ (A.blueprint.raw.z i).side) (hU : x ∈ (A.blueprint.raw.z i).upper)
    (hxB : x ∉ range (bottom (U : Set P))) :
    ¬ H67Leaves A.source := by
  rintro ⟨C, inc, cover, finite, traj⟩
  obtain ⟨p, hsp⟩ := traj (localProducts_of_source C)
  have hxU' : x ∈ ((exchangeSystem C p cover finite).Z i).upper :=
    side_upper_transferred_to_exchanged A C i hS hU
  exact not_seamPastingLeaf_of_even_upper_off_bottom
    (exchangeSystem C p cover finite) inc hi hxU' hxB hsp

end Anchored
end Poincare4D.H7SReviewR3

namespace Poincare4D.H7S.R3

open Section10Skeleton Section10H6 ProperCobordism H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

theorem even_raw_lower_subset_bottom (S : ChunkSystem U)
    (M : LowerMarks (flowSystem S)) (stop : Stops (flowSystem S))
    (h : ItineraryRemainder (flowSystem S) M stop) {i : ℕ} (hi : i % 2 = 0) :
    (S.Z i).lower ⊆ range (bottom (U : Set P)) := by
  intro x hx
  let y : ((flowSystem S).Z i).lower := ⟨x, by
    change x ∈ (orientedTriad flipEven i (S.Z i)).lower
    simpa [orientedTriad, even_unflipped i hi] using hx⟩
  exact ⟨baseOf M i y, ((h.physical_root i y (baseOf M i y)).mpr
    ⟨rfl, h.first_start i y hi⟩).symm⟩

open OriginalCountableMorseDecomposition H2R5 H3

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Φ : FlowExportR3 B} {Pk : PackageR3 B Φ} {H : H345.R2.H4Read Pk}

/-- On the same literal exchanged family, the preserved side endpoints now
require the even raw lower side to lie in the physical bottom. -/
theorem even_preChunk_side_lower_subset_bottom (F : H345.R2.Action Pk H)
    (C : ExchangeFamily F.source) (inc : ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C)
    (traj : ProductTrajectoryLeaf C inc cover finite) {i : ℕ} (hi : i % 2 = 0) :
    (B.core.raw.z i).side ∩ (B.core.raw.z i).lower ⊆ range (bottom (U : Set P)) := by
  rintro x ⟨hs, hl⟩
  obtain ⟨p, D, rem⟩ := traj (localProducts_of_source C)
  let S := exchangeSystem C p cover finite
  have hS : x ∈ (C i).triad.side := (C i).side_eq.symm ▸ hs
  have bc : ((B.core.raw.z i).side_chart ⟨x, hs⟩).2 = 0 :=
    ((B.core.raw.z i).side_lower ⟨x, hs⟩).mp hl
  have ec : ((C i).triad.side_chart ⟨x, hS⟩).2 = 0 :=
    (congrArg Prod.snd ((C i).side_chart_eq ⟨x, hS⟩ hs)).trans bc
  exact even_raw_lower_subset_bottom S (chosenSeamReads S inc D).mark D.stop rem hi
    (((C i).triad.side_lower ⟨x, hS⟩).mpr ec)

end Poincare4D.H7S.R3
