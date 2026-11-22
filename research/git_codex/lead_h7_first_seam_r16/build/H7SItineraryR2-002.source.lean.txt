import H7SAllSeams

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6 ProperCobordism
open OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Physical-end, reachability, side and injectivity data left by the seam adapter. -/
structure ItineraryRemainder (S : ChunkSystem U) (M : LowerMarks S) (stop : Stops S) : Prop where
  window : ∀ i y, startOf M i y < stop i y
  first_start : ∀ i y, i % 2 = 0 → startOf M i y = 0
  last_stop : ∀ i y, i % 2 ≠ 0 → stop i y = 1
  physical_root : ∀ i (y : (S.Z i).lower) (p : P), y.val = bottom (U : Set P) p ↔
    baseOf M i y = p ∧ startOf M i y = 0
  bottom_cover : ∀ p : P, ∃ i, bottom (U : Set P) p ∈ (S.Z i).lower
  forward : ∀ i (y : (S.Z i).lower), stop i y < 1 →
    ∃ j, ((S.product i).e.symm (y, 1)).val ∈ (S.Z j).lower
  backward : ∀ j (y : (S.Z j).lower), 0 < startOf M j y → ∃ i, y.val ∈ (S.Z i).upper
  side_agree : NormalizedSideAgreement S M stop
  unique : ∀ i j (x : (S.Z i).carrier) (y : (S.Z j).carrier),
    S.mark (baseOf M) (startOf M) stop i x = S.mark (baseOf M) (startOf M) stop j y →
      x.val = y.val

def itineraryOfSeams {S : ChunkSystem U} {D : SeamPastingInput S}
    (A : AllSeamReads S D) (h : ItineraryRemainder S A.mark D.stop) : Itinerary S where
  base := baseOf A.mark
  start := startOf A.mark
  stop := D.stop
  window := h.window
  rooted i y p := (h.physical_root i y p).mp
  start_zero i y hzero := (h.physical_root i y (baseOf A.mark i y)).mpr ⟨rfl, hzero⟩
  two_legs i y := by
    by_cases he : i % 2 = 0
    · exact Or.inl (h.first_start i y he)
    · exact Or.inr (h.last_stop i y he)
  bottom_cover := h.bottom_cover
  forward := h.forward
  backward := h.backward
  continuation := A.continuation h.side_agree
  faces := A.faces
  side_agree := h.side_agree
  unique := h.unique

section Actual

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}

theorem tailLower_even (n : ℕ) (h : n % 2 = 0) :
    H2R5.tailLower E.raw n =
      {x : E.raw.tail n | x.val ∈ frontier (E.raw.tail n) ∪
        (E.raw.tail n ∩ range (bottom (U : Set P)))} := by
  simp [H2R5.tailLower, h]

theorem tailLower_odd (n : ℕ) (h : n % 2 = 1) :
    H2R5.tailLower E.raw n =
      {x : E.raw.tail n | x.val ∈ frontier (E.raw.tail n) ∪
        (E.raw.tail n ∩ range (top (U : Set P)))} := by
  simp [H2R5.tailLower, h]

section Legacy

open Section10SkeletonR3 Section10RequestBridge
variable {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

theorem h7_of_orientedItinerary (Cc : CertifiedChunks I)
    (L : Itinerary (Cc.orientedSystem flipEven)) : H7TargetR3 R := by
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  obtain ⟨D, -⟩ := chunkTrajectoryBridgeTarget_holds (Cc.orientedSystem flipEven) L
  exact ⟨D⟩

end Legacy

section Live

open H2R5 (BlueprintCore)
open H2R5Port H2R5PortBridge H456.PortH6
variable {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M} {F : ActionR4 I}

theorem liveAllSeamReads (Cc : CertifiedChunksR4 F)
    (h : ExchangedSeamIncidence (fun i => (Cc.chunk i).triad))
    (D : SeamPastingInput (Cc.orientedSystem flipEven)) :
    Nonempty (AllSeamReads (Cc.orientedSystem flipEven) D) :=
  allSeamsAdapter_holds (liveRawSystem Cc) h D

theorem liveH7_of_orientedItinerary (Cc : CertifiedChunksR4 F)
    (L : Itinerary (Cc.orientedSystem flipEven)) : H7TargetR3 R := by
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  obtain ⟨D, -⟩ := chunkTrajectoryBridgeTarget_holds (Cc.orientedSystem flipEven) L
  exact ⟨D⟩

end Live
end Actual

end Poincare4D.H7S
