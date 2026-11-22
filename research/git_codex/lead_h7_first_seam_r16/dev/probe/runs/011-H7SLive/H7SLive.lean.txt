import H7SSeam
import H2R5PortReductions

/-! Specialization of the same first-pair adapter to the BlueprintCore port of
the H456 gate. The old and R5-port chunk systems store the same types of
marked triads and products under different structure names. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.Live

open Section10Skeleton Section10H6 ProperCobordism OriginalCountableMorseDecomposition
open H2R5 (BlueprintCore)
open H2R5Port H2R5PortBridge
open H456.PortH6 (ActionR4 CertifiedChunksR4)

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem continuationAt {S : H2R5PortH6.ChunkSystem U} (L : H2R5PortH6.Itinerary S)
    (i j : ℕ) : PairContinuation (S.product i) (L.base i) (L.stop i) (L.base j) (L.start j) :=
  L.continuation i j

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

/-- The R5-port statement uses the same ownership field, with the initial removal
simplified using the accepted H456 initial law. -/
theorem firstSeamAdapterR4 {F : ActionR4 I} (Cc : CertifiedChunksR4 F)
    (owner : ∀ (x : W U),
      x ∈ (B.raw.z 0).carrier ∪ F.removed 1 →
      x ∈ closure ((B.raw.z 1).carrier \ F.removed 1) ∪ F.removed 2 →
      x ∉ (B.raw.z 0).side ∩ (B.raw.z 1).side →
      x ∈ (Cc.chunk 0).triad.upper ∧ x ∈ (Cc.chunk 1).triad.lower)
    (base : C((Cc.system.Z 0).lower, P)) (stop : C((Cc.system.Z 0).lower, unitInterval))
    (D : Set (Cc.system.Z 1).lower) (other : C(D, P × unitInterval))
    (paste : LowerPastingInput (Cc.system.product 0) base stop D other) :
    H2R5PortH6.FaceIncidence (Cc.system.Z 0) (Cc.system.Z 1) ∧
    ∃ (baseLast : C((Cc.system.Z 1).lower, P)) (startLast : C((Cc.system.Z 1).lower, unitInterval)),
      (∀ z : D, (baseLast z.val, startLast z.val) = other z) ∧
      PairContinuation (Cc.system.product 0) base stop baseLast startLast := by
  have h₀ : (Cc.chunk 0).triad.carrier = (B.raw.z 0).carrier ∪ F.removed 1 := by
    rw [(Cc.chunk 0).exchange, exchangedCarrier, F.removed_zero, F.added_eq_successor,
      sdiff_empty, (B.raw.z 0).compact.isClosed.closure_eq]
    rfl
  have h₁ : (Cc.chunk 1).triad.carrier =
      closure ((B.raw.z 1).carrier \ F.removed 1) ∪ F.removed 2 := by
    rw [(Cc.chunk 1).exchange, exchangedCarrier, F.added_eq_successor]
    rfl
  have hfaces : (Cc.chunk 0).triad.carrier ∩ (Cc.chunk 1).triad.carrier =
      ((Cc.chunk 0).triad.upper ∩ (Cc.chunk 1).triad.lower) ∪
        ((Cc.chunk 0).triad.side ∩ (Cc.chunk 1).triad.side) := by
    apply directed_overlap_of_owners
    intro x hx₀ hx₁ hs
    apply owner x (h₀ ▸ hx₀) (h₁ ▸ hx₁)
    intro hraw
    exact hs ⟨(Cc.chunk 0).side_eq ▸ hraw.1, (Cc.chunk 1).side_eq ▸ hraw.2⟩
  refine ⟨?_, continuationPasting_holds (Cc.system.product 0) base stop D other paste⟩
  intro x hx
  change x ∈ (Cc.chunk 0).triad.carrier ∩ (Cc.chunk 1).triad.carrier at hx
  rw [hfaces] at hx
  exact hx.elim (fun h => Or.inl (Or.inl h)) Or.inr

end Poincare4D.H7S.Live
