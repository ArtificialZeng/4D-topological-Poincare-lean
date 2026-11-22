import OneChunkReductions
import H456H6

/-! Frozen first-seam statements. Freedman (1982), pp. 443–444, Diagram 10.6 and Specs 0–2;
p. 451, following the products on the exchanged chunks. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10SkeletonR3 Section10H6 ProperCobordism
open OriginalCountableMorseDecomposition Section10RequestBridge

section Reads

variable {P : Type} [TopologicalSpace P] {U : Opens P} {A B : RelTriad U}

/-- The portion of the original successor lower face met by the original predecessor upper
face. Its elements already carry the two memberships of one ambient point. -/
def Incoming (A B : RelTriad U) : Set B.lower := {z | z.val ∈ A.upper}

/-- Read the predecessor's own product along the endpoint on the same ambient point. -/
def firstRead (p : TriadProduct A) : C(Incoming A B, A.lower) :=
  ⟨fun z => (p.e ⟨z.val.val, A.upper_in z.property⟩).1,
    continuous_fst.comp (p.e.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))⟩

/-- Combined base and endpoint clock transported from the predecessor. -/
def incomingMark (p : TriadProduct A) (base : C(A.lower, P))
    (stop : C(A.lower, unitInterval)) : C(Incoming A B, P × unitInterval) :=
  (base.comp (firstRead p)).prodMk (stop.comp (firstRead p))

/-- Exactly the two equations of `Itinerary.continuation`, at the chosen pair. -/
def PairContinuation (p : TriadProduct A) (baseFirst : C(A.lower, P))
    (stopFirst : C(A.lower, unitInterval)) (baseLast : C(B.lower, P))
    (startLast : C(B.lower, unitInterval)) : Prop :=
  ∀ (x : W U) (hi : x ∈ A.upper) (hj : x ∈ B.lower),
    baseLast ⟨x, hj⟩ = baseFirst (p.e ⟨x, A.upper_in hi⟩).1 ∧
    startLast ⟨x, hj⟩ = stopFirst (p.e ⟨x, A.upper_in hi⟩).1

/-- The first seam and another closed piece cover the successor lower face. The other
piece's own data must agree with the transported mark at their common points. -/
def LowerPastingInput (p : TriadProduct A) (base : C(A.lower, P))
    (stop : C(A.lower, unitInterval)) (D : Set B.lower) (other : C(D, P × unitInterval)) :
    Prop :=
  IsClosed D ∧ Incoming A B ∪ D = univ ∧
    ∀ (z : B.lower) (h : z ∈ Incoming A B) (hd : z ∈ D),
      other ⟨z, hd⟩ = incomingMark p base stop ⟨z, h⟩

/-- The two closed pieces assemble to continuous last-leg data. The conclusion
retains the supplied mark on the second piece and fills the actual continuation field. -/
def ContinuationPastingTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P} {A B : RelTriad U}
    (p : TriadProduct A) (base : C(A.lower, P)) (stop : C(A.lower, unitInterval))
    (D : Set B.lower) (other : C(D, P × unitInterval)),
    LowerPastingInput p base stop D other →
    ∃ (baseLast : C(B.lower, P)) (startLast : C(B.lower, unitInterval)),
      (∀ z : D, (baseLast z.val, startLast z.val) = other z) ∧
      PairContinuation p base stop baseLast startLast

end Reads

section Actual

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

/-- Proposed first-pair exchange geometry field. The successor removal and the next
addition refer to the same action. At a common point of those carrier formulas outside
the shared original sides, Diagram 10.6 must identify both actual face owners.
Compare OneChunkTarget.lean:28,160 and OneChunkReductions.lean:23. -/
def FirstExchangeOwnership (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1) : Prop :=
  ∀ (x : W U),
    x ∈ closure ((B.raw.z 0).carrier \ I.removed 0) ∪ I.removed 1 →
    x ∈ closure ((B.raw.z 1).carrier \ I.removed 1) ∪ I.removed 2 →
    x ∉ (B.raw.z 0).side ∩ (B.raw.z 1).side →
    x ∈ C₀.triad.upper ∧ x ∈ C₁.triad.lower

/-- Directed first-pair incidence, with both original side owners in the side case. -/
def FirstExchangeIncidenceTarget (I : WhitneyActionR3 (N.toLegacy X) H M) : Prop :=
  ∀ (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1),
    FirstExchangeOwnership C₀ C₁ →
    C₀.triad.carrier ∩ C₁.triad.carrier =
      (C₀.triad.upper ∩ C₁.triad.lower) ∪ (C₀.triad.side ∩ C₁.triad.side)

/-- First-pair consumer on the original certified family. The products and all face
reads are exactly those of `Cc.system`; a candidate itinerary is not an input. -/
def FirstSeamAdapterTarget (I : WhitneyActionR3 (N.toLegacy X) H M) : Prop :=
  ∀ (Cc : CertifiedChunks I),
    FirstExchangeOwnership (Cc.chunk 0) (Cc.chunk 1) →
    ∀ (base : C((Cc.system.Z 0).lower, P)) (stop : C((Cc.system.Z 0).lower, unitInterval))
      (D : Set (Cc.system.Z 1).lower) (other : C(D, P × unitInterval)),
      LowerPastingInput (Cc.system.product 0) base stop D other →
      FaceIncidence (Cc.system.Z 0) (Cc.system.Z 1) ∧
      ∃ (baseLast : C((Cc.system.Z 1).lower, P))
        (startLast : C((Cc.system.Z 1).lower, unitInterval)),
        (∀ z : D, (baseLast z.val, startLast z.val) = other z) ∧
        ∀ (x : W U) (hi : x ∈ (Cc.system.Z 0).upper) (hj : x ∈ (Cc.system.Z 1).lower),
          baseLast ⟨x, hj⟩ = base ((Cc.system.product 0).e ⟨x, (Cc.system.Z 0).upper_in hi⟩).1 ∧
          startLast ⟨x, hj⟩ = stop ((Cc.system.product 0).e ⟨x, (Cc.system.Z 0).upper_in hi⟩).1

end Actual
end Poincare4D.H7S
