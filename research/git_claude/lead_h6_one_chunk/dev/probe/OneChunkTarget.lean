import TopChunkTarget
import RequestBridge
import CompactBlockStageCore

/-!
LEAD-CL-H6-CHUNK. FROZEN design statements only. Original theorem INCOMPLETE.

§10 H6 for ONE exchanged chunk of the SAME Whitney action and the SAME N-indexed
request data, its finite iteration, and the H6→H7 trajectory bridge.
Freedman 1982 p.451 (text lines 3889-3904). No existence is asserted here:
`oneChunkExchangeTarget` is an OPEN port whose truth depends on H1-H5 and on the
missing Diagram 10.6 incidence; `oneChunkProductTarget`, `finiteChunksTarget` and
`chunkTrajectoryBridgeTarget` are universally quantified over certified inputs.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open Section10RequestBridge

section System
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Shared-face law for two marked triads of the same `W U`: they meet only in
upper/lower faces or in their sides. Freedman Spec 0 and Spec 2, p.444 lines 3600-3606. -/
def FaceIncidence (A B : RelTriad U) : Prop :=
  A.carrier ∩ B.carrier ⊆ (A.upper ∩ B.lower) ∪ (A.lower ∩ B.upper) ∪ (A.side ∩ B.side)

/-- Side coordinates of a point, read in the ambient `W U` (edge point and time). -/
def sideCoordinate (A : RelTriad U) (x : A.side) : W U × unitInterval :=
  ((A.side_chart x).1.val, (A.side_chart x).2)

/-- Product coordinates of a point, read in the ambient `W U` (lower point and time). -/
def productCoordinate {A : RelTriad U} (p : TriadProduct A) (x : A.carrier) :
    W U × unitInterval := ((p.e x).1.val, (p.e x).2)

/-- Seams of a finite family: face incidence, and equal prescribed coordinates on
every shared part of two sides. -/
structure SharedSeams {n : ℕ} (Z : Fin n → RelTriad U) : Prop where
  faces : ∀ a b, a ≠ b → FaceIncidence (Z a) (Z b)
  sides : ∀ a b (x : W U) (ha : x ∈ (Z a).side) (hb : x ∈ (Z b).side),
    sideCoordinate (Z a) ⟨x,ha⟩ = sideCoordinate (Z b) ⟨x,hb⟩

/-- Countably many certified chunks with their marked products, covering `W U`
locally finitely. The products are DATA here: this record is the antecedent of the
trajectory bridge, never its conclusion. -/
structure ChunkSystem (U : Opens P) where
  Z : ℕ → RelTriad U
  certificate : ∀ i, TopCertificate (Z i)
  product : ∀ i, TriadProduct (Z i)
  cover : ∀ w : W U, ∃ i, w ∈ (Z i).carrier
  locallyFinite : LocallyFinite (fun i => (Z i).carrier)

/-- Affine reparametrization of chunk time `t` onto the window `[a,b]`. -/
def affineTime (a b t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * a + t * b, by
    have ha := a.property; have hb := b.property; have ht := t.property
    constructor
    · nlinarith [ha.1, hb.1, ht.1, ht.2]
    · nlinarith [ha.2, hb.2, ht.1, ht.2]⟩

/-- Normalized mark of a point of chunk `i`: bottom mark of its product line and
its normalized time. A formula in the chunk's OWN product, not a global map. -/
def ChunkSystem.mark (S : ChunkSystem U) (base : ∀ i, C((S.Z i).lower, P))
    (start stop : ∀ i, C((S.Z i).lower, unitInterval)) (i : ℕ) (x : (S.Z i).carrier) :
    P × unitInterval :=
  (base i ((S.product i).e x).1,
    affineTime (start i ((S.product i).e x).1) (stop i ((S.product i).e x).1)
      ((S.product i).e x).2)

/-- Marked itinerary of a chunk system (Freedman p.451 lines 3902-3904: follow the
product structures, never through more than two chunks). `base` is the bottom mark of
each product line, `[start,stop]` its normalized time window.
* `rooted`, `start_zero`: unique bottom marks; a line starts at time zero exactly on
  the physical bottom, at its own point.
* `two_legs`: every chunk line is a first or a last leg, so at most two chunks.
* `bottom_cover`, `forward`, `backward`: complete trajectories.
* `continuation`, `faces`, `side_agree`: shared-face identifications.
* `unique`: distinct points have distinct marks (uniqueness of trajectories). -/
structure Itinerary (S : ChunkSystem U) where
  base : ∀ i, C((S.Z i).lower, P)
  start : ∀ i, C((S.Z i).lower, unitInterval)
  stop : ∀ i, C((S.Z i).lower, unitInterval)
  window : ∀ i y, start i y < stop i y
  rooted : ∀ i (y : (S.Z i).lower) (p : P), y.val = bottom (U : Set P) p →
    base i y = p ∧ start i y = 0
  start_zero : ∀ i (y : (S.Z i).lower), start i y = 0 →
    y.val = bottom (U : Set P) (base i y)
  two_legs : ∀ i y, start i y = 0 ∨ stop i y = 1
  bottom_cover : ∀ p : P, ∃ i, bottom (U : Set P) p ∈ (S.Z i).lower
  forward : ∀ i (y : (S.Z i).lower), stop i y < 1 →
    ∃ j, ((S.product i).e.symm (y,1)).val ∈ (S.Z j).lower
  backward : ∀ j (y : (S.Z j).lower), 0 < start j y → ∃ i, y.val ∈ (S.Z i).upper
  continuation : ∀ i j (x : W U) (hi : x ∈ (S.Z i).upper) (hj : x ∈ (S.Z j).lower),
    base j ⟨x,hj⟩ = base i ((S.product i).e ⟨x,(S.Z i).upper_in hi⟩).1 ∧
    start j ⟨x,hj⟩ = stop i ((S.product i).e ⟨x,(S.Z i).upper_in hi⟩).1
  faces : ∀ i j, i ≠ j → FaceIncidence (S.Z i) (S.Z j)
  side_agree : ∀ i j (x : W U) (hi : x ∈ (S.Z i).side) (hj : x ∈ (S.Z j).side),
    S.mark base start stop i ⟨x,(S.Z i).side_in hi⟩ =
      S.mark base start stop j ⟨x,(S.Z j).side_in hj⟩
  unique : ∀ i j (x : (S.Z i).carrier) (x' : (S.Z j).carrier),
    S.mark base start stop i x = S.mark base start stop j x' → x.val = x'.val

/-- The normalized mark of an itinerary. -/
def Itinerary.mark {S : ChunkSystem U} (L : Itinerary S) (i : ℕ) (x : (S.Z i).carrier) :
    P × unitInterval := S.mark L.base L.start L.stop i x

/-- FROZEN H6→H7 interface. From certified chunk products and a marked itinerary:
compact block charts on the SAME `W U` with target `P × [0,1]`, whose blocks are the
chunk carriers, whose charts are the normalized marks, and which send the physical
bottom to time zero at its own point. Consumed by `CompactBlockStage` and by
`TopChainTerminal.OwnRealizationBlockCharts`. -/
def chunkTrajectoryBridgeTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] {U : Opens P}
    (S : ChunkSystem U) (L : Itinerary S),
    ∃ D : CompactBlockStage.CompactBlockCharts (W U) (P × unitInterval),
      (∀ i, D.B i = (S.Z i).carrier) ∧
      (∀ i (x : W U) (hB : x ∈ D.B i) (hZ : x ∈ (S.Z i).carrier),
        (D.chart i ⟨x,hB⟩ : P × unitInterval) = L.mark i ⟨x,hZ⟩) ∧
      (∀ i (p : P) (hB : bottom (U : Set P) p ∈ D.B i),
        (D.chart i ⟨bottom (U : Set P) p,hB⟩ : P × unitInterval) = (p,0))

end System

section Action
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}

/-- The moved passed descending sphere `k` of X_i: the SAME set as `movedD` in
`WhitneyActionR3.delta`, for the SAME normalization `N` and the SAME `Xmove`. -/
def movedDescending (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ)
    (k : Fin (B.raw.Xhandles i).three) : Set (W U) :=
  (I.Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))

/-- The moved augmented ascending carrier `a`: the SAME set as `movedA` in
`WhitneyActionR3.delta` (honest X ascenders fixed, K components moved by `Bmove`). -/
def movedAscending (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) (a : AIndex T i) :
    Set (W U) :=
  match a with
  | .inl _ => (T.withPostPass X).Xascending i a
  | .inr (.inl _) => (I.Bmove i).map 1 '' (T.withPostPass X).Xascending i a
  | .inr (.inr _) => (I.Bmove (i+1)).map 1 '' (T.withPostPass X).Xascending i a

/-- One exchanged chunk Z_i of THIS action (Freedman p.451 lines 3889-3893), certified
intrinsically as a topological chunk and presented in cancelling position.
* `exchange`: the carrier is R3's exchange formula for THIS action's moved traces of
  the canonical characteristic three-cells of B_i and B_(i+1).
* `side_eq`, `side_chart_eq`: the prescribed side marking of the original chunk z_i.
* `threeIndex`, `twoIndex`, `matching_eq`: the handles are indexed by the original
  three-handles of X_i and by the augmented A collection, matched by THIS `N`.
* `descending_eq`, `ascending_eq`, `kept`: attaching spheres are the moved passed
  descending spheres, honest belt spheres are the original X ascending spheres, and
  each tube-level crossing is centred on the action's delta intersection. -/
structure ExchangedChunk (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) where
  triad : RelTriad U
  certificate : TopCertificate triad
  exchange : triad.carrier =
    exchangedCarrier (B.raw.z i).carrier (I.removed i) (I.added i)
  side_eq : triad.side = (B.raw.z i).side
  side_chart_eq : ∀ (x : triad.side) (hx : x.val ∈ (B.raw.z i).side),
    sideCoordinate triad x = sideCoordinate (B.raw.z i) ⟨x.val,hx⟩
  presentation : CancellingPresentation triad
  threeIndex : Fin presentation.three ≃ Fin (B.raw.Xhandles i).three
  twoIndex : Fin presentation.two ≃ AIndex T i
  matching_eq : ∀ k, twoIndex (presentation.matching k) = N.matching i (threeIndex k)
  descending_eq : ∀ k, presentation.attachingSphere k = movedDescending I i (threeIndex k)
  ascending_eq : ∀ (j : Fin presentation.two) (j₀ : Fin (B.raw.Xhandles i).two),
    twoIndex j = Sum.inl j₀ → presentation.beltSphere j = movedAscending I i (Sum.inl j₀)
  kept : ∀ k, presentation.keptPoint k ∈
    movedDescending I i (threeIndex k) ∩ movedAscending I i (N.matching i (threeIndex k))

/-- OPEN PORT (not universally valid for arbitrary records; depends on H1-H5):
THIS action's chunk `i` is a certified exchanged chunk in cancelling position. -/
def oneChunkExchangeTarget (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) : Prop :=
  Nonempty (ExchangedChunk I i)

/-- FROZEN H6 for one chunk: every certified exchanged chunk of THIS action has the
marked cancellation product of R3 (`TriadProductR3`): a homeomorphism onto
`lower × [0,1]` which is the identity on the lower face, puts the upper face at time
one and restricts to the prescribed side coordinates. -/
def oneChunkProductTarget (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) : Prop :=
  ∀ Xc : ExchangedChunk I i, Nonempty (TriadProductR3 Xc.triad)

/-- Both halves of H6 for one chunk. -/
def oneChunkTarget (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) : Prop :=
  ∃ Xc : ExchangedChunk I i, Nonempty (TriadProductR3 Xc.triad)

/-- FROZEN finite iteration: for finitely many consecutive chunks `m, …, m+n-1` of
ONE action with shared seams, marked products exist simultaneously and agree, as
ambient product coordinates, on every shared part of two sides. -/
def finiteChunksTarget (I : WhitneyActionR3 (N.toLegacy X) H M) : Prop :=
  ∀ (m n : ℕ) (Xc : ∀ a : Fin n, ExchangedChunk I (m + a.val)),
    SharedSeams (fun a => (Xc a).triad) →
    ∃ p : ∀ a, TriadProductR3 (Xc a).triad,
      ∀ a b (x : W U) (ha : x ∈ (Xc a).triad.side) (hb : x ∈ (Xc b).triad.side),
        productCoordinate (p a) ⟨x,(Xc a).triad.side_in ha⟩ =
          productCoordinate (p b) ⟨x,(Xc b).triad.side_in hb⟩

/-- All chunks of one action, certified, with products, covering locally finitely. -/
structure CertifiedChunks (I : WhitneyActionR3 (N.toLegacy X) H M) where
  chunk : ∀ i, ExchangedChunk I i
  product : ∀ i, TriadProductR3 (chunk i).triad
  cover : ∀ w : W U, ∃ i, w ∈ (chunk i).triad.carrier
  locallyFinite : LocallyFinite (fun i => (chunk i).triad.carrier)

/-- The underlying chunk system, with the SAME triads and products. -/
def CertifiedChunks.system {I : WhitneyActionR3 (N.toLegacy X) H M} (Cc : CertifiedChunks I) :
    ChunkSystem U where
  Z := fun i => (Cc.chunk i).triad
  certificate := fun i => (Cc.chunk i).certificate
  product := Cc.product
  cover := Cc.cover
  locallyFinite := Cc.locallyFinite

/-- The R3 output record `CancelledChunksR3`, with the SAME triads and products. -/
def CertifiedChunks.toCancelledChunksR3 {I : WhitneyActionR3 (N.toLegacy X) H M}
    (Cc : CertifiedChunks I) : CancelledChunksR3 I where
  Z := fun i => (Cc.chunk i).triad
  products := Cc.product
  cover := Cc.cover
  locallyFinite := Cc.locallyFinite
  exchange := fun i => (Cc.chunk i).exchange

/-- FROZEN H6→H7 for one action: certified chunks with a marked itinerary give R3's
`H7TargetR3 R`, the block charts consumed by the terminal. -/
def h6ToH7Target (I : WhitneyActionR3 (N.toLegacy X) H M) : Prop :=
  ∀ Cc : CertifiedChunks I, Itinerary Cc.system → H7TargetR3 R

end Action
end Poincare4D.Section10H6
