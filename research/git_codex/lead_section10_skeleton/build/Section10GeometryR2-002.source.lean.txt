import Section10PairingR2
import Section10ControlR2

/-!
R2 conditional §10 data ONLY. Original theorem INCOMPLETE.
No geometric existence is proved. Compact triads/presentations are supplied by
lead_triad_interface; framed charts, collars and SAME-track return are supplied
by lead_threading_contract. This file defines only the ports needed to retain
chosen maps, not those two supplier contracts or their existence proofs.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR2
open Section10Skeleton OriginalCountableMorseDecomposition Consumers
open CassonDesignRealization.ArbitraryFinite
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Replacement for R1 MiddleTowers. Never extends/imports its wrong pairing.
M^1, M^(8/14), M^2 are NAMED; no fourteen deaths are inferred from notation.
Mini-slab and actual tower/Whitney comparisons remain DESIGN-OPEN. -/
structure MiddleTowersR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    (B : Blueprint R E) where
  N : ℕ → Fin 8 → Set (W U)
  Nfirst : ∀ i, N i 0 = (B.Bhandles i).middle
  Nsmooth : ∀ i j, SmoothFourPiece U (N i j)
  Nnested : ∀ i (j : Fin 7), N i j.castSucc ⊆ N i j.succ
  Ndeath : ∀ i (j : Fin 7), Pi1Zero (N i j.castSucc) (N i j.succ) (Nnested i j)
  Bmiddle_in : ∀ i, (B.Bhandles i).middle ⊆ N i 7
  M1 : ℕ → Set (W U)
  M8 : ℕ → Set (W U)
  M2 : ℕ → Set (W U)
  M1smooth : ∀ i, SmoothFourPiece U (M1 i)
  M8smooth : ∀ i, SmoothFourPiece U (M8 i)
  M2smooth : ∀ i, SmoothFourPiece U (M2 i)
  firstIn : ∀ i, M1 i ⊆ M8 i
  firstDeath : ∀ i, Pi1Zero (M1 i) (M8 i) (firstIn i)
  remaining : ℕ → Fin 7 → Set (W U)
  remaining_first : ∀ i, remaining i 0 = M8 i
  remaining_last : ∀ i, remaining i 6 = M2 i
  remaining_in : ∀ i (j : Fin 6), remaining i j.castSucc ⊆ remaining i j.succ
  remaining_death : ∀ i (j : Fin 6),
    Pi1Zero (remaining i j.castSucc) (remaining i j.succ) (remaining_in i j)
  K : KFamilyR2 U
  Xsystem : ∀ i, XSystemR2 (B.Xhandles i) K i (M1 i)
  intersections : ∀ i, SignedIntersectionsR2 (Xsystem i)
  /-- Actual handle passes are OUTPUT data, distinct from a Whitney isotopy.
  lead_triad_interface/whitney_geometry must identify these with real slides. -/
  passBasis : ∀ i, (Fin (B.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.Xhandles i).three → ℤ)
  passMatching : ∀ i, Fin (B.Xhandles i).three ≃ AIndexR2 (B.Xhandles i) K i
  pass_delta : ∀ i (v : Fin (B.Xhandles i).three → ℤ) a,
    (intersections i).intersectionMap (passBasis i v) a = v ((passMatching i).symm a)
  passedDescending : ∀ i, Fin (B.Xhandles i).three → C(Sphere2, M2 i)
  passed_embedded : ∀ i k, IsClosedEmbedding (passedDescending i k)
  Bconstructed : ∀ i, TowerFamily (N i 7)
  BthreadLevel : ℕ → Set (W U)
  Bthread : ∀ i j, TowerIn (BthreadLevel i) ((Bconstructed i).tree j) 5
  XT : ∀ i, TowerFamily (M2 i)
  /-- Exports of ACTUAL handle carriers from lead_triad_interface are still required. -/
  BhandleTrace : ∀ i, Fin (B.Bhandles i).three → Set (W U)

/-- Minimal Type-level exported witness. Full Whitney framing, collar and return
track conditions are NOT implemented here; lead_threading_contract supplies them
about THESE chart and returned maps. No Prop-level existence witness is erased. -/
structure ChosenReturnR2 {S : Set (W U)} {T : FiniteBranchingPlumbingTower.LevelTree}
    (tower : TowerIn S T 5) where
  originalLevel : Set (W U)
  chart : C(CompactHandle (rootKinks T), S)
  embedded : IsClosedEmbedding chart
  inside : range chart ⊆ range tower.e
  attaching : ∀ a, chart (standardTorus (rootKinks T) a) = tower.e (rootAttaching T 5 a)
  returned : C(CompactHandle (rootKinks T), originalLevel)
  returned_embedded : IsClosedEmbedding returned

/-- Retains every chosen threaded AND returned map, with intended destination
levels and allowed extended support regions. This is only a supplier export port. -/
structure ReturnedHandlesR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} (T : MiddleTowersR2 B) where
  Bchosen : ∀ i j, ChosenReturnR2 (T.Bthread i j)
  Xchosen : ∀ i j, ChosenReturnR2 ((T.XT i).tower j)
  Blevel : ∀ i j, (Bchosen i j).originalLevel = T.N i 7
  Xlevel : ∀ i j, (Xchosen i j).originalLevel = T.M2 i
  Bregion : ℕ → Set (W U)
  Xregion : ℕ → Set (W U)
  Bcontains : ∀ i j x, ((Bchosen i j).returned x).val ∈ Bregion i
  Xcontains : ∀ i j x, ((Xchosen i j).returned x).val ∈ Xregion i

/-- Intrinsic boundary of the selected smooth four-piece, rather than a freely
chosen set in an isotopy container. Neat embedding is the triad supplier's job. -/
def boundaryCarrierR2 {S : Set (W U)} (F : SmoothFourPiece U S) : Set (W U) :=
  letI := F.charts
  letI := F.manifold
  Subtype.val '' (𝓡∂ 4).boundary S

/-- Actual 5-dimensional ambient extension, with joint inverse continuity,
physical-end protection and compact support. No freely chosen boundary field. -/
structure AmbientIsotopyR2 (U : Opens P) where
  map : unitInterval → (W U ≃ₜ W U)
  joint : Continuous (fun tx : unitInterval × W U => map tx.1 tx.2)
  inverse_joint : Continuous (fun tx : unitInterval × W U => (map tx.1).symm tx.2)
  initial : ∀ x, map 0 x = x
  support : Set (W U)
  compact : IsCompact support
  fixed_outside : ∀ t x, x ∉ support → map t x = x
  bottom_fixed : ∀ t x, map t (ProperCobordism.bottom (U : Set P) x) =
    ProperCobordism.bottom (U : Set P) x
  top_fixed : ∀ t x, map t (ProperCobordism.top (U : Set P) x) =
    ProperCobordism.top (U : Set P) x

abbrev PlaneR2 := EuclideanSpace ℝ (Fin 2)

/-- Explicit standard transverse-point chart in an ACTUAL four-level. -/
structure StandardTransversePointR2 (S A D : Set (W U)) (p : W U) where
  point_in : p ∈ S
  chart : OpenPartialHomeomorph S (PlaneR2 × PlaneR2)
  source : (⟨p, point_in⟩ : S) ∈ chart.source
  center : chart ⟨p, point_in⟩ = (0,0)
  sheets : ∀ x ∈ chart.source,
    (x.val ∈ A ↔ (chart x).2 = 0) ∧ (x.val ∈ D ↔ (chart x).1 = 0)

namespace MiddleTowersR2
variable {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B)

def Bdescending (i : ℕ) (k : Fin (B.Bhandles i).three) : Set (W U) :=
  Subtype.val '' range ((inc (B.Bhandles i).middle (T.N i 7) (T.Bmiddle_in i)).comp
    ((B.Bhandles i).descending k))
def Bascending (i : ℕ) (j : Fin (B.Bhandles i).two) : Set (W U) :=
  Subtype.val '' range ((inc (B.Bhandles i).middle (T.N i 7) (T.Bmiddle_in i)).comp
    ((B.Bhandles i).ascending j))
def Xdescending (i : ℕ) (k : Fin (B.Xhandles i).three) : Set (W U) :=
  Subtype.val '' range (T.passedDescending i k)
def Xascending (i : ℕ) (a : AIndexR2 (B.Xhandles i) T.K i) : Set (W U) :=
  Subtype.val '' (T.Xsystem i).ascendingCarrier a
end MiddleTowersR2

/-- Concrete movement equations, not just an isotopy container. Plus/minus
A-components are moved by their own chosen B isotopies; honest X ascenders stay
fixed. X descenders move by the X isotopy. Identity cannot discharge this record
for arbitrary source geometry: the off-B and geometric-delta fields are mandatory.
An already clean configuration may correctly require no motion. -/
structure WhitneyActionR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} {T : MiddleTowersR2 B} (H : ReturnedHandlesR2 T) where
  Bmove : ℕ → AmbientIsotopyR2 U
  Xmove : ℕ → AmbientIsotopyR2 U
  Bsupport : ∀ i, (Bmove i).support ⊆ H.Bregion i
  Xsupport : ∀ i, (Xmove i).support ⊆ H.Xregion i
  local_supports : LocallyFinite (fun i => (Bmove i).support ∪ (Xmove i).support)
  Bboundary : ∀ i t x, x ∈ boundaryCarrierR2 (T.Nsmooth i 7) → (Bmove i).map t x = x
  Xboundary : ∀ i t x, x ∈ boundaryCarrierR2 (T.M2smooth i) → (Xmove i).map t x = x
  Blevel : ∀ i t, (Bmove i).map t '' (T.N i 7) = T.N i 7
  Xlevel : ∀ i t, (Xmove i).map t '' (T.M2 i) = T.M2 i
  /-- No arbitrary 'moved' sphere lists: these are the images under THESE maps. -/
  offB : ∀ i k j, Disjoint ((Bmove i).map 1 '' T.Bdescending i k) (T.Bascending i j)
  delta : ∀ i k a,
    let movedA : Set (W U) := match a with
      | .inl _ => T.Xascending i a
      | .inr (.inl _) => (Bmove i).map 1 '' T.Xascending i a
      | .inr (.inr _) => (Bmove (i+1)).map 1 '' T.Xascending i a
    let movedD := (Xmove i).map 1 '' T.Xdescending i k
    (T.passMatching i k = a →
      ∃ p, movedD ∩ movedA = {p} ∧ Nonempty (StandardTransversePointR2 (T.M2 i) movedA movedD p)) ∧
    (T.passMatching i k ≠ a → Disjoint movedD movedA)

namespace WhitneyActionR2
variable {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
  {T : MiddleTowersR2 B} {H : ReturnedHandlesR2 T} (I : WhitneyActionR2 H)
/-- EXACT augmented ascending images used in delta, with the two neighboring
B isotopies retained. -/
def movedAscending (i : ℕ) (a : AIndexR2 (B.Xhandles i) T.K i) : Set (W U) :=
  match a with
  | .inl _ => T.Xascending i a
  | .inr (.inl _) => (I.Bmove i).map 1 '' T.Xascending i a
  | .inr (.inr _) => (I.Bmove (i+1)).map 1 '' T.Xascending i a

/-- Chosen ACTUAL moved handle traces, not freely supplied removed/added sets. -/
def movedTrace (i : ℕ) (k : Fin (B.Bhandles i).three) : Set (W U) :=
  (I.Bmove i).map 1 '' T.BhandleTrace i k
def removed (i : ℕ) : Set (W U) := ⋃ k, I.movedTrace i k
def added (i : ℕ) : Set (W U) := ⋃ k, I.movedTrace (i+1) k
end WhitneyActionR2

/-- Product OUTPUT indexed by THESE chosen returned maps, THIS action and its
moved traces. Actual collared exchange/seams remain open; no product is inferred
by projection and no H7 target-valued charts are included as an input. -/
structure CancelledChunksR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} {T : MiddleTowersR2 B} {H : ReturnedHandlesR2 T}
    (I : WhitneyActionR2 H) where
  Z : ℕ → RelTriad U
  products : ∀ i, TriadProduct (Z i)
  cover : ∀ w : W U, ∃ i, w ∈ (Z i).carrier
  locallyFinite : LocallyFinite (fun i => (Z i).carrier)
  exchange : ∀ i, (Z i).carrier = closure ((B.z i).carrier \ I.removed i) ∪ I.added i

/-- EXTERNAL pending interpretations, with explicit named ownership.
No implementation of either supplier's contract or geometry is attempted here.
The remaining relations cannot substitute for the concrete R2 action fields. -/
structure PendingGeometryR2 (R : OriginalRealization U) where
  protected_exchanges : ImprovedEndsR2 R → Prop
  /-- SUPPLIER: lead_triad_interface (compact triads, relative presentation,
  intrinsic boundaries, actual Morse comparison, chain/homology identifications). -/
  lead_triad_interface : ∀ E : ImprovedEndsR2 R, Blueprint R E.raw → Prop
  blueprint_specs : ∀ E : ImprovedEndsR2 R, Blueprint R E.raw → Prop
  /-- Includes actual K surgery/push/main sections, geometric signs, tower
  coverage/framing/negligibility, named mini-slabs and H3 geometry. It does NOT
  include the separately OPEN exchanged-boundary identification theorem. -/
  whitney_geometry : ∀ (E : ImprovedEndsR2 R) (B : Blueprint R E.raw), MiddleTowersR2 B → Prop
  /-- SUPPLIER: lead_threading_contract. Full framing/collar/controlled standardness
  and same-track return comparisons refer to these retained charts/returned maps. -/
  lead_threading_contract : ∀ (E : ImprovedEndsR2 R) (B : Blueprint R E.raw)
    (T : MiddleTowersR2 B), ReturnedHandlesR2 T → Prop
  /-- Extension/trace compatibility with THESE returned charts and action maps;
  no arbitrary Prop can remove offB, delta, intrinsic-boundary or support obligations. -/
  return_action_compatibility : ∀ (E : ImprovedEndsR2 R) (B : Blueprint R E.raw)
    (T : MiddleTowersR2 B) (H : ReturnedHandlesR2 T), WhitneyActionR2 H → Prop
  exchange_collars : ∀ (E : ImprovedEndsR2 R) (B : Blueprint R E.raw)
    (T : MiddleTowersR2 B) (H : ReturnedHandlesR2 T) (I : WhitneyActionR2 H),
      CancelledChunksR2 I → Prop

end Poincare4D.Section10SkeletonR2
