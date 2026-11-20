import H7SOrient

/-! Frozen seam contract in handle orientation. The flow-oriented system supplies
the existing H6 trajectory bridge. Freedman pp. 443–444, 447 and 451. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6 ProperCobordism

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Spec 0 after the exchange, on the original handle-oriented marks. -/
def ExchangedSeamIncidence (Z : ℕ → RelTriad U) : Prop :=
  ∀ i j (x : W U), i ≠ j →
    x ∈ (Z i).carrier → x ∈ (Z j).carrier →
    x ∉ (Z i).side ∩ (Z j).side →
    i % 2 ≠ j % 2 ∧ x ∈ (Z i).lower ∧ x ∈ (Z j).lower

/-- H3.dir is negative on even chunks. Reversing those charts reads the
product in the selected physical bottom-to-top direction. -/
def flipEven : Bool := true

def flipped (even : Bool) (i : ℕ) : Prop := (i % 2 == 0) = even

instance (even : Bool) (i : ℕ) : Decidable (flipped even i) :=
  inferInstanceAs (Decidable ((i % 2 == 0) = even))

def orientedTriad (even : Bool) (i : ℕ) (Z : RelTriad U) : RelTriad U :=
  if flipped even i then flipTriad Z else Z

theorem oriented_carrier (even : Bool) (i : ℕ) (Z : RelTriad U) :
    (orientedTriad even i Z).carrier = Z.carrier := by
  unfold orientedTriad
  split <;> rfl

theorem oriented_side (even : Bool) (i : ℕ) (Z : RelTriad U) :
    (orientedTriad even i Z).side = Z.side := by
  unfold orientedTriad
  split <;> rfl

def orientSystem (even : Bool) (S : ChunkSystem U) : ChunkSystem U where
  Z := fun i => orientedTriad even i (S.Z i)
  certificate i := by
    unfold orientedTriad
    split
    · exact flipCertificate (S.certificate i)
    · exact S.certificate i
  product i := by
    unfold orientedTriad
    split
    · exact flipProduct (S.product i)
    · exact S.product i
  cover := by simpa only [oriented_carrier] using S.cover
  locallyFinite := by simpa only [oriented_carrier] using S.locallyFinite

abbrev flowSystem (S : ChunkSystem U) : ChunkSystem U := orientSystem flipEven S

section Actual
open OriginalCountableMorseDecomposition
variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}

section Legacy
open Section10SkeletonR3 Section10RequestBridge
variable {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

def _root_.Poincare4D.Section10H6.CertifiedChunks.orientedSystem
    (Cc : CertifiedChunks I) (even : Bool) : ChunkSystem U :=
  orientSystem even Cc.system

end Legacy

section LivePort
open H2R5 (BlueprintCore)
open H2R5Port H2R5PortBridge H456.PortH6
variable {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M} {F : ActionR4 I}

def liveRawSystem (Cc : CertifiedChunksR4 F) : ChunkSystem U where
  Z := fun i => (Cc.chunk i).triad
  certificate := fun i => (Cc.chunk i).certificate
  product := Cc.product
  cover := Cc.cover
  locallyFinite := Cc.locallyFinite

def _root_.Poincare4D.H456.PortH6.CertifiedChunksR4.orientedSystem
    (Cc : CertifiedChunksR4 F) (even : Bool) : ChunkSystem U :=
  orientSystem even (liveRawSystem Cc)

end LivePort
end Actual

/-- Indices of the first-leg layer in the selected convention. -/
abbrev FirstLayer := {i : ℕ // i % 2 = 0}

def lowerPiece (S : ChunkSystem U) (j : ℕ) (D : Set (S.Z j).lower) :
    Option FirstLayer → Set (S.Z j).lower
  | none => D
  | some i => Incoming (S.Z i.val) (S.Z j)

abbrev LowerMarks (S : ChunkSystem U) := ∀ j, C((S.Z j).lower, P × unitInterval)
abbrev Stops (S : ChunkSystem U) := ∀ j, C((S.Z j).lower, unitInterval)

def lowerPieceRead {S : ChunkSystem U} (first : LowerMarks S) (stop : Stops S)
    (j : ℕ) {D : Set (S.Z j).lower} (other : C(D, P × unitInterval)) :
    ∀ k, C(lowerPiece S j D k, P × unitInterval)
  | none => other
  | some i => incomingMark (S.product i.val) (ContinuousMap.fst.comp (first i.val)) (stop i.val)

/-- Every odd lower face is a closed union of the original incoming face pieces and
one supplied closed piece. Incoming reads come from the first-layer endpoint marks. -/
structure SeamPastingInput (S : ChunkSystem U) where
  first : LowerMarks S
  stop : Stops S
  otherPiece : ∀ j, Set (S.Z j).lower
  otherMark : ∀ j, C(otherPiece j, P × unitInterval)
  otherClosed : ∀ j, IsClosed (otherPiece j)
  cover : ∀ j, j % 2 ≠ 0 → ⋃ k, lowerPiece S j (otherPiece j) k = univ
  agree : ∀ j, j % 2 ≠ 0 → ∀ k l (y : (S.Z j).lower)
    (hk : y ∈ lowerPiece S j (otherPiece j) k) (hl : y ∈ lowerPiece S j (otherPiece j) l),
    lowerPieceRead first stop j (otherMark j) k ⟨y, hk⟩ =
      lowerPieceRead first stop j (otherMark j) l ⟨y, hl⟩

def baseOf {S : ChunkSystem U} (M : LowerMarks S) (i : ℕ) : C((S.Z i).lower, P) :=
  ContinuousMap.fst.comp (M i)

def startOf {S : ChunkSystem U} (M : LowerMarks S) (i : ℕ) : C((S.Z i).lower, unitInterval) :=
  ContinuousMap.snd.comp (M i)

def NormalizedSideAgreement (S : ChunkSystem U) (M : LowerMarks S) (stop : Stops S) : Prop :=
  ∀ i j (x : W U) (hi : x ∈ (S.Z i).side) (hj : x ∈ (S.Z j).side),
    S.mark (baseOf M) (startOf M) stop i ⟨x, (S.Z i).side_in hi⟩ =
      S.mark (baseOf M) (startOf M) stop j ⟨x, (S.Z j).side_in hj⟩

structure AllSeamReads (S : ChunkSystem U) (D : SeamPastingInput S) where
  mark : LowerMarks S
  first_eq : ∀ i, i % 2 = 0 → mark i = D.first i
  piece_eq : ∀ j, j % 2 ≠ 0 → ∀ k (z : lowerPiece S j (D.otherPiece j) k),
    mark j z.val = lowerPieceRead D.first D.stop j (D.otherMark j) k z
  faces : ∀ i j, i ≠ j → FaceIncidence (S.Z i) (S.Z j)
  continuation : NormalizedSideAgreement S mark D.stop →
    ∀ i j, PairContinuation (S.product i) (baseOf mark i) (D.stop i)
      (baseOf mark j) (startOf mark j)

/-- A single choice of lower marks works on all directed seams. In particular,
every consecutive pair is read in both orders, with its actual face memberships. -/
def AllSeamsAdapterTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}
    (S : ChunkSystem U), ExchangedSeamIncidence S.Z →
    ∀ D : SeamPastingInput (flowSystem S), Nonempty (AllSeamReads (flowSystem S) D)

end Poincare4D.H7S
