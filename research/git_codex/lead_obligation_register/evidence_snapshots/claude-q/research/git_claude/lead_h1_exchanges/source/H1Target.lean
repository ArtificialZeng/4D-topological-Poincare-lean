import Section10SkeletonTargetR3
import Section10ControlR2
import OriginalRealizationTerminal

/-!
# §10 H1 — FROZEN statements (LEAD-CL-H1-DESIGN)

Definitions and targets ONLY. The original theorem is INCOMPLETE. No improvement
is constructed here. Freedman 1982, proof of Theorem 10.3, pp. 440–442.

Design (see SPEC.md): the improved tails of the SAME `R : OriginalRealization U`
agree with original superlevel sets of `R.function` outside pairwise separated
bands between levels of `R.inputs` (protection), have regular defining functions
(neat frontiers), and satisfy the five invariants cumulatively.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Provenance from the same realization -/

/-- Freedman's unimproved `W_k = f⁻¹[level k, ∞)` for the Morse function of `R`. -/
def originalTail (R : OriginalRealization U) (k : ℕ) : Set (W U) :=
  {x | R.inputs.level k ≤ R.function x}

/-- The open band strictly between two levels of `R`. -/
def band (R : OriginalRealization U) (a b : ℕ) : Set (W U) :=
  {x | R.inputs.level a < R.function x ∧ R.function x < R.inputs.level b}

/-- PROTECTION. `T n` is the original tail `src n` outside the band `(lo n, hi n)`,
and consecutive bands are separated by at least one full level step. All exchanges
that produced `T n` therefore happened inside its own band ("use up neighborhoods",
p. 440). `T 0` is not constrained here. -/
structure BandProvenance (R : OriginalRealization U) (T : ℕ → Set (W U)) where
  src : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lo_lt : ∀ n, lo n < src n
  lt_hi : ∀ n, src n < hi n
  hi_lt : ∀ n, hi n < lo (n+1)
  outside : ∀ n, 0 < n →
    T n \ band R (lo n) (hi n) = originalTail R (src n) \ band R (lo n) (hi n)

/-- A regular defining function: `A = {c ≤ ρ}`, with `c` a regular value of `ρ` on
`W U` and of its restrictions to the bottom and to the top. This is neatness of the
frontier of `A`; `SmoothFourPiece` alone does not say it. -/
structure NeatFrontier (U : Opens P) (A : Set (W U)) where
  ρ : W U → ℝ
  c : ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ
  eq : A = {x | c ≤ ρ x}
  regular : ∀ x, ρ x = c → ¬ Morse.IsCriticalPointAt nativeModel ρ x
  bottom_regular : ∀ p : P, ρ (bottom (U : Set P) p) = c →
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : P => ρ (bottom (U : Set P) q)) p
  top_regular : ∀ u : U, ρ (top (U : Set P) u) = c →
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : U => ρ (top (U : Set P) q)) u

/-! ## The five invariants of ONE tail (definitionally the `ImprovedEnds` fields) -/

/-- Improvement 1 (p. 440): no compact component. -/
def Inv1 (A : Set (W U)) : Prop :=
  ∀ x : A, ¬ IsCompact (connectedComponent x : Set A)

/-- Half of improvement 2 for one end `V ⊆ W`: π0(A ∩ V) → π0(A) is a bijection. -/
def EndComponents (V A : Set (W U)) : Prop :=
  (∀ y : A, ∃ x : {w : A | w.val ∈ V}, Joined x.val y) ∧
  (∀ x y : {w : A | w.val ∈ V}, Joined x.val y.val → Joined x y)

/-- Improvement 2 (pp. 440–441). -/
def Inv2 (A : Set (W U)) : Prop :=
  EndComponents (range (bottom (U : Set P))) A ∧ EndComponents (range (top (U : Set P))) A

/-- Improvement 3 (p. 441). -/
def Inv3 (A : Set (W U)) : Prop :=
  RelativePi1Zero (A ∩ range (bottom (U : Set P))) A inter_subset_left ∧
  RelativePi1Zero (A ∩ range (top (U : Set P))) A inter_subset_left

/-- Improvement 4 (pp. 441–442) with Freedman's asymmetry: the top for odd `n`. -/
def Inv4 (n : ℕ) (A : Set (W U)) : Prop :=
  Subsingleton (integralRelativeHomology 2
    {x : A | x.val ∈ frontier A ∪
      (A ∩ (if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))))})

/-- Improvement 5 (p. 442): every component of the frontier is simply connected. -/
def Inv5 (A : Set (W U)) : Prop :=
  ∀ x : frontier A, Subsingleton (FundamentalGroup (frontier A) x)

/-- The first `k` improvements hold for the tail `A` with index `n`. -/
def InvUpTo (k n : ℕ) (A : Set (W U)) : Prop :=
  (1 ≤ k → Inv1 A) ∧ (2 ≤ k → Inv2 A) ∧ (3 ≤ k → Inv3 A) ∧ (4 ≤ k → Inv4 n A) ∧ (5 ≤ k → Inv5 A)

/-! ## Stages -/

/-- A stage of the improvement: closed tails with protected provenance from `R`
and neat frontiers. No invariant yet. -/
structure ProtectedTails (R : OriginalRealization U) where
  tail : ℕ → Set (W U)
  zero : tail 0 = univ
  closed : ∀ n, IsClosed (tail n)
  provenance : BandProvenance R tail
  neat : ∀ n, 0 < n → NeatFrontier U (tail n)

/-- Cumulative invariants: "nothing gained will later be given up" (p. 440). -/
def ProtectedTails.Cumulative {R : OriginalRealization U} (T : ProtectedTails R) (k : ℕ) : Prop :=
  ∀ n, 0 < n → InvUpTo k n (T.tail n)

/-- THE EXCHANGE STEP, local form. The tails `T.tail (sel n)` of a parity-preserving
subsequence are modified inside bands `(a n, b n)` containing their old bands; the
lower ends `a n` still go to infinity. ("The improved information will only hold for
... some infinite but proper subset of the positive integers", p. 440.) No
disjointness of the new bands is asked: that reindexing is the lemma `thin`. -/
structure LocalImprovement {R : OriginalRealization U} (T : ProtectedTails R) where
  sel : ℕ → ℕ
  sel_strict : StrictMono sel
  sel_parity : ∀ n, sel n % 2 = n % 2
  tail : ℕ → Set (W U)
  a : ℕ → ℕ
  b : ℕ → ℕ
  a_le : ∀ n, a n ≤ T.provenance.lo (sel n)
  le_b : ∀ n, T.provenance.hi (sel n) ≤ b n
  a_unbounded : ∀ c, ∃ N, ∀ n, N ≤ n → c ≤ a n
  closed : ∀ n, 0 < n → IsClosed (tail n)
  neat : ∀ n, 0 < n → NeatFrontier U (tail n)
  outside : ∀ n, 0 < n →
    tail n \ band R (a n) (b n) = T.tail (sel n) \ band R (a n) (b n)

/-! ## Sub-targets (all OPEN) -/

/-- OPEN sub-target for improvement `k+1` (`k = 0,…,4`): every stage with the first
`k` invariants can be locally improved to have the first `k+1`. The input is a stage
of the SAME `R`; there is no other input class. -/
def improveTarget (R : OriginalRealization U) (k : ℕ) : Prop :=
  ∀ T : ProtectedTails R, T.Cumulative k →
    ∃ L : LocalImprovement T, ∀ n, 0 < n → InvUpTo (k+1) n (L.tail n)

/-- OPEN sub-target (regular level set theorem with boundary; no Freedman content). -/
def neatPieceTarget (U : Opens P) : Prop :=
  ∀ A : Set (W U), NeatFrontier U A → Nonempty (SmoothFourPiece U (frontier A))

/-! ## The H1 output and target -/

/-- What H1 hands to H2 and H6. `ends` is consumed unchanged by `BlueprintR4`,
`ChunkProvenanceR4` and H6 T2; `provenance` and `neat` are the new H2 inputs. -/
structure H1Output (R : OriginalRealization U) where
  ends : Section10SkeletonR2.ImprovedEndsR2 R
  provenance : BandProvenance R ends.raw.tail
  neat : ∀ n, 0 < n → NeatFrontier U (ends.raw.tail n)

/-- FROZEN H1 producer statement for the same `R`. OPEN. -/
def H1Target (R : OriginalRealization U) : Prop := Nonempty (H1Output R)

/-- The concrete meaning proposed for `RemainingGeometryR3.protected_exchanges`. -/
def protectedExchanges (R : OriginalRealization U)
    (E : Section10SkeletonR2.ImprovedEndsR2 R) : Prop :=
  ∃ O : H1Output R, O.ends = E

end Poincare4D.H1
