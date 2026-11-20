import H1HandleTargetR21
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-!
# §10 H1 Improvement 4 — frozen leaf statements (`I4CStatements`)

Definitions and frozen leaf statements ONLY. Nothing here is proved; the original
theorem `poincare_4d_topological` is INCOMPLETE.
Target: `Poincare4D.H1.Handle.i4GeometryWR21 R`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Concrete minus-side and collar-excision subspaces -/

/-- The ∂⁻ boundary of a tail `A` for parity index `n` (`Fr A ∪ (A ∩ V_s)`). -/
def minusBoundary (n : ℕ) (A : Set (W U)) : Set A :=
  {x : A | x.val ∈ frontier A ∪ (A ∩ sideSet U (minusSide n))}

/-- The closed complement `K_X := closure Xᶜ` of a tail `X`. -/
def compactCompl (A : Set (W U)) : Set (W U) :=
  closure Aᶜ

/-- The ambient excision subspace `K_X ∪ V_s` in `W U`. -/
def complMinus (n : ℕ) (A : Set (W U)) : Set (W U) :=
  compactCompl A ∪ sideSet U (minusSide n)

/-- The compact side boundary `K_X ∩ V_s` inside `K_X`. -/
def compactMinusSide (n : ℕ) (A : Set (W U)) : Set (compactCompl A) :=
  {x : compactCompl A | x.val ∈ sideSet U (minusSide n)}

/-- The full side `V_s` inside `K_X ∪ V_s`. -/
def complMinusSide (n : ℕ) (A : Set (W U)) : Set (complMinus n A) :=
  {x : complMinus n A | x.val ∈ sideSet U (minusSide n)}

/-- The union of the subtraction trace `X \ interior Y` and `X ∩ V_s` inside `X`. -/
def traceMinus (n : ℕ) (X Y : Set (W U)) : Set X :=
  {x : X | x.val ∈ (X \ interior Y) ∪ (X ∩ sideSet U (minusSide n))}

/-- The old `∂⁻ X` sitting inside `traceMinus n X Y`. -/
def traceMinusSub (n : ℕ) (X Y : Set (W U)) : Set (traceMinus n X Y) :=
  {x : traceMinus n X Y | x.val.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n))}

/-- Continuous inclusion of a subset `A ⊆ B` as subtypes of `W U`. -/
def inclSub {A B : Set (W U)} (hAB : A ⊆ B) : C(A, B) :=
  ⟨fun x => ⟨x.val, hAB x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Pair map condition for `(X, ∂⁻ X) ↪ (W U, K_X ∪ V_s)`. -/
theorem mapsTo_minusBoundary_complMinus (n : ℕ) (X : Set (W U)) :
    MapsTo (singularSubspaceInclusion X) (minusBoundary n X) (complMinus n X) := by
  rintro x (hf | ⟨-, hs⟩)
  · exact Or.inl (by rw [compactCompl, closure_compl]; exact hf.2)
  · exact Or.inr hs

/-- Pair map condition for `(K_X, K_X ∩ V_s) ↪ (K_X ∪ V_s, V_s)`. -/
theorem mapsTo_compactMinusSide_complMinusSide (n : ℕ) (X : Set (W U)) :
    MapsTo (inclSub (subset_union_left : compactCompl X ⊆ complMinus n X))
      (compactMinusSide n X) (complMinusSide n X) :=
  fun _ hx => hx

/-- Pair map condition for `(Y, ∂⁻ Y) ↪ (X, trace ∪ (X ∩ V_s))` when `Y ⊆ X`. -/
theorem mapsTo_minusBoundary_traceMinus (n : ℕ) {X Y : Set (W U)} (hYX : Y ⊆ X) :
    MapsTo (inclSub hYX) (minusBoundary n Y) (traceMinus n X Y) := by
  rintro y (hf | ⟨-, hs⟩)
  · exact Or.inl ⟨hYX y.property, hf.2⟩
  · exact Or.inr ⟨hYX y.property, hs⟩

/-- Inclusion `∂⁻ X ⊆ trace ∪ (X ∩ V_s)` inside `X` when `Y ⊆ X`. -/
theorem subset_minusBoundary_traceMinus (n : ℕ) {X Y : Set (W U)} (hYX : Y ⊆ X) :
    MapsTo (ContinuousMap.id X) (minusBoundary n X) (traceMinus n X Y) := by
  rintro x (hf | ⟨hx, hs⟩)
  · exact Or.inl ⟨x.property, fun hi => hf.2 (interior_mono hYX hi)⟩
  · exact Or.inr ⟨hx, hs⟩

/-! ## Frozen leaves of the I4 chain -/

variable (U) in
/-- Leaf I4-CE1 (collar excision, tail side): `(X, ∂⁻_n X) ↪ (W U, K_X ∪ V_s)` is an
isomorphism on integral relative homology in every degree. -/
def I4CollarExcisionTail : Prop :=
  ∀ (n k : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Function.Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion X)
      (mapsTo_minusBoundary_complMinus n X))

variable (U) in
/-- Leaf I4-CE2 (collar excision, compact side): `(K_X, K_X ∩ V_s) ↪ (K_X ∪ V_s, V_s)` is an
isomorphism on integral relative homology in every degree. -/
def I4CollarExcisionCompact : Prop :=
  ∀ (n k : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Function.Bijective (integralRelativeHomologyMap k
      (inclSub (subset_union_left : compactCompl X ⊆ complMinus n X))
      (mapsTo_compactMinusSide_complMinusSide n X))

/-- Leaf I4-TR (triple commensurability, Freedman p. 442): the triviality of `(W U, V_s)`
identifies `H_{k+1}(W U, K_X ∪ V_s)` with `H_k(K_X ∪ V_s, V_s)`. -/
def I4TripleCommensurability (_R : OriginalRealization U) : Prop :=
  ∀ (n k : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Nonempty (integralRelativeHomology (k + 1) (complMinus n X) ≃ₗ[ℤ]
      integralRelativeHomology k (complMinusSide n X))

variable (U) in
/-- Leaf I4a-1: `H_1(K_X; ℤ)` is finitely generated for compact neat `K_X`. -/
def I4CompactH1FG : Prop :=
  ∀ (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Module.Finite ℤ (integralSingularHomology 1 (compactCompl X))

variable (U) in
/-- Leaf I4a-2: `H_0(K_X ∩ V_s; ℤ)` is finitely generated for compact neat `K_X`. -/
def I4CompactSideH0FG : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Module.Finite ℤ (integralSingularHomology 0 (compactMinusSide n X))

/-- Derived I4a summary: `H_2(X, ∂⁻_n X; ℤ)` is finitely generated over `ℤ`. -/
def I4FiniteGenH2 (_R : OriginalRealization U) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsCompact (compactCompl X) →
    Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X))

variable (U) in
/-- Leaf I4-CE3 (collar excision for subtraction): `(Y, ∂⁻_n Y) ↪ (X, trace ∪ (X ∩ V_s))`
induces a bijection on integral relative homology in every degree. -/
def I4SubtractionExcision : Prop :=
  ∀ (n k : ℕ) (X Y : Set (W U)) (_NX : NeatFrontier U X) (_NY : NeatFrontier U Y)
    (hYX : Y ⊆ X), IsCompact (frontier Y) →
    Function.Bijective (integralRelativeHomologyMap k (inclSub hYX)
      (mapsTo_minusBoundary_traceMinus n hYX))

variable (U) in
/-- Leaf I4c-1: the relative `H_1` of the 2-handle subtraction trace rel `∂⁻_n X` vanishes. -/
def I4TraceH1Zero : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
    (S : Fin j → HandleSiteR2 X N .subtract),
    (∀ i, (S i).k = 2) → Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ (O : Set (W U)) (Res : HandleResultR2 X N .subtract S O),
      Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Res.tail))

/-- Leaf I4b (RISKIEST — obstructed for arbitrary `X` with clopen interior frontier
components): given finite generation of `H_2(X, ∂⁻_n X)`, select a disjoint batch of
subtracted 2-handles in `band R m b` whose trace kills `H_2(X, ∂⁻_n X)`. -/
def I4GeneratorBatch (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
    Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)) →
      ∃ b, h ≤ b ∧ ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract),
        (∀ i, (S i).k = 2) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
        ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            integralRelativeHomologyMap 2 (ContinuousMap.id X)
              (subset_minusBoundary_traceMinus n Res.nested) = 0

/-- Leaf I4d: subtracting a disjoint batch of 2-handles in `band R m b` preserves `Inv1–3`. -/
def I4PreservesInv123 (R : OriginalRealization U) : Prop :=
  ∀ (m n b : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ∀ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract),
    (∀ i, (S i).k = 2) → Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ (O : Set (W U)), IsOpen O → O ⊆ band R m b →
    ∀ Res : HandleResultR2 X N .subtract S O, InvUpTo 3 n Res.tail

end Poincare4D.H1.Handle.I4C
