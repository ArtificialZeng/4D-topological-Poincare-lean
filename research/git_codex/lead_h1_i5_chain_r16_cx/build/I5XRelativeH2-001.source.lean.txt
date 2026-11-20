import I5XSideInvariants

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- The actual subspace pair `(A, A ∩ B)` in one ambient space. -/
abbrev relH {Z : Type} [TopologicalSpace Z] (k : ℕ) (A B : Set Z) :=
  integralRelativeHomology k {a : A | a.val ∈ B}

/-- The two vanishing implications from the degree-two exact sequence of a triple. -/
def relativeTripleVanishingTarget : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (A B C : Set Z), A ⊆ B → B ⊆ C →
    (Subsingleton (relH 2 B A) → Subsingleton (relH 2 C B) → Subsingleton (relH 2 C A)) ∧
    (Subsingleton (relH 2 C A) → Subsingleton (relH 1 B A) → Subsingleton (relH 2 C B))

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The identical parity side used in the frozen `Inv4`. -/
def paritySection (n : ℕ) (A : Set (W U)) : Set (W U) :=
  A ∩ (if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P)))

theorem paritySection_trade_eq {n : ℕ} {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Res : M.Result) :
    paritySection n X = paritySection n Res.tail := by
  unfold paritySection
  split
  · exact M.inter_side_eq Res .top
  · exact M.inter_side_eq Res .bottom

variable (U) in
/-- Excise the trace from the bigger tail after including it in the relative subspace.
This needs the actual overlap and a gluing or excision argument. -/
def tradeExcisionTarget : Prop :=
  ∀ (n : ℕ) (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode)
    (M : TradeMove B X N mode) (Res : M.Result),
      let S := paritySection n X
      let T := trace mode X Res.tail
      match mode with
      | .attach => Nonempty (relH 2 X (frontier X ∪ S) ≅ relH 2 Res.tail (T ∪ S))
      | .subtract => Nonempty (relH 2 Res.tail (frontier Res.tail ∪ S) ≅ relH 2 X (T ∪ S))

variable (U) in
/-- Only the low relative degrees needed for preservation.
The attach case uses the dual cocore. The subtract case uses the core. -/
def tradeTraceLowHomologyTarget : Prop :=
  ∀ (n : ℕ) (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode)
    (M : TradeMove B X N mode) (Res : M.Result),
      let S := paritySection n X
      let T := trace mode X Res.tail
      match mode with
      | .attach => Subsingleton (relH 2 (T ∪ S) (frontier Res.tail ∪ S))
      | .subtract => Subsingleton (relH 1 (T ∪ S) (frontier X ∪ S))

private theorem subsingleton_of_iso {M N : ModuleCat ℤ} (e : M ≅ N)
    (h : Subsingleton M) : Subsingleton N := by
  let := h
  have hi : Injective e.inv := by
    intro x y hxy
    have he := congrArg (fun x : M => e.hom x) hxy
    simpa using he
  exact hi.subsingleton

/-- Assembly of the two modes for the exact parity-dependent `Inv4`. -/
theorem inv4TradeTarget_of_triangle
    (htriple : relativeTripleVanishingTarget) (hexc : tradeExcisionTarget U)
    (hlow : tradeTraceLowHomologyTarget U) : inv4TradeTarget U := by
  intro n B X N mode M Res hOld
  let Y := Res.tail
  let T := trace mode X Y
  let S := paritySection n X
  have hS : paritySection n Y = S := (paritySection_trade_eq M Res).symm
  have hS₀ : S ⊆ X := inter_subset_left
  have hS₁ : S ⊆ Y := by
    rw [← hS]
    exact inter_subset_left
  have h₀ : Subsingleton (relH 2 X (frontier X ∪ S)) := hOld
  have hnecc (h : Subsingleton (relH 2 Y (frontier Y ∪ S))) : Inv4 n Y := by
    change Subsingleton (relH 2 Y (frontier Y ∪ paritySection n Y))
    rwa [hS]
  cases mode with
  | attach =>
    have hT : T ⊆ Y := sdiff_subset
    have hFY : frontier Y ⊆ T :=
      subset_union_left.trans Res.retract_cocore.1
    obtain ⟨e⟩ := hexc n B X N .attach M Res
    exact hnecc ((htriple (frontier Y ∪ S) (T ∪ S) Y
      (union_subset_union hFY Subset.rfl) (union_subset hT hS₁)).1
      (hlow n B X N .attach M Res) (subsingleton_of_iso e h₀))
  | subtract =>
    have hT : T ⊆ X := sdiff_subset
    have hFX : frontier X ⊆ T :=
      subset_union_left.trans Res.retract_core.1
    obtain ⟨e⟩ := hexc n B X N .subtract M Res
    have h₁ := (htriple (frontier X ∪ S) (T ∪ S) X
      (union_subset_union hFX Subset.rfl) (union_subset hT hS₀)).2
      h₀ (hlow n B X N .subtract M Res)
    exact hnecc (subsingleton_of_iso e.symm h₁)

end Poincare4D.H1.Handle.I5X
