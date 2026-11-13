import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient

/-! Actual unfilled finite prefixes: restrict the original corrected edge
relation before taking its generated equivalence, never the evaluation kernel.
No terminal cap or standard-handle homeomorphism is supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower
open CassonDesignRealization.ArbitraryTree

abbrev PrefixBlocks (T : LevelTree) (n : ℕ) := {x : InfiniteCorrected.BlockSum T // x.1.1 ≤ n}

def prefixPoint (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) : PrefixBlocks T n :=
  ⟨InfiniteCorrected.blockPoint T d v p,hd⟩

def PrefixEdge (T : LevelTree) (n : ℕ) (x y : PrefixBlocks T n) : Prop :=
  InfiniteCorrected.Edge T x.val y.val

abbrev PrefixGenerated (T : LevelTree) (n : ℕ) := Relation.EqvGen (PrefixEdge T n)

def prefixSetoid (T : LevelTree) (n : ℕ) : Setoid (PrefixBlocks T n) where
  r := PrefixGenerated T n
  iseqv := Relation.EqvGen.is_equivalence (PrefixEdge T n)

/-- Original levels 0 through n, with exactly the original corrected seams. -/
abbrev Stage (T : LevelTree) (n : ℕ) := Quotient (prefixSetoid T n)

def stageQuotient (T : LevelTree) (n : ℕ) : C(PrefixBlocks T n,Stage T n) :=
  ⟨Quotient.mk _,continuous_quotient_mk'⟩

theorem prefix_generated_global {T : LevelTree} {n : ℕ} {x y : PrefixBlocks T n}
    (h : PrefixGenerated T n x y) : InfiniteCorrected.Generated T x.val y.val := by
  induction h with
  | rel x y h => exact .rel _ _ h
  | refl => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ij => exact .trans _ _ _ ih ij

/-- The map is forced by the original edge relation, not a chosen recognition. -/
def inclusion (T : LevelTree) (n : ℕ) : Stage T n → InfiniteCorrected.BlockUnion T :=
  Quotient.lift (fun x : PrefixBlocks T n => InfiniteCorrected.quotientMap T x.val)
    (fun _ _ h => Quotient.sound (prefix_generated_global h))

def stageBlock (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d) :
    C(FiniteKinkPlumbing.Space (T.sign d v),Stage T n) :=
  ⟨fun p => stageQuotient T n (prefixPoint T n d hd v p),
    by
      apply (stageQuotient T n).continuous.comp
      change Continuous (fun p => (⟨⟨⟨d,v⟩,p⟩,hd⟩ : PrefixBlocks T n))
      have h : Continuous (fun p : FiniteKinkPlumbing.Space (T.sign d v) =>
        (⟨⟨d,v⟩,p⟩ : InfiniteCorrected.BlockSum T)) :=
        continuous_sigmaMk (σ := fun a : InfiniteCorrected.Index T =>
          FiniteKinkPlumbing.Space (T.sign a.1 a.2)) (i := ⟨d,v⟩)
      exact h.subtype_mk _⟩

/-- No path through later blocks creates extra finite identifications. -/
def correctedFiniteRelationTarget : Prop :=
  ∀ (T : LevelTree) (n : ℕ) (x y : PrefixBlocks T n),
    PrefixGenerated T n x y ↔ InfiniteCorrected.Generated T x.val y.val

/-- The actual finite quotient embeds, preserving every original block point. -/
def correctedFiniteEmbeddingTarget : Prop :=
  ∀ (T : LevelTree) (n : ℕ), IsClosedEmbedding (inclusion T n) ∧
    ∀ (d : ℕ) (hd : d ≤ n) (v : Vertex T d)
      (p : FiniteKinkPlumbing.Space (T.sign d v)),
      inclusion T n (stageBlock T n d hd v p)=InfiniteCorrected.blockIn T d v p

/-- Final topology of the actual increasing finite quotients. -/
def correctedFiniteFinalTopologyTarget : Prop :=
  ∀ (T : LevelTree) (Y : Type) [TopologicalSpace Y] (f : InfiniteCorrected.BlockUnion T → Y),
    Continuous f ↔ ∀ n, Continuous (f ∘ inclusion T n)

end Poincare4D.ActualCorrectedInfiniteCasson
