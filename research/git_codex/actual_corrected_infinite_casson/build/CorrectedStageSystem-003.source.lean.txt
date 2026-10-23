import CorrectedFiniteStagesCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

def prefixMap (T : LevelTree) {n m : ℕ} (h : n ≤ m) : PrefixBlocks T n → PrefixBlocks T m :=
  fun x => ⟨x.val,le_trans x.property h⟩

theorem generated_prefixMap {T : LevelTree} {n m : ℕ} (h : n ≤ m)
    {x y : PrefixBlocks T n} (hxy : PrefixGenerated T n x y) :
    PrefixGenerated T m (prefixMap T h x) (prefixMap T h y) :=
  (correctedFiniteRelationTarget_holds T m _ _).mpr (prefix_generated_global (T := T) (n := n) hxy)

def stageMap (T : LevelTree) {n m : ℕ} (h : n ≤ m) : C(Stage T n,Stage T m) where
  toFun := Quotient.map (prefixMap T h) (fun _ _ hxy => generated_prefixMap h hxy)
  continuous_toFun := continuous_quot_lift _
    ((stageQuotient T m).continuous.comp (continuous_subtype_val.subtype_mk _))

theorem inclusion_stageMap (T : LevelTree) {n m : ℕ} (h : n ≤ m) (x : Stage T n) :
    inclusion T m (stageMap T h x)=inclusion T n x := by
  induction x using Quotient.inductionOn
  rfl

theorem stageMap_refl (T : LevelTree) (n : ℕ) (x : Stage T n) :
    stageMap T (le_refl n) x=x := by
  apply injective_inclusion T n
  exact inclusion_stageMap T _ x

theorem stageMap_trans (T : LevelTree) {n m k : ℕ} (h : n ≤ m) (j : m ≤ k)
    (x : Stage T n) : stageMap T j (stageMap T h x)=stageMap T (le_trans h j) x := by
  apply injective_inclusion T k
  simp only [inclusion_stageMap]

theorem isClosedEmbedding_stageMap (T : LevelTree) {n m : ℕ} (h : n ≤ m) :
    IsClosedEmbedding (stageMap T h) := by
  apply (stageMap T h).continuous.isClosedEmbedding
  intro x y he
  apply injective_inclusion T n
  simpa only [inclusion_stageMap] using congrArg (inclusion T m) he

theorem stageMap_block (T : LevelTree) {n m : ℕ} (h : n ≤ m)
    (d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageMap T h (stageBlock T n d hd v p)=stageBlock T m d (le_trans hd h) v p := rfl

/-- Whole root marking, before restricting the normal disk or deleting boundary. -/
def stageRootMark (T : LevelTree) (n : ℕ) :
    C(FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T)),Stage T n) :=
  (stageBlock T n 0 (Nat.zero_le n) (rootVertex T)).comp
    ⟨FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)),
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous⟩

theorem stageMap_rootMark (T : LevelTree) {n m : ℕ} (h : n ≤ m)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    stageMap T h (stageRootMark T n a)=stageRootMark T m a := rfl

theorem inclusion_rootMark (T : LevelTree) (n : ℕ)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    (InfiniteCorrected.homeomorph T (inclusion T n (stageRootMark T n a)) : RootHandle T)=
      rootOuter T a := InfiniteCorrected.homeomorph_root_outer T a

/-- The whole increasing diagram is the existing actual block union. -/
def correctedColimitTarget : Prop :=
  ∀ (T : LevelTree) (Y : Type) [TopologicalSpace Y]
    (f : (n : ℕ) → C(Stage T n,Y)),
    (∀ n x, f (n+1) (stageMap T (Nat.le_succ n) x)=f n x) →
    ∃! F : C(InfiniteCorrected.BlockUnion T,Y),
      ∀ n x, F (inclusion T n x)=f n x

end Poincare4D.ActualCorrectedInfiniteCasson
