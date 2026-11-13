import PrefixComparisonTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPrefixComparison
open Set Topology Function
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Evaluation is fixed by the original corrected quotient, never chosen from
an abstract recognition theorem. -/
def read (T : LevelTree) (m : ℕ) :
    C(ActualCorrectedInfiniteCasson.Stage T m,RootHandle T) :=
  ⟨fun x => (InfiniteCorrected.homeomorph T
    (ActualCorrectedInfiniteCasson.inclusion T m x)).val,
    continuous_subtype_val.comp ((InfiniteCorrected.homeomorph T).continuous.comp
      (ActualCorrectedInfiniteCasson.continuous_inclusion T m))⟩

theorem read_mem (T : LevelTree) (m : ℕ)
    (x : ActualCorrectedInfiniteCasson.Stage T m) : read T m x ∈ PlacementContractR3.stageSet T m := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    exact mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩

def evaluation (T : LevelTree) (m : ℕ) :
    C(ActualCorrectedInfiniteCasson.Stage T m,PlacementContractR3.Stage T m) :=
  ⟨fun x => ⟨read T m x,read_mem T m x⟩,(read T m).continuous.subtype_mk _⟩

theorem evaluation_block (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    evaluation T m (ActualCorrectedInfiniteCasson.stageBlock T m d hd v p) =
      PlacementContractR3.blockIn T m d hd v p := rfl

theorem evaluation_injective (T : LevelTree) (m : ℕ) : Injective (evaluation T m) := by
  intro x y h
  apply ActualCorrectedInfiniteCasson.injective_inclusion T m
  apply (InfiniteCorrected.homeomorph T).injective
  apply Subtype.ext
  exact congrArg (fun z : PlacementContractR3.Stage T m => z.val) h

theorem evaluation_surjective (T : LevelTree) (m : ℕ) : Surjective (evaluation T m) := by
  rintro ⟨x,hx⟩
  obtain ⟨d,hv⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hv
  refine ⟨ActualCorrectedInfiniteCasson.stageBlock T m d.val (Nat.le_of_lt_succ d.isLt) v p,?_⟩
  apply Subtype.ext
  exact hp

/-- Compact finite adjunction, Hausdorff actual subspace: the forced continuous
bijection is a homeomorphism. The source contains no terminal cap. -/
def homeomorph (T : LevelTree) (m : ℕ) :
    ActualCorrectedInfiniteCasson.Stage T m ≃ₜ PlacementContractR3.Stage T m :=
  (Equiv.ofBijective (evaluation T m)
    ⟨evaluation_injective T m,evaluation_surjective T m⟩).toHomeomorphOfContinuousClosed
      (evaluation T m).continuous (evaluation T m).continuous.isClosedMap

theorem homeomorph_block (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    homeomorph T m (ActualCorrectedInfiniteCasson.stageBlock T m d hd v p) =
      PlacementContractR3.blockIn T m d hd v p := rfl

theorem homeomorph_root (T : LevelTree) (m : ℕ) (a : PlacementContractR3.RootTorus T) :
    homeomorph T m (ActualCorrectedInfiniteCasson.stageRootMark T m a) =
      PlacementContractR3.rootMark T m a := rfl

theorem homeomorph_naturality (T : LevelTree) {n m : ℕ} (h : n ≤ m)
    (x : ActualCorrectedInfiniteCasson.Stage T n) :
    homeomorph T m (ActualCorrectedInfiniteCasson.stageMap T h x) =
      PlacementContractR3.stageMap T h (homeomorph T n x) := by
  apply Subtype.ext
  exact congrArg (fun z => (InfiniteCorrected.homeomorph T z).val)
    (ActualCorrectedInfiniteCasson.inclusion_stageMap T h x)

theorem homeomorph_base (T : LevelTree)
    (p : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :
    homeomorph T 0 (ActualCorrectedInfiniteCasson.rootStageHomeomorph T p) =
      PlacementContractR3.blockIn T 0 0 le_rfl (rootVertex T) p := rfl

end Poincare4D.CorrectedPrefixComparison
