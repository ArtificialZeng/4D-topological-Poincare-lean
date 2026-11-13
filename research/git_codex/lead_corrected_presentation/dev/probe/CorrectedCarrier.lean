import CorrectedQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPresentation
open Set Metric Topology
open FiniteBranchingPlumbingTower
open CassonDesignRealization

/-- The exact existing corrected block-union homeomorphism, followed by the defining quotient. -/
def retainedQuotientMap (T : LevelTree) :
    C(ArbitraryTree.InfiniteCorrected.BlockUnion T,Compactification T) :=
  ⟨fun x => quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T x).val,
    (quotientMap T).continuous.comp
      (continuous_subtype_val.comp (ArbitraryTree.InfiniteCorrected.homeomorph T).continuous)⟩

 theorem retainedQuotientMap_injective (T : LevelTree) : Function.Injective (retainedQuotientMap T) := by
  intro x y h
  change quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T x).val =
    quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T y).val at h
  apply (ArbitraryTree.InfiniteCorrected.homeomorph T).injective
  apply Subtype.ext
  have he : (ArbitraryTree.actualRegions T).quotientMap
      (ArbitraryTree.InfiniteCorrected.homeomorph T x).val =
      (ArbitraryTree.actualRegions T).quotientMap (ArbitraryTree.InfiniteCorrected.homeomorph T y).val := by
    apply (quotientComparison T).injective
    simpa only [quotientComparison_apply] using h
  exact ((ArbitraryTree.actualRegions T).singleton_off_limit
    (ArbitraryTree.InfiniteCorrected.homeomorph T y).property _).mp he

 theorem retainedQuotientMap_block (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    retainedQuotientMap T (ArbitraryTree.InfiniteCorrected.blockIn T d v p) =
      quotientMap T (ArbitraryTree.nodeBlock T d v p) := by
  change quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T
    (ArbitraryTree.InfiniteCorrected.blockIn T d v p)).val = _
  rw [ArbitraryTree.InfiniteCorrected.homeomorph_block]

 theorem retainedQuotientMap_root (T : LevelTree) (a : PlacementContractR3.RootTorus T) :
    retainedQuotientMap T (ArbitraryTree.InfiniteCorrected.blockIn T 0 (rootVertex T)
      (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a)) =
        quotientMap T (ArbitraryTree.rootOuter T a) := by
  change quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T
    (ArbitraryTree.InfiniteCorrected.blockIn T 0 (rootVertex T)
      (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a))).val = _
  rw [ArbitraryTree.InfiniteCorrected.homeomorph_root_outer]

 theorem correctedUnionTarget_holds : correctedUnionTarget := by
  intro T
  refine ⟨ArbitraryTree.InfiniteCorrected.homeomorph T,rfl,?_,?_,?_⟩
  · exact ArbitraryTree.InfiniteCorrected.homeomorph_block T
  · exact ArbitraryTree.InfiniteCorrected.homeomorph_root_outer T
  · exact retainedQuotientMap_injective T

 theorem quotient_mem_end_iff (T : LevelTree) (x : Handle T) :
    quotientMap T x ∈ endSet T ↔ x ∈ limitSet T := by
  constructor
  · rintro ⟨y,hy,he⟩
    rcases (quotientMap_eq_iff T y x).mp he with h | h
    · exact h ▸ hy
    · rw [limitSet_eq]
      apply mem_iInter.mpr
      intro n
      obtain ⟨v,_,hx⟩ := h n
      exact mem_iUnion.mpr ⟨v,hx⟩
  · intro hx
    exact ⟨x,hx,rfl⟩

 theorem retainedQuotientMap_range (T : LevelTree) :
    range (retainedQuotientMap T) = (endSet T)ᶜ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T x).val ∉ endSet T
    rw [quotient_mem_end_iff,limitSet_eq]
    exact (ArbitraryTree.InfiniteCorrected.homeomorph T x).property
  · intro hy
    obtain ⟨x,rfl⟩ := Quot.exists_rep y
    have hx : x ∉ (ArbitraryTree.actualRegions T).limitSet := by
      rw [← limitSet_eq]
      exact fun h => hy ((quotient_mem_end_iff T x).mpr h)
    let p : ArbitraryTree.InfiniteCorrected.Complement T := ⟨x,hx⟩
    refine ⟨(ArbitraryTree.InfiniteCorrected.homeomorph T).symm p,?_⟩
    change quotientMap T (ArbitraryTree.InfiniteCorrected.homeomorph T
      ((ArbitraryTree.InfiniteCorrected.homeomorph T).symm p)).val = quotientMap T x
    rw [Homeomorph.apply_symm_apply]


 theorem root_not_limit (T : LevelTree) (a : PlacementContractR3.RootTorus T) :
    ArbitraryTree.rootOuter T a ∉ limitSet T := by
  rw [limitSet_eq]
  exact ArbitraryTree.rootOuter_not_mem_limit T a

 theorem quotient_root_injective (T : LevelTree) :
    Function.Injective (fun a : PlacementContractR3.RootTorus T => quotientMap T (ArbitraryTree.rootOuter T a)) := by
  intro a b h
  apply ArbitraryTree.quotient_rootOuter_injective T
  apply (quotientComparison T).injective
  simpa only [quotientComparison_apply] using h

 theorem finite_root_eq (T : LevelTree) (m : ℕ) (a : PlacementContractR3.RootTorus T) :
    (PlacementContractR3.rootMark T m a).val = ArbitraryTree.rootOuter T a := by
  change ArbitraryTree.nodeEmbedding T 0 (rootVertex T)
    (ArbitraryTree.block (T.sign 0 (rootVertex T))
      (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a)) = _
  rw [ArbitraryTree.block_outer]
  rfl

 theorem rootMarkTarget_holds : rootMarkTarget :=
  fun T => ⟨root_not_limit T,quotient_root_injective T,finite_root_eq T⟩

 theorem definingDataQuotientComparison_root {T : LevelTree} (D : PlacementContractR3.SBDefiningData T)
    (hregion : D.region = definingRegion T) (a : PlacementContractR3.RootTorus T) :
    definingDataQuotientComparison D hregion (D.closedAttaching a) =
      quotientMap T (ArbitraryTree.rootOuter T a) := rfl

end Poincare4D.CorrectedPresentation
