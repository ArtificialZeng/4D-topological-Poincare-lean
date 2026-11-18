import ActualRetainedRegularInclusion

/-! Stable open stage images in the whole defining quotient away from the
collapsed end set, including the original positive normal boundary. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageSet stageMap)
open CorrectedPresentation
open ActualSBDefining (Exterior)
open CassonDesignRealization.ArbitraryTree (actualFiniteModel)
open ActualStableStage (definingData region_eq finiteModel_val finitePoint_stageMap)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet antitone_levelSet block_not_mem_two_levels)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- The same defining quotient, with only the actual collapsed ends removed. -/
def offLimit : Set (definingData T hT).K :=
  ((definingData T hT).q '' (definingData T hT).limitSet)ᶜ

theorem q_mem_offLimit_iff (x : PlacementContractR3.FullHandle T) :
    (definingData T hT).q x ∈ offLimit hT ↔ x ∉ (definingData T hT).limitSet := by
  constructor
  · intro h hx
    exact h ⟨x,hx,rfl⟩
  · rintro hx ⟨y, hy, he⟩
    have he' := (quotient_singleton_off_limit _ (region_eq hT) hx y).mp he
    exact hx (he' ▸ hy)

theorem finitePoint_mem_offLimit (n : ℕ) (x : Stage T n) :
    (definingData T hT).finitePoint n x ∈ offLimit hT :=
  (q_mem_offLimit_iff hT _).mpr (finiteModel_not_mem_limit _ n x)

theorem retained_subset_offLimit : (definingData T hT).Retained ⊆ offLimit hT := by
  intro x hx
  rintro ⟨y,hy,he⟩
  exact hx ⟨y, Or.inr hy,he⟩

/-- Pull back the complement of the entire depth-(n+1) closed region union,
keeping the whole normal coordinate of the original root handle. -/
def offStageDomain (n m : ℕ) : Opens (Stage T m) :=
  ⟨(fun x => x.val) ⁻¹' outsideLevel (definingData T hT) n,
    (isOpen_outsideLevel _ n).preimage continuous_subtype_val⟩

theorem mem_offStageDomain_stageMap {n m k : ℕ} (h : m ≤ k) {x : Stage T m} :
    stageMap T h x ∈ offStageDomain hT n k ↔ x ∈ offStageDomain hT n m :=
  Iff.rfl

theorem offStageDomain_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) :
    (offStageDomain hT n k : Set (Stage T k)) ⊆ offStageDomain hT m k :=
  fun _ hx hm => hx (antitone_levelSet T (Nat.succ_le_succ h) hm)

theorem mem_range_stageMap_of_offStageDomain {n m : ℕ} (h : n ≤ m)
    {x : Stage T m} (hx : x ∈ offStageDomain hT n m) :
    x ∈ range (stageMap T h) := by
  let u : Exterior T n :=
    ⟨x.val, fun hu => hx (by
      obtain ⟨v,hv⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨v, interior_subset hv⟩)⟩
  refine ⟨(actualFiniteModel T n).symm u, Subtype.ext ?_⟩
  exact congrArg (fun p : Exterior T n => p.val) ((actualFiniteModel T n).apply_symm_apply u)

/-- Every point of stage n, including the entire next attaching boundary,
lies in the off-limit stable domain by stage n+1. -/
theorem stageMap_succ_mem_offStageDomain (n : ℕ) (x : Stage T n) :
    stageMap T (Nat.le_succ n) x ∈ offStageDomain hT (n+1) (n+1) := by
  change x.val ∉ levelSet T (n+2)
  obtain ⟨d,hd⟩ := mem_iUnion.mp x.property
  obtain ⟨v,p,he⟩ := mem_iUnion.mp hd
  intro hx
  exact block_not_mem_two_levels T d.val v p
    (antitone_levelSet T (by omega : d.val+2 ≤ n+2) (he ▸ hx))

theorem q_outsideLevel_subset_offLimit (n : ℕ) :
    (definingData T hT).q '' outsideLevel (definingData T hT) n ⊆ offLimit hT := by
  rintro _ ⟨x,hx,rfl⟩
  exact (q_mem_offLimit_iff hT _).mpr (not_mem_limit_of_outsideLevel _ hx)

theorem iUnion_q_outsideLevel :
    (⋃ n, (definingData T hT).q '' outsideLevel (definingData T hT) n) = offLimit hT := by
  apply Subset.antisymm
  · exact iUnion_subset (q_outsideLevel_subset_offLimit hT)
  · intro y hy
    obtain ⟨x,rfl⟩ := Quot.exists_rep y
    have h := (q_mem_offLimit_iff hT x).mp hy
    have he : ∃ n, x ∈ outsideLevel (definingData T hT) n := by
      simpa only [PlacementContractR3.SBDefiningData.limitSet, outsideLevel, mem_compl_iff, mem_iInter, not_forall] using h
    obtain ⟨n,hn⟩ := he
    exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩

theorem isOpen_offLimit : IsOpen (offLimit hT) := by
  rw [← iUnion_q_outsideLevel hT]
  exact isOpen_iUnion fun n => isOpen_quotient_outsideLevel _ (region_eq hT) n

end Poincare4D.ActualOffLimitStage
