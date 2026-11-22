import ActualOffLimitStageCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open CorrectedPresentation SmoothStageLead SBA5
open ActualStableStage (definingData region_eq finitePoint_stageMap)

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem nonempty_offStageDomain (n : ℕ) : Nonempty (offStageDomain hT n n) := by
  obtain ⟨x⟩ := ActualStableStage.nonempty_stableDomain hT n
  exact ⟨⟨x.val,x.property.2⟩⟩

/-- The literal finite point on the open stage domain, now retaining the rim. -/
def offLimitPoint (n : ℕ) (x : offStageDomain hT n n) : offLimit hT :=
  ⟨(definingData T hT).finitePoint n x.val, finitePoint_mem_offLimit hT n x.val⟩

theorem offLimitPoint_range (n : ℕ) :
    range (offLimitPoint hT n) =
      Subtype.val ⁻¹' ((definingData T hT).q '' outsideLevel (definingData T hT) n) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.val,x.property,rfl⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨z,hz⟩ := outsideLevel_finitePoint (definingData T hT) hx
    have hz' : z.val = x := (quotient_singleton_off_limit _ (region_eq hT)
      (not_mem_limit_of_outsideLevel _ hx) _).mp hz
    refine ⟨⟨z,?_⟩,Subtype.ext (hz.trans he)⟩
    change z.val ∈ outsideLevel (definingData T hT) n
    rwa [hz']

theorem offLimitPoint_openEmbedding (n : ℕ) : IsOpenEmbedding (offLimitPoint hT n) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    ((actual_finitePoint_embedding _ (region_eq hT) n).comp IsEmbedding.subtypeVal),?_⟩
  rw [offLimitPoint_range]
  exact (isOpen_quotient_outsideLevel _ (region_eq hT) n).preimage continuous_subtype_val

theorem offLimitPoint_stageMap {n m : ℕ} (h : n ≤ m) (x : offStageDomain hT n n) :
    offLimitPoint hT m
      ⟨stageMap T h x.val, offStageDomain_mono hT m h ((mem_offStageDomain_stageMap hT h).mpr x.property)⟩ =
      offLimitPoint hT n x :=
  Subtype.ext (finitePoint_stageMap hT h x.val)

/-- The certified atlas chart on the full off-limit stable stage domain. -/
def offLimitChart (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph (offLimit hT) H4 :=
  transport (offStageDomain hT n n) (nonempty_offStageDomain hT n) (offLimitPoint hT n)
    (offLimitPoint_openEmbedding hT n) e.val

theorem offLimitChart_source (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    (offLimitChart hT n e).source = offLimitPoint hT n '' {x | x.val ∈ e.val.source} :=
  transport_source _ _ _ _ _

theorem offLimitChart_apply (n : ℕ) (e : (definingData T hT).FiniteChart n)
    (x : offStageDomain hT n n) :
    offLimitChart hT n e (offLimitPoint hT n x) = e.val x.val :=
  transport_apply _ _ _ _ _ x

/-- H4-to-quotient orientation, with the same finite coordinate formulas. -/
def offLimitFiniteChart (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph H4 (offLimit hT) := (offLimitChart hT n e).symm

theorem offLimitFiniteChart_source (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    (offLimitFiniteChart hT n e).source =
      {p | p ∈ e.val.target ∧ e.val.symm p ∈ offStageDomain hT n n} := by
  ext p
  change p ∈ (offLimitChart hT n e).target ↔ _
  constructor
  · intro hp
    have hy := (offLimitChart hT n e).map_target hp
    rw [offLimitChart_source] at hy
    obtain ⟨x,hx,he⟩ := hy
    have hv : e.val x.val = p := by
      rw [← offLimitChart_apply hT n e x, he, (offLimitChart hT n e).right_inv hp]
    refine ⟨hv ▸ e.val.map_source hx,?_⟩
    rw [← hv, e.val.left_inv hx]
    exact x.property
  · rintro ⟨hp,hs⟩
    let x : offStageDomain hT n n := ⟨e.val.symm p, hs⟩
    have hx : offLimitPoint hT n x ∈ (offLimitChart hT n e).source := by
      rw [offLimitChart_source]
      exact ⟨x,e.val.map_target hp,rfl⟩
    have hy := (offLimitChart hT n e).map_source hx
    rwa [offLimitChart_apply hT n e x, show x.val = e.val.symm p from rfl, e.val.right_inv hp] at hy

theorem offLimitFiniteChart_value (n : ℕ) (e : (definingData T hT).FiniteChart n) (p : H4)
    (hp : p ∈ (offLimitFiniteChart hT n e).source) :
    (offLimitFiniteChart hT n e p).val = (definingData T hT).finitePoint n (e.val.symm p) := by
  obtain ⟨ht,hs⟩ := (Set.ext_iff.mp (offLimitFiniteChart_source hT n e) p).mp hp
  let x : offStageDomain hT n n := ⟨e.val.symm p, hs⟩
  have hx : offLimitPoint hT n x ∈ (offLimitChart hT n e).source := by
    rw [offLimitChart_source]
    exact ⟨x,e.val.map_target ht,rfl⟩
  have hv : offLimitChart hT n e (offLimitPoint hT n x) = p :=
    (offLimitChart_apply hT n e x).trans (e.val.right_inv ht)
  change ((offLimitChart hT n e).symm p).val = (offLimitPoint hT n x).val
  exact congrArg Subtype.val ((congrArg (offLimitChart hT n e).symm hv).symm.trans
    ((offLimitChart hT n e).left_inv hx))

/-- The previous finite chart extends with its entire source and old pointwise formula. -/
theorem retainedFiniteChart_extends (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    (ActualStableStage.finiteChart hT n e).source ⊆ (offLimitFiniteChart hT n e).source ∧
      ∀ p ∈ (ActualStableStage.finiteChart hT n e).source,
        (offLimitFiniteChart hT n e p).val = (ActualStableStage.finiteChart hT n e p).val := by
  have h : (ActualStableStage.finiteChart hT n e).source ⊆ (offLimitFiniteChart hT n e).source := by
    rw [ActualStableStage.finiteChart_source, offLimitFiniteChart_source]
    exact fun _ hp => ⟨hp.1, ((ActualStableStage.stable_iff hT n _).mp hp.2).2⟩
  exact ⟨h, fun p hp => (offLimitFiniteChart_value hT n e p (h hp)).trans
    (ActualStableStage.finiteChart_value hT n e p hp).symm⟩

end Poincare4D.ActualOffLimitStage
