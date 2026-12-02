import ActualStableStageCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualStableStage
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (Stage stageMap rootMark RootTorus standardMark)
open CassonDesignRealization.ArbitraryTree (rootOuter nodeEmbedding cap outer_not_mem_cap)
open GlobalSelfPlumbing (normalRadius)
open CorrectedPresentation SmoothStageLead SBA5

variable {T : LevelTree} (hT : NoTerminalVertices T)

private theorem root_outsideLevel_zero (a : RootTorus T) :
    standardMark (rootKinks T) a ∈ outsideLevel (definingData T hT) 0 := by
  rintro hm
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hm
  change nodeEmbedding T 0 (T.children 0 v).1
    (cap (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (T.kinkCount 1 v) p) =
      rootOuter T a at hp
  generalize he : T.children 0 v = ev at hp
  rcases ev with ⟨w,k⟩
  have hw := rootVertex_unique T w
  subst w
  change cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) p = rootOuter T a at hp
  exact outer_not_mem_cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) a ⟨p,hp⟩

theorem nonempty_stableDomain (n : ℕ) : Nonempty (stableDomain hT n n) := by
  let r := FiniteKinkPorts.outerRadius (rootKinks T)
  let a : RootTorus T := (⟨(r : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg]
    exact (FiniteKinkPorts.outerRadius_pos _).le⟩, GlobalPlumbingCore.normalZero)
  refine ⟨⟨rootMark T n a, stableDomain_mono hT n (Nat.zero_le n) ?_⟩⟩
  change ((definingData T hT).finiteModel n (rootMark T n a)).val ∈ stableCarrier hT 0
  rw [(definingData T hT).finite_root]
  have ha := root_outsideLevel_zero hT a
  refine ⟨?_,ha⟩
  rintro (hr | hl)
  · change ‖(0 : ℂ)‖ = normalRadius at hr
    norm_num [normalRadius] at hr
  · exact not_mem_limit_of_outsideLevel _ ha hl

/-- The quotient on the exact stable open stage domain. -/
def stablePoint (n : ℕ) (x : stableDomain hT n n) : (definingData T hT).Retained :=
  ⟨(definingData T hT).finitePoint n x.val, (mem_retained_iff_raw _ (region_eq hT) _).mpr x.property.1⟩

theorem stablePoint_range (n : ℕ) :
    range (stablePoint hT n) = interior ((definingData T hT).retainedFiniteImage n) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,hz,hi⟩ := (stable_iff hT n x.val).mpr x.property
    exact (Subtype.ext hz : z = stablePoint hT n x) ▸ hi
  · intro hy
    obtain ⟨x,hx⟩ := interior_subset hy
    refine ⟨⟨x,(stable_iff hT n x).mp ⟨y,hx.symm,hy⟩⟩,Subtype.ext hx⟩

theorem stablePoint_openEmbedding (n : ℕ) : IsOpenEmbedding (stablePoint hT n) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    ((actual_finitePoint_embedding _ (region_eq hT) n).comp IsEmbedding.subtypeVal),?_⟩
  rw [stablePoint_range]
  exact isOpen_interior

theorem stablePoint_stageMap {n m : ℕ} (h : n ≤ m) (x : stableDomain hT n n) :
    stablePoint hT m
      ⟨stageMap T h x.val, stableDomain_mono hT m h ((mem_stableDomain_stageMap hT h).mpr x.property)⟩ =
      stablePoint hT n x :=
  Subtype.ext (finitePoint_stageMap hT h x.val)

/-- Transport exactly the stable restriction of each actual atlas chart. -/
def retainedChart (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph (definingData T hT).Retained H4 :=
  transport (stableDomain hT n n) (nonempty_stableDomain hT n) (stablePoint hT n)
    (stablePoint_openEmbedding hT n) e.val

theorem retainedChart_source (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    (retainedChart hT n e).source = stablePoint hT n '' {x | x.val ∈ e.val.source} :=
  transport_source _ _ _ _ _

theorem retainedChart_apply (n : ℕ) (e : (definingData T hT).FiniteChart n)
    (x : stableDomain hT n n) :
    retainedChart hT n e (stablePoint hT n x) = e.val x.val :=
  transport_apply _ _ _ _ _ x

/-- Orientation of the actual RetainedGeometry.finiteCharts field. -/
def finiteChart (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph H4 (definingData T hT).Retained := (retainedChart hT n e).symm

theorem finiteChart_source (n : ℕ) (e : (definingData T hT).FiniteChart n) :
    (finiteChart hT n e).source =
      {p | p ∈ e.val.target ∧ (definingData T hT).stableFinitePoint n (e.val.symm p)} := by
  ext p
  change p ∈ (retainedChart hT n e).target ↔ _
  constructor
  · intro hp
    have hy := (retainedChart hT n e).map_target hp
    rw [retainedChart_source] at hy
    obtain ⟨x,hx,he⟩ := hy
    have hv : e.val x.val = p := by
      rw [← retainedChart_apply hT n e x, he, (retainedChart hT n e).right_inv hp]
    refine ⟨hv ▸ e.val.map_source hx,?_⟩
    rw [← hv, e.val.left_inv hx]
    exact (stable_iff hT n x.val).mpr x.property
  · rintro ⟨hp,hs⟩
    let x : stableDomain hT n n := ⟨e.val.symm p, (stable_iff hT n _).mp hs⟩
    have hx : stablePoint hT n x ∈ (retainedChart hT n e).source := by
      rw [retainedChart_source]
      exact ⟨x,e.val.map_target hp,rfl⟩
    have hy := (retainedChart hT n e).map_source hx
    rwa [retainedChart_apply hT n e x, show x.val = e.val.symm p from rfl, e.val.right_inv hp] at hy

theorem finiteChart_value (n : ℕ) (e : (definingData T hT).FiniteChart n) (p : H4)
    (hp : p ∈ (finiteChart hT n e).source) :
    (finiteChart hT n e p).val = (definingData T hT).finitePoint n (e.val.symm p) := by
  obtain ⟨ht,hs⟩ := (Set.ext_iff.mp (finiteChart_source hT n e) p).mp hp
  let x : stableDomain hT n n := ⟨e.val.symm p, (stable_iff hT n _).mp hs⟩
  have hx : stablePoint hT n x ∈ (retainedChart hT n e).source := by
    rw [retainedChart_source]
    exact ⟨x,e.val.map_target ht,rfl⟩
  have hv : retainedChart hT n e (stablePoint hT n x) = p :=
    (retainedChart_apply hT n e x).trans (e.val.right_inv ht)
  change ((retainedChart hT n e).symm p).val = (stablePoint hT n x).val
  exact congrArg Subtype.val ((congrArg (retainedChart hT n e).symm hv).symm.trans
    ((retainedChart hT n e).left_inv hx))

end Poincare4D.ActualStableStage
