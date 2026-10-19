import Poincare4D.InfiniteBranchingFinalTopology
import Poincare4D.BranchingAtlas

/-! The literal boundary of the actual infinite branching quotient.
Finite physical boundaries are compatible under every real system map.
Full quotient representative comparison gives exact inclusion preimages,
and actual finite charts produce compatible charts on the actual limit. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold

namespace Poincare4D.InfiniteBranchingPlumbingTower.Boundary

open Set Metric Topology GlobalSelfPlumbing DifferentialGeometry.Topology
open HalfSpaceBoundaryRestriction

theorem step_boundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ)
    (x:FiniteBranchingPlumbingTower.Stage T n) :
    FiniteBranchingPlumbingTower.step T n x∈FiniteBranchingPlumbingTower.physicalBoundary T (n+1) ↔
      x∈FiniteBranchingPlumbingTower.keptStage T n (FiniteBranchingPlumbingTower.physicalBoundary T n) :=
  MarkedAdjunctionBoundary.lower_mem_iff _ _
    (FiniteKinkMarkedAttachment.injective_childMark (FiniteBranchingPlumbingTower.childSign T n))
    (FiniteBranchingPlumbingTower.injective_markedAttachingMap T n) _ _ (FiniteBranchingPlumbingTower.markEdge T n)
    (FiniteBranchingPlumbingTower.childMark_mem_kept_iff T n)
    (FiniteBranchingPlumbingTower.markedAttachingMap_mem_kept_iff T n) x

theorem step_boundary_iff_of_away (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ)
    (x:FiniteBranchingPlumbingTower.Stage T n)
    (hx:x∉Set.range (FiniteBranchingPlumbingTower.markedAttachingMap T n)) :
    FiniteBranchingPlumbingTower.step T n x∈FiniteBranchingPlumbingTower.physicalBoundary T (n+1) ↔
      x∈FiniteBranchingPlumbingTower.physicalBoundary T n :=
  (step_boundary_iff T n x).trans (and_iff_left (by rintro ⟨a,_,h⟩; exact hx ⟨a,h⟩))

abbrev Model := EuclideanHalfSpace 4

def openBoundary (T:FiniteBranchingPlumbingTower.LevelTree) (n : ℕ) : Set (OpenStage T n) :=
  Subtype.val ⁻¹' FiniteBranchingPlumbingTower.physicalBoundary T n

def physicalBoundaryLimit (T:FiniteBranchingPlumbingTower.LevelTree) : Set (Limit T) :=
  ⋃ n, (system T).incl n '' openBoundary T n

theorem step_mem_openBoundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n : ℕ) (x : OpenStage T n) :
    step T n x ∈ openBoundary T (n + 1) ↔ x ∈ openBoundary T n :=
  step_boundary_iff_of_away T n x.val x.property

theorem map_mem_openBoundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) {k ℓ : ℕ} (h : k ≤ ℓ)
    (x : OpenStage T k) :
    (system T).map h x ∈ openBoundary T ℓ ↔ x ∈ openBoundary T k := by
  induction ℓ, h using Nat.le_induction with
  | base => rw [(system T).map_self]
  | succ ℓ hkℓ ih =>
    rw [← (system T).map_map hkℓ (Nat.le_succ ℓ), system_map_succ]
    exact (step_mem_openBoundary_iff T ℓ ((system T).map hkℓ x)).trans ih

theorem incl_mem_physicalBoundaryLimit_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n : ℕ)
    (x : OpenStage T n) :
    (system T).incl n x ∈ physicalBoundaryLimit T ↔
      x.val ∈ FiniteBranchingPlumbingTower.physicalBoundary T n := by
  constructor
  · intro hx
    obtain ⟨m, y, hy, he⟩ := mem_iUnion.mp hx
    obtain ⟨k, hm, hn, heq⟩ := Quotient.exact he
    have hyk : (system T).map hm y ∈ openBoundary T k :=
      (map_mem_openBoundary_iff T hm y).mpr hy
    have hxk : (system T).map hn x ∈ openBoundary T k := heq ▸ hyk
    exact (map_mem_openBoundary_iff T hn x).mp hxk
  · intro hx
    exact mem_iUnion.mpr ⟨n, x, hx, rfl⟩

/-- The old strict attaching interiors become interior; their edges stay.
This is the exact preimage for every point of a whole compact stage. -/
theorem wholeInclusion_mem_boundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ)
    (x:FiniteBranchingPlumbingTower.Stage T n) :
    wholeInclusion T n x∈physicalBoundaryLimit T ↔
      x∈FiniteBranchingPlumbingTower.keptStage T n (FiniteBranchingPlumbingTower.physicalBoundary T n) :=
  (incl_mem_physicalBoundaryLimit_iff T (n+1) (stageToOpen T n x)).trans (step_boundary_iff T n x)

theorem preimage_wholeInclusion_boundary (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ) :
    wholeInclusion T n ⁻¹' physicalBoundaryLimit T=
      FiniteBranchingPlumbingTower.keptStage T n (FiniteBranchingPlumbingTower.physicalBoundary T n) := by
  ext x
  exact wholeInclusion_mem_boundary_iff T n x

theorem wholeInclusion_mark_mem_boundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ)
    (a:FiniteKinkMarkedAttachment.Trace (FiniteBranchingPlumbingTower.childCount T n)) :
    wholeInclusion T n (FiniteBranchingPlumbingTower.markedAttachingMap T n a)∈physicalBoundaryLimit T ↔
      a∈FiniteBranchingPlumbingTower.markEdge T n :=
  (wholeInclusion_mem_boundary_iff T n _).trans (FiniteBranchingPlumbingTower.markedAttachingMap_mem_kept_iff T n a)

/-- The original outer marking is retained as a full embedded solid
torus on the literal limit boundary. Its closed transverse disk is intact. -/
def rootMark (T:FiniteBranchingPlumbingTower.LevelTree) :
    C(FiniteKinkMarkedAttachment.Trace (T.kinkCount 0),Limit T) :=
  (wholeInclusion T 0).comp (FiniteBranchingPlumbingTower.outerMark T 0)

theorem isClosedEmbedding_rootMark (T:FiniteBranchingPlumbingTower.LevelTree) :
    IsClosedEmbedding (rootMark T) :=
  (isClosedEmbedding_wholeInclusion T 0).comp (FiniteBranchingPlumbingTower.isClosedEmbedding_outerMark T 0)

theorem rootMark_mem_boundary (T:FiniteBranchingPlumbingTower.LevelTree)
    (a:FiniteKinkMarkedAttachment.Trace (T.kinkCount 0)) : rootMark T a∈physicalBoundaryLimit T := by
  apply (wholeInclusion_mem_boundary_iff T 0 _).mpr
  constructor
  · change FiniteKinkPlumbing.outerMark (T.sign 0 a.1) a.2∈FiniteKinkBoundary.boundarySet _
    apply (FiniteKinkBoundary.outsideInclusion_mem_iff _ _).mpr
    exact (FiniteKinkBoundary.outsideBoundary_iff _).mpr (Or.inl (mem_sphere_zero_iff_norm.mp a.2.1.2))
  · rintro ⟨b,_,he⟩
    exact FiniteBranchingPlumbingTower.frontierPort_not_outerTrace T 0 b.1 _ b.2 ⟨a,he.symm⟩

/-- Even a leaf that disappears from later frontier index sets remains
in the complete-stage exhaustion, with all its actual retained boundary. -/
theorem leaf_boundary_iff (T:FiniteBranchingPlumbingTower.LevelTree) (n:ℕ)
    (v:FiniteBranchingPlumbingTower.Vertex T n) (hv:T.kinkCount n v=0)
    (x:FiniteKinkPlumbing.Space (T.sign n v)) :
    wholeInclusion T n (FiniteBranchingPlumbingTower.frontierInclusion T n ⟨v,x⟩)∈physicalBoundaryLimit T ↔
      FiniteBranchingPlumbingTower.frontierInclusion T n ⟨v,x⟩∈FiniteBranchingPlumbingTower.physicalBoundary T n := by
  have hn:FiniteBranchingPlumbingTower.frontierInclusion T n ⟨v,x⟩∉
      range (FiniteBranchingPlumbingTower.markedAttachingMap T n) := by
    rintro ⟨a,he⟩
    have hpoint:FiniteBranchingPlumbingTower.frontierMark T n a=⟨v,x⟩ :=
      (FiniteBranchingPlumbingTower.isClosedEmbedding_frontierInclusion T n).injective he
    have hnode:a.1.1=v := congrArg Sigma.fst hpoint
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq a.1.2.isLt ((congrArg (T.kinkCount n) hnode).trans hv))
  exact (wholeInclusion_mem_boundary_iff T n _).trans
    (and_iff_left (by rintro ⟨a,_,he⟩; exact hn ⟨a,he⟩))

theorem preimage_incl_physicalBoundaryLimit (T:FiniteBranchingPlumbingTower.LevelTree) (n : ℕ) :
    (system T).incl n ⁻¹' physicalBoundaryLimit T = openBoundary T n := by
  ext x
  exact incl_mem_physicalBoundaryLimit_iff T n x

theorem isClosed_openBoundary (T:FiniteBranchingPlumbingTower.LevelTree) (n : ℕ) : IsClosed (openBoundary T n) :=
  (FiniteBranchingPlumbingTower.isClosed_physicalBoundary T n).preimage continuous_subtype_val

/-- Closedness is proved by the actual sequential quotient topology and
its complete inclusion preimages, without a C¹ chart-independence theorem. -/
theorem isClosed_physicalBoundaryLimit (T:FiniteBranchingPlumbingTower.LevelTree) : IsClosed (physicalBoundaryLimit T) := by
  rw [← isOpen_compl_iff, (system T).isOpen_iff_incl]
  intro n
  rw [preimage_compl, preimage_incl_physicalBoundaryLimit]
  exact (isClosed_openBoundary T n).isOpen_compl

theorem exists_compatible_chart_limit (T:FiniteBranchingPlumbingTower.LevelTree) (z : Limit T) :
    ∃ e : OpenPartialHomeomorph (Limit T) Model,
      z ∈ e.source ∧ Compatible e (physicalBoundaryLimit T) := by
  obtain ⟨n, x, rfl⟩ := (system T).exists_incl_eq z
  let : Nonempty (OpenStage T n) := ⟨x⟩
  obtain ⟨e, he, hcomp⟩ := FiniteBranchingPlumbingTower.exists_compatible_chart T n x.val
  have hs := (isOpen_openStage T n).isOpenEmbedding_subtypeVal
  have ht := (system T).incl_isOpenEmb n
  refine ⟨ActualAttachmentAtlas.transportChart _ hs _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ hs _ ht e x he, ?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp y.val hy).trans (incl_mem_physicalBoundaryLimit_iff T n y).symm

def boundaryChart_limit (T:FiniteBranchingPlumbingTower.LevelTree) (z : Limit T) :
    OpenPartialHomeomorph (Limit T) Model :=
  (exists_compatible_chart_limit T z).choose

theorem boundaryChart_limit_mem_source (T:FiniteBranchingPlumbingTower.LevelTree) (z : Limit T) :
    z ∈ (boundaryChart_limit T z).source := (exists_compatible_chart_limit T z).choose_spec.1

theorem boundaryChart_limit_compatible (T:FiniteBranchingPlumbingTower.LevelTree) (z : Limit T) :
    Compatible (boundaryChart_limit T z) (physicalBoundaryLimit T) :=
  (exists_compatible_chart_limit T z).choose_spec.2

@[instance_reducible]
def boundaryChartedSpace_limit (T:FiniteBranchingPlumbingTower.LevelTree) : ChartedSpace Model (Limit T) where
  atlas := range (boundaryChart_limit T)
  chartAt z := boundaryChart_limit T z
  mem_chart_source z := boundaryChart_limit_mem_source T z
  chart_mem_atlas z := mem_range_self z

theorem isBoundaryPoint_iff (T:FiniteBranchingPlumbingTower.LevelTree) (z : Limit T) :
    letI := boundaryChartedSpace_limit T
    (𝓡∂ 4).IsBoundaryPoint z ↔ z ∈ physicalBoundaryLimit T := by
  let : ChartedSpace Model (Limit T) := boundaryChartedSpace_limit T
  change (boundaryChart_limit T z z).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (boundaryChart_limit T z z).val 0 ↔ _
  simpa only [eq_comm] using
    boundaryChart_limit_compatible T z z (boundaryChart_limit_mem_source T z)

theorem manifoldBoundary_eq (T:FiniteBranchingPlumbingTower.LevelTree) :
    letI := boundaryChartedSpace_limit T
    (𝓡∂ 4).boundary (Limit T) = physicalBoundaryLimit T := by
  let : ChartedSpace Model (Limit T) := boundaryChartedSpace_limit T
  ext z
  exact isBoundaryPoint_iff T z

theorem isManifold_zero (T:FiniteBranchingPlumbingTower.LevelTree) :
    letI := boundaryChartedSpace_limit T
    IsManifold (𝓡∂ 4) 0 (Limit T) := by
  infer_instance

end Poincare4D.InfiniteBranchingPlumbingTower.Boundary
