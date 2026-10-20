import UnchangedPhysicalCharts
import ActualFiniteSmoothRetainedHalfhandles

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualUnchangedPhysicalFrontier
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeHalfhandleTailAdjunction
  ActualFiniteSmoothRetainedHalfhandles ActualRegularFootOpenCornerChart ActualTopOpenCorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt] {n : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
  {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
  {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level n)
    {x | ProperCobordism.bottom (U:Set P) x ∈ retainedSet R n}}
  {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (ProperCobordism.bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
  {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
  {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level n)
    {x | ProperCobordism.top (U:Set P) x ∈ retainedSet R n}}
  {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (ProperCobordism.top (U:Set P))}



variable (F : FiniteSmoothRetainedFamily R n Tb Cb Hb Tt Ct Ht)

/-- The complete finite obstacle consists of ALL actual whole five-dimensional
images, not just feet, cores, selected marks or one endpoint family. -/
def finiteWholeObstacle : Set (CappedCylinder (U:Set P)) :=
  ⋃s : Sum Ib Jt, match s with
    | .inl i => range (F.Sb i).calibrated.map
    | .inr j => range (F.St j).calibrated.map

/-- Finite whole images are closed from their actual closed embeddings. -/
theorem finiteWholeObstacle_closed : IsClosed (finiteWholeObstacle F) := by
  apply isClosed_iUnion_of_finite
  intro s
  cases s with
  | inl i => exact (F.Sb i).calibrated.closed_embedding.isClosed_range
  | inr j => exact (F.St j).calibrated.closed_embedding.isClosed_range

/-- Away from the COMPLETE added whole-image obstacle, literal actual Aplus
membership is old retained membership. This is not a global set equality. -/
theorem Aplus_iff_retained_of_not_whole (w : CappedCylinder (U:Set P))
    (hw : w∉finiteWholeObstacle F) :
    w∈Aplus R n (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) ↔
      w∈retainedSet R n := by
  constructor
  · rintro ((hold|hb)|ht)
    · exact hold
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      exact (hw (mem_iUnion.mpr ⟨Sum.inl i,hi⟩)).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
      exact (hw (mem_iUnion.mpr ⟨Sum.inr j,hj⟩)).elim
  · intro h
    exact Or.inl (Or.inl h)

/-- Any actual DS141 family admits a true height/physical-normal corner chart
at each retained original bottom level point outside every added whole image.
No coherence or physical-clock law for its opaque old G is assumed. -/
theorem exists_actual_bottom_unchanged_frontier_chart (p : P)
    (hret : bottom (U:Set P) p∈retainedSet R n)
    (hlevel : R.function (bottom (U:Set P) p)=R.inputs.level n)
    (hp : bottom (U:Set P) p∉finiteWholeObstacle F) :
    ∃φ : OpenPartialHomeomorph OpenFootModel (CappedCylinder (U:Set P)),
      bottom (U:Set P) p∈φ.target ∧
      ∀y∈φ.source, φ y∉finiteWholeObstacle F ∧
        (φ y∈Aplus R n (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) ↔ 0≤y.1.1) ∧
        (φ y∈range (bottom (U:Set P)) ↔ (y.2:ℝ)=0) ∧
        φ y∉range (top (U:Set P)) := by
  obtain ⟨_D,_V,_hV,_hsub,φ,_hφ,hpφ,hall⟩ :=
    exists_bottom_chart_avoiding_closed R n p hret hlevel
      (finiteWholeObstacle F) (finiteWholeObstacle_closed F) hp
  refine ⟨φ,hpφ,?_⟩
  intro y hy
  obtain ⟨hfree,hraw,hbottom,htop⟩ := hall y hy
  exact ⟨hfree,(Aplus_iff_retained_of_not_whole F (φ y) hfree).trans hraw,hbottom,htop⟩

/-- Literal U-valued top mirror on the SAME actual finite enlarged tail. -/
theorem exists_actual_top_unchanged_frontier_chart (p : U)
    (hret : top (U:Set P) p∈retainedSet R n)
    (hlevel : R.function (top (U:Set P) p)=R.inputs.level n)
    (hp : top (U:Set P) p∉finiteWholeObstacle F) :
    ∃φ : OpenPartialHomeomorph TopOpenModel (CappedCylinder (U:Set P)),
      top (U:Set P) p∈φ.target ∧
      ∀y∈φ.source, φ y∉finiteWholeObstacle F ∧
        (φ y∈Aplus R n (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) ↔ 0≤y.1.1) ∧
        (φ y∈range (top (U:Set P)) ↔ (y.2:ℝ)=0) ∧
        φ y∉range (bottom (U:Set P)) := by
  obtain ⟨_D,_V,_hV,_hsub,φ,_hφ,hpφ,hall⟩ :=
    exists_top_chart_avoiding_closed R n p hret hlevel
      (finiteWholeObstacle F) (finiteWholeObstacle_closed F) hp
  refine ⟨φ,hpφ,?_⟩
  intro y hy
  obtain ⟨hfree,hraw,htop,hbottom⟩ := hall y hy
  exact ⟨hfree,(Aplus_iff_retained_of_not_whole F (φ y) hfree).trans hraw,htop,hbottom⟩

end Poincare4D.ActualUnchangedPhysicalFrontier
