import ActualFiniteUnchangedPhysicalFrontier
import ActualUnchangedInteriorFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFrontierClassification
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeHalfhandleTailAdjunction
  ActualFiniteSmoothRetainedHalfhandles ActualRegularFootOpenCornerChart ActualTopOpenCorner
  ActualUnchangedPhysicalFrontier ActualOpenHalfhandleFootPairChart ActualUnchangedInteriorFrontier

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

/-- The SAME complete finite enlarged tail, with no modification of its data. -/
def enlarged : Set (CappedCylinder (U:Set P)) :=
  Aplus R n (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)

/-- At an unchanged frontier point, actual old retention and the original
regular height are DERIVED from the actual frontier, not new inputs. -/
theorem unmodified_frontier_retained_and_level (x : CappedCylinder (U:Set P))
    (hx : x ∈ frontier (enlarged F)) (hfree : x ∉ finiteWholeObstacle F) :
    x ∈ retainedSet R n ∧ R.function x = R.inputs.level n := by
  have hc : x ∈ closure (enlarged F) := hx.1
  have hclosed : IsClosed (enlarged F) := F.isClosed
  have hxA : x ∈ enlarged F := by rwa [hclosed.closure_eq] at hc
  have hret : x ∈ retainedSet R n :=
    (Aplus_iff_retained_of_not_whole F x hfree).mp hxA
  refine ⟨hret,?_⟩
  by_contra hne
  have hlt : R.inputs.level n < R.function x := lt_of_le_of_ne hret.1 (Ne.symm hne)
  obtain ⟨V,hV,hRV,hactual⟩ := exists_actual_retention_neighborhood R n
  let O : Set (CappedCylinder (U:Set P)) := V ∩ {y | R.inputs.level n < R.function y}
  have hO : IsOpen O := hV.inter (isOpen_lt continuous_const R.data.smooth.continuous)
  have hxO : x ∈ O := ⟨hRV hret,hlt⟩
  have hOA : O ⊆ enlarged F := by
    intro y hy
    exact F.old_subset ((hactual y hy.1).mpr hy.2.le)
  have hxInterior : x ∈ interior (enlarged F) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds hxO) hOA)
  exact hx.2 hxInterior

/-- EVERY unchanged bottom frontier point receives the actual full finite
Aplus chart without supplying retained membership or a level equation. -/
theorem exists_bottom_unmodified_frontier_chart (p : P)
    (hx : bottom (U:Set P) p ∈ frontier (enlarged F))
    (hfree : bottom (U:Set P) p ∉ finiteWholeObstacle F) :
    ∃ φ : OpenPartialHomeomorph OpenFootModel (CappedCylinder (U:Set P)),
      bottom (U:Set P) p ∈ φ.target ∧ ∀ y ∈ φ.source,
        φ y ∉ finiteWholeObstacle F ∧
        (φ y ∈ enlarged F ↔ 0 ≤ y.1.1) ∧
        (φ y ∈ range (bottom (U:Set P)) ↔ (y.2:ℝ)=0) ∧
        φ y ∉ range (top (U:Set P)) := by
  obtain ⟨hret,hlevel⟩ := unmodified_frontier_retained_and_level F _ hx hfree
  exact exists_actual_bottom_unchanged_frontier_chart F p hret hlevel hfree

/-- The literal top, on its genuine U-valued physical end. -/
theorem exists_top_unmodified_frontier_chart (p : U)
    (hx : top (U:Set P) p ∈ frontier (enlarged F))
    (hfree : top (U:Set P) p ∉ finiteWholeObstacle F) :
    ∃ φ : OpenPartialHomeomorph TopOpenModel (CappedCylinder (U:Set P)),
      top (U:Set P) p ∈ φ.target ∧ ∀ y ∈ φ.source,
        φ y ∉ finiteWholeObstacle F ∧
        (φ y ∈ enlarged F ↔ 0 ≤ y.1.1) ∧
        (φ y ∈ range (top (U:Set P)) ↔ (y.2:ℝ)=0) ∧
        φ y ∉ range (bottom (U:Set P)) := by
  obtain ⟨hret,hlevel⟩ := unmodified_frontier_retained_and_level F _ hx hfree
  exact exists_actual_top_unchanged_frontier_chart F p hret hlevel hfree

/-- The real ambient IFT chart, upgraded to the literal full enlarged tail.
Strict clock is only a branch condition, not a boundaryless-W hypothesis. -/
theorem exists_interior_unmodified_frontier_chart (x : CappedCylinder (U:Set P))
    (hx : x ∈ frontier (enlarged F)) (hfree : x ∉ finiteWholeObstacle F)
    (hclock : 0 < (x.val.2:ℝ) ∧ (x.val.2:ℝ) < 1) :
    ∃ φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 4)) (CappedCylinder (U:Set P)),
      x ∈ φ.target ∧ (φ.symm x).1=0 ∧ ∀ y ∈ φ.source,
        (φ y ∈ enlarged F ↔ 0 ≤ y.1) ∧
        R.function (φ y)=R.inputs.level n+y.1 ∧
        φ y ∉ finiteWholeObstacle F ∧
        φ y ∉ range (bottom (U:Set P)) ∧ φ y ∉ range (top (U:Set P)) := by
  obtain ⟨hret,hlevel⟩ := unmodified_frontier_retained_and_level F x hx hfree
  obtain ⟨φ,hxφ,hcenter,hall⟩ := exists_actual_unchanged_interior_chart R n x hret hlevel hclock
    (finiteWholeObstacle F) (finiteWholeObstacle_closed F) hfree
  refine ⟨φ,hxφ,hcenter,?_⟩
  intro y hy
  obtain ⟨hretained,hheight,havoid,hbottom,htop⟩ := hall y hy
  exact ⟨(Aplus_iff_retained_of_not_whole F (φ y) havoid).trans hretained,
    hheight,havoid,hbottom,htop⟩

end Poincare4D.ActualFrontierClassification

