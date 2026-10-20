import ActualStrictHalfhandleInterior
import ActualFiniteSmoothRetainedHalfhandles

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualStrictHalfhandleInterior
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualSmoothRetainedHalfhandle ActualWholeHalfhandleTailAdjunction
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

variable {Ib Jt : Type}
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}


/-- This member of ANY actual finite family contributes its strict whole
points to the ambient interior of that family's literal enlarged tail. -/
theorem bottom_mem_interior_Aplus
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (i : Ib)
    (hd0 : deriv (fun t => R.bottom_function ((Tb i).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<(F.Sb i).calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    (F.Sb i).calibrated.map q∈interior
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated)) := by
  apply interior_mono (show retainedSet R m∪range (F.Sb i).calibrated.map⊆
    Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) from ?_)
    (Bottom.strict_mem_interior (F.Sb i) hd0 hd1 q hn hs)
  exact union_subset F.old_subset (bottom_range_subset_Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) i)

/-- The same conclusion at the genuine U-valued top, with no change of W. -/
theorem top_mem_interior_Aplus
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (j : Jt)
    (hd0 : deriv (fun t => R.top_function ((Tt j).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<(F.St j).calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    (F.St j).calibrated.map q∈interior
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated)) := by
  apply interior_mono (show retainedSet R m∪range (F.St j).calibrated.map⊆
    Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) from ?_)
    (Top.strict_mem_interior (F.St j) hd0 hd1 q hn hs)
  exact union_subset F.old_subset (top_range_subset_Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated) j)

/-- A complete strict bottom whole point cannot be on the enlarged frontier. -/
theorem bottom_not_mem_frontier_Aplus
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (i : Ib)
    (hd0 : deriv (fun t => R.bottom_function ((Tb i).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<(F.Sb i).calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    (F.Sb i).calibrated.map q∉frontier
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated)) := by
  intro hf
  exact hf.2 (bottom_mem_interior_Aplus R F i hd0 hd1 q hn hs)

/-- The same frontier exclusion for the genuine top whole image. -/
theorem top_not_mem_frontier_Aplus
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (j : Jt)
    (hd0 : deriv (fun t => R.top_function ((Tt j).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<(F.St j).calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    (F.St j).calibrated.map q∉frontier
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated)) := by
  intro hf
  exact hf.2 (top_mem_interior_Aplus R F j hd0 hd1 q hn hs)

/-- Therefore a frontier point in this actual bottom whole image must lie
on its normal boundary or roof; axial feet alone are not frontier cases. -/
theorem bottom_frontier_normal_or_roof
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (i : Ib)
    (hd0 : deriv (fun t => R.bottom_function ((Tb i).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius)
    (hf : (F.Sb i).calibrated.map q∈frontier
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated))) :
    ‖(q.1.2:Fin 3→ℝ)‖=(F.Sb i).calibrated.base.radius ∨ (q.2:ℝ)=1 := by
  by_contra h
  push Not at h
  have hb : ‖(q.1.2:Fin 3→ℝ)‖≤(F.Sb i).calibrated.base.radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
  exact bottom_not_mem_frontier_Aplus R F i hd0 hd1 q
    (lt_of_le_of_ne hb h.1) (lt_of_le_of_ne q.2.property.2 h.2) hf

/-- The identical actual top whole-image frontier alternative. -/
theorem top_frontier_normal_or_roof
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (j : Jt)
    (hd0 : deriv (fun t => R.top_function ((Tt j).center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius)
    (hf : (F.St j).calibrated.map q∈frontier
      (Aplus R m (fun i=>(F.Sb i).calibrated) (fun j=>(F.St j).calibrated))) :
    ‖(q.1.2:Fin 3→ℝ)‖=(F.St j).calibrated.base.radius ∨ (q.2:ℝ)=1 := by
  by_contra h
  push Not at h
  have hb : ‖(q.1.2:Fin 3→ℝ)‖≤(F.St j).calibrated.base.radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
  exact top_not_mem_frontier_Aplus R F j hd0 hd1 q
    (lt_of_le_of_ne hb h.1) (lt_of_le_of_ne q.2.property.2 h.2) hf

end Poincare4D.ActualStrictHalfhandleInterior
