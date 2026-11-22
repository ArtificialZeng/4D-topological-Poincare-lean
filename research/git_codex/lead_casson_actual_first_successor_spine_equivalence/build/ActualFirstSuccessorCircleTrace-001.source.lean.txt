import ActualFirstSuccessorFilling
import Poincare4D.TraceSpanReduction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteChildTraceHomotopy (normalAt continuous_normalAt)
open FiniteKinkFundamentalGroup (pinchedCircle)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstCircleTrace := BranchVertex T v 1 × loopCircle

def firstTraceProjection : C(FirstTrace T v,FirstCircleTrace T v) :=
  ⟨fun a => (a.1,FiniteOuterCoordinates.circleCoordinate (FirstCount T v a.1) a.2.1),
    continuous_sigma fun w => continuous_const.prodMk
      ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).continuous.comp continuous_fst)⟩

def firstTraceSection : C(FirstCircleTrace T v,FirstTrace T v) :=
  ⟨fun a => firstTraceCircle T v a.1 a.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (firstTraceCircle T v w).continuous⟩

theorem firstTraceProjection_section (a : FirstCircleTrace T v) :
    firstTraceProjection T v (firstTraceSection T v a) = a := by
  apply Prod.ext
  · rfl
  · change FiniteOuterCoordinates.circleCoordinate _
      ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v a.1)).symm a.2) = a.2
    exact Homeomorph.apply_symm_apply _ _

def firstTraceRadial :
    (ContinuousMap.id (FirstTrace T v)).Homotopy
      ((firstTraceSection T v).comp (firstTraceProjection T v)) where
  toFun p := ⟨p.2.1,(p.2.2.1,normalAt p.1 p.2.2.2)⟩
  continuous_toFun := by
    let e := FiniteChildTraceHomotopy.distribute (count := FirstCount T v)
    change Continuous ((fun a : (Σ w : BranchVertex T v 1, FiniteKinkPorts.OuterTorus (FirstCount T v w) × I) =>
      (⟨a.1,(a.2.1.1,normalAt a.2.2 a.2.1.2)⟩ : FirstTrace T v)) ∘ e)
    refine (continuous_sigma fun w => ?_).comp e.continuous
    exact continuous_sigmaMk.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_normalAt.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  map_zero_left a := by
    change (⟨a.1,(a.2.1,normalAt 0 a.2.2)⟩ : FirstTrace T v) = a
    rw [FiniteChildTraceHomotopy.normalAt_zero]
  map_one_left a := by
    change (⟨a.1,(a.2.1,normalAt 1 a.2.2)⟩ : FirstTrace T v) =
      ⟨a.1,((FiniteOuterCoordinates.circleCoordinate (FirstCount T v a.1)).symm
        (FiniteOuterCoordinates.circleCoordinate (FirstCount T v a.1) a.2.1),
        GlobalPlumbingCore.normalZero)⟩
    rw [FiniteChildTraceHomotopy.normalAt_one,Homeomorph.symm_apply_apply]

def firstCircleIndex : C(FirstCircleTrace T v,BranchVertex T v 1) := ContinuousMap.fst

def firstCircleMark : C(FirstCircleTrace T v,FiniteKinkCoreGraph.PinchedInterval (T.kinkCount 6 v)) :=
  ⟨fun a => pinchedCircle (T.kinkCount 6 v) (firstPort T v a.1) a.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (pinchedCircle _ (firstPort T v w)).continuous⟩

abbrev FirstFilledCircleParent := Span (firstCircleIndex T v) (firstCircleMark T v)

def firstFilledParentCircleEquiv : FirstFilledParent T v ≃ₕ FirstFilledCircleParent T v :=
  TraceSpanReduction.spanEquiv (firstCircleIndex T v) (firstCircleMark T v)
    (firstTraceProjection T v) (firstTraceSection T v)
    (firstTraceProjection_section T v) (firstTraceRadial T v) (fun _ _ => rfl)

theorem firstFilledParentCircleEquiv_parent (p : FiniteKinkCoreGraph.PinchedInterval (T.kinkCount 6 v)) :
    firstFilledParentCircleEquiv T v (lower (firstTraceIndex T v) (firstGraphMark T v) p) =
      lower (firstCircleIndex T v) (firstCircleMark T v) p := rfl

theorem firstFilledParentCircleEquiv_cylinder (a : FirstTrace T v) (t : I) :
    firstFilledParentCircleEquiv T v (cell (firstTraceIndex T v) (firstGraphMark T v)
      (mappingCylinderProduct (firstTraceIndex T v) (a,t))) =
      cell (firstCircleIndex T v) (firstCircleMark T v)
        (mappingCylinderProduct (firstCircleIndex T v) (firstTraceProjection T v a,t)) := rfl

end Poincare4D.ActualMitosis
