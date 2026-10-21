import CleanSphereArcsTarget
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.WhiskeredWhitney
universe u w

/-- The genuine compact injective sheet, homeomorphic to its ENTIRE original
range in the original Hausdorff ambient. -/
def sheetRangeHomeomorph {X : Type u} {V : Type w}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V] [T2Space V]
    (f : C(X,V)) (hf : Injective f) : X ≃ₜ range f :=
  (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph

/-- Lift the actual whole continuous arc, not a separately chosen path. -/
def liftSheetArc {X : Type u} {V : Type w}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V] [T2Space V]
    (f : C(X,V)) (hf : Injective f) (α : C(unitInterval,V))
    (hα : ∀ t, α t ∈ range f) : C(unitInterval,X) :=
  ((sheetRangeHomeomorph f hf).symm : C(range f,X)).comp
    ⟨fun t => ⟨α t,hα t⟩,α.continuous.subtype_mk _⟩

theorem map_liftSheetArc {X : Type u} {V : Type w}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V] [T2Space V]
    (f : C(X,V)) (hf : Injective f) (α : C(unitInterval,V))
    (hα : ∀ t, α t ∈ range f) (t : unitInterval) :
    f (liftSheetArc f hf α hα t) = α t :=
  congrArg Subtype.val ((sheetRangeHomeomorph f hf).apply_symm_apply ⟨α t,hα t⟩)

def liftSheetPath {X : Type u} {V : Type w}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V] [T2Space V]
    (f : C(X,V)) (hf : Injective f) (α : C(unitInterval,V))
    (hα : ∀ t, α t ∈ range f) (a b : X) (ha : f a = α 0) (hb : f b = α 1) :
    Path a b where
  toContinuousMap := liftSheetArc f hf α hα
  source' := hf ((map_liftSheetArc f hf α hα 0).trans ha.symm)
  target' := hf ((map_liftSheetArc f hf α hα 1).trans hb.symm)

theorem liftSheetPath_map {X : Type u} {V : Type w}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V] [T2Space V]
    (f : C(X,V)) (hf : Injective f) (α : C(unitInterval,V))
    (hα : ∀ t, α t ∈ range f) (a b : X) (ha : f a = α 0) (hb : f b = α 1)
    (t : unitInterval) : f (liftSheetPath f hf α hα a b ha hb t) = α t :=
  map_liftSheetArc f hf α hα t

/-- The predecessor's SphereTwo is definitionally the same genuine metric
sphere as the existing proved simply-connected-sphere source theorem. -/
theorem sphereTwo_source_simplyConnected : SimplyConnectedSpace CleanSphereArcs.SphereTwo :=
  DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace

end Poincare4D.WhiskeredWhitney
