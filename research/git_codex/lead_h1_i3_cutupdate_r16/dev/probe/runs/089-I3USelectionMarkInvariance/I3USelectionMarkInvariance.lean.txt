import I3ULinkedBoundarySelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def transfer_boundary_cut {B X : Set (W U)} {N : NeatFrontier U X}
    {E F : ExchangeGeometry B N} (C : BoundaryCut E) (j : Fin F.presentation.count)
    (hr : (F.disk j).read = (E.disk C.i).read)
    (hu : (F.boundary j).upper = (E.boundary C.i).upper) : BoundaryCut F where
  i := j
  a := C.a
  d := C.d
  ordered := C.ordered
  interval := C.interval
  a_level := by rw [hu]; exact C.a_level
  d_level := by rw [hu]; exact C.d_level
  off_level := by rw [hu]; exact C.off_level
  edge := C.edge
  edge_cont := C.edge_cont
  edge_emb := C.edge_emb
  edge_on_circle := C.edge_on_circle
  edge_read := fun t => (congrFun hr _).trans ((C.edge_read t).trans (congrFun hu _).symm)
  curved := C.curved
  curved_emb := C.curved_emb
  curved_level := by rw [hr]; exact C.curved_level
  curved_inside := C.curved_inside
  carrier := C.carrier
  compact_carrier := C.compact_carrier
  carrier_in := C.carrier_in
  carrier_boundary := C.carrier_boundary
  carrier_clear := by rw [hr]; exact C.carrier_clear

private theorem transfer_geometric_cut {B X : Set (W U)} {N : NeatFrontier U X}
    {E F : ExchangeGeometry B N} (e : Fin E.presentation.count → Fin F.presentation.count)
    (hr : ∀ i, (F.disk (e i)).read = (E.disk i).read)
    (hu : ∀ i, (F.boundary (e i)).upper = (E.boundary i).upper) :
    HasGeometricCut E → HasGeometricCut F := by
  rintro (⟨i,hi⟩ | hC)
  · exact Or.inl ⟨e i,by rw [hr i]; exact hi⟩
  · obtain ⟨C⟩ := hC
    exact Or.inr ⟨transfer_boundary_cut C (e C.i) (hr C.i) (hu C.i)⟩

/-- The two geometric branches of encounter selection depend only on
the reads and their upper parametrizations, independently of the presentation paths. -/
theorem geometric_cut_iff_of_same_reads {B X : Set (W U)} {N : NeatFrontier U X}
    {E F : ExchangeGeometry B N} (e : Fin E.presentation.count ≃ Fin F.presentation.count)
    (hr : ∀ i, (F.disk (e i)).read = (E.disk i).read)
    (hu : ∀ i, (F.boundary (e i)).upper = (E.boundary i).upper) :
    HasGeometricCut E ↔ HasGeometricCut F :=
  ⟨transfer_geometric_cut e hr hu,transfer_geometric_cut e.symm
    (fun j => (hr (e.symm j)).symm.trans
      (congrArg (fun k => (F.disk k).read) (e.apply_symm_apply j)))
    (fun j => (hu (e.symm j)).symm.trans
      (congrArg (fun k => (F.boundary k).upper) (e.apply_symm_apply j)))⟩

/-- The inputs used to refute the unlinked update already supply a true
selection branch, regardless of their relative-path obstruction. -/
theorem boundary_encounter_conclusion_of_actual_cut {B X : Set (W U)}
    {N : NeatFrontier U X} {n : ℕ} (S : ExchangeState B n N)
    (C : BoundaryCut S.geometry) : SettledExchange n X ∨ HasGeometricCut S.geometry :=
  Or.inr (Or.inr ⟨C⟩)

end Poincare4D.H1.Handle.I3U
