import SimultaneousAmbientFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming TransverseSphereIntersections
  OriginalSmoothSphereTubes

variable {ι κ X : Type} [Fintype ι] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ι→ℝ} (hr : ∀i,0<r i) {O : ι→Opens X}
  {T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i}
  {C : Set X} {f : κ→CellBoundary 3→X} {ε : ι→ℝ}
  (D : FiniteParallelData r O T C f ε)

/-- Every moved sphere uses the ONE SAME actual ambient endpoint. -/
def movedSphere (i : ι) (u : CellBoundary 3) : X :=
  simultaneousAmbient D 1 (tubeZeroSphere (hr i) (O i) (T i) u)

theorem movedSphere_eq (i : ι) : movedSphere hr D i=normalSlice (O i) (T i) (D.normal i) :=
  funext (simultaneousAmbient_endpoint hr D i)

theorem movedSphere_in_core (i : ι) (u : CellBoundary 3) :
    movedSphere hr D i u∈actualCore D i := by
  have hx := old_zero_mem_controlledTubeCore (O i) (T i) (D.supports.positive i) (hr i) u
  change simultaneousAmbient D 1 (tubeZeroSphere (hr i) (O i) (T i) u)∈actualCore D i
  rw [simultaneousAmbient_on_core D i 1 _ hx]
  exact localAmbient_preserves_core D i 1 _ hx

/-- The entire moved original family remains pairwise disjoint. This is
proved for the SAME global map, not asserted for unrelated new slices. -/
theorem movedSphere_pairwise : Pairwise (fun i j=>Disjoint
    (range (movedSphere hr D i)) (range (movedSphere hr D j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨u,rfl⟩ ⟨v,hv⟩
  exact disjoint_left.mp (D.supports.disjoint hij) (movedSphere_in_core hr D i u)
    (hv ▸ movedSphere_in_core hr D j v)

/-- Actual derivative transversality of the SAME globally moved spheres. -/
theorem movedSphere_transverse (i : ι) (j : κ) (u v : CellBoundary 3)
    (h : movedSphere hr D i u=f j v) :
    MeetTransverseAt (movedSphere hr D i) (f j) u v h := by
  have h' : normalSlice (O i) (T i) (D.normal i) u=f j v :=
    (congrFun (movedSphere_eq hr D i) u).symm.trans h
  simpa only [movedSphere_eq hr D i] using D.transverse i j u v h'

theorem movedSphere_finite_parameter (i : ι) (j : κ) :
    {q : CellBoundary 3×CellBoundary 3 | movedSphere hr D i q.1=f j q.2}.Finite := by
  rw [movedSphere_eq hr D i]
  exact D.finite_parameter i j

theorem movedSphere_finite_points (i : ι) (j : κ) :
    (range (movedSphere hr D i)∩range (f j)).Finite := by
  rw [movedSphere_eq hr D i]
  exact D.finite_points i j

variable [Fintype κ] [IsManifold (𝓡∂ 4) ∞ X]

/-- ORIGINAL-GEOMETRY TERMINAL. Old pairwise disjoint zero sections and old
smooth whole tubes produce real separated compact cores and ONE jointly smooth
compactly supported ambient family. Every original sphere is moved by that
SAME endpoint, all original comparison maps stay unchanged, all meetings are
transverse and finite, and the original protected set is pointwise fixed.
No requested support, desired ambient family, transversality or finite-set
certificate is accepted as input. -/
theorem exists_simultaneous_finite_ambient_transversality
    (hpair : Pairwise (fun i j=>Disjoint (range (tubeZeroSphere (hr i) (O i) (T i)))
      (range (tubeZeroSphere (hr j) (O j) (T j)))))
    (hC : IsClosed C) (hzero : ∀i u,tubeZeroSphere (hr i) (O i) (T i) u∉C)
    (hε : ∀i,0<ε i) (hf : ∀j,ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f j))
    (Cf : ∀j,ContinuousNormalFrame (f j)) :
    ∃D : FiniteParallelData r O T C f ε,
      IsCompact (simultaneousCore D) ∧
      (∀x,simultaneousAmbient D 0 x=x) ∧
      ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
        (fun p : X×ℝ=>simultaneousAmbient D p.2 p.1) ∧
      (∀t x,x∉simultaneousCore D→simultaneousAmbient D t x=x) ∧
      (∀i u,simultaneousAmbient D 1 (tubeZeroSphere (hr i) (O i) (T i) u)=
        normalSlice (O i) (T i) (D.normal i) u) ∧
      Pairwise (fun i j=>Disjoint (range (movedSphere hr D i)) (range (movedSphere hr D j))) ∧
      (∀i j u v (h : movedSphere hr D i u=f j v),MeetTransverseAt (movedSphere hr D i) (f j) u v h) ∧
      (∀i j,{q : CellBoundary 3×CellBoundary 3 | movedSphere hr D i q.1=f j q.2}.Finite) ∧
      (∀i j,(range (movedSphere hr D i)∩range (f j)).Finite) ∧
      ∀t x,x∈C→simultaneousAmbient D t x=x := by
  obtain ⟨D⟩ := exists_finiteParallelData r hr O T C f ε hpair hC hzero hε hf Cf
  exact ⟨D,simultaneousCore_compact D,simultaneousAmbient_zero D,
    simultaneousAmbient_joint_smooth D,simultaneousAmbient_stationary D,
    simultaneousAmbient_endpoint hr D,movedSphere_pairwise hr D,movedSphere_transverse hr D,
    movedSphere_finite_parameter hr D,movedSphere_finite_points hr D,simultaneousAmbient_protected D⟩

end Poincare4D.SimultaneousFiniteAmbientTransversality
