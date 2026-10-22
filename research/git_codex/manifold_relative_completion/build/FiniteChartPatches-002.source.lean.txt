import NativeRankCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Static source geometry, not successful replacement data. -/
structure ChartPatches (ι : Type) where
  chart : ι→PartialDiffeomorph JFour ICoord X Ambient ∞
  inner : ι→Set ℂ
  core : ι→Set ℂ
  modify : ι→Set ℂ
  buffer : ι→Set ℂ
  domain : ι→Set ℂ
  control : ι→Set ℂ
  inner_open : ∀ i, IsOpen (inner i)
  inner_core : ∀ i, inner i⊆core i
  core_compact : ∀ i, IsCompact (core i)
  modify_open : ∀ i, IsOpen (modify i)
  core_modify : ∀ i, core i⊆modify i
  modify_buffer : ∀ i, modify i⊆buffer i
  buffer_compact : ∀ i, IsCompact (buffer i)
  buffer_domain : ∀ i, buffer i⊆domain i
  domain_open : ∀ i, IsOpen (domain i)
  domain_control : ∀ i, domain i⊆control i
  control_compact : ∀ i, IsCompact (control i)

variable {X}

/-- Choose the finite actual family, including an EMPTY family when Q is
empty. Both open inner cores and compact repair cores have strict source room. -/
theorem choose_chart_patches (δ : ℂ→X) (hδ : Continuous δ)
    {Q U : Set ℂ} (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q⊆U)
    (hinterior : ∀ z∈Q, JFour.IsInteriorPoint (δ z)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ChartPatches X ι),
      Q⊆⋃ i, p.inner i ∧ (∀ i, p.control i⊆U) ∧
      ∀ i, MapsTo δ (p.control i) (p.chart i).source := by
  obtain ⟨r,F,hr,hcover,hsub⟩ := finite_euclidean_chart_cover δ hδ hQ hU hQU hinterior
  let ι := {z : Q // z∈F}
  let p : ChartPatches X ι := {
    chart:=fun i=>nativeInteriorChart (δ i.val)
    inner:=fun i=>ball (i.val:ℂ) (r i.val)
    core:=fun i=>closedBall (i.val:ℂ) (r i.val)
    modify:=fun i=>ball (i.val:ℂ) (2*r i.val)
    buffer:=fun i=>closedBall (i.val:ℂ) (2*r i.val)
    domain:=fun i=>ball (i.val:ℂ) (3*r i.val)
    control:=fun i=>closedBall (i.val:ℂ) (3*r i.val)
    inner_open:=fun _=>isOpen_ball
    inner_core:=fun _=>ball_subset_closedBall
    core_compact:=fun _=>isCompact_closedBall _ _
    modify_open:=fun _=>isOpen_ball
    core_modify:=fun i=>closedBall_subset_ball (by have h:=hr i.val; linarith)
    modify_buffer:=fun _=>ball_subset_closedBall
    buffer_compact:=fun _=>isCompact_closedBall _ _
    buffer_domain:=fun i=>closedBall_subset_ball (by have h:=hr i.val; linarith)
    domain_open:=fun _=>isOpen_ball
    domain_control:=fun _=>ball_subset_closedBall
    control_compact:=fun _=>isCompact_closedBall _ _ }
  refine ⟨ι,inferInstance,p,?_,fun i=>(hsub i.val).2.1,fun i=>(hsub i.val).2.2⟩
  intro z hz
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hcover hz)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩

end Poincare4D.ManifoldRelativeCompletion
