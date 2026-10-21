import NativeFiniteShrinkAll
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCommonSetupSignature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b:ℝ}
  {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
example (D:GradientLikeStrip fiveModel g a b crit) (p:CappedCylinder (U:Set P)) (hp:p∈crit) :
  a<g p ∧ g p<b := D.f_mem_Ioo p hp
#check @GradientLikeStrip.half_r₀_ball_subset
#check @NativeFiniteShrinkAll.exists_uniform_shrink_native
private theorem exists_pos_le_finset {α:Type*} (T:Finset α) (f:α→ℝ)
    (hf:∀x∈T,0<f x) : ∃r:ℝ,0<r ∧ ∀x∈T,r≤f x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert x T hx ih =>
    obtain ⟨r,hr,hT⟩ := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
    refine ⟨min r (f x),lt_min hr (hf x (Finset.mem_insert_self x T)),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hT y hy)
end Poincare4D.NativeCommonSetupSignature
