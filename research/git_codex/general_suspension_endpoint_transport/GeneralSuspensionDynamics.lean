import GeneralSuspensionCompleteness

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeJointSuspension
open ProperCobordism NativeFlow NativeBoundaryFlow NativeComparisonTransport NativeSuspensionFlow
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
open DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

structure GeneralSuspensionDynamics
    {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε:ℝ}
    (C:GeneralComparisonSuspension U H ε) where
  flow : (CappedCylinder (U:Set P)×ℝ)→ℝ→CappedCylinder (U:Set P)×ℝ
  initial : ∀z,flow z 0=z
  solves : ∀z,IsMIntegralCurve (flow z) C.Z
  add : ∀z s t,flow z (t+s)=flow (flow z s) t
  continuous : Continuous (fun q:ℝ×(CappedCylinder (U:Set P)×ℝ)=>flow q.2 q.1)
  ends : ∀z t,((flow z t).1∈range (bottom (U:Set P)) ↔ z.1∈range (bottom (U:Set P))) ∧
    ((flow z t).1∈range (top (U:Set P)) ↔ z.1∈range (top (U:Set P)))
  support : ∀z t,flow z t∈tsupport C.Z ↔ z∈tsupport C.Z
  stationary : ∀z,z∉tsupport C.Z→∀t,flow z t=z
  local_smooth : ∀p,∃O:Set (CappedCylinder (U:Set P)×ℝ),IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod suspensionModel) suspensionModel ∞
      (fun q:ℝ×(CappedCylinder (U:Set P)×ℝ)=>flow q.2 q.1) (Ioo (-T) T ×ˢ O)


theorem exists_general_suspension_dynamics
    {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε:ℝ}
    (C:GeneralComparisonSuspension U H ε) : Nonempty (GeneralSuspensionDynamics U C) := by
  obtain ⟨Φ,hzero,hcurve,hadd,hends,hstationary,hlocal⟩ :=
    C.hasProductCompleteSolutionFamily
  have hc : Continuous (fun q:ℝ×(CappedCylinder (U:Set P)×ℝ)=>Φ q.2 q.1) := by
    apply NativeRegularSlabProduct.continuous_compact_solution_family Φ (tsupport C.Z)
      C.compact_support isClosed_closure hzero hadd hstationary
    intro p
    obtain ⟨O,hO,hp,T,hT,hsm⟩ := hlocal p
    exact ⟨O,hO,hp,T,hT,hsm.continuousOn⟩
  exact ⟨⟨Φ,hzero,hcurve,hadd,hc,fun z t=>⟨(hends z t).1,(hends z t).2.1⟩,
    fun z t=>(hends z t).2.2,hstationary,hlocal⟩⟩


variable {U:Opens P} {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε:ℝ}
  {C:GeneralComparisonSuspension U H ε}

/-- Genuine time-t homeomorphisms on W×R, with inverse time -t. This is
not yet the endpoint map between the two original spatial sublevels. -/
def GeneralSuspensionDynamics.timeHomeomorph (F:GeneralSuspensionDynamics U C) (t:ℝ) :
    (CappedCylinder (U:Set P)×ℝ) ≃ₜ (CappedCylinder (U:Set P)×ℝ) where
  toFun := fun z=>F.flow z t
  invFun := fun z=>F.flow z (-t)
  left_inv := by intro z; dsimp only; rw [←F.add,neg_add_cancel,F.initial]
  right_inv := by intro z; dsimp only; rw [←F.add,add_neg_cancel,F.initial]
  continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := F.continuous.comp (continuous_const.prodMk continuous_id)

end Poincare4D.NativeJointSuspension
