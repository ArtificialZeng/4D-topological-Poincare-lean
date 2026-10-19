import GeneralSuspensionDynamics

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
variable {U:Opens P} {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε:ℝ}
  {C:GeneralComparisonSuspension U H ε}

/-- Actual scalar trace field, using the original suspension cutoff. -/
def scalarTrace (C:GeneralComparisonSuspension U H ε) (x:CappedCylinder (U:Set P))
    (s:ℝ) : TangentSpace 𝓘(ℝ,ℝ) s := C.ρ (x,s)*temporalCutoff s

omit [T2Space P] in
theorem scalarTrace_smooth (C:GeneralComparisonSuspension U H ε) (x:CappedCylinder (U:Set P)) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞
      (fun s=>(⟨s,scalarTrace C x s⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
  have hf := (C.ρ_smooth.comp ((contMDiff_const (c:=x)).prodMk contMDiff_id)).mul temporalCutoff_smooth
  intro y
  rw [Bundle.contMDiffAt_totalSpace]
  constructor
  · exact contMDiffAt_id
  · exact (hf y).congr_of_eventuallyEq (Eventually.of_forall (fun s=>by simp [scalarTrace]))

omit [T2Space P] in
/-- The scalar trace is genuinely complete; Boundaryless is used here only
for the real line, never for W or W×R. -/
theorem exists_scalarTrace_curve (C:GeneralComparisonSuspension U H ε)
    (x:CappedCylinder (U:Set P)) (s₀:ℝ) :
    ∃τ:ℝ→ℝ,τ 0=s₀ ∧ IsMIntegralCurve τ (scalarTrace C x) := by
  have hsub : tsupport (scalarTrace C x)⊆tsupport temporalCutoff := by
    apply closure_mono
    intro s hs
    by_contra h
    have hz:temporalCutoff s=0 := not_not.mp h
    exact hs (by change C.ρ (x,s)*temporalCutoff s=0; rw [hz,mul_zero])
  have hc : IsCompact (tsupport (scalarTrace C x)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsub.trans temporalCutoff_support)
  exact exists_globalIntegralCurve_of_compactSupport (scalarTrace C x) (scalarTrace_smooth C x) hc s₀

private theorem stationary_of_scalarTrace
    (C:GeneralComparisonSuspension U H ε) (F:GeneralSuspensionDynamics U C)
    (x:CappedCylinder (U:Set P)) {s₀:ℝ} {τ:ℝ→ℝ}
    (hi:τ 0=s₀) (hd:IsMIntegralCurve τ (scalarTrace C x))
    (hz:∀t,(C.Z (x,τ t)).1=0) : ∀t,(F.flow (x,s₀) t).1=x := by
  let γ : ℝ→CappedCylinder (U:Set P)×ℝ := fun t=>(x,τ t)
  have hγ : IsMIntegralCurve γ C.Z := by
    intro t
    apply ((hasMFDerivAt_const (c:=x) (x:=t)).prodMk (hd t)).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro b
    let r:ℝ := b
    change ((0:Euclidean4×EuclideanSpace ℝ (Fin 1)),r • scalarTrace C x (τ t))=r • C.Z (x,τ t)
    apply Prod.ext
    · change 0=r • (C.Z (x,τ t)).1
      rw [hz t,smul_zero]
    · change r • scalarTrace C x (τ t)=r • (C.Z (x,τ t)).2
      rw [C.point_formula]
      rfl
  have he := integralCurve_eq (t₀:=0)
    (C.smooth.of_le (by simp : (1:WithTop ℕ∞)≤∞)) (F.solves (x,s₀)) hγ
    (by rw [F.initial]; exact Prod.ext rfl hi.symm)
  intro t
  exact congrArg Prod.fst (congrFun he t)

/-- Spatial stationarity off the actual active projection, for every
initial parameter and every time. The parameter may still move. -/
theorem GeneralSuspensionDynamics.spatial_stationary_outside
    {C:GeneralComparisonSuspension U H ε} (F:GeneralSuspensionDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:x∉C.active) (s₀ t:ℝ) :
    (F.flow (x,s₀) t).1=x := by
  obtain ⟨τ,hi,hd⟩ := exists_scalarTrace_curve C x s₀
  exact stationary_of_scalarTrace C F x hi hd (fun u=>C.spatial_zero_outside (x,τ u) hx) t

/-- Active-set membership follows from actual off-active stationarity and
the proved group law, without assuming a trapped trajectory. -/
theorem GeneralSuspensionDynamics.active_iff
    {C:GeneralComparisonSuspension U H ε} (F:GeneralSuspensionDynamics U C)
    (z:CappedCylinder (U:Set P)×ℝ) (t:ℝ) :
    (F.flow z t).1∈C.active ↔ z.1∈C.active := by
  constructor
  · intro h
    by_contra hz
    have he:=F.spatial_stationary_outside z.1 hz z.2 t
    exact hz (he ▸ h)
  · intro hz
    by_contra h
    have he:=F.spatial_stationary_outside (F.flow z t).1 h (F.flow z t).2 (-t)
    have hr : F.flow (F.flow z t) (-t)=z := by rw [←F.add,neg_add_cancel,F.initial]
    have he' : z.1=(F.flow z t).1 := (congrArg Prod.fst hr).symm.trans he
    exact h (he' ▸ hz)

end Poincare4D.NativeJointSuspension
