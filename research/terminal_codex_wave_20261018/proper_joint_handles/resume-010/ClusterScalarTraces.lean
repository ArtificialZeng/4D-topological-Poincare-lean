import ClusterCompleteFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeFiniteClusterFlow
open NativeFiniteCluster NativeSuspensionFlow ProperJointHandles
open ProperCobordism NativeFlow NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
open DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {u v c:ℝ} {N:Set (CappedCylinder (U:Set P))}
  {JH:JointFamily U g f₀ f₁ u v N} {T:ClusterScales U JH c}

/-- Actual scalar trace field, using the original suspension cutoff. -/
def scalarTrace (C:ClusterSuspension U T) (x:CappedCylinder (U:Set P))
    (s:ℝ) : TangentSpace 𝓘(ℝ,ℝ) s := C.ρ (x,s)*temporalCutoff s

omit [T2Space P] in
theorem scalarTrace_smooth (C:ClusterSuspension U T) (x:CappedCylinder (U:Set P)) :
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
theorem exists_scalarTrace_curve (C:ClusterSuspension U T)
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

omit [T2Space P] in
/-- The actual cutoff equilibria at -1 and 2 confine every trace starting
in [0,1]. Confinement follows from uniqueness and the intermediate value theorem. -/
theorem scalarTrace_curve_bounds (C:ClusterSuspension U T)
    (x:CappedCylinder (U:Set P)) {s₀:ℝ} (hs₀:s₀∈Icc 0 1)
    {τ:ℝ→ℝ} (hi:τ 0=s₀) (hd:IsMIntegralCurve τ (scalarTrace C x)) :
    ∀t,τ t∈Ioo (-1:ℝ) 2 := by
  have hz : scalarTrace C x (-1)=0 ∧ scalarTrace C x 2=0 := by
    constructor <;> change C.ρ _*temporalCutoff _=0 <;>
      norm_num [temporalCutoff,Real.smoothTransition.zero]
  have hne (b:ℝ) (hb:scalarTrace C x b=0) (hinit:s₀≠b) : ∀t,τ t≠b := by
    intro t ht
    have he := integralCurve_eq (t₀:=t)
      ((scalarTrace_smooth C x).of_le (by simp : (1:WithTop ℕ∞)≤∞))
      hd (isMIntegralCurve_const hb) ht
    exact hinit (hi.symm.trans (congrFun he 0))
  have hlo := hne (-1) hz.1 (by linarith [hs₀.1])
  have hhi := hne 2 hz.2 (by linarith [hs₀.2])
  intro t
  constructor
  · by_contra hn
    have hle:τ t≤-1 := le_of_not_gt hn
    have hm : -1∈uIcc (τ 0) (τ t) :=
      ⟨(min_le_right _ _).trans hle,le_trans (by rw [hi]; linarith [hs₀.1]) (le_max_left _ _)⟩
    obtain ⟨u,_,hu⟩ := intermediate_value_uIcc (f:=τ) (a:=0) (b:=t) hd.continuous.continuousOn hm
    exact hlo u hu
  · by_contra hn
    have hle:2≤τ t := le_of_not_gt hn
    have hm : 2∈uIcc (τ 0) (τ t) :=
      ⟨le_trans (min_le_left _ _) (by rw [hi]; linarith [hs₀.2]),hle.trans (le_max_right _ _)⟩
    obtain ⟨u,_,hu⟩ := intermediate_value_uIcc (f:=τ) (a:=0) (b:=t) hd.continuous.continuousOn hm
    exact hhi u hu

private theorem stationary_of_scalarTrace
    (C:ClusterSuspension U T) (F:ClusterDynamics U C)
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
theorem ClusterDynamics.spatial_stationary_outside
    {C:ClusterSuspension U T} (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:x∉C.active) (s₀ t:ℝ) :
    (F.flow (x,s₀) t).1=x := by
  obtain ⟨τ,hi,hd⟩ := exists_scalarTrace_curve C x s₀
  exact stationary_of_scalarTrace C F x hi hd (fun u=>C.spatial_zero_outside (x,τ u) hx) t

/-- The ORIGINAL deep sublevel is spatially fixed for every time, when
started with parameter in [0,1]. This uses the actual cutoff confinement. -/
theorem ClusterDynamics.spatial_stationary_deep
    {C:ClusterSuspension U T} (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:g x≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2)
    {s₀:ℝ} (hs₀:s₀∈Icc 0 1) (t:ℝ) : (F.flow (x,s₀) t).1=x := by
  obtain ⟨τ,hi,hd⟩ := exists_scalarTrace_curve C x s₀
  have hb := scalarTrace_curve_bounds C x hs₀ hi hd
  exact stationary_of_scalarTrace C F x hi hd
    (fun u=>C.spatial_zero_deep (x,τ u) hx ⟨(hb u).1.le,(hb u).2.le⟩) t

/-- Active-set membership follows from actual off-active stationarity and
the proved group law, without assuming a trapped trajectory. -/
theorem ClusterDynamics.active_iff
    {C:ClusterSuspension U T} (F:ClusterDynamics U C)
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
end Poincare4D.NativeFiniteClusterFlow
