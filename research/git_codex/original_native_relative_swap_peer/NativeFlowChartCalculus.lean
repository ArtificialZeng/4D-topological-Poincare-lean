import NativeSardTwistedGradient

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

omit [T2Space P] in
theorem continuous_flow_curve (x:CappedCylinder (U:Set P)) :
    Continuous (fun t=>F.flow t x) := (F.integral x).continuous

omit [T2Space P] in
theorem exists_Icc_flow_mem_open {O:Set (CappedCylinder (U:Set P))}
    (hO:IsOpen O) {x:CappedCylinder (U:Set P)} {t:ℝ} (ht:F.flow t x∈O) :
    ∃δ>0,∀s∈Icc (t-δ) (t+δ),F.flow s x∈O := by
  have hmem : {s:ℝ | F.flow s x∈O}∈𝓝 t :=
    (F.continuous_flow_curve x).continuousAt.preimage_mem_nhds (hO.mem_nhds ht)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε/2,by positivity,fun s hs=>hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hs.1,hs.2]

omit [T2Space P] in
/-- Actual flow in an original normal chart satisfies its true pulled-back
Euclidean vector field, by the manifold chain rule. -/
theorem hasDerivAt_symm_flow_of_pullback {p:CappedCylinder (U:Set P)}
    (d:MorseNormalChart fiveModel g p) {Y:(Fin 5→ℝ)→Fin 5→ℝ}
    {x:CappedCylinder (U:Set P)} {s:ℝ}
    (hs:F.flow s x∈d.χ '' Metric.ball 0 d.R')
    (hY:mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) d.χ.symm (F.flow s x) (D.V (F.flow s x))=
      Y (d.χ.symm (F.flow s x))) :
    HasDerivAt (fun u=>d.χ.symm (F.flow u x)) (Y (d.χ.symm (F.flow s x))) s := by
  have hsymm := (d.mdifferentiableAt_symm hs).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp s hsymm (F.integral x s)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hfd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro r
  change (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) d.χ.symm (F.flow s x))
    ((id r:ℝ) • D.V (F.flow s x))=(id r:ℝ) • Y (d.χ.symm (F.flow s x))
  rw [map_smul,hY]
  rfl

end RelativeGradientFlow

theorem relative_flow_eq_of_agree_neg
    {D₁ D₂:GradientLikeStrip fiveModel g a b crit}
    (F₁:RelativeGradientFlow D₁) (F₂:RelativeGradientFlow D₂)
    {O:Set (CappedCylinder (U:Set P))} (hO:IsOpen O)
    (hV:∀x∈O,D₁.V x=D₂.V x) {x:CappedCylinder (U:Set P)} {T:ℝ} (hT:0≤T)
    (hmem:∀s∈Ico (-T) 0,F₁.flow s x∈O) :
    ∀s∈Icc (-T) 0,F₂.flow s x=F₁.flow s x := by
  set y := F₁.flow (-T) x with hy
  have h1 : ∀s∈Ico 0 T,F₁.flow s y∈O := by
    intro s hs
    rw [hy,F₁.add]
    exact hmem _ ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have h2 := relative_flow_eq_of_agree F₁ F₂ hO hV h1
  have hTy : F₂.flow T y=x := by
    rw [h2 T (right_mem_Icc.mpr hT),hy,F₁.add,neg_add_cancel,F₁.flow_zero]
  intro s hs
  have h := h2 (s+T) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [hy,F₁.add,show -T+(s+T)=s by ring] at h
  calc F₂.flow s x=F₂.flow s (F₂.flow T y) := by rw [hTy]
       _=F₂.flow (T+s) y := F₂.add y T s
       _=F₁.flow s x := by rw [add_comm];exact h

end Poincare4D.NativeRelativeCriticalSwap
