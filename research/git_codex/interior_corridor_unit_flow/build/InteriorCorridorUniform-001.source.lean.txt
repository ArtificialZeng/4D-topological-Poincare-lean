import InteriorCorridorFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorCorridorUniform
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap DifferentialGeometry.Analysis.ODE
open InteriorCorridorTargets InteriorCorridorField InteriorCorridorFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {K O : Set (CappedCylinder (U:Set P))}

/-- The genuine product time tube is derived from joint continuity and
compact K. Pointwise existence times alone are not substituted for it. -/
theorem exists_uniform_time_tube (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    (hK : IsCompact K) :
    ∃ T : ℝ,0<T ∧ ∀ x∈K,∀ s : ℝ,|s|≤T→F.flow s x∈A.N := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ),∀ x∈K,F.flow s x∈A.N := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hf : F.flow 0 x∈A.N := by simpa only [F.initial] using A.contains hx
    exact (F.smooth.continuous.continuousAt : ContinuousAt
      (fun z : ℝ×CappedCylinder (U:Set P)=>F.flow z.1 z.2) (0,x)).eventually
      (A.openN.mem_nhds hf)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx s hs
  apply hball ?_ x hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact hs.trans_lt (by linarith)

theorem intermediate_abs_le {s t T : ℝ} (hT : 0≤T) (ht : |t|≤T) (hs : s∈uIcc 0 t) : |s|≤T := by
  obtain ⟨htlo,hthi⟩ := abs_le.mp ht
  rcases le_total (0:ℝ) t with h | h
  · rw [uIcc_of_le h] at hs
    exact abs_le.mpr ⟨by linarith [hs.1],hs.2.trans hthi⟩
  · rw [uIcc_of_ge h] at hs
    exact abs_le.mpr ⟨htlo.trans hs.1,by linarith [hs.2]⟩

/-- Integrate the ACTUAL native manifold derivative along the WHOLE real
orbit interval. Both positive and negative times are covered. -/
theorem height_of_whole_stay (D₀ : OriginalMorseData U g f₀ f₁)
    (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    (x : CappedCylinder (U:Set P)) (t : ℝ)
    (hstay : ∀ s∈uIcc 0 t,F.flow s x∈A.N) : g (F.flow t x)=g x+t := by
  have hd : ∀ s∈uIcc 0 t,HasDerivAt (fun r=>g (F.flow r x)) (1:ℝ) s := by
    intro s hs
    have H := hasDerivAt_df_comp_integralCurve g D₀.smooth A.V (F.integral x) s
    rw [A.unitNative _ (hstay s hs)] at H
    exact H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(1:ℝ)) volume 0 t)
  have H' : t=g (F.flow t x)-g (F.flow 0 x) := by simpa using H
  rw [F.initial] at H'
  linarith

/-- TRUE raw Final: field, complete smooth native/five flow, actual open
unit-rate neighbourhood and ONE uniform signed-time tube are all produced. -/
theorem interiorCorridorUnitFlowTarget_holds :
    interiorCorridorUnitFlowTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ K hK O hO hKO hInt hReg
  obtain ⟨A⟩ := interiorCorridorUnitFieldTarget_holds D₀ K hK O hO hKO hInt hReg
  obtain ⟨F⟩ := exists_complete_corridor_flow A
  obtain ⟨T,hT,hstay⟩ := exists_uniform_time_tube A F hK
  have hwhole : ∀ x∈K,∀ t : ℝ,|t|≤T→∀ s∈uIcc 0 t,F.flow s x∈A.N := by
    intro x hx t ht s hs
    exact hstay x hx s (intermediate_abs_le hT.le ht hs)
  exact ⟨A,F,T,hT,hstay,hwhole,
    fun x hx t ht=>height_of_whole_stay D₀ A F x t (hwhole x hx t ht)⟩

#print axioms interiorCorridorUnitFlowTarget_holds
end Poincare4D.InteriorCorridorUniform
