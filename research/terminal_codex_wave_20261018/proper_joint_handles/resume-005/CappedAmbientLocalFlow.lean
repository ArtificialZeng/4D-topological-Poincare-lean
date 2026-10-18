import AmbientHalfspaceInvariance

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
open ProperCobordism NativeFlow DifferentialGeometry.Analysis.ODE
variable {P:Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Actual uniformly defined coordinate flow for the original native field
near an original boundary point. The full relative half-ball is allowed as
initial data. Smooth extension, ball and halfspace confinement are PROVED. -/
theorem exists_capped_ambient_local_flow
    (p:CappedCylinder (U:Set P))
    (hp:((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint p)
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) :
    ∃r T:ℝ,0<r ∧ 0<T ∧ ∃Φ:(Euclidean4×ℝ)×ℝ→Euclidean4×ℝ,
      (∀q∈ball (nativeLinearCoordinates
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)) r,Φ (q,0)=q) ∧
      ContDiffOn ℝ ∞ Φ (ball (nativeLinearCoordinates
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)) r ×ˢ Ioo (-T) T) ∧
      ∀q∈ball (nativeLinearCoordinates
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)) r,0≤q.2→
        ∀t∈Ioo (-T) T,0≤(Φ (q,t)).2 ∧
          nativeLinearCoordinates.symm (Φ (q,t))∈
            (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target ∧
          HasDerivAt (fun s=>Φ (q,s)) (nativeChartField p V (Φ (q,t))) t := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let c := nativeLinearCoordinates (extChartAt J p p)
  obtain ⟨R,hR,G,hG,hGn,hagree⟩:=exists_capped_ambient_extension U p hp V hV htan
  have hGt:ContDiff ℝ ∞ (Function.uncurry (fun _:ℝ=>G)) := hG.comp contDiff_snd
  obtain ⟨r₀,ε,hr₀,hε,Φ,hflow,ρ,T,hρ,hT,hρr,hTε,hsm⟩:=
    exists_isLocalFlow_contDiffOn_top (t₀:=0) (x₀:=c) hGt
  simp only [zero_sub,zero_add] at hflow hsm
  have hinit : ∀q∈ball c ρ,Φ (q,0)=q :=
    fun q hq=>hflow.apply_initial q (ball_subset_closedBall (ball_subset_ball hρr hq))
  have hec : extChartAt 𝓘(ℝ,Euclidean4×ℝ) c c = c := by
    rw [extChartAt_model_space_eq_id]; rfl
  obtain ⟨r,T',hr,hT',hrR,hTT,hconf⟩:=
    chartflow_confined_to_agreementBall (I:=𝓘(ℝ,Euclidean4×ℝ)) (t₀:=0) c Φ
      (lt_min hR hρ) (min_le_right R ρ) hT (by simpa only [zero_sub,zero_add,hec] using hsm.continuousOn)
      (by simpa only [hec] using hinit)
  simp only [zero_sub,zero_add,hec] at hconf
  have hrrho:r≤ρ := hrR.trans (min_le_right R ρ)
  have hTTε:T'≤ε := hTT.trans hTε
  have hder : ∀q∈ball c r,∀t∈Ioo (-T') T',HasDerivAt (fun s=>Φ (q,s)) (G (Φ (q,t))) t := by
    intro q hq t ht
    have hq₀:q∈closedBall c r₀ :=
      ball_subset_closedBall (ball_subset_ball (hrrho.trans hρr) hq)
    have htε:t∈Ioo (-ε) ε := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (hflow.hasDerivWithinAt q hq₀ t (Ioo_subset_Icc_self htε)).hasDerivAt
      (Icc_mem_nhds htε.1 htε.2)
  refine ⟨r,T',hr,hT',Φ,fun q hq=>hinit q (ball_subset_ball hrrho hq),
    hsm.mono (Set.prod_mono (ball_subset_ball hrrho) (Ioo_subset_Ioo (by linarith) hTT)),?_⟩
  intro q hq hq0
  have hstay : ∀t∈Ioo (-T') T',0≤(Φ (q,t)).2 :=
    ambient_curve_stays_halfspace (t₀:=0) G (hG.of_le (by simp)) hGn (hder q hq)
      ⟨by linarith,by linarith⟩ (by rw [hinit q (ball_subset_ball hrrho hq)]; exact hq0)
  intro t ht
  have hb:Φ (q,t)∈ball c R := ball_subset_ball (min_le_left R ρ) (hconf q hq t ht)
  have ha:=hagree (Φ (q,t)) hb (hstay t ht)
  exact ⟨hstay t ht,ha.1,(hder q hq t ht).congr_deriv ha.2⟩
end Poincare4D.NativeBoundaryFlow
