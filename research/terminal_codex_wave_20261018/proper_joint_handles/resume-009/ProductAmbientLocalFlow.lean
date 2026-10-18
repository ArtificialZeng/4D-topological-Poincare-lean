import ProductHalfspaceInvariance

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeFlow NativeComparisonTransport DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Actual uniformly defined coordinate flow for the original native field
near an original boundary point. The full relative half-ball is allowed as
initial data. Smooth extension, ball and halfspace confinement are PROVED. -/
theorem exists_product_ambient_local_flow
    (p:(CappedCylinder (U:Set P)×ℝ))
    (hp:suspensionModel.IsBoundaryPoint p)
    (V:(z:(CappedCylinder (U:Set P)×ℝ))→TangentSpace suspensionModel z)
    (hV:ContMDiff suspensionModel
      (suspensionModel.tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle suspensionModel _)))
    (htan:∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (V z).1 : ℝ)=0) :
    ∃r T:ℝ,0<r ∧ 0<T ∧ ∃Φ:(SuspensionHorizontal×ℝ)×ℝ→SuspensionHorizontal×ℝ,
      (∀q∈ball (suspensionLinearCoordinates
        (extChartAt suspensionModel p p)) r,Φ (q,0)=q) ∧
      ContDiffOn ℝ ∞ Φ (ball (suspensionLinearCoordinates
        (extChartAt suspensionModel p p)) r ×ˢ Ioo (-T) T) ∧
      ∀q∈ball (suspensionLinearCoordinates
        (extChartAt suspensionModel p p)) r,0≤q.2→
        ∀t∈Ioo (-T) T,0≤(Φ (q,t)).2 ∧
          suspensionLinearCoordinates.symm (Φ (q,t))∈
            (extChartAt suspensionModel p).target ∧
          HasDerivAt (fun s=>Φ (q,s)) (suspensionChartField p V (Φ (q,t))) t ∧
          (q.2=0→(Φ (q,t)).2=0) := by
  let J := suspensionModel
  let c := suspensionLinearCoordinates (extChartAt J p p)
  obtain ⟨R,hR,G,hG,hGn,hagree⟩:=exists_product_ambient_extension U p hp V hV htan
  have hGt:ContDiff ℝ ∞ (Function.uncurry (fun _:ℝ=>G)) := hG.comp contDiff_snd
  obtain ⟨r₀,ε,hr₀,hε,Φ,hflow,ρ,T,hρ,hT,hρr,hTε,hsm⟩:=
    exists_isLocalFlow_contDiffOn_top (t₀:=0) (x₀:=c) hGt
  simp only [zero_sub,zero_add] at hflow hsm
  have hinit : ∀q∈ball c ρ,Φ (q,0)=q :=
    fun q hq=>hflow.apply_initial q (ball_subset_closedBall (ball_subset_ball hρr hq))
  have hec : extChartAt 𝓘(ℝ,SuspensionHorizontal×ℝ) c c = c := by
    rw [extChartAt_model_space_eq_id]; rfl
  obtain ⟨r,T',hr,hT',hrR,hTT,hconf⟩:=
    chartflow_confined_to_agreementBall (I:=𝓘(ℝ,SuspensionHorizontal×ℝ)) (t₀:=0) c Φ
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
  refine ⟨hstay t ht,ha.1,(hder q hq t ht).congr_deriv ha.2,?_⟩
  intro hqzero
  exact ambient_curve_normal_zero_on_interval (t₀:=0) G (hG.of_le (by simp)) hGn
    (hder q hq) ⟨by linarith,by linarith⟩
    (by rw [hinit q (ball_subset_ball hrrho hq)]; exact hqzero) t ht
end Poincare4D.NativeSuspensionFlow
