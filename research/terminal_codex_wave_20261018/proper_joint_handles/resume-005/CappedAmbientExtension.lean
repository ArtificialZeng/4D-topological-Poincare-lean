import CappedCoordinateTangency

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
open ProperCobordism NativeFlow
variable {P:Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Genuine smooth Euclidean extension of the SAME native field near an
original boundary point. It agrees on a full relative half-ball (including
interior initial points), has globally zero normal component on the boundary
hyperplane, and its relative half-ball lies in the actual chart target. -/
theorem exists_capped_ambient_extension
    (p:CappedCylinder (U:Set P))
    (hp:((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint p)
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) :
    ∃r:ℝ,0<r ∧ ∃G:Euclidean4×ℝ→Euclidean4×ℝ,ContDiff ℝ ∞ G ∧
      (∀q:Euclidean4×ℝ,q.2=0→(G q).2=0) ∧
      ∀q∈ball (nativeLinearCoordinates
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)) r,0≤q.2→
        nativeLinearCoordinates.symm q∈
          (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target ∧
        G q=nativeChartField p V q := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let c := nativeLinearCoordinates (extChartAt J p p)
  obtain ⟨A,hA,hcA,hAtgt,G₀,hG₀,hGF⟩:=exists_native_chart_extension p hp V hV
  obtain ⟨R,hR,hRA⟩:=Metric.isOpen_iff.mp hA c hcA
  let b : ContDiffBump c :=
    {rIn:=R/4,rOut:=R/2,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  have hclosed : closedBall c b.rOut⊆A :=
    (closedBall_subset_ball (by change R/2<R; linarith)).trans hRA
  let G : Euclidean4×ℝ→Euclidean4×ℝ := fun q=>b q • G₀ q
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq:q∈closedBall c b.rOut
    · exact b.contDiff.contDiffAt.smul (hG₀.contDiffAt (hA.mem_nhds (hclosed hq)))
    · have hd:b.rOut<dist q c := not_le.mp hq
      have hO:IsOpen {q:Euclidean4×ℝ|b.rOut<dist q c} :=
        (continuous_id.dist continuous_const).isOpen_preimage _ isOpen_Ioi
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hO.mem_nhds hd] with y hy
      change b y • G₀ y=0
      rw [b.zero_of_le_dist hy.le,zero_smul]
  refine ⟨b.rIn,b.rIn_pos,G,hG,?_,?_⟩
  · intro q hq0
    by_cases hq:q∈closedBall c b.rOut
    · have hqA:=hclosed hq
      have hzero := nativeChartField_normal_zero U p V hV htan q
        (hAtgt q hqA (by rw [hq0])) hq0
      have he := hGF (show q∈A∩(univ ×ˢ Ici (0:ℝ)) from
        ⟨hqA,mem_univ _,show (0:ℝ)≤q.2 from hq0.symm ▸ le_refl (0:ℝ)⟩)
      change (b q • G₀ q).2=0
      rw [he]
      change b q • (nativeChartField p V q).2=0
      rw [hzero,smul_zero]
    · have hb : b q=0 := b.zero_of_le_dist (not_le.mp hq).le
      change (b q • G₀ q).2=0
      rw [hb,zero_smul]
      rfl
  · intro q hq hq0
    have hqA : q∈A := hclosed (closedBall_subset_closedBall b.rIn_lt_rOut.le
      (ball_subset_closedBall hq))
    refine ⟨hAtgt q hqA hq0,?_⟩
    change b q • G₀ q=nativeChartField p V q
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hq),one_smul]
    exact hGF ⟨hqA,mem_univ _,hq0⟩
end Poincare4D.NativeBoundaryFlow
