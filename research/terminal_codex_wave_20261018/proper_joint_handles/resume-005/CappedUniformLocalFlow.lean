import NativeInteriorLocalFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
open ProperCobordism NativeFlow
variable {P:Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Uniform-time joint native local solutions around EVERY original point
of W, with a neighborhood open in W even at either end. -/
theorem exists_capped_joint_integralCurves
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (p:CappedCylinder (U:Set P)) :
    ∃O:Set (CappedCylinder (U:Set P)),IsOpen O ∧ p∈O ∧
      ∃T:ℝ,0<T ∧ ∃Ψ:CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P),
        (∀x∈O,Ψ x 0=x) ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)))
          ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
          (fun q:ℝ×CappedCylinder (U:Set P)=>Ψ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
        ∀x∈O,∀t∈Ioo (-T) T,
          HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (Ψ x) t
            ((1:ℝ→L[ℝ]ℝ).smulRight (V (Ψ x t))) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  by_cases hp:J.IsBoundaryPoint p
  · exact exists_capped_boundary_joint_integralCurves U p hp V hV htan
  have hi:J.IsInteriorPoint p := (J.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp
  have hX:ContMDiff (𝓘(ℝ,ℝ).prod J) J.tangent ∞
      (fun q:ℝ×CappedCylinder (U:Set P)=>(⟨q.2,V q.2⟩ : TangentBundle J _)) :=
    hV.comp contMDiff_snd
  obtain ⟨O,hO,hp,T,hT,Ψ,hinit,hsm,hder⟩:=local_flow_at_interior_point (I:=J) (fun _=>V) hX 0 p hi
  simp only [zero_sub,zero_add] at hsm hder
  exact ⟨O,hO,hp,T,hT,Ψ,hinit,hsm,hder⟩

/-- A finite open cover of the EXACT compact support gives one positive
local time for every original point. Outside the support the solution is
proved stationary. No flow or uniform-time certificate is assumed. -/
theorem exists_capped_uniform_local_time
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (hc:IsCompact (tsupport V)) :
    ∃ε:ℝ,0<ε ∧ ∀x:CappedCylinder (U:Set P),
      ∃γ:ℝ→CappedCylinder (U:Set P),γ 0=x ∧ IsMIntegralCurveOn γ V (Ioo (-ε) ε) := by
  classical
  choose O hO hp T hT Ψ hinit hsm hder using exists_capped_joint_integralCurves U V hV htan
  obtain ⟨s,hs⟩:=hc.elim_finite_subcover O hO (fun x _=>mem_iUnion.mpr ⟨x,hp x⟩)
  have hmin : ∃ε:ℝ,0<ε ∧ ∀p∈s,ε≤T p := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p s hps ih =>
      obtain ⟨ε,hε,hle⟩:=ih
      refine ⟨min ε (T p),lt_min hε (hT p),?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle q hq)
  obtain ⟨ε,hε,hle⟩:=hmin
  refine ⟨ε,hε,?_⟩
  intro x
  by_cases hx:x∈tsupport V
  · obtain ⟨p,hps,hxp⟩:=mem_iUnion₂.mp (hs hx)
    refine ⟨Ψ p x,hinit p x hxp,?_⟩
    intro t ht
    exact (hder p x hxp t ⟨by linarith [ht.1,hle p hps],by linarith [ht.2,hle p hps]⟩).hasMFDerivWithinAt
  · have hv:V x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    exact ⟨fun _=>x,rfl,(isMIntegralCurve_const hv).isMIntegralCurveOn _⟩
end Poincare4D.NativeBoundaryFlow
