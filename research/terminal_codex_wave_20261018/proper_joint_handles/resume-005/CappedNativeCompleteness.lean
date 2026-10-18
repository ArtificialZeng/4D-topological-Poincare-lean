import NativeUniformTime

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
open ProperCobordism NativeFlow
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Native compact-support completeness on the literal original capped W.
This uses the PROVED uniform time and native uniqueness, with no boundaryless
atlas, assumed flow, or further smoothing input. -/
theorem exists_capped_global_integralCurve
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (hc:IsCompact (tsupport V)) (x:CappedCylinder (U:Set P)) :
    ∃γ:ℝ→CappedCylinder (U:Set P),γ 0=x ∧ IsMIntegralCurve γ V := by
  obtain ⟨ε,hε,h⟩:=exists_capped_uniform_local_time U V hV htan hc
  exact NativeUniformTime.exists_isMIntegralCurve_of_isMIntegralCurveOn
    (hV.of_le (by simp : (1:WithTop ℕ∞)≤∞)) hε h x

/-- Output of the actual compact-support completeness producer. It asserts
joint smoothness on a full W-neighborhood around time zero; it does not assert
a globally jointly continuous flow or the regular-slab homeomorphism. -/
def HasNativeCompleteSolutionFamily
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z) : Prop :=
    ∃Φ:CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P),
      (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) V) ∧
      (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
      (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport V ↔ x∈tsupport V)) ∧
      (∀x,x∉tsupport V→∀t,Φ x t=x) ∧
      ∀p,∃O:Set (CappedCylinder (U:Set P)),IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)))
          ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
          (fun q:ℝ×CappedCylinder (U:Set P)=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O)

/-- The actual complete solution family has the flow law, preserves both
original ends and the original support, is stationary outside that support,
and has joint smooth dependence near (0,p) on a FULL W-neighborhood.
Global joint regularity at arbitrary (t,p) is not asserted here. -/
theorem exists_capped_complete_solution_family
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (hc:IsCompact (tsupport V)) :
    HasNativeCompleteSolutionFamily U V := by
  classical
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hv1:=hV.of_le (by simp : (1:WithTop ℕ∞)≤∞)
  choose Φ hinit hcurve using exists_capped_global_integralCurve U V hV htan hc
  refine ⟨Φ,hinit,hcurve,?_,?_,?_,?_⟩
  · intro x s t
    have he:(Φ x ∘ (·+s))=Φ (Φ x s) :=
      integralCurve_eq (t₀:=0) hv1 ((hcurve x).comp_add s) (hcurve (Φ x s))
        (by simpa only [comp_apply,zero_add] using (hinit (Φ x s)).symm)
    exact congrFun he t
  · intro x t
    have hT : 0 < |t| + 1 := by positivity
    have ht:t∈Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (lt_add_one _)
    have h0:(0:ℝ)∈Ioo (-(|t|+1)) (|t|+1) := ⟨by linarith, hT⟩
    have he:=capped_integralCurveOn_end_iff U V hV htan
      ((hcurve x).isMIntegralCurveOn _) ht h0
    have hs:=integralCurveOn_Ioo_tsupport_iff hv1 ((hcurve x).isMIntegralCurveOn _) ht h0
    simpa only [hinit] using And.intro he.1 (And.intro he.2 hs)
  · intro x hx t
    have hz:V x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    have he:Φ x=(fun _:ℝ=>x) :=
      integralCurve_eq (t₀:=0) hv1 (hcurve x) (isMIntegralCurve_const hz) (hinit x)
    exact congrFun he t
  · intro p
    obtain ⟨O,hO,hp,T,hT,Ψ,hΨ0,hΨsm,hΨder⟩:=exists_capped_joint_integralCurves U V hV htan p
    refine ⟨O,hO,hp,T,hT,hΨsm.congr ?_⟩
    intro q hq
    exact (integralCurveOn_Ioo_eqOn (t₀:=0) ⟨by linarith, hT⟩ hv1
      ((hcurve q.2).isMIntegralCurveOn _)
      (fun t ht=>(hΨder q.2 hq.2 t ht).hasMFDerivWithinAt)
      ((hinit q.2).trans (hΨ0 q.2 hq.2).symm)) hq.1
end Poincare4D.NativeBoundaryFlow
