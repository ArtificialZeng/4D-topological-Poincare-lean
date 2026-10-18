import NativeCoordinateCurves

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

/-- The normal component of the ORIGINAL field's actual coordinate
expression vanishes on the chart boundary. Derived from original height
tangency, actual end curves, and chart compatibility; not assumed. -/
theorem nativeChartField_normal_zero
    (p:CappedCylinder (U:Set P))
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V)
    (q:Euclidean4×ℝ)
    (hq:nativeLinearCoordinates.symm q∈
      (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target)
    (hq0:q.2=0) : (nativeChartField p V q).2=0 := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := extChartAt J p
  let x := e.symm (nativeLinearCoordinates.symm q)
  have hx : x∈e.source := e.map_target hq
  have hqx : nativeLinearCoordinates (e x)=q := by
    exact (congrArg nativeLinearCoordinates (e.right_inv hq)).trans
      (nativeLinearCoordinates.apply_symm_apply q)
  have hxb : J.IsBoundaryPoint x :=
    (native_chart_normal_zero_iff_boundary p x hx).mp
      ((congrArg Prod.snd hqx).trans hq0)
  have hend : x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) :=
    (CappedBoundary.boundary_eq_ends (E:=Euclidean4) U) ▸ hxb
  obtain ⟨γ,hγ0,hγ,hγbd⟩ : ∃γ:ℝ→CappedCylinder (U:Set P),
      γ 0=x ∧ IsMIntegralCurveAt γ V 0 ∧ ∀t,J.IsBoundaryPoint (γ t) := by
    rcases hend with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨γ,hγ0,hγ,hγB⟩ := exists_bottom_integralCurveAt U V hV htan a
      refine ⟨γ,hγ0.trans ha,hγ,?_⟩
      intro t
      have hmem : γ t∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := Or.inl (hγB t)
      change γ t∈J.boundary _
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hmem
    · obtain ⟨γ,hγ0,hγ,hγT⟩ := exists_top_integralCurveAt U V hV htan a
      refine ⟨γ,hγ0.trans ha,hγ,?_⟩
      intro t
      have hmem : γ t∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := Or.inr (hγT t)
      change γ t∈J.boundary _
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hmem
  have hs0 : γ 0∈e.source := hγ0.symm ▸ hx
  have hsrc : ∀ᶠt in 𝓝 (0:ℝ),γ t∈e.source :=
    hγ.continuousAt.eventually (isOpen_extChartAt_source p |>.mem_nhds hs0)
  have heq : (fun t=>(nativeLinearCoordinates (e (γ t))).2) =ᶠ[𝓝 (0:ℝ)] (fun _=>0) := by
    filter_upwards [hsrc] with t ht
    exact (native_chart_normal_zero_iff_boundary p (γ t) ht).mpr (hγbd t)
  have hd := (ContinuousLinearMap.snd ℝ Euclidean4 ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_native_coordinate_curve p V hγ.hasMFDerivAt hs0)
  have hd0 : HasDerivAt (fun t=>(nativeLinearCoordinates (e (γ t))).2) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq heq
  have hq' : nativeLinearCoordinates (e (γ 0))=q :=
    (congrArg (fun y=>nativeLinearCoordinates (e y)) hγ0).trans hqx
  exact (congrArg (fun y=>(nativeChartField p V y).2) hq').symm.trans (hd.unique hd0)
end Poincare4D.NativeBoundaryFlow
