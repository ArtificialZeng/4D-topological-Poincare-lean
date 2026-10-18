import ProductCoordinateCurves
import CappedCoordinateTangency

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeFlow NativeBoundaryFlow NativeComparisonTransport
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Spatial slices of the actual native product field are genuine smooth
fields on the unchanged W. -/
theorem smooth_spatial_slice
    (Z:(z:CappedCylinder (U:Set P)×ℝ)→TangentSpace suspensionModel z)
    (hZ:ContMDiff suspensionModel suspensionModel.tangent ∞
      (fun z=>(⟨z,Z z⟩ : TangentBundle suspensionModel _))) (s:ℝ) :
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,(Z (x,s)).1⟩ : TangentBundle nativeModel _)) :=
  (((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ))
    (n:=∞)).comp hZ).fst).comp (contMDiff_id.prodMk contMDiff_const)

/-- The actual product normal velocity vanishes. To prove it, realize the
spatial tangent vector by a proved original-end curve of the frozen spatial
slice, and the parameter tangent by a linear real curve. This requires no
product integral curve and is therefore independent of the flow being built. -/
theorem suspensionChartField_normal_zero
    (p:CappedCylinder (U:Set P)×ℝ)
    (Z:(z:CappedCylinder (U:Set P)×ℝ)→TangentSpace suspensionModel z)
    (hZ:ContMDiff suspensionModel suspensionModel.tangent ∞
      (fun z=>(⟨z,Z z⟩ : TangentBundle suspensionModel _)))
    (htan:∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (Z z).1 : ℝ)=0)
    (q:SuspensionHorizontal×ℝ)
    (hq:suspensionLinearCoordinates.symm q∈(extChartAt suspensionModel p).target)
    (hq0:q.2=0) : (suspensionChartField p Z q).2=0 := by
  let e := extChartAt suspensionModel p
  let x := e.symm (suspensionLinearCoordinates.symm q)
  have hx : x∈e.source := e.map_target hq
  have hqx : suspensionLinearCoordinates (e x)=q :=
    (congrArg suspensionLinearCoordinates (e.right_inv hq)).trans
      (suspensionLinearCoordinates.apply_symm_apply q)
  have hxb : suspensionModel.IsBoundaryPoint x :=
    (suspension_chart_normal_zero_iff_boundary p x hx).mp
      ((congrArg Prod.snd hqx).trans hq0)
  have hend : x.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
    have hb : suspensionModel.boundary (CappedCylinder (U:Set P)×ℝ)=
        (range (bottom (U:Set P)) ∪ range (top (U:Set P))) ×ˢ (univ:Set ℝ) :=
      comparison_product_boundary U
    change x∈suspensionModel.boundary _ at hxb
    rw [hb] at hxb
    exact hxb.1
  let V := fun y:CappedCylinder (U:Set P)=>(Z (y,x.2)).1
  have hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun y=>(⟨y,V y⟩ : TangentBundle nativeModel _)) := smooth_spatial_slice U Z hZ x.2
  have hVtan : TangentToEnds U V := fun y hy=>htan (y,x.2) hy
  obtain ⟨δ,hδ0,hδ,hδend⟩ : ∃δ:ℝ→CappedCylinder (U:Set P),
      δ 0=x.1 ∧ IsMIntegralCurveAt δ V 0 ∧
      ∀t,δ t∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
    rcases hend with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨δ,h0,hd,he⟩ := exists_bottom_integralCurveAt U V hV hVtan a
      exact ⟨δ,h0.trans ha,hd,fun t=>Or.inl (he t)⟩
    · obtain ⟨δ,h0,hd,he⟩ := exists_top_integralCurveAt U V hV hVtan a
      exact ⟨δ,h0.trans ha,hd,fun t=>Or.inr (he t)⟩
  let r : ℝ := (Z x).2
  let γ : ℝ→CappedCylinder (U:Set P)×ℝ := fun t=>(δ t,x.2+t*r)
  have hγ0 : γ 0=x := Prod.ext hδ0 (by simp [γ])
  have ht : HasDerivAt (fun t:ℝ=>x.2+t*r) r 0 := by
    convert (hasDerivAt_const (0:ℝ) x.2).add ((hasDerivAt_id (0:ℝ)).mul_const r) using 1
    · funext t; rfl
    · simp
  have hγ : HasMFDerivAt 𝓘(ℝ,ℝ) suspensionModel γ 0
      ((1:ℝ→L[ℝ]ℝ).smulRight (Z (γ 0))) := by
    have ht' : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t:ℝ=>x.2+t*r) 0
        ((1:ℝ→L[ℝ]ℝ).smulRight r) := hasMFDerivAt_iff_hasFDerivAt.mpr ht.hasFDerivAt
    apply (hδ.hasMFDerivAt.prodMk ht').congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    let b:ℝ := a
    change (b • V (δ 0),b • r)=b • Z (γ 0)
    rw [hγ0,hδ0]
    rfl
  have hγbd : ∀t,suspensionModel.IsBoundaryPoint (γ t) := by
    intro t
    change γ t∈suspensionModel.boundary _
    rw [comparison_product_boundary U]
    exact ⟨hδend t,mem_univ _⟩
  have hs0 : γ 0∈e.source := hγ0.symm ▸ hx
  have hsrc : ∀ᶠt in 𝓝 (0:ℝ),γ t∈e.source :=
    hγ.continuousAt.eventually (isOpen_extChartAt_source p |>.mem_nhds hs0)
  have heq : (fun t=>(suspensionLinearCoordinates (e (γ t))).2) =ᶠ[𝓝 (0:ℝ)] (fun _=>0) := by
    filter_upwards [hsrc] with t ht
    exact (suspension_chart_normal_zero_iff_boundary p (γ t) ht).mpr (hγbd t)
  have hd := (ContinuousLinearMap.snd ℝ SuspensionHorizontal ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_suspension_coordinate_curve p Z hγ hs0)
  have hd0 : HasDerivAt (fun t=>(suspensionLinearCoordinates (e (γ t))).2) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq heq
  have hq' : suspensionLinearCoordinates (e (γ 0))=q :=
    (congrArg (fun y=>suspensionLinearCoordinates (e y)) hγ0).trans hqx
  exact (congrArg (fun y=>(suspensionChartField p Z y).2) hq').symm.trans (hd.unique hd0)
end Poincare4D.NativeSuspensionFlow
