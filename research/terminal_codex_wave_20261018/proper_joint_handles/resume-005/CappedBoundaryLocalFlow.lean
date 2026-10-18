import CappedAmbientLocalFlow
import NativeCoordinateTransport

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

/-- Uniform local native solutions and joint smooth dependence on a FULL
open neighborhood in the original W at an original boundary point. Initial
data include the interior of W. All extension and confinement are derived. -/
theorem exists_capped_boundary_joint_integralCurves
    (p:CappedCylinder (U:Set P))
    (hp:((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint p)
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) :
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
  let e := extChartAt J p
  let c := nativeLinearCoordinates (e p)
  obtain ⟨r,T,hr,hT,Φ,hinit,hsm,hsolve⟩ :=
    exists_capped_ambient_local_flow U p hp V hV htan
  let O := e.source ∩ (fun x=>nativeLinearCoordinates (e x)) ⁻¹' ball c r
  let Ψ := fun x t=>e.symm (nativeLinearCoordinates.symm
    (Φ (nativeLinearCoordinates (e x),t)))
  have heopen:IsOpen e.source := by simpa only [e,extChartAt_source] using (chartAt _ p).open_source
  have hec:ContMDiffOn J 𝓘(ℝ,Euclidean4×ℝ) ∞
      (fun x=>nativeLinearCoordinates (e x)) e.source :=
    nativeLinearCoordinates.contDiff.contMDiff.comp_contMDiffOn (by simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt (I:=J) (x:=p) (n:=∞)))
  have hO:IsOpen O := hec.continuousOn.isOpen_inter_preimage heopen isOpen_ball
  have hpO:p∈O := ⟨mem_extChartAt_source p,mem_ball_self hr⟩
  have hnonneg (x:CappedCylinder (U:Set P)) (hx:x∈O) :
      0≤(nativeLinearCoordinates (e x)).2 := by
    apply (nativeLinearCoordinates_mem_range _).mp
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact extChartAt_target_subset_range (I:=J) p (e.map_source hx.1)
  have hstay (x:CappedCylinder (U:Set P)) (hx:x∈O) (t:ℝ) (ht:t∈Ioo (-T) T) :=
    hsolve (nativeLinearCoordinates (e x)) hx.2 (hnonneg x hx) t ht
  refine ⟨O,hO,hpO,T,hT,Ψ,?_,?_,?_⟩
  · intro x hx
    change e.symm (nativeLinearCoordinates.symm (Φ (nativeLinearCoordinates (e x),0)))=x
    rw [hinit _ hx.2,ContinuousLinearEquiv.symm_apply_apply,e.left_inv hx.1]
  · have hcoords:ContMDiffOn (𝓘(ℝ,ℝ).prod J) 𝓘(ℝ,Euclidean4×ℝ) ∞
        (fun q:ℝ×CappedCylinder (U:Set P)=>nativeLinearCoordinates (e q.2))
        (Ioo (-T) T ×ˢ O) :=
      (hec.mono inter_subset_left).comp contMDiffOn_snd (fun q hq=>hq.2)
    have hpair := hcoords.prodMk_space (contMDiffOn_fst
      (I:=𝓘(ℝ,ℝ)) (J:=J) (n:=∞) (s:=Ioo (-T) T ×ˢ O))
    have hamb := hsm.contMDiffOn.comp hpair (fun q hq=>⟨hq.2.2,hq.1⟩)
    have hraw := nativeLinearCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn hamb
    exact (contMDiffOn_extChartAt_symm p).comp hraw
      (fun q hq=>(hstay q.2 hq.2 q.1 hq.1).2.1)
  · intro x hx t ht
    apply hasMFDerivAt_inverse_native_coordinate p V (hstay x hx t ht).2.2
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hstay x hx s hs).2.1
end Poincare4D.NativeBoundaryFlow
