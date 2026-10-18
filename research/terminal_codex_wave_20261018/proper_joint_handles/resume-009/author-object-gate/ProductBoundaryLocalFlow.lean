import ProductAmbientLocalFlow
import ProductCoordinateTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeFlow NativeComparisonTransport
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Uniform local native solutions and joint smooth dependence on a FULL
open neighborhood in the original W×R at an original boundary point. Initial
data include the interior of W×R. All extension and confinement are derived. -/
theorem exists_product_boundary_joint_integralCurves
    (p:(CappedCylinder (U:Set P)×ℝ))
    (hp:suspensionModel.IsBoundaryPoint p)
    (V:(z:(CappedCylinder (U:Set P)×ℝ))→TangentSpace suspensionModel z)
    (hV:ContMDiff suspensionModel
      (suspensionModel.tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle suspensionModel _)))
    (htan:∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (V z).1 : ℝ)=0) :
    ∃O:Set ((CappedCylinder (U:Set P)×ℝ)),IsOpen O ∧ p∈O ∧
      ∃T:ℝ,0<T ∧ ∃Ψ:(CappedCylinder (U:Set P)×ℝ)→ℝ→(CappedCylinder (U:Set P)×ℝ),
        (∀x∈O,Ψ x 0=x) ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod suspensionModel)
          suspensionModel ∞
          (fun q:ℝ×(CappedCylinder (U:Set P)×ℝ)=>Ψ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
        ∀x∈O,∀t∈Ioo (-T) T,
          HasMFDerivAt 𝓘(ℝ,ℝ) suspensionModel (Ψ x) t
            ((1:ℝ→L[ℝ]ℝ).smulRight (V (Ψ x t))) ∧
      (suspensionModel.IsBoundaryPoint x → suspensionModel.IsBoundaryPoint (Ψ x t)) := by
  let J := suspensionModel
  let e := extChartAt J p
  let c := suspensionLinearCoordinates (e p)
  obtain ⟨r,T,hr,hT,Φ,hinit,hsm,hsolve⟩ :=
    exists_product_ambient_local_flow U p hp V hV htan
  let O := e.source ∩ (fun x=>suspensionLinearCoordinates (e x)) ⁻¹' ball c r
  let Ψ := fun x t=>e.symm (suspensionLinearCoordinates.symm
    (Φ (suspensionLinearCoordinates (e x),t)))
  have heopen:IsOpen e.source := by simpa only [e,extChartAt_source] using (chartAt _ p).open_source
  have hec:ContMDiffOn J 𝓘(ℝ,SuspensionHorizontal×ℝ) ∞
      (fun x=>suspensionLinearCoordinates (e x)) e.source :=
    suspensionLinearCoordinates.contDiff.contMDiff.comp_contMDiffOn (by simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt (I:=J) (x:=p) (n:=∞)))
  have hO:IsOpen O := hec.continuousOn.isOpen_inter_preimage heopen isOpen_ball
  have hpO:p∈O := ⟨mem_extChartAt_source p,mem_ball_self hr⟩
  have hnonneg (x:(CappedCylinder (U:Set P)×ℝ)) (hx:x∈O) :
      0≤(suspensionLinearCoordinates (e x)).2 := by
    apply (suspensionLinearCoordinates_mem_range _).mp
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact extChartAt_target_subset_range (I:=J) p (e.map_source hx.1)
  have hstay (x:(CappedCylinder (U:Set P)×ℝ)) (hx:x∈O) (t:ℝ) (ht:t∈Ioo (-T) T) :=
    hsolve (suspensionLinearCoordinates (e x)) hx.2 (hnonneg x hx) t ht
  refine ⟨O,hO,hpO,T,hT,Ψ,?_,?_,?_⟩
  · intro x hx
    change e.symm (suspensionLinearCoordinates.symm (Φ (suspensionLinearCoordinates (e x),0)))=x
    rw [hinit _ hx.2,ContinuousLinearEquiv.symm_apply_apply,e.left_inv hx.1]
  · have hcoords:ContMDiffOn (𝓘(ℝ,ℝ).prod J) 𝓘(ℝ,SuspensionHorizontal×ℝ) ∞
        (fun q:ℝ×(CappedCylinder (U:Set P)×ℝ)=>suspensionLinearCoordinates (e q.2))
        (Ioo (-T) T ×ˢ O) :=
      (hec.mono inter_subset_left).comp contMDiffOn_snd (fun q hq=>hq.2)
    have hpair := hcoords.prodMk_space (contMDiffOn_fst
      (I:=𝓘(ℝ,ℝ)) (J:=J) (n:=∞) (s:=Ioo (-T) T ×ˢ O))
    have hamb := hsm.contMDiffOn.comp hpair (fun q hq=>⟨hq.2.2,hq.1⟩)
    have hraw := suspensionLinearCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn hamb
    exact (contMDiffOn_extChartAt_symm p).comp hraw
      (fun q hq=>(hstay q.2 hq.2 q.1 hq.1).2.1)
  · intro x hx t ht
    constructor
    · apply hasMFDerivAt_inverse_suspension_coordinate p V (hstay x hx t ht).2.2.1
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hstay x hx s hs).2.1
    · intro hxb
      have hn := (suspension_chart_normal_zero_iff_boundary p x hx.1).mpr hxb
      have hz := (hstay x hx t ht).2.2.2 hn
      apply (suspension_chart_normal_zero_iff_boundary p (Ψ x t)
        (e.map_target (hstay x hx t ht).2.1)).mp
      change (suspensionLinearCoordinates (e (e.symm (suspensionLinearCoordinates.symm
        (Φ (suspensionLinearCoordinates (e x),t)))))).2=0
      rw [e.right_inv (hstay x hx t ht).2.1,ContinuousLinearEquiv.apply_symm_apply]
      exact hz
end Poincare4D.NativeSuspensionFlow
