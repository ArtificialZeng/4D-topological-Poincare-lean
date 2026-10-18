import ProductHalfspaceCoordinates
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) M]
  [IsManifold suspensionModel ∞ M]

/-- Coordinate expression of the ORIGINAL native vector field, in the
actual preferred extended chart followed by the explicit normal linear
coordinate. This is not an auxiliary field on a replacement manifold. -/
def suspensionChartField (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    (q:SuspensionHorizontal×ℝ) : SuspensionHorizontal×ℝ :=
  suspensionLinearCoordinates ((trivializationAt (SuspensionAmbient)
    (TangentSpace suspensionModel) p)
      ⟨(extChartAt suspensionModel p).symm (suspensionLinearCoordinates.symm q),
        V ((extChartAt suspensionModel p).symm
          (suspensionLinearCoordinates.symm q))⟩).2

/-- Smoothness on the TRUE native chart target, without an ambient-ball
assumption at its boundary. -/
theorem contDiffOn_suspensionChartField (p:M)
    (V:(z:M)→TangentSpace suspensionModel z)
    (hV:ContMDiff suspensionModel
      (suspensionModel.tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle suspensionModel M))) :
    ContDiffOn ℝ ∞ (suspensionChartField p V)
      (suspensionLinearCoordinates.symm ⁻¹'
        (extChartAt suspensionModel p).target) := by
  let J := suspensionModel
  let e := extChartAt J p
  let τ := trivializationAt (SuspensionAmbient) (TangentSpace J) p
  let F := fun x:M=>(τ (⟨x,V x⟩ : TangentBundle J M)).2
  have hmaps : MapsTo (fun x=>(⟨x,V x⟩ : TangentBundle J M)) e.source τ.source := by
    intro x hx
    change x∈(chartAt _ p).source
    simpa only [e,extChartAt_source] using hx
  have hread : ContMDiffOn J 𝓘(ℝ,SuspensionAmbient) ∞ F e.source :=
    ((τ.contMDiffOn_iff hmaps).mp hV.contMDiffOn).2
  have hF : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target := by
    rw [←contMDiffOn_iff_contDiffOn]
    exact hread.comp (contMDiffOn_extChartAt_symm p) (fun q hq=>e.map_target hq)
  exact suspensionLinearCoordinates.contDiff.comp_contDiffOn
    (hF.comp suspensionLinearCoordinates.symm.contDiff.contDiffOn (fun q hq=>hq))

/-- ACTUAL extension at a specified original native boundary point. The
open ambient neighborhood, its relative chart compatibility, extension,
smoothness and agreement are all outputs derived from native smoothness. -/
theorem exists_suspension_chart_extension (p:M)
    (hp:suspensionModel.IsBoundaryPoint p)
    (V:(z:M)→TangentSpace suspensionModel z)
    (hV:ContMDiff suspensionModel
      (suspensionModel.tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle suspensionModel M))) :
    ∃A:Set (SuspensionHorizontal×ℝ),IsOpen A ∧
      suspensionLinearCoordinates (extChartAt suspensionModel p p)∈A ∧
      (∀q∈A,0≤q.2→suspensionLinearCoordinates.symm q∈
        (extChartAt suspensionModel p).target) ∧
      ∃G:SuspensionHorizontal×ℝ→SuspensionHorizontal×ℝ,ContDiffOn ℝ ∞ G A ∧
        EqOn G (suspensionChartField p V) (A∩(univ ×ˢ Ici (0:ℝ))) := by
  let J := suspensionModel
  let c := suspensionLinearCoordinates (extChartAt J p p)
  obtain ⟨A,hA,hcA,hAtgt⟩ := exists_suspension_chart_halfspace_neighborhood p
  have hc : (c.1,(0:ℝ))=c := Prod.ext rfl (suspension_boundary_center_normal_zero p hp).symm
  have hf : ContDiffOn ℝ ∞ (suspensionChartField p V) (A∩(univ ×ˢ Ici (0:ℝ))) :=
    (contDiffOn_suspensionChartField p V hV).mono (fun q hq=>hAtgt q hq.1 hq.2.2)
  have hcA' : c∈A := hcA
  obtain ⟨B,hB,hcB,hBA,G,hG,hGF⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary
      hA (hc.symm ▸ hcA') hf
  have hcB' : c∈B := hc ▸ hcB
  exact ⟨B,hB,hcB',fun q hq hq0=>hAtgt q (hBA hq) hq0,G,hG,hGF⟩
end Poincare4D.NativeSuspensionFlow
