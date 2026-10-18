import NativeHalfspaceCoordinates
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeBoundaryFlow
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ M]

/-- Coordinate expression of the ORIGINAL native vector field, in the
actual preferred extended chart followed by the explicit normal linear
coordinate. This is not an auxiliary field on a replacement manifold. -/
def nativeChartField (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (q:Euclidean4×ℝ) : Euclidean4×ℝ :=
  nativeLinearCoordinates ((trivializationAt (Euclidean4×EuclideanSpace ℝ (Fin 1))
    (TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))) p)
      ⟨(extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm (nativeLinearCoordinates.symm q),
        V ((extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).symm
          (nativeLinearCoordinates.symm q))⟩).2

/-- Smoothness on the TRUE native chart target, without an ambient-ball
assumption at its boundary. -/
theorem contDiffOn_nativeChartField (p:M)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) M))) :
    ContDiffOn ℝ ∞ (nativeChartField p V)
      (nativeLinearCoordinates.symm ⁻¹'
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := extChartAt J p
  let τ := trivializationAt (Euclidean4×EuclideanSpace ℝ (Fin 1)) (TangentSpace J) p
  let F := fun x:M=>(τ (⟨x,V x⟩ : TangentBundle J M)).2
  have hmaps : MapsTo (fun x=>(⟨x,V x⟩ : TangentBundle J M)) e.source τ.source := by
    intro x hx
    change x∈(chartAt _ p).source
    simpa only [e,extChartAt_source] using hx
  have hread : ContMDiffOn J 𝓘(ℝ,Euclidean4×EuclideanSpace ℝ (Fin 1)) ∞ F e.source :=
    ((τ.contMDiffOn_iff hmaps).mp hV.contMDiffOn).2
  have hF : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target := by
    rw [←contMDiffOn_iff_contDiffOn]
    exact hread.comp (contMDiffOn_extChartAt_symm p) (fun q hq=>e.map_target hq)
  exact nativeLinearCoordinates.contDiff.comp_contDiffOn
    (hF.comp nativeLinearCoordinates.symm.contDiff.contDiffOn (fun q hq=>hq))

/-- ACTUAL extension at a specified original native boundary point. The
open ambient neighborhood, its relative chart compatibility, extension,
smoothness and agreement are all outputs derived from native smoothness. -/
theorem exists_native_chart_extension (p:M)
    (hp:((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint p)
    (V:(z:M)→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) M))) :
    ∃A:Set (Euclidean4×ℝ),IsOpen A ∧
      nativeLinearCoordinates (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p p)∈A ∧
      (∀q∈A,0≤q.2→nativeLinearCoordinates.symm q∈
        (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) p).target) ∧
      ∃G:Euclidean4×ℝ→Euclidean4×ℝ,ContDiffOn ℝ ∞ G A ∧
        EqOn G (nativeChartField p V) (A∩(univ ×ˢ Ici (0:ℝ))) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let c := nativeLinearCoordinates (extChartAt J p p)
  obtain ⟨A,hA,hcA,hAtgt⟩ := exists_native_chart_halfspace_neighborhood p
  have hc : (c.1,(0:ℝ))=c := Prod.ext rfl (native_boundary_center_normal_zero p hp).symm
  have hf : ContDiffOn ℝ ∞ (nativeChartField p V) (A∩(univ ×ˢ Ici (0:ℝ))) :=
    (contDiffOn_nativeChartField p V hV).mono (fun q hq=>hAtgt q hq.1 hq.2.2)
  have hcA' : c∈A := hcA
  obtain ⟨B,hB,hcB,hBA,G,hG,hGF⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary
      hA (hc.symm ▸ hcA') hf
  have hcB' : c∈B := hc ▸ hcB
  exact ⟨B,hB,hcB',fun q hq hq0=>hAtgt q (hBA hq) hq0,G,hG,hGF⟩
end Poincare4D.NativeBoundaryFlow
