import A9XRootInterior5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

def interiorStageDiffeomorph {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2) :
    letI := S.charts
    PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,FourSpace) (Stage Q 2) FourSpace ∞ := by
  letI := S.charts
  exact (interiorStageDiffeomorphE S x).trans fourSpaceEuclidean.toDiffeomorph.toPartialDiffeomorph

def interiorStageChart {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2) :
    OpenPartialHomeomorph (Stage Q 2) FourSpace := by
  letI := S.charts
  exact (interiorStageDiffeomorph S x).toOpenPartialHomeomorph

theorem interiorStageChart_mem_source {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x ∈ (interiorStageChart S x).source := by
  letI := S.charts
  change x ∈ (interiorStageChartE S x).source ∩ _ ⁻¹' univ
  exact ⟨interiorStageChartE_mem_source S x hx,mem_univ _⟩

theorem interiorStageChart_source_interior {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2)
    {z : Stage Q 2} (hz : z ∈ (interiorStageChart S x).source) : z ∉ physicalBoundary Q 2 :=
  interiorStageChartE_source_interior S x hz.1

theorem interiorStageChart_target_nonempty {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : Nonempty (interiorStageChart S x).target :=
  ⟨⟨_,(interiorStageChart S x).map_source (interiorStageChart_mem_source S x hx)⟩⟩

section Transition

variable {Q : LevelTree} [ChartedSpace (EuclideanHalfSpace 4) (Stage Q 2)]
  [IsManifold (𝓡∂ 4) ∞ (Stage Q 2)]
variable (φ ψ : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,FourSpace) (Stage Q 2) FourSpace ∞)
variable (hφ : Nonempty φ.toOpenPartialHomeomorph.target)
  (hψ : Nonempty ψ.toOpenPartialHomeomorph.target)

theorem extended_chart_stage_compatible (z : Stage Q 2) (hz : z ∈ φ.source) :
    let f := fun y : Stage Q 2 => extendStageChart φ.toOpenPartialHomeomorph hφ y.val
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f z ∧
      Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) f z) := by
  let f := fun y : Stage Q 2 => extendStageChart φ.toOpenPartialHomeomorph hφ y.val
  have he : f =ᶠ[𝓝 z] φ := by
    apply Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hz)
    intro y hy
    exact extendStageChart_apply φ.toOpenPartialHomeomorph hφ hy
  have hc := φ.isLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ hz
  change ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f z ∧ _
  refine ⟨hc.contMDiffAt.congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq]
  exact (tangentSpaceCast 𝓘(ℝ,FourSpace) (φ z) (f z)).bijective.comp
    (hc.isInvertible_mfderiv (by simp)).bijective

theorem extended_charts_smooth_transition :
    let x := extendStageChart φ.toOpenPartialHomeomorph hφ
    let y := extendStageChart ψ.toOpenPartialHomeomorph hψ
    ContDiffOn ℝ ∞ (y ∘ x.symm) (x.target ∩ x.symm ⁻¹' y.source) := by
  let x := extendStageChart φ.toOpenPartialHomeomorph hφ
  let y := extendStageChart ψ.toOpenPartialHomeomorph hψ
  change ContDiffOn ℝ ∞ (y ∘ x.symm) (x.target ∩ x.symm ⁻¹' y.source)
  intro u hu
  have huφ : u ∈ φ.target := (extendStageChart_target φ.toOpenPartialHomeomorph hφ) ▸ hu.1
  have hzψ : φ.symm u ∈ ψ.source := by
    have h := hu.2
    change (extendStageChart φ.toOpenPartialHomeomorph hφ).symm u ∈
      (extendStageChart ψ.toOpenPartialHomeomorph hψ).source at h
    rw [extendStageChart_source ψ.toOpenPartialHomeomorph hψ,
      extendStageChart_symm_apply φ.toOpenPartialHomeomorph hφ huφ] at h
    obtain ⟨z,hz,he⟩ := h
    have he' : z = φ.symm u := Subtype.ext he
    rw [← he']
    exact hz
  have he : y ∘ x.symm =ᶠ[𝓝 u] ψ ∘ φ.symm := by
    have hc : ContinuousAt φ.symm u := φ.toOpenPartialHomeomorph.continuousAt_symm huφ
    have hn := hc.preimage_mem_nhds (ψ.open_source.mem_nhds hzψ)
    filter_upwards [φ.open_target.mem_nhds huφ,hn] with v hv hz
    change extendStageChart ψ.toOpenPartialHomeomorph hψ
      ((extendStageChart φ.toOpenPartialHomeomorph hφ).symm v) = ψ (φ.symm v)
    rw [extendStageChart_symm_apply φ.toOpenPartialHomeomorph hφ hv]
    exact extendStageChart_apply ψ.toOpenPartialHomeomorph hψ hz
  have hc := (ψ.isLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ hzψ).contMDiffAt
  have hd := (φ.symm.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ huφ).contMDiffAt
  have hcd := contMDiffAt_iff_contDiffAt.mp (hc.comp u hd)
  exact (hcd.congr_of_eventuallyEq he).contDiffWithinAt

end Transition

end Poincare4D.A9X
