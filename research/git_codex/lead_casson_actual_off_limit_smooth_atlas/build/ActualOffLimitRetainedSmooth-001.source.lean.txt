import ActualOffLimitRegular
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology IsManifold
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (SmoothEmbedding4)
open SmoothStageLead
open ActualStableStage (definingData retainedChart retainedCharts retainedManifold retainedChart_cover)

variable {T : LevelTree} (hT : NoTerminalVertices T)

def retainedIntoOffLimit (x : (definingData T hT).Retained) : offLimit hT :=
  ⟨x.val,retained_subset_offLimit hT x.property⟩

theorem retainedIntoOffLimit_embedding : IsEmbedding (retainedIntoOffLimit hT) :=
  (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal

/-- The entire old chart restricts the new chart on the same parameters,
so the inclusion is a local diffeomorphism at every retained point. -/
theorem retainedIntoOffLimit_localDiffeomorph (x : (definingData T hT).Retained) :
    letI := retainedCharts hT
    letI := offLimitCharts hT
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (retainedIntoOffLimit hT) x := by
  let : ChartedSpace H4 (definingData T hT).Retained := retainedCharts hT
  let : ChartedSpace H4 (offLimit hT) := offLimitCharts hT
  let : IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained := retainedManifold hT
  let : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := offLimitManifold hT
  obtain ⟨⟨n,c⟩,hx⟩ := retainedChart_cover hT x
  let e₀ := retainedChart hT n c
  let e₁ := offLimitChart hT n c
  have hm₀ : e₀ ∈ (retainedCharts hT).atlas := ⟨⟨n,c⟩,rfl⟩
  have hm₁ : e₁ ∈ (offLimitCharts hT).atlas := ⟨⟨n,c⟩,rfl⟩
  have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (definingData T hT).Retained := subset_maximalAtlas hm₀
  have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) := subset_maximalAtlas hm₁
  let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (definingData T hT).Retained H4 ∞ :=
    { __ := e₀
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
  let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
    { __ := e₁
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
  let χ := φ.trans ψ.symm
  obtain ⟨hsub,hval⟩ := retainedFiniteChart_extends hT n c
  have hs : χ.source = e₀.source := by
    change e₀.source ∩ (e₀ ⁻¹' e₁.target) = e₀.source
    exact inter_eq_left.mpr fun _ hy => hsub (e₀.map_source hy)
  refine ⟨χ,hs.symm ▸ hx,?_⟩
  intro y hy
  have hy' : y ∈ e₀.source := hs ▸ hy
  apply Subtype.ext
  change y.val = (e₁.symm (e₀ y)).val
  rw [show (e₁.symm (e₀ y)).val = ((e₀.symm (e₀ y))).val from hval _ (e₀.map_source hy'),
    e₀.left_inv hy']

theorem retainedIntoOffLimit_smoothEmbedding :
    letI := retainedCharts hT
    letI := offLimitCharts hT
    SmoothEmbedding4 (retainedIntoOffLimit hT) := by
  let : ChartedSpace H4 (definingData T hT).Retained := retainedCharts hT
  let : ChartedSpace H4 (offLimit hT) := offLimitCharts hT
  let : IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained := retainedManifold hT
  let : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := offLimitManifold hT
  exact ⟨fun x => (retainedIntoOffLimit_localDiffeomorph hT x).contMDiffAt,
    retainedIntoOffLimit_embedding hT,
    fun x => ((retainedIntoOffLimit_localDiffeomorph hT x).mfderivToContinuousLinearEquiv
      (by simp)).injective⟩

end Poincare4D.ActualOffLimitStage
