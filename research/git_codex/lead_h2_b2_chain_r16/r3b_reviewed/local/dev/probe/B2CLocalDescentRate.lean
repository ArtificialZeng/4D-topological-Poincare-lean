import B2CRebuildLocal

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance


theorem b2c_rate_continuousAt {g : W U → ℝ}
    (hg₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {x : W U}
    {V : (y : W U) → TangentSpace fiveModel y}
    (hV : ContMDiffAt fiveModel fiveModel.tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle fiveModel (W U))) x) :
    ContinuousAt (dfV fiveModel g V) x := by
  have hD : ContMDiff fiveModel.tangent (𝓘(ℝ,ℝ)).tangent ∞
      (tangentMap fiveModel 𝓘(ℝ,ℝ) g) := hg₅.contMDiff_tangentMap (by simp)
  have hT := (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,ℝ) (⊤ : ℕ∞)).contMDiff
  let : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun y : ModelProd ℝ ℝ => y.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_snd : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.2)).contMDiff
  exact (hp.contMDiffAt.comp x (hT.contMDiffAt.comp x (hD.contMDiffAt.comp x hV))).continuousAt

end Poincare4D.B2S.StandaloneR3b
