import Submission.P4D.Port436
import Submission.P4D.SmoothAtlasTransportContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Topology Poincare4D
open scoped Manifold ContDiff

namespace DS066SmoothAtlasTransport

universe u v

/-- The explicit pullback atlas: a chart at `x` is the original chart at `e x`,
composed with the global homeomorphism; the atlas is the image of the original one. -/
noncomputable def pullbackChartedSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Euclidean4 Y]
    (e : X ≃ₜ Y) : ChartedSpace Euclidean4 X where
  atlas := (fun c => e.toOpenPartialHomeomorph ≫ₕ c) ''
    (inferInstance : ChartedSpace Euclidean4 Y).atlas
  chartAt x := e.toOpenPartialHomeomorph ≫ₕ chartAt Euclidean4 (e x)
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simp, by simp⟩
  chart_mem_atlas x :=
    ⟨chartAt Euclidean4 (e x), chart_mem_atlas Euclidean4 (e x), rfl⟩

/-- Checkpoint 1: global transitions of the pulled-back atlas are exactly the
original transitions — the homeomorphism and its inverse cancel. -/
theorem pullback_trans_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Euclidean4 Y]
    (e : X ≃ₜ Y) (c c' : OpenPartialHomeomorph Y Euclidean4) :
    (e.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  rw [OpenPartialHomeomorph.trans_assoc]
  rw [← OpenPartialHomeomorph.trans_assoc (e.toOpenPartialHomeomorph.symm)
    e.toOpenPartialHomeomorph c']
  rw [Homeomorph.toOpenPartialHomeomorph_symm_trans_self, OpenPartialHomeomorph.refl_trans]

/-- Checkpoint 1 (atlas level): every pulled-back chart transition is an original
chart transition, so the pulled-back atlas satisfies the original smooth
structure groupoid. -/
theorem pullback_hasGroupoid {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Euclidean4 Y]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ Y] (e : X ≃ₜ Y) :
    letI : ChartedSpace Euclidean4 X := pullbackChartedSpace e
    HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, Euclidean4)) := by
  letI : ChartedSpace Euclidean4 X := pullbackChartedSpace e
  haveI hY : HasGroupoid Y (contDiffGroupoid ∞ 𝓘(ℝ, Euclidean4)) :=
    (inferInstance : IsManifold 𝓘(ℝ, Euclidean4) ∞ Y).toHasGroupoid
  refine ⟨?_⟩
  intro c c' hc hc'
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨c₁, hc₁, rfl⟩ := hc'
  rw [pullback_trans_eq e c₀ c₁]
  exact hY.compatible hc₀ hc₁

/-- Checkpoint 2: an existing compatible smooth atlas on `Y` transports along a
homeomorphism to a compatible smooth atlas on the original topology of `X`,
preserving both universes. -/
theorem exists_compatible_smooth_atlas {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Poincare4D.Euclidean4 Y]
    [IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ Y] (e : X ≃ₜ Y) :
    DS066Contract.TransportCheckpoint e := by
  let atlas : ChartedSpace Euclidean4 X := pullbackChartedSpace e
  refine ⟨atlas, ?_⟩
  letI : ChartedSpace Euclidean4 X := atlas
  haveI : HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, Euclidean4)) := pullback_hasGroupoid e
  exact IsManifold.mk' 𝓘(ℝ, Euclidean4) ∞ X

end DS066SmoothAtlasTransport

#print axioms DS066SmoothAtlasTransport.pullback_trans_eq
#print axioms DS066SmoothAtlasTransport.pullback_hasGroupoid
#print axioms DS066SmoothAtlasTransport.exists_compatible_smooth_atlas
