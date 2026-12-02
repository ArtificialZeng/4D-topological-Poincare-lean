import B2SLocalStatements
import ControlledSelfMain
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.B2S.AtlasBridge
open ManifoldRelativeImmersion (JFour)

abbrev I4 := 𝓘(ℝ,E4)
abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev H4 := EuclideanHalfSpace 4

/-- Both smooth atlases use the original topology and the same points. -/
def AtlasBridgeTarget (L : Type) [TopologicalSpace L] [ChartedSpace E4 L] : Prop :=
  ∃ atlas : ChartedSpace H4 L,
    letI := atlas
    IsManifold JFour ∞ L ∧ (∀ x : L, JFour.IsInteriorPoint x) ∧
      ∃ e : L ≃ₘ⟮I4,JFour⟯ L, ∀ x, e x = x ∧ e.symm x = x

theorem model_read : JFour = 𝓡∂ 4 := rfl

end Poincare4D.B2S.AtlasBridge
