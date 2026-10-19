import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-! DS040: continuity on one compact carrier preserves a null family. -/
noncomputable section
open Set Metric
namespace FreedmanCompactNullImage
variable {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem finite_large_diam_image_of_compact
    (K : Set X) (hK : IsCompact K) (f : X → Y) (hf : ContinuousOn f K)
    (C : ι → Set X) (hC : ∀ i, C i ⊆ K)
    (hnull : ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (C i)}.Finite) :
    ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (f '' C i)}.Finite := by
  skip

end FreedmanCompactNullImage
#print axioms FreedmanCompactNullImage.finite_large_diam_image_of_compact
