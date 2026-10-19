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
  intro ε hε
  have huc := hK.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by positivity)
  refine (hnull δ hδpos).subset ?_
  intro i hi
  by_contra h
  have hlt : Metric.diam (C i) < δ := lt_of_not_ge h
  have hdiam : Metric.diam (f '' C i) ≤ ε / 2 := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    have hab : dist a b < δ :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hK.isBounded.subset (hC i)) ha hb) hlt
    exact le_of_lt (hδ a (hC i ha) b (hC i hb) hab)
  have hi' : ε ≤ Metric.diam (f '' C i) := hi
  have hcontr : ε ≤ ε / 2 := le_trans hi' hdiam
  linarith

end FreedmanCompactNullImage
#print axioms FreedmanCompactNullImage.finite_large_diam_image_of_compact
