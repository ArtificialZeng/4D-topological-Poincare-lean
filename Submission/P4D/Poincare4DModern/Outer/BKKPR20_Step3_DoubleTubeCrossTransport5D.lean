import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_DoubleTubeCoreDecomposition5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Cross-index intersection transport for two actual attached necks.
No genericity or general-position claim is made by these lemmas. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {L G : AnnularCInfFramedSphere M ∅}
  {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
  {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
  (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)

/-- A target disjoint from the raw constituent core and both bands is
disjoint from the final core. -/
theorem SmoothDoubleTubeNeckData.disjoint_core_of_parts
    (K : Set M)
    (hL : Disjoint (Set.range L.core) K)
    (hP : Disjoint (Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).core) K)
    (hN : Disjoint (Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core) K)
    (h₁ : Disjoint N.core_neckBand₁ K)
    (h₂ : Disjoint N.core_neckBand₂ K) :
    Disjoint (Set.range N.toAnnularCInfFramedSphere.core) K :=
  Disjoint.mono_left N.range_core_subset_step3
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hL,hP⟩,hN⟩,h₁⟩,h₂⟩)

/-- If an external target encounters neither the old Clifford core nor the
neck bands, parameter-zone restrictions for its intersections with the
partner cores persist after attachment. -/
theorem SmoothDoubleTubeNeckData.external_zone_of_parts
    (T : AnnularCInfFramedSphere M ∅) (Z : SphereS2 → Prop)
    (hL : Disjoint (Set.range L.core) (Set.range T.core))
    (h₁ : Disjoint N.core_neckBand₁ (Set.range T.core))
    (h₂ : Disjoint N.core_neckBand₂ (Set.range T.core))
    (hP : ∀ a w : SphereS2, (G.shiftFrame v₁ r₀ hr₀ hb₁).core a = T.core w → Z w)
    (hN : ∀ a w : SphereS2,
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core a = T.core w → Z w) :
    ∀ a w : SphereS2, N.toAnnularCInfFramedSphere.core a = T.core w → Z w := by
  intro a w he
  have hm := N.range_core_subset_step3 ⟨a,he⟩
  rcases hm with (((h|h)|h)|h)|h
  · exact (Set.disjoint_left.mp hL h ⟨w,rfl⟩).elim
  · obtain ⟨a',ha'⟩ := h
    exact hP a' w ha'
  · obtain ⟨a',ha'⟩ := h
    exact hN a' w ha'
  · exact (Set.disjoint_left.mp h₁ h ⟨w,rfl⟩).elim
  · exact (Set.disjoint_left.mp h₂ h ⟨w,rfl⟩).elim

end

#print axioms SmoothDoubleTubeNeckData.disjoint_core_of_parts
#print axioms SmoothDoubleTubeNeckData.external_zone_of_parts
end Poincare4DModern.Outer
