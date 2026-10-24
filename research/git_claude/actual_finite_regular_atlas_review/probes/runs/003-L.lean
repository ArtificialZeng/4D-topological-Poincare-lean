import BoundaryInverse
/-! Review probe (no receipt). Under EXACTLY the hypotheses of root's `relative_transition` (`0790df73e`), the
transition is LOCALLY LIPSCHITZ on the closed piece, i.e. it agrees there with the C¹ germ `e.symm ∘ g`. This is the
form Mathlib's dimension-count general-position tools consume; `ContDiffWithinAt` on a non-convex piece does not
supply it. This is evidence for an export gap, not a production proof. -/
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.ActualFiniteRegularAtlasReviewProbe
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem relative_transition_locallyLipschitz {f : E → F} {g : G → F} {T : G → E} {s : Set G} {a : G}
    (ha : a ∈ s) (hf : ActualBoundaryPieceInverses.SmoothInverseAt f (T a)) (hg : ContDiffAt ℝ ∞ g a)
    (hT : ContinuousWithinAt T s a) (heq : ∀ x ∈ s, f (T x) = g x) :
    ∃ (K : NNReal) (u : Set G), u ∈ 𝓝[s] a ∧ LipschitzOnWith K T u := by
  obtain ⟨e, hef, hea, heinv⟩ := hf
  have hinv : ContDiffAt ℝ ∞ e.symm (g a) := by rw [← heq a ha]; exact heinv
  have hcomp : ContDiffAt ℝ 1 (fun x => e.symm (g x)) a := (hinv.comp a hg).of_le (by simp)
  obtain ⟨K, t, ht, hK⟩ := hcomp.exists_lipschitzOnWith
  have hnear : ∀ᶠ x in 𝓝[s] a, T x ∈ e.source := hT (e.open_source.mem_nhds hea)
  refine ⟨K, t ∩ {x | x ∈ s ∧ T x ∈ e.source}, inter_mem (mem_nhdsWithin_of_mem_nhds ht) ?_, ?_⟩
  · filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxs
    exact ⟨hxs, hx⟩
  · have hE : ∀ x ∈ t ∩ {x | x ∈ s ∧ T x ∈ e.source}, e.symm (g x) = T x := by
      intro x hx
      have hphys : e (T x) = g x := by rw [hef]; exact heq x hx.2.1
      rw [← hphys, e.left_inv hx.2.2]
    intro x hx y hy
    rw [← hE x hx, ← hE y hy]
    exact hK hx.1 hy.1

end Poincare4D.ActualFiniteRegularAtlasReviewProbe

#print axioms Poincare4D.ActualFiniteRegularAtlasReviewProbe.relative_transition_locallyLipschitz
