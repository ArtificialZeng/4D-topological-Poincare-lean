import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.Prop16GeometricSurgery
import Mathlib.Topology.MetricSpace.Thickening

set_option maxSynthPendingDepth 3

noncomputable section


/-! Proper-control compact envelopes for locally finite editing. 
The envelopes contain every point whose control coordinate is within a fixed
distance of a component's original compact carrier. The geometric assertion
that every local edit stays within these envelopes is separate. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter

/-- Uniform bounded control-track extensions of a compact locally finite family
admit compact locally finite envelopes. No disjointness of original sheets is
necessary. -/
theorem stage3_exists_control_envelopes
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] {ι : Type*}
    (r : M → HalfLine) (hr : Continuous r)
    (hp : Tendsto r (cocompact M) (cocompact HalfLine))
    (A : ι → Set M) (hA : ∀ i, IsCompact (A i)) (hlf : LocallyFinite A)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ E : ι → Set M,
      (∀ i, IsCompact (E i)) ∧ LocallyFinite E ∧
      (∀ i, A i ⊆ E i) ∧
      (∀ i (x y : M), y ∈ A i → dist (r x) (r y) ≤ R → x ∈ E i) := by
  letI : ProperSpace HalfLine := ProperSpace.of_isClosed (s := Set.Ici (0 : ℝ)) isClosed_Ici
  let E (i : ι) := r ⁻¹' Metric.cthickening R (r '' A i)
  have hI (i : ι) : IsCompact (r '' A i) := (hA i).image hr
  have hproper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨hr, hp⟩
  have hCompact (i : ι) : IsCompact (E i) :=
    hproper.isCompact_preimage (hI i).cthickening
  have hTrack : ∀ i (x y : M), y ∈ A i → dist (r x) (r y) ≤ R → x ∈ E i := by
    intro i x y hy hdist
    change r x ∈ Metric.cthickening R (r '' A i)
    rw [(hI i).cthickening_eq_biUnion_closedBall hR]
    exact Set.mem_iUnion₂.mpr ⟨r y, ⟨y, hy, rfl⟩, hdist⟩
  refine ⟨E, hCompact, ?_, fun i x hx => hTrack i x x hx (by simpa using hR), hTrack⟩
  refine locallyFinite_of_proper_r_proximity hr hp hlf ?_
  intro B
  refine ⟨B + R, fun i x hx hxB => ?_⟩
  change r x ∈ Metric.cthickening R (r '' A i) at hx
  rw [(hI i).cthickening_eq_biUnion_closedBall hR] at hx
  obtain ⟨t, ⟨y, hy, rfl⟩, hdist⟩ := Set.mem_iUnion₂.mp hx
  have habs : |(r x).1 - (r y).1| ≤ R := by
    simpa [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] using hdist
  exact ⟨y, hy, by linarith [(abs_le.mp habs).1]⟩

#print axioms stage3_exists_control_envelopes
end Poincare4DModern.Core
