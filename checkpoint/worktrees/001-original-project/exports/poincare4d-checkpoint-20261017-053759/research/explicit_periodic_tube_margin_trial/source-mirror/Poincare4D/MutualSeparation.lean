import Poincare4D.FlatAvoidance

/-!
# Mutual separation by a small supported homeomorphism

Two sets are mutually separated when each misses the closure of the other.
For a sigma-compact nowhere-dense obstacle with collared flat neighborhoods,
the forward and inverse avoidance conditions are dense `Gδ` sets in the
complete supported inverse-pair space. Their Baire intersection gives actual
mutual separation, with arbitrary closeness in both directions to an initial
supported homeomorphism.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.MutualSeparation

open HomeomorphismSpace AvoidanceBaire FlatAvoidance

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable {A V : Set X}

/-- Inversion is coordinate exchange in the actual complete inverse-pair model. -/
def invertSupported (p : SupportedInversePair V) : SupportedInversePair V :=
  ⟨⟨(p.1.1.2, p.1.1.1), p.1.2.2, p.1.2.1⟩, fun _x hx =>
    supportedToHomeomorph_symm_apply_of_notMem p hx⟩

omit [CompactSpace X] in
@[simp] theorem invertSupported_involutive (p : SupportedInversePair V) :
    invertSupported (invertSupported p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

omit [CompactSpace X] in
@[simp] theorem supportedToHomeomorph_invertSupported (p : SupportedInversePair V) :
    supportedToHomeomorph (invertSupported p) = (supportedToHomeomorph p).symm := by
  ext x
  rfl

/-- The two-coordinate sup metric is invariant under inversion. -/
theorem isometry_invertSupported : Isometry (invertSupported (V := V)) := by
  apply isometry_iff_dist_eq.mpr
  intro p q
  change max (dist p.1.1.2 q.1.1.2) (dist p.1.1.1 q.1.1.1) =
    max (dist p.1.1.1 q.1.1.1) (dist p.1.1.2 q.1.1.2)
  exact max_comm _ _

/-- Supported inversion is an actual homeomorphism, with itself as inverse. -/
def supportedInversion (V : Set X) : SupportedInversePair V ≃ₜ SupportedInversePair V where
  toFun := invertSupported
  invFun := invertSupported
  left_inv := invertSupported_involutive
  right_inv := invertSupported_involutive
  continuous_toFun := isometry_invertSupported.continuous
  continuous_invFun := isometry_invertSupported.continuous

@[simp] theorem supportedInversion_apply (p : SupportedInversePair V) :
    supportedInversion V p = invertSupported p := rfl

/-- Impose both the forward and inverse compact-closure avoidance conditions. -/
def mutualSeparationSet (V A : Set X) : Set (SupportedInversePair V) :=
  avoidanceSet V (closure A) A ∩
    supportedInversion V ⁻¹' avoidanceSet V (closure A) A

/-- Both inverse-pair avoidance conditions mean actual mutual separation,
including the closure of the image set. -/
theorem mem_mutualSeparationSet_iff (p : SupportedInversePair V) :
    p ∈ mutualSeparationSet V A ↔
      Disjoint (closure A) (supportedToHomeomorph p '' A) ∧
      Disjoint A (closure (supportedToHomeomorph p '' A)) := by
  change (Disjoint (supportedToHomeomorph p '' closure A) A ∧
    Disjoint (supportedToHomeomorph (invertSupported p) '' closure A) A) ↔ _
  rw [supportedToHomeomorph_invertSupported]
  constructor
  · rintro ⟨hf, hi⟩
    refine ⟨disjoint_left.mpr ?_, ?_⟩
    · rintro y hy ⟨a, ha, rfl⟩
      exact disjoint_left.mp hi
        ⟨supportedToHomeomorph p a, hy, (supportedToHomeomorph p).symm_apply_apply a⟩ ha
    · rw [← (supportedToHomeomorph p).image_closure]
      exact hf.symm
  · rintro ⟨hleft, hright⟩
    constructor
    · rw [(supportedToHomeomorph p).image_closure]
      exact hright.symm
    · apply disjoint_left.mpr
      rintro a ⟨y, hy, rfl⟩ ha
      exact disjoint_left.mp hleft hy
        ⟨(supportedToHomeomorph p).symm y, ha,
          (supportedToHomeomorph p).apply_symm_apply y⟩

/-- The forward compact-closure avoidance condition is dense without requiring
the closure of `A` to be contained in the support region. -/
theorem dense_forward_closure_avoidance (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hN : IsNowhereDense A)
    (hV : IsOpen V) (hAV : A ⊆ V) :
    Dense (avoidanceSet V (closure A) A) := by
  have heq : A ∩ V = A := inter_eq_left.mpr hAV
  simpa only [heq] using dense_avoidance_closure_inter_support hA hflat hN hV

/-- Both conditions are `Gδ`: compactness is needed only for `closure A`,
and the sigma-compact obstacle is handled by its compact decomposition. -/
theorem isGδ_mutualSeparationSet (hA : IsSigmaCompact A) :
    IsGδ (mutualSeparationSet V A) := by
  have hF := isGδ_avoidanceSet (U := V) (K := closure A) isClosed_closure.isCompact hA
  exact hF.inter (IsGδ.preimage (supportedInversion V).continuous hF)

/-- Forward and inverse closure avoidance hold simultaneously on a dense set,
by the Baire theorem for two dense `Gδ` subsets of the supported model. -/
theorem dense_mutualSeparationSet (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hN : IsNowhereDense A)
    (hV : IsOpen V) (hAV : A ⊆ V) :
    Dense (mutualSeparationSet V A) := by
  have hF := isGδ_avoidanceSet (U := V) (K := closure A) isClosed_closure.isCompact hA
  have hd := dense_forward_closure_avoidance hA hflat hN hV hAV
  exact Dense.inter_of_Gδ hF
    (IsGδ.preimage (supportedInversion V).continuous hF) hd
    (hd.preimage (supportedInversion V).isOpenMap)

/-- An actual supported homeomorphism can be arbitrarily close in both
directions to a prescribed supported map while making `A` and its image
mutually separated. The image is the newly constructed `H '' A`. -/
theorem exists_close_mutual_separation (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hN : IsNowhereDense A)
    (hV : IsOpen V) (hAV : A ⊆ V) (p : SupportedInversePair V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ V, H x = x) ∧
      Disjoint (closure A) (H '' A) ∧ Disjoint A (closure (H '' A)) ∧
      (∀ x, dist (H x) (supportedToHomeomorph p x) < ε) ∧
      (∀ x, dist (H.symm x) ((supportedToHomeomorph p).symm x) < ε) := by
  obtain ⟨q, hq, hpq⟩ := (dense_mutualSeparationSet hA hflat hN hV hAV).exists_dist_lt p hε
  have hsep := (mem_mutualSeparationSet_iff q).mp hq
  have hqp : dist q p < ε := by simpa only [dist_comm] using hpq
  refine ⟨supportedToHomeomorph q, q.2, hsep.1, hsep.2, ?_, ?_⟩
  · intro x
    exact (dist_forward_apply_le q.1 p.1 x).trans_lt hqp
  · intro x
    exact (dist_inverse_apply_le q.1 p.1 x).trans_lt hqp

/-- In particular the map may have arbitrarily small forward and inverse
displacement from the identity. -/
theorem exists_small_mutual_separation (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hN : IsNowhereDense A)
    (hV : IsOpen V) (hAV : A ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ V, H x = x) ∧
      Disjoint (closure A) (H '' A) ∧ Disjoint A (closure (H '' A)) ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  exact exists_close_mutual_separation hA hflat hN hV hAV default hε

end Poincare4D.MutualSeparation
