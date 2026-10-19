import Poincare4D.HomeomorphismSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The Baire step for supported avoidance

For compact `K` and closed `A`, avoiding `A` by the image of `K` is open in the
complete inverse-pair model. Consequently dense avoidance of each compact
member of a countable family implies dense simultaneous avoidance.

The geometric input is kept separate: the postcomposition criterion below
requires arbitrarily small supported moves for one obstacle at a time. It
does not assume the conclusion for a sigma-compact obstacle.
-/

noncomputable section

open Set Metric

namespace Poincare4D.AvoidanceBaire

open HomeomorphismSpace

universe u v

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable {U K A : Set X}

/-- Supported homeomorphisms whose image of `K` avoids `A`. -/
def avoidanceSet (U K A : Set X) : Set (SupportedInversePair U) :=
  {p | Disjoint (supportedToHomeomorph p '' K) A}

omit [CompactSpace X] in
/-- A positive uniform tolerance on the forward map preserves compact avoidance.
The inverse maps need no estimate for this openness statement. -/
theorem exists_forward_avoidance_radius (hK : IsCompact K) (hA : IsClosed A)
    (p : SupportedInversePair U) (hp : p ∈ avoidanceSet U K A) :
    ∃ δ > 0, ∀ f : X → X,
      (∀ x ∈ K, dist (f x) (supportedToHomeomorph p x) < δ) →
      Disjoint (f '' K) A := by
  have himage : IsCompact (supportedToHomeomorph p '' K) :=
    hK.image (supportedToHomeomorph p).continuous
  have hsub : supportedToHomeomorph p '' K ⊆ Aᶜ :=
    disjoint_left.mp hp
  obtain ⟨δ, hδ, hthick⟩ := himage.exists_thickening_subset_open hA.isOpen_compl hsub
  refine ⟨δ, hδ, fun f hf => disjoint_left.mpr ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hthick (mem_thickening_iff.mpr
    ⟨supportedToHomeomorph p x, mem_image_of_mem _ hx, hf x hx⟩)

/-- Avoiding a closed obstacle by a compact image is an open condition. -/
theorem isOpen_avoidanceSet (hK : IsCompact K) (hA : IsClosed A) :
    IsOpen (avoidanceSet U K A) := by
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨δ, hδ, hpreserve⟩ := exists_forward_avoidance_radius hK hA p hp
  refine ⟨δ, hδ, fun q hq => ?_⟩
  apply hpreserve (supportedToHomeomorph q)
  intro x _
  exact lt_of_le_of_lt (dist_forward_apply_le q.1 p.1 x) hq

/-- The useful compact/compact specialization of the open avoidance condition. -/
theorem isOpen_avoidanceSet_of_isCompact (hK : IsCompact K) (hA : IsCompact A) :
    IsOpen (avoidanceSet U K A) :=
  isOpen_avoidanceSet hK hA.isClosed

omit [CompactSpace X] in
/-- Avoidance of a union is exactly simultaneous avoidance of its members. -/
theorem avoidanceSet_iUnion {ι : Sort v} (A : ι → Set X) :
    avoidanceSet U K (⋃ i, A i) = ⋂ i, avoidanceSet U K (A i) := by
  ext p
  simp only [avoidanceSet, mem_ofPred_eq, mem_iInter, disjoint_iUnion_right]

/-- Sigma-compact avoidance is a `Gδ` condition in the complete supported model. -/
theorem isGδ_avoidanceSet (hK : IsCompact K) (hA : IsSigmaCompact A) :
    IsGδ (avoidanceSet U K A) := by
  obtain ⟨C, hC, rfl⟩ := hA
  rw [avoidanceSet_iUnion]
  exact IsGδ.iInter fun n => (isOpen_avoidanceSet_of_isCompact hK (hC n)).isGδ

/-- The Baire convergence step: compact avoidance for every member of a countable
family yields a dense set avoiding the whole union. -/
theorem dense_avoidanceSet_iUnion {ι : Type v} [Countable ι] (A : ι → Set X)
    (hK : IsCompact K) (hA : ∀ i, IsCompact (A i))
    (hdense : ∀ i, Dense (avoidanceSet U K (A i))) :
    Dense (avoidanceSet U K (⋃ i, A i)) := by
  rw [avoidanceSet_iUnion]
  exact dense_iInter_of_isOpen (fun i => isOpen_avoidanceSet_of_isCompact hK (hA i)) hdense

/-- A countable dense family can be met arbitrarily close to any prescribed
supported homeomorphism, in the metric that controls both directions. -/
theorem exists_close_avoidance_iUnion {ι : Type v} [Countable ι] (A : ι → Set X)
    (hK : IsCompact K) (hA : ∀ i, IsCompact (A i))
    (hdense : ∀ i, Dense (avoidanceSet U K (A i)))
    (p : SupportedInversePair U) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : SupportedInversePair U,
      dist p q < ε ∧ Disjoint (supportedToHomeomorph q '' K) (⋃ i, A i) := by
  obtain ⟨q, hq, hpq⟩ := (dense_avoidanceSet_iUnion A hK hA hdense).exists_dist_lt p hε
  exact ⟨q, hpq, hq⟩

/-- Composition of supported homeomorphisms, represented in the complete model. -/
def postcompose (p e : SupportedInversePair U) : SupportedInversePair U :=
  ⟨ofHomeomorph ((supportedToHomeomorph p).trans (supportedToHomeomorph e)), by
    intro x hx
    change supportedToHomeomorph e (supportedToHomeomorph p x) = x
    rw [supportedToHomeomorph_apply_of_notMem p hx,
      supportedToHomeomorph_apply_of_notMem e hx]⟩

omit [CompactSpace X] in
@[simp] theorem postcompose_apply (p e : SupportedInversePair U) (x : X) :
    supportedToHomeomorph (postcompose p e) x =
      supportedToHomeomorph e (supportedToHomeomorph p x) := rfl

omit [CompactSpace X] in
@[simp] theorem postcompose_symm_apply (p e : SupportedInversePair U) (x : X) :
    (supportedToHomeomorph (postcompose p e)).symm x =
      (supportedToHomeomorph p).symm ((supportedToHomeomorph e).symm x) := rfl

omit [CompactSpace X] in
/-- Forward displacement bounds automatically bound inverse displacement. -/
theorem inverse_displacement_lt (e : X ≃ₜ X) {δ : ℝ}
    (he : ∀ x, dist (e x) x < δ) (x : X) :
    dist (e.symm x) x < δ := by
  simpa only [Homeomorph.apply_symm_apply, dist_comm] using he (e.symm x)

/-- Small supported postcomposition is small in the two-way metric. Uniform
continuity of the given inverse supplies the required tolerance. -/
theorem exists_postcomposition_radius (p : SupportedInversePair U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : SupportedInversePair U,
      (∀ x, dist (supportedToHomeomorph e x) x < δ) →
      dist (postcompose p e) p < ε := by
  have huc := CompactSpace.uniformContinuous_of_continuous
    (supportedToHomeomorph p).symm.continuous
  obtain ⟨η, hη, hcontrol⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨min ε η, lt_min hε hη, fun e he => ?_⟩
  have hf : dist (postcompose p e).1.1.1 p.1.1.1 < ε := by
    apply (ContinuousMap.dist_lt_iff hε).mpr
    intro x
    exact (he (supportedToHomeomorph p x)).trans_le (min_le_left _ _)
  have hi : dist (postcompose p e).1.1.2 p.1.1.2 < ε := by
    apply (ContinuousMap.dist_lt_iff hε).mpr
    intro x
    exact hcontrol ((inverse_displacement_lt (supportedToHomeomorph e) he x).trans_le
      (min_le_right _ _))
  exact max_lt hf hi

/-- Precise one-obstacle geometric input for density: after every supported
homeomorphism, a further supported move can avoid this obstacle with arbitrarily
small displacement. No countable or sigma-compact avoidance is assumed. -/
theorem dense_avoidanceSet_of_small_postcomposition
    (hmove : ∀ (p : SupportedInversePair U) (δ : ℝ), 0 < δ →
      ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' (supportedToHomeomorph p '' K)) A) :
    Dense (avoidanceSet U K A) := by
  apply Metric.dense_iff.mpr
  intro p ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := exists_postcomposition_radius p hε
  obtain ⟨e, he, havoid⟩ := hmove p δ hδ
  refine ⟨postcompose p e, hcontrol e he, ?_⟩
  change Disjoint ((fun x => supportedToHomeomorph e (supportedToHomeomorph p x)) '' K) A
  simpa only [← image_image] using havoid

/-- Applying the one-obstacle geometric input countably often gives dense
simultaneous avoidance, by the proved open-set and Baire arguments. -/
theorem dense_avoidanceSet_iUnion_of_small_postcomposition
    {ι : Type v} [Countable ι] (A : ι → Set X)
    (hK : IsCompact K) (hA : ∀ i, IsCompact (A i))
    (hmove : ∀ (i : ι) (p : SupportedInversePair U) (δ : ℝ), 0 < δ →
      ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' (supportedToHomeomorph p '' K)) (A i)) :
    Dense (avoidanceSet U K (⋃ i, A i)) := by
  exact dense_avoidanceSet_iUnion A hK hA fun i =>
    dense_avoidanceSet_of_small_postcomposition (hmove i)

/-- A local movement theorem for arbitrary compact nowhere-dense sets supplies
the postcomposition input, because homeomorphisms preserve both properties. -/
theorem dense_avoidanceSet_of_compact_nowhereDense_moves
    (hK : IsCompact K) (hKN : IsNowhereDense K)
    (hmove : ∀ (B : Set X), IsCompact B → IsNowhereDense B →
      ∀ (δ : ℝ), 0 < δ → ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' B) A) :
    Dense (avoidanceSet U K A) := by
  apply dense_avoidanceSet_of_small_postcomposition
  intro p δ hδ
  exact hmove (supportedToHomeomorph p '' K)
    (hK.image (supportedToHomeomorph p).continuous)
    ((supportedToHomeomorph p).isInducing.isNowhereDense_image hKN) δ hδ

/-- The same density criterion, accepting actual homeomorphisms from the local
geometric construction rather than requiring the inverse-pair packaging. -/
theorem dense_avoidanceSet_of_local_homeomorphs
    (hK : IsCompact K) (hKN : IsNowhereDense K)
    (hmove : ∀ (B : Set X), IsCompact B → IsNowhereDense B →
      ∀ (δ : ℝ), 0 < δ → ∃ e : X ≃ₜ X,
        (∀ x ∉ U, e x = x) ∧ (∀ x, dist (e x) x < δ) ∧ Disjoint (e '' B) A) :
    Dense (avoidanceSet U K A) := by
  apply dense_avoidanceSet_of_compact_nowhereDense_moves hK hKN
  intro B hB hBN δ hδ
  obtain ⟨e, hfix, hsmall, hdisj⟩ := hmove B hB hBN δ hδ
  exact ⟨⟨ofHomeomorph e, hfix⟩, hsmall, hdisj⟩

/-- The standard countable compact-obstacle formulation. The local movement
hypothesis concerns a single compact obstacle and a single positive tolerance. -/
theorem dense_avoidanceSet_iUnion_of_compact_nowhereDense_moves
    {ι : Type v} [Countable ι] (A : ι → Set X)
    (hK : IsCompact K) (hKN : IsNowhereDense K) (hA : ∀ i, IsCompact (A i))
    (hmove : ∀ (i : ι) (B : Set X), IsCompact B → IsNowhereDense B →
      ∀ (δ : ℝ), 0 < δ → ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' B) (A i)) :
    Dense (avoidanceSet U K (⋃ i, A i)) := by
  exact dense_avoidanceSet_iUnion A hK hA fun i =>
    dense_avoidanceSet_of_compact_nowhereDense_moves hK hKN (hmove i)

/-- An intrinsic sigma-compact formulation: only movement away from each compact
subset of `A` is assumed. The countable simultaneous conclusion is proved by Baire. -/
theorem dense_avoidanceSet_of_isSigmaCompact
    (hK : IsCompact K) (hKN : IsNowhereDense K) (hA : IsSigmaCompact A)
    (hmove : ∀ (C : Set X), C ⊆ A → IsCompact C →
      ∀ (B : Set X), IsCompact B → IsNowhereDense B →
      ∀ (δ : ℝ), 0 < δ → ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' B) C) :
    Dense (avoidanceSet U K A) := by
  obtain ⟨C, hC, hCA⟩ := hA
  rw [← hCA]
  apply dense_avoidanceSet_iUnion_of_compact_nowhereDense_moves C hK hKN hC
  intro n B hB hBN δ hδ
  exact hmove (C n) (hCA ▸ subset_iUnion C n) (hC n) B hB hBN δ hδ

/-- Convert a dense avoidance statement to actual supported homeomorphisms
uniformly close, in both directions, to any prescribed supported map. -/
theorem exists_homeomorph_close_of_dense
    (hdense : Dense (avoidanceSet U K A)) (p : SupportedInversePair U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x ∉ U, h x = x) ∧ Disjoint (h '' K) A ∧
      (∀ x, dist (h x) (supportedToHomeomorph p x) < ε) ∧
      (∀ x, dist (h.symm x) ((supportedToHomeomorph p).symm x) < ε) := by
  obtain ⟨q, hq, hpq⟩ := hdense.exists_dist_lt p hε
  have hqp : dist q p < ε := by simpa only [dist_comm] using hpq
  refine ⟨supportedToHomeomorph q, q.2, hq, ?_, ?_⟩
  · intro x
    exact (dist_forward_apply_le q.1 p.1 x).trans_lt hqp
  · intro x
    exact (dist_inverse_apply_le q.1 p.1 x).trans_lt hqp

/-- In particular, simultaneous avoidance can be achieved with arbitrarily small
forward and inverse displacement from the identity. -/
theorem exists_small_homeomorph_of_dense
    (hdense : Dense (avoidanceSet U K A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x ∉ U, h x = x) ∧ Disjoint (h '' K) A ∧
      (∀ x, dist (h x) x < ε) ∧ (∀ x, dist (h.symm x) x < ε) := by
  exact exists_homeomorph_close_of_dense hdense default hε

/-- The sigma-compact Baire conclusion, with its remaining geometric assumption
stated entirely for individual compact obstacles. -/
theorem exists_small_avoidance_homeomorph
    (hK : IsCompact K) (hKN : IsNowhereDense K) (hA : IsSigmaCompact A)
    (hmove : ∀ (C : Set X), C ⊆ A → IsCompact C →
      ∀ (B : Set X), IsCompact B → IsNowhereDense B →
      ∀ (δ : ℝ), 0 < δ → ∃ e : SupportedInversePair U,
        (∀ x, dist (supportedToHomeomorph e x) x < δ) ∧
        Disjoint (supportedToHomeomorph e '' B) C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x ∉ U, h x = x) ∧ Disjoint (h '' K) A ∧
      (∀ x, dist (h x) x < ε) ∧ (∀ x, dist (h.symm x) x < ε) := by
  exact exists_small_homeomorph_of_dense
    (dense_avoidanceSet_of_isSigmaCompact hK hKN hA hmove) hε

end Poincare4D.AvoidanceBaire
