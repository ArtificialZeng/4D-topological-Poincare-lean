import GPLFixedPlanStepStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- Finite plans chosen from the original incidence. The near-incidence
bound localizes the stationary endpoint of a hit after a small composite. -/
structure OriginalIncidenceCover (P : Problem D S T) where
  preparedOpen : Set M.Space
  preparedOpen_isOpen : IsOpen preparedOpen
  fixed_in_prepared : P.fixedSet ⊆ preparedOpen
  prepared : ∀ a b, M.into (f a) ∈ preparedOpen → f a = g b → TransverseAt S T a b
  n : ℕ
  center : Fin n → M.Space
  capture : ∀ i, CommonCapture P (center i)
  plan : ∀ i, FixedChartPlan (capture i)
  original_center : ∀ i, ∃ a ∈ P.first.window, ∃ b ∈ P.second.window,
    M.into (f a) = center i ∧ M.into (g b) = center i
  outside_prepared : ∀ i, center i ∉ preparedOpen
  δ : ℝ
  positive : 0 < δ
  within_plans : ∀ i, δ ≤ (plan i).δ
  covers_near : ∀ a b, D.metric.dist (M.into (f a)) (M.into (g b)) < δ →
    M.into (g b) ∈ preparedOpen ∨ ∃ i, M.into (g b) ∈ (plan i).inner

private theorem near_windows (P : Problem D S T) (a : A) (b : B)
    (h : D.metric.dist (M.into (f a)) (M.into (g b)) < P.buffer) :
    a ∈ P.first.window ∧ b ∈ P.second.window := by
  constructor
  · by_contra h'
    exact (not_le_of_gt h) (P.separated a b (Or.inl h'))
  · by_contra h'
    exact (not_le_of_gt h) (P.separated a b (Or.inr h'))

/-- Choose the finite plans once, before changing either native map. -/
theorem originalIncidenceCover_holds (P : Problem D S T) :
    Nonempty (OriginalIncidenceCover P) := by
  classical
  let : T2Space M.Space := D.ambient_t2
  obtain ⟨U, hU, hfixed, hprepared⟩ := P.prepared
  let W := P.first.window ×ˢ P.second.window
  let p₁ : A × B → M.Space := fun p => M.into (f p.1)
  let p₂ : A × B → M.Space := fun p => M.into (g p.2)
  have hW : IsCompact W := P.first.compact.prod P.second.compact
  have hp₁ : Continuous p₁ := M.into.continuous.comp (f.continuous.comp continuous_fst)
  have hp₂ : Continuous p₂ := M.into.continuous.comp (g.continuous.comp continuous_snd)
  let Y := (p₂ '' (W ∩ {p | p₁ p = p₂ p})) \ U
  have hY : IsCompact Y := ((hW.inter_right (isClosed_eq hp₁ hp₂)).image hp₂).inter_right
    hU.isClosed_compl
  have horig (y : ↥Y) : ∃ a ∈ P.first.window, ∃ b ∈ P.second.window,
      M.into (f a) = y.val ∧ M.into (g b) = y.val := by
    obtain ⟨⟨a, b⟩, ⟨hw, he⟩, he'⟩ := y.property.1
    exact ⟨a, hw.1, b, hw.2, he.trans he', he'⟩
  have hC (y : ↥Y) : Nonempty (CommonCapture P y.val) := by
    obtain ⟨a, ha, b, hb, hea, heb⟩ := horig y
    have hnot : y.val ∉ P.fixedSet := fun h => y.property.2 (hfixed h)
    have hregion : y.val ∈ P.region := by
      have h := P.movable a
      rw [hea] at h
      exact h.resolve_left hnot
    exact commonCapture_holds P y.val ⟨hregion, hnot⟩ ⟨a, ha, hea⟩ ⟨b, hb, heb⟩
  let C (y : ↥Y) := Classical.choice (hC y)
  let L (y : ↥Y) := Classical.choice (fixedChartPlan_holds P y.val (C y))
  obtain ⟨t, ht⟩ := hY.elim_nhds_subcover' (fun y hy => (L ⟨y, hy⟩).inner)
    (fun y hy => (L ⟨y, hy⟩).open_inner.mem_nhds (L ⟨y, hy⟩).center_inner)
  let e := Fintype.equivFin (↥t)
  let n := Fintype.card (↥t)
  let y (i : Fin n) : ↥Y := (e.symm i).val
  let V := U ∪ ⋃ i : Fin n, (L (y i)).inner
  have hV : IsOpen V := hU.union (isOpen_iUnion fun i => (L (y i)).open_inner)
  have hhit (a : A) (b : B) (h : f a = g b) : M.into (g b) ∈ V := by
    by_cases hU' : M.into (g b) ∈ U
    · exact Or.inl hU'
    have hd : D.metric.dist (M.into (f a)) (M.into (g b)) < P.buffer := by
      let : MetricSpace M.Space := D.metric
      rw [h]
      exact (show dist (M.into (g b)) (M.into (g b)) < P.buffer by simpa using P.buffer_pos)
    have hw := near_windows P a b hd
    have hy : M.into (g b) ∈ Y :=
      ⟨⟨(a, b), ⟨hw, congrArg M.into h⟩, rfl⟩, hU'⟩
    obtain ⟨z, hz, hinner⟩ := mem_iUnion₂.mp (ht hy)
    refine Or.inr (mem_iUnion.mpr ⟨e ⟨z, hz⟩, ?_⟩)
    change M.into (g b) ∈ (L (e.symm (e ⟨z, hz⟩)).val).inner
    have he : (e.symm (e (⟨z, hz⟩ : ↥t))).val = z :=
      congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
    rw [he]
    exact hinner
  let Bad := W ∩ p₂ ⁻¹' Vᶜ
  have hBad : IsCompact Bad := hW.inter_right (hV.isClosed_compl.preimage hp₂)
  let d : A × B → ℝ := fun p => D.metric.dist (p₁ p) (p₂ p)
  have hpos (p : A × B) (hp : p ∈ Bad) : 0 < d p := by
    let : MetricSpace M.Space := D.metric
    change 0 < dist (p₁ p) (p₂ p)
    apply dist_pos.mpr
    intro h
    exact hp.2 (hhit p.1 p.2 (M.embedding.injective h))
  have hdcont : Continuous d := by
    let : MetricSpace M.Space := D.metric
    have h₁ : @Continuous (A × B) M.Space inferInstance
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p₁ := by
      rw [D.compatible]
      exact hp₁
    have h₂ : @Continuous (A × B) M.Space inferInstance
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p₂ := by
      rw [D.compatible]
      exact hp₂
    let : TopologicalSpace M.Space := D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact h₁.dist h₂
  have hgap : ∃ q > 0, ∀ p ∈ Bad, q ≤ d p := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hBad.exists_isMinOn hn hdcont.continuousOn
      exact ⟨d p, hpos p hp, fun a ha => hmin ha⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hn ⟨p, hp⟩).elim⟩
  obtain ⟨q, hq, hqgap⟩ := hgap
  have hm (s : Finset (Fin n)) : ∃ r > 0, ∀ i ∈ s, r ≤ (L (y i)).δ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r, hr, hri⟩ := ih
      refine ⟨min (L (y i)).δ r, lt_min (L (y i)).δ_pos hr, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hri j hj)
  obtain ⟨r, hr, hri⟩ := hm Finset.univ
  let δ := min r (min q P.buffer)
  refine ⟨⟨U, hU, hfixed, hprepared, n, fun i => (y i).val, fun i => C (y i), fun i => L (y i),
    fun i => horig (y i), fun i => (y i).property.2, δ, lt_min hr (lt_min hq P.buffer_pos),
    fun i => (min_le_left _ _).trans (hri i (Finset.mem_univ _)), ?_⟩⟩
  intro a b h
  have hw := near_windows P a b (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hv : M.into (g b) ∈ V := by
    by_contra hout
    have hbad : (a, b) ∈ Bad := ⟨hw, hout⟩
    have hd : d (a, b) < q := h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (not_le_of_gt hd) (hqgap _ hbad)
  rcases hv with huv | hcov
  · exact Or.inl huv
  · exact Or.inr (mem_iUnion.mp hcov)

/-- Actual marked final hits localize in the very same prechosen finite
cover, provided the cumulative displacement is below its original gap. -/
theorem OriginalIncidenceCover.localizes_marked_hit
    {f' : C(A, X)} {S' : ImmersedSurface M f'} {P : Problem D S T} {Q : Problem D S' T}
    (K : OriginalIncidenceCover P) (R : MarkedWindowRefresh P Q)
    (hmove : ∀ y, D.metric.dist (R.H y) y < K.δ) (a : A) (b : B) (h : f' a = g b) :
    M.into (g b) ∈ K.preparedOpen ∨ ∃ i, M.into (g b) ∈ (K.plan i).inner := by
  apply K.covers_near a b
  let : MetricSpace M.Space := D.metric
  have hy : R.H (M.into (f a)) = M.into (g b) :=
    (R.point a).symm.trans (congrArg M.into h)
  change dist (M.into (f a)) (M.into (g b)) < K.δ
  rw [dist_comm, ← hy]
  exact hmove _

end Poincare4D.GPL.Global
