import RoundTransportTopology
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport

/-- One pass is used only for mutually disjoint configurations. Other occupied centers
are protected by an open neighborhood because every support is compact. -/
theorem disjoint_configuration_transport (m : ℕ) (R : ℝ) (hR : 0 < R)
    (E : Set ℂ) (hE : E.Finite) (p q : Fin m → ℂ)
    (hp : Injective p) (hq : Injective q)
    (hpU : ∀ i, p i ∈ Metric.ball 0 R \ E)
    (hqU : ∀ i, q i ∈ Metric.ball 0 R \ E)
    (hpq : ∀ i j, p i ≠ q j) :
    ∃ F : Supported (Metric.ball 0 R \ E), ∀ i, TranslationGerm F.f (p i) (q i) := by
  classical
  induction m generalizing E with
  | zero =>
    exact ⟨Supported.refl _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let p' : Fin n → ℂ := fun i => p i.succ
    let q' : Fin n → ℂ := fun i => q i.succ
    let T := E ∪ range p' ∪ range q'
    have hT : T.Finite := (hE.union (finite_range p')).union (finite_range q')
    have hpin : p 0 ∈ Metric.ball 0 R \ T := by
      refine ⟨(hpU 0).1, ?_⟩
      rintro ((h | ⟨i, hi⟩) | ⟨i, hi⟩)
      · exact (hpU 0).2 h
      · exact Fin.succ_ne_zero i (hp hi)
      · exact hpq 0 i.succ hi.symm
    have hqin : q 0 ∈ Metric.ball 0 R \ T := by
      refine ⟨(hqU 0).1, ?_⟩
      rintro ((h | ⟨i, hi⟩) | ⟨i, hi⟩)
      · exact (hqU 0).2 h
      · exact hpq i.succ 0 hi
      · exact Fin.succ_ne_zero i (hq hi)
    obtain ⟨F, hF⟩ := punctured_ball_translation R hR T hT hpin hqin
    have hpe : ∀ i, p' i ∈ Metric.ball 0 R \ insert (q 0) E := by
      intro i
      refine ⟨(hpU i.succ).1, ?_⟩
      simp only [mem_insert_iff, not_or]
      exact ⟨hpq i.succ 0, (hpU i.succ).2⟩
    have hqe : ∀ i, q' i ∈ Metric.ball 0 R \ insert (q 0) E := by
      intro i
      refine ⟨(hqU i.succ).1, ?_⟩
      simp only [mem_insert_iff, not_or]
      exact ⟨fun h => Fin.succ_ne_zero i (hq h), (hqU i.succ).2⟩
    obtain ⟨G, hG⟩ := ih (insert (q 0) E) (hE.insert _) p' q'
      (hp.comp (Fin.succ_injective n)) (hq.comp (Fin.succ_injective n)) hpe hqe
      (fun i j => hpq i.succ j.succ)
    let F' := F.mono (show Metric.ball 0 R \ T ⊆ Metric.ball 0 R \ E from
      fun _ hx => ⟨hx.1, fun h => hx.2 (Or.inl (Or.inl h))⟩)
    let G' := G.mono (show Metric.ball 0 R \ insert (q 0) E ⊆ Metric.ball 0 R \ E from
      fun _ hx => ⟨hx.1, fun h => hx.2 (Or.inr h)⟩)
    refine ⟨F'.trans G', ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hgfix : TranslationGerm G.f (q 0) (q 0) := G.fixed_germ (by
        intro h
        exact (G.inside h).2 (mem_insert _ _))
      exact hF.trans hgfix
    · have hffix : TranslationGerm F.f (p' j) (p' j) := F.fixed_germ (by
        intro h
        exact (F.inside h).2 (Or.inl (Or.inr ⟨j, rfl⟩)))
      exact hffix.trans (hG j)

/-- Two genuine passes handle arbitrary overlaps between the old and new configurations. -/
theorem finite_configuration_germs (m : ℕ) (R : ℝ) (hR : 0 < R)
    (p q : Fin m → ℂ) (hp : Injective p) (hq : Injective q)
    (hpU : ∀ i, p i ∈ Metric.ball 0 R) (hqU : ∀ i, q i ∈ Metric.ball 0 R) :
    ∃ F : Supported (Metric.ball 0 R), ∀ i, TranslationGerm F.f (p i) (q i) := by
  obtain ⟨r, hr, hrU⟩ := parking_configuration m R hR (range p ∪ range q)
    ((finite_range p).union (finite_range q))
  have hp0 : ∀ i, p i ∈ Metric.ball 0 R \ (∅ : Set ℂ) := by simpa using hpU
  have hq0 : ∀ i, q i ∈ Metric.ball 0 R \ (∅ : Set ℂ) := by simpa using hqU
  have hr0 : ∀ i, r i ∈ Metric.ball 0 R \ (∅ : Set ℂ) := by
    intro i; exact ⟨(hrU i).1, notMem_empty _⟩
  obtain ⟨F, hF⟩ := disjoint_configuration_transport m R hR ∅ finite_empty p r
    hp hr hp0 hr0 (by
      intro i j h
      exact (hrU j).2 (Or.inl ⟨i, h⟩))
  obtain ⟨G, hG⟩ := disjoint_configuration_transport m R hR ∅ finite_empty r q
    hr hq hr0 hq0 (by
      intro i j h
      exact (hrU i).2 (Or.inr ⟨j, h.symm⟩))
  let F' := F.mono (sdiff_subset : Metric.ball 0 R \ (∅ : Set ℂ) ⊆ Metric.ball 0 R)
  let G' := G.mono (sdiff_subset : Metric.ball 0 R \ (∅ : Set ℂ) ⊆ Metric.ball 0 R)
  exact ⟨F'.trans G', fun i => (hF i).trans (hG i)⟩
end Poincare4D.ActualFiniteRoundRoomTransport

