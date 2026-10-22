import RawRoundTransportConsumer
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport

theorem translated_closedBall_image (f : Diff) (p q : ℂ) (a : ℝ)
    (h : ∀ u, ‖u‖ ≤ a → f (p + u) = q + u) :
    f '' Metric.closedBall p a = Metric.closedBall q a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hu : ‖x - p‖ ≤ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have he : p + (x - p) = x := by abel
    have hf := h (x - p) hu
    rw [he] at hf
    rw [hf]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  · intro hy
    have hu : ‖y - q‖ ≤ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    refine ⟨p + (y - q), ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    · rw [h (y - q) hu]
      abel

/-- All trace equations use the same diffeomorphism, support and output radius. The
normal coordinate is unchanged on the whole plane, hence on every closed normal disk. -/
theorem actual_round_room_trace_consumer (m : ℕ) (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (p q : Fin m → ℂ) (hp : Injective p) (hq : Injective q)
    (hpU : ∀ i, p i ∈ Metric.ball 0 R) (hqU : ∀ i, q i ∈ Metric.ball 0 R) :
    ∃ (a : ℝ) (f : Diff) (J V : Set ℂ),
      0 < a ∧ a < A ∧ IsCompact J ∧ J ⊆ Metric.ball 0 R ∧
      EqOn f id Jᶜ ∧ EqOn f.symm id Jᶜ ∧
      (∀ i u, ‖u‖ ≤ a → f (p i + u) = q i + u) ∧
      (∀ i, Metric.closedBall (p i) a ⊆ Metric.ball 0 R) ∧
      (∀ i, Metric.closedBall (q i) a ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (q i) a) (Metric.closedBall (q j) a)) ∧
      (∀ i, f '' Metric.closedBall (p i) a = Metric.closedBall (q i) a) ∧
      (∀ i u, u ∈ Metric.sphere 0 a → f (p i + u) = q i + u) ∧
      (∀ i u w, ‖u‖ ≤ a →
        (f.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞)) (p i + u, w) = (q i + u, w)) ∧
      IsOpen V ∧ Metric.sphere 0 R ⊆ V ∧ EqOn f id V ∧ EqOn f.symm id V := by
  obtain ⟨a, f, J, ha, haA, hJ, hJU, hout, hinv, hmove, hpball, hqball, hpd, hqd⟩ :=
    rawFiniteRoundRoomTransportConsumer m R A hR hA p q hp hq hpU hqU
  refine ⟨a, f, J, Jᶜ, ha, haA, hJ, hJU, hout, hinv, hmove,
    hpball, hqball, hpd, hqd, ?_, ?_, ?_, hJ.isClosed.isOpen_compl, ?_, hout, hinv⟩
  · intro i
    exact translated_closedBall_image f (p i) (q i) a (hmove i)
  · intro i u hu
    apply hmove i u
    exact le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hu)
  · intro i u w hu
    change (f (p i + u), w) = (q i + u, w)
    rw [hmove i u hu]
  · intro x hx hxJ
    have he : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
    have hl : ‖x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hJU hxJ
    linarith

/-- The empty family has a literal identity witness and empty support. -/
theorem empty_configuration_identity (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (p q : Fin 0 → ℂ) :
    ∃ a : ℝ, 0 < a ∧ a < A ∧
      IsCompact (∅ : Set ℂ) ∧ (∅ : Set ℂ) ⊆ Metric.ball 0 R ∧
      EqOn (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) id (∅ : Set ℂ)ᶜ ∧
      (∀ i u, ‖u‖ ≤ a → (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) (p i + u) = q i + u) ∧
      (∀ i, Metric.closedBall (p i) a ⊆ Metric.ball 0 R) ∧
      (∀ i, Metric.closedBall (q i) a ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (q i) a) (Metric.closedBall (q j) a)) := by
  refine ⟨A / 2, by linarith, by linarith, isCompact_empty, empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rfl
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
end Poincare4D.ActualFiniteRoundRoomTransport
