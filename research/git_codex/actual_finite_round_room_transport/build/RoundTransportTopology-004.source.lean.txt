import RoundTransportGerms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport

theorem punctured_ball_preconnected (R : ℝ) (hR : 0 < R)
    (T : Set ℂ) (hT : T.Finite) : IsPreconnected (Metric.ball (0 : ℂ) R \ T) := by
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have he : Injective e := by
    intro x y h
    exact e.injOn (by simp [e]) (by simp [e]) h
  have hpre : (e ⁻¹' T).Finite := hT.preimage he.injOn
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hc := hpre.countable.isPathConnected_compl_of_one_lt_rank hrank
  have hi : e '' (e ⁻¹' T)ᶜ = Metric.ball (0 : ℂ) R \ T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [e, OpenPartialHomeomorph.univBall_target _ hR] using
        e.map_source (by simp [e] : x ∈ e.source), hx⟩
    · rintro ⟨hy, hyT⟩
      have hy' : y ∈ e.target := by
        simpa [e, OpenPartialHomeomorph.univBall_target _ hR] using hy
      refine ⟨e.symm y, ?_, e.right_inv hy'⟩
      simpa only [mem_compl_iff, mem_preimage, e.right_inv hy'] using hyT
  rw [← hi]
  exact hc.isConnected.isPreconnected.image e
    (OpenPartialHomeomorph.continuous_univBall 0 R).continuousOn

theorem punctured_ball_translation (R : ℝ) (hR : 0 < R)
    (T : Set ℂ) (hT : T.Finite) {p q : ℂ}
    (hp : p ∈ Metric.ball 0 R \ T) (hq : q ∈ Metric.ball 0 R \ T) :
    ∃ F : Supported (Metric.ball 0 R \ T), TranslationGerm F.f p q :=
  connected_translation (Metric.isOpen_ball.sdiff hT.isClosed)
    (punctured_ball_preconnected R hR T hT) hp hq

theorem round_ball_infinite (R : ℝ) (hR : 0 < R) :
    (Metric.ball (0 : ℂ) R).Infinite := by
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have he : Injective e := by
    intro x y h
    exact e.injOn (by simp [e]) (by simp [e]) h
  intro hf
  have hpre := hf.preimage he.injOn
  have hall : e ⁻¹' Metric.ball (0 : ℂ) R = univ := by
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    simpa [e, OpenPartialHomeomorph.univBall_target _ hR] using
      e.map_source (by simp [e] : x ∈ e.source)
  rw [hall] at hpre
  exact infinite_univ hpre

theorem parking_configuration (m : ℕ) (R : ℝ) (hR : 0 < R)
    (T : Set ℂ) (hT : T.Finite) :
    ∃ r : Fin m → ℂ, Injective r ∧ ∀ i, r i ∈ Metric.ball 0 R \ T := by
  let s := Metric.ball (0 : ℂ) R \ T
  have hs : s.Infinite := (round_ball_infinite R hR).sdiff hT
  let e := hs.natEmbedding s
  refine ⟨fun i => (e i.val).val, ?_, fun i => (e i.val).property⟩
  intro i j h
  apply Fin.ext
  exact e.injective (Subtype.ext h)
end Poincare4D.ActualFiniteRoundRoomTransport
