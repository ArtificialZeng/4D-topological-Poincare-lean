import RoundTransportFinite
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport

theorem finite_positive_lower_bound {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ v i := by
  classical
  have aux : ∀ s : Finset ι, ∃ b : ℝ, 0 < b ∧ ∀ i ∈ s, b ≤ v i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b, hb, hbi⟩ := ih
      refine ⟨min (v i) b, lt_min (hv i) hb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbi j hj)
  obtain ⟨b, hb, hbi⟩ := aux Finset.univ
  exact ⟨b, hb, fun i => hbi i (Finset.mem_univ i)⟩

theorem small_common_radius (ε A b s : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hb : 0 < b) (hs : 0 < s) :
    ∃ a : ℝ, 0 < a ∧ a < A ∧ a < ε ∧ a < b ∧ 2 * a < s := by
  let d := min ε (min A (min b s))
  have hd : 0 < d := lt_min hε (lt_min hA (lt_min hb hs))
  have hdε : d ≤ ε := min_le_left _ _
  have hdA : d ≤ A := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : d ≤ b := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hds : d ≤ s := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨d / 3, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem round_room_contained {R a b : ℝ} {c : ℂ} (hb : b ≤ R - ‖c‖)
    (ha : a < b) : Metric.closedBall c a ⊆ Metric.ball 0 R := by
  intro z hz
  have hz' : dist z c ≤ a := Metric.mem_closedBall.mp hz
  have hn : ‖z‖ ≤ dist z c + ‖c‖ := by
    simpa only [dist_zero_right] using dist_triangle z c 0
  rw [Metric.mem_ball, dist_zero_right]
  linarith

theorem round_rooms_disjoint {a s : ℝ} {c d : ℂ} (hs : s ≤ dist c d)
    (ha : 2 * a < s) : Disjoint (Metric.closedBall c a) (Metric.closedBall d a) := by
  rw [Set.disjoint_left]
  intro z hz hc
  have hzc : dist z c ≤ a := Metric.mem_closedBall.mp hz
  have hzd : dist z d ≤ a := Metric.mem_closedBall.mp hc
  have ht := dist_triangle c z d
  rw [dist_comm c z] at ht
  linarith

/-- The common radius is selected only after both actual maps and every germ exist. -/
theorem finiteRoundRoomTransportTarget_holds : finiteRoundRoomTransportTarget := by
  classical
  intro m R A hR hA p q hp hq hpU hqU
  obtain ⟨F, hF⟩ := finite_configuration_germs m R hR p q hp hq hpU hqU
  have hg : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, F.f (p i + u) = q i + u :=
    eventually_all.mpr hF
  obtain ⟨ε, hε, hεg⟩ := Metric.mem_nhds_iff.mp hg
  obtain ⟨b, hb, hbi⟩ := finite_positive_lower_bound
    (fun i => min (R - ‖p i‖) (R - ‖q i‖)) (by
      intro i
      have hp' : ‖p i‖ < R := by simpa using hpU i
      have hq' : ‖q i‖ < R := by simpa using hqU i
      exact lt_min (by linarith) (by linarith))
  let sep : Fin m × Fin m → ℝ := fun ij =>
    if ij.1 = ij.2 then 1 else min (dist (p ij.1) (p ij.2)) (dist (q ij.1) (q ij.2))
  have hsep : ∀ ij, 0 < sep ij := by
    rintro ⟨i, j⟩
    dsimp [sep]
    split_ifs with hij
    · norm_num
    · exact lt_min (dist_pos.mpr (fun h => hij (hp h)))
        (dist_pos.mpr (fun h => hij (hq h)))
  obtain ⟨s, hs, hsi⟩ := finite_positive_lower_bound sep hsep
  obtain ⟨a, ha, haA, haε, hab, has⟩ := small_common_radius ε A b s hε hA hb hs
  refine ⟨a, F.f, F.carrier, ha, haA, F.compact, F.inside, F.outside,
    F.outside_inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u hu
    exact hεg (by simpa [Metric.mem_ball, dist_eq_norm] using hu.trans_lt haε) i
  · intro i
    exact round_room_contained ((hbi i).trans (min_le_left _ _)) hab
  · intro i
    exact round_room_contained ((hbi i).trans (min_le_right _ _)) hab
  · intro i j hij
    have h := hsi (i, j)
    simp only [sep, ite_eq_right hij] at h
    exact round_rooms_disjoint (h.trans (min_le_left _ _)) has
  · intro i j hij
    have h := hsi (i, j)
    simp only [sep, ite_eq_right hij] at h
    exact round_rooms_disjoint (h.trans (min_le_right _ _)) has
end Poincare4D.ActualFiniteRoundRoomTransport
