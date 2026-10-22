import ReflectedEuclideanChart
import LensInteriorImages
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport

theorem finite_disjoint_target_balls {ι : Type*} [Fintype ι]
    (q : ι → ℂ) (hq : Injective q) (R : ℝ)
    (hqR : ∀ i, q i ∈ Metric.ball 0 R) :
    ∃ d : ℝ, 0 < d ∧
      (∀ i, Metric.closedBall (q i) d ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (q i) d) (Metric.closedBall (q j) d)) := by
  classical
  obtain ⟨b, hb, hbi⟩ := finite_positive_lower_bound (fun i => R - ‖q i‖) (by
    intro i
    have hi : ‖q i‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hqR i
    linarith)
  let sep : ι × ι → ℝ := fun ij => if ij.1 = ij.2 then 1 else dist (q ij.1) (q ij.2)
  have hspos : ∀ ij, 0 < sep ij := by
    rintro ⟨i,j⟩
    dsimp [sep]
    split_ifs with h
    · norm_num
    · exact dist_pos.mpr (fun hh => h (hq hh))
  obtain ⟨s, hs, hsi⟩ := finite_positive_lower_bound sep hspos
  obtain ⟨d, hd, _, _, hdb, hds⟩ := small_common_radius 1 1 b s (by norm_num) (by norm_num) hb hs
  refine ⟨d, hd, fun i => round_room_contained (hbi i) hdb, ?_⟩
  intro i j hij
  have h := hsi (i,j)
  simp only [sep, ite_eq_right hij] at h
  exact round_rooms_disjoint h hds

theorem euclideanStripChart_zero_source (p : ℂ) (R : ℝ) (hR : R ≠ 0)
    (hp : p ∈ sourceStrip) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (euclideanStripChart p R hR).source := by
  change ((True ∧ ((True ∧ (p + (1 : ℝ) • euclideanCoordinates.symm 0) ∈ sourceStrip) ∧ True)) ∧ True)
  simpa only [map_zero, smul_zero, add_zero, and_true, true_and] using hp

/-- From actual continuity at zero, obtain a positive closed radius with both full images
inside the requested neighborhood and both full balls inside the chart sources. -/
theorem actual_pair_chart_radius (p : ℂ) (R : ℝ) (hR : 0 < R) (hp : p ∈ sourceStrip)
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hV : IsOpen V)
    (hqV : euclideanCoordinates (R • stripF p) ∈ V) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall 0 ρ ⊆ (euclideanStripChart p R (ne_of_gt hR)).source ∧
      Metric.closedBall 0 ρ ⊆ (euclideanReflectedChart (R • stripF p)).source ∧
      (euclideanStripChart p R (ne_of_gt hR)) '' Metric.closedBall 0 ρ ⊆ V ∧
      (euclideanReflectedChart (R • stripF p)) '' Metric.closedBall 0 ρ ⊆ V := by
  let φ₀ := euclideanStripChart p R (ne_of_gt hR)
  let φ₁ := euclideanReflectedChart (R • stripF p)
  have h₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ φ₀.source := euclideanStripChart_zero_source p R (ne_of_gt hR) hp
  have h₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ φ₁.source := by rw [euclideanReflectedChart_source]; trivial
  have hn₀ : V ∈ 𝓝 (φ₀ 0) := by
    rw [(actual_chart_centers p R (ne_of_gt hR)).1]
    exact hV.mem_nhds hqV
  have hn₁ : V ∈ 𝓝 (φ₁ 0) := by
    rw [(actual_chart_centers p R (ne_of_gt hR)).2]
    exact hV.mem_nhds hqV
  have hc₀ := (euclidean_chart_derivative p R (ne_of_gt hR) hp).continuousAt
  have hc₁ := (euclideanReflectedChart_derivative (R • stripF p) 0).continuousAt
  have hn : φ₀.source ∩ φ₁.source ∩ φ₀ ⁻¹' V ∩ φ₁ ⁻¹' V ∈ 𝓝 0 :=
    inter_mem (inter_mem (inter_mem (φ₀.open_source.mem_nhds h₀) (φ₁.open_source.mem_nhds h₁))
      (hc₀.tendsto.eventually hn₀)) (hc₁.tendsto.eventually hn₁)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hn
  have hs : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ε/2) ⊆
      φ₀.source ∩ φ₁.source ∩ φ₀ ⁻¹' V ∩ φ₁ ⁻¹' V :=
    (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hεsub
  refine ⟨ε/2, by linarith, fun _ hx => (hs hx).1.1.1,
    fun _ hx => (hs hx).1.1.2, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact (hs hx).1.2
  · rintro _ ⟨x,hx,rfl⟩; exact (hs hx).2
end Poincare4D.ActualOriginalLensRoundRooms
