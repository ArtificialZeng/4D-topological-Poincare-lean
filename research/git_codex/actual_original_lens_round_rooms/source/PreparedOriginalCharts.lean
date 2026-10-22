import FiniteChartNeighborhoods
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport WholeWhitneyCollar ActualWhitneyCircle
  ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection

theorem original_strip_images_injective (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ)
    (hp : Injective p) (hpint : ∀ l, p l ∈ interior complexLens) :
    Injective (fun l => (FiniteKinkPorts.outerRadius n) • stripF (p l)) := by
  obtain ⟨h, _, _, hi, _⟩ := actual_scaled_original_comparison n
  intro i j hij
  have hh : h ⟨p i, interior_subset (hpint i)⟩ = h ⟨p j, interior_subset (hpint j)⟩ := by
    apply Subtype.ext
    rw [hi _ (hpint i), hi _ (hpint j)]
    exact hij
  exact hp (congrArg Subtype.val (h.injective hh))

theorem closedBall_neighborhood_radius {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall p ε ⊆ U := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  exact ⟨ε/2, by linarith, (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hsub⟩

/-- Genuine finite neighborhoods and one positive source radius for BOTH actual chart
images and the original lens interior. No isotopy or successful-germ input occurs. -/
theorem prepared_original_charts (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ)
    (hp : Injective p) (hpint : ∀ l, p l ∈ interior complexLens) :
    let R := FiniteKinkPorts.outerRadius n
    let hR := FiniteKinkPorts.outerRadius_pos n
    let q := fun l => R • stripF (p l)
    ∃ d ρ : ℝ, 0 < d ∧ 0 < ρ ∧
      (∀ l, Metric.closedBall (p l) ρ ⊆ interior complexLens) ∧
      (∀ l, Metric.ball (euclideanCoordinates (q l)) d ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (euclideanCoordinates (q i)) d)
        (Metric.ball (euclideanCoordinates (q j)) d)) ∧
      (∀ l, Metric.closedBall 0 ρ ⊆ (euclideanStripChart (p l) R (ne_of_gt hR)).source) ∧
      (∀ l, Metric.closedBall 0 ρ ⊆ (euclideanReflectedChart (q l)).source) ∧
      (∀ l, (euclideanStripChart (p l) R (ne_of_gt hR)) '' Metric.closedBall 0 ρ ⊆
        Metric.ball (euclideanCoordinates (q l)) d) ∧
      (∀ l, (euclideanReflectedChart (q l)) '' Metric.closedBall 0 ρ ⊆
        Metric.ball (euclideanCoordinates (q l)) d) := by
  classical
  dsimp only
  let R := FiniteKinkPorts.outerRadius n
  have hR : 0 < R := FiniteKinkPorts.outerRadius_pos n
  let q := fun l => R • stripF (p l)
  obtain ⟨d, hd, hball, hdis⟩ := finite_disjoint_target_balls q
    (original_strip_images_injective n p hp hpint) R
    (fun l => original_image_in_round_disk n (hpint l))
  have hepre : ∀ {c : ℂ} {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ Metric.ball (euclideanCoordinates c) d → euclideanCoordinates.symm x ∈ Metric.closedBall c d := by
    intro c x hx
    rw [Metric.mem_closedBall, ← euclideanCoordinates.dist_map]
    simpa only [euclideanCoordinates.apply_symm_apply] using (Metric.mem_ball.mp hx).le
  have hV : ∀ l, Metric.ball (euclideanCoordinates (q l)) d ⊆ Metric.ball 0 R := by
    intro l x hx
    have hm := hball l (hepre hx)
    rw [Metric.mem_ball, dist_zero_right] at hm ⊢
    simpa using hm
  have hDV : Pairwise (fun i j => Disjoint (Metric.ball (euclideanCoordinates (q i)) d)
      (Metric.ball (euclideanCoordinates (q j)) d)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdis hij) (hepre hxi) (hepre hxj)
  have hradii : ∀ l, ∃ ε : ℝ, 0 < ε ∧
      Metric.closedBall (p l) ε ⊆ interior complexLens ∧
      Metric.closedBall 0 ε ⊆ (euclideanStripChart (p l) R (ne_of_gt hR)).source ∧
      Metric.closedBall 0 ε ⊆ (euclideanReflectedChart (q l)).source ∧
      (euclideanStripChart (p l) R (ne_of_gt hR)) '' Metric.closedBall 0 ε ⊆ Metric.ball (euclideanCoordinates (q l)) d ∧
      (euclideanReflectedChart (q l)) '' Metric.closedBall 0 ε ⊆ Metric.ball (euclideanCoordinates (q l)) d := by
    intro l
    obtain ⟨ε, hε, hi⟩ := closedBall_neighborhood_radius isOpen_interior (hpint l)
    have hpstrip : p l ∈ sourceStrip :=
      ⟨(interior_complex_lens_strict (hpint l)).1, (interior_complex_lens_strict (hpint l)).2.1⟩
    obtain ⟨s, hs, hs₀, hs₁, hi₀, hi₁⟩ := actual_pair_chart_radius (p l) R hR hpstrip
      (Metric.ball (euclideanCoordinates (q l)) d) Metric.isOpen_ball (Metric.mem_ball_self hd)
    refine ⟨min ε s, lt_min hε hs, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hi
    · exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hs₀
    · exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hs₁
    · exact (image_mono (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans hi₀
    · exact (image_mono (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans hi₁
  choose ε hε hroom h₀ h₁ hi₀ hi₁ using hradii
  obtain ⟨ρ, hρ, hρε⟩ := finite_positive_lower_bound ε hε
  refine ⟨d, ρ, hd, hρ, ?_, hV, hDV, ?_, ?_, ?_, ?_⟩
  · intro l; exact (Metric.closedBall_subset_closedBall (hρε l)).trans (hroom l)
  · intro l; exact (Metric.closedBall_subset_closedBall (hρε l)).trans (h₀ l)
  · intro l; exact (Metric.closedBall_subset_closedBall (hρε l)).trans (h₁ l)
  · intro l; exact (image_mono (Metric.closedBall_subset_closedBall (hρε l))).trans (hi₀ l)
  · intro l; exact (image_mono (Metric.closedBall_subset_closedBall (hρε l))).trans (hi₁ l)
end Poincare4D.ActualOriginalLensRoundRooms
