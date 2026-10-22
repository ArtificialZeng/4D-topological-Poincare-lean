import ActualReflectedIsotopyInputs
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection

/-- Common original source rooms are disjoint because their SAME explicit strip map
images lie in disjoint target neighborhoods. No independent desired-germ assumption is used. -/
theorem original_rooms_disjoint_from_chart_images {ι : Type*} (p : ι → ℂ)
    (R ρ d : ℝ) (hR : R ≠ 0)
    (hdis : Pairwise (fun i j => Disjoint
      (Metric.ball (euclideanCoordinates (R • stripF (p i))) d)
      (Metric.ball (euclideanCoordinates (R • stripF (p j))) d)))
    (himage : ∀ i, (euclideanStripChart (p i) R hR) '' Metric.closedBall 0 ρ ⊆
      Metric.ball (euclideanCoordinates (R • stripF (p i))) d) :
    Pairwise (fun i j => Disjoint (Metric.closedBall (p i) ρ) (Metric.closedBall (p j) ρ)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : ∀ k, x ∈ Metric.closedBall (p k) ρ →
      euclideanCoordinates (R • stripF x) ∈ Metric.ball (euclideanCoordinates (R • stripF (p k))) d := by
    intro k hx
    have hu : euclideanCoordinates (x - p k) ∈ Metric.closedBall 0 ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, euclideanCoordinates_norm, dist_eq_norm, sub_zero] using hx
    apply himage k
    refine ⟨euclideanCoordinates (x - p k), hu, ?_⟩
    rw [euclideanStripChart_apply, euclideanCoordinates.symm_apply_apply]
    have he : p k + (x - p k) = x := by abel
    rw [he]
  exact Set.disjoint_left.mp (hdis hij) (hi i hxi) (hi j hxj)

/-- Actual disjoint original rooms below the raw ceiling, with full strip/reflected
chart image bounds. These are concrete geometric inputs for the pending local isotopies. -/
theorem actual_disjoint_original_chart_rooms (n : ℕ)
    (p : FiniteKinkPorts.Label n → ℂ) (hp : Injective p)
    (hpint : ∀ l, p l ∈ interior complexLens) (A : ℝ) (hA : 0 < A) :
    let R := FiniteKinkPorts.outerRadius n
    let hR := FiniteKinkPorts.outerRadius_pos n
    let q := fun l => R • stripF (p l)
    ∃ d a : ℝ, 0 < d ∧ 0 < a ∧ a < min A GlobalSelfPlumbing.portRadius ∧
      (∀ l, Metric.closedBall (p l) a ⊆ interior complexLens) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
      (∀ l, Metric.ball (euclideanCoordinates (q l)) d ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (euclideanCoordinates (q i)) d)
        (Metric.ball (euclideanCoordinates (q j)) d)) ∧
      (∀ l, Metric.closedBall 0 a ⊆ (euclideanStripChart (p l) R (ne_of_gt hR)).source) ∧
      (∀ l, Metric.closedBall 0 a ⊆ (euclideanReflectedChart (q l)).source) ∧
      (∀ l, (euclideanStripChart (p l) R (ne_of_gt hR)) '' Metric.closedBall 0 a ⊆
        Metric.ball (euclideanCoordinates (q l)) d) ∧
      (∀ l, (euclideanReflectedChart (q l)) '' Metric.closedBall 0 a ⊆
        Metric.ball (euclideanCoordinates (q l)) d) := by
  obtain ⟨d,ρ,hd,hρ,hroom,hVU,hdis,h₀,h₁,hi₀,hi₁⟩ := prepared_original_charts n p hp hpint
  have hb : 0 < min A GlobalSelfPlumbing.portRadius := lt_min hA (by norm_num [GlobalSelfPlumbing.portRadius])
  let a := min ρ (min A GlobalSelfPlumbing.portRadius) / 2
  have ha : 0 < a := by dsimp [a]; exact div_pos (lt_min hρ hb) (by norm_num)
  have har : a ≤ ρ := by dsimp [a]; have h := min_le_left ρ (min A GlobalSelfPlumbing.portRadius); linarith
  have haA : a < min A GlobalSelfPlumbing.portRadius := by
    dsimp [a]; have h := min_le_right ρ (min A GlobalSelfPlumbing.portRadius); linarith
  have hsmall : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) a ⊆ Metric.closedBall 0 ρ :=
    Metric.closedBall_subset_closedBall har
  have hi₀' := fun l => (image_mono hsmall).trans (hi₀ l)
  refine ⟨d,a,hd,ha,haA,?_,?_,hVU,hdis,?_,?_,hi₀',?_⟩
  · intro l; exact (Metric.closedBall_subset_closedBall har).trans (hroom l)
  · exact original_rooms_disjoint_from_chart_images p _ a d _ hdis hi₀'
  · intro l; exact hsmall.trans (h₀ l)
  · intro l; exact hsmall.trans (h₁ l)
  · intro l; exact (image_mono hsmall).trans (hi₁ l)
end Poincare4D.ActualOriginalLensRoundRooms
