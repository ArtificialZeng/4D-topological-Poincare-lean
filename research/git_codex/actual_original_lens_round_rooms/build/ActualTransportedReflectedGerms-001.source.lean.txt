import ActualFirstReflectedCorrections
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport WholeWhitneyCollar ActualWhitneyCircle
  ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection

/-- Actual reflected original formulas AFTER both the genuine corrections and actual
finite transport. The common radius is chosen after those maps and germs exist. -/
theorem actual_transported_original_reflections (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ)
    (hp : Injective p) (hpint : ∀ l, p l ∈ interior complexLens) (A : ℝ) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ a < min A GlobalSelfPlumbing.portRadius ∧
      (∀ l, Metric.closedBall (p l) a ⊆ interior complexLens) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
      ∃ G : Supported (Metric.ball 0 (FiniteKinkPorts.outerRadius n)),
        ∀ l u, ‖u‖ ≤ a →
          G.f ((FiniteKinkPorts.outerRadius n) • stripF (p l + u)) = FiniteKinkPorts.center l + star u := by
  obtain ⟨ρ,hρ,hroom,hdis,F,hF⟩ := actual_first_reflected_corrections n p hp hpint
  obtain ⟨δ,f,J,hδ,_,hJ,hJU,hout,hinv,hmove⟩ :=
    actual_original_center_image_transport n p hp hpint 1 (by norm_num)
  let T : Supported (Metric.ball 0 (FiniteKinkPorts.outerRadius n)) := ⟨f,J,hJ,hJU,hout,hinv⟩
  have hb : 0 < min A GlobalSelfPlumbing.portRadius := lt_min hA (by norm_num [GlobalSelfPlumbing.portRadius])
  let b := min ρ (min δ (min A GlobalSelfPlumbing.portRadius))
  have hbpos : 0 < b := lt_min hρ (lt_min hδ hb)
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have har : a ≤ ρ := by
    have h : b ≤ ρ := min_le_left _ _
    dsimp [a]; linarith
  have had : a ≤ δ := by
    have h : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [a]; linarith
  have haA : a < min A GlobalSelfPlumbing.portRadius := by
    have h : b ≤ min A GlobalSelfPlumbing.portRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [a]; linarith
  refine ⟨a,ha,haA,?_,?_,F.trans T,?_⟩
  · intro l; exact (Metric.closedBall_subset_closedBall har).trans (hroom l)
  · intro i j hij
    exact (hdis hij).mono (Metric.closedBall_subset_closedBall har) (Metric.closedBall_subset_closedBall har)
  · intro l u hu
    change f (F.f ((FiniteKinkPorts.outerRadius n) • stripF (p l + u))) = _
    rw [hF l u (hu.trans har)]
    exact hmove l (star u) (by simpa only [norm_star] using hu.trans had)
end Poincare4D.ActualOriginalLensRoundRooms
