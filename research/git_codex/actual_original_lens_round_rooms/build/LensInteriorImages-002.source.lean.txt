import ScaledOriginalComparison
import LensEuclideanOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection CollarFillingInsertion

theorem norm_stripF_lt_one {z : ℂ} (hz : z ∈ interior complexLens) : ‖stripF z‖ < 1 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := interior_complex_lens_strict hz
  have hq := lensQ_pos ⟨hx0, hx1⟩
  have hs : 0 < Real.sqrt (lensQ z.re) := Real.sqrt_pos.mpr hq
  have hs2 := Real.sq_sqrt hq.le
  have hd0 : 0 < z.im / Real.sqrt (lensQ z.re) := div_pos hy0 hs
  have hd1 : z.im / Real.sqrt (lensQ z.re) < Real.sqrt (lensQ z.re) := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith [hy1]
  have hpoly : (2 * z.re - 1) ^ 2 + 4 * lensQ z.re = 1 := by dsimp [lensQ]; ring
  have hisq : (2 * Real.sqrt (lensQ z.re) - 4 * z.im / Real.sqrt (lensQ z.re)) ^ 2 <
      4 * lensQ z.re := by
    have h1 : 0 < (2 * Real.sqrt (lensQ z.re) -
        (2 * Real.sqrt (lensQ z.re) - 4 * z.im / Real.sqrt (lensQ z.re))) := by simp only [mul_div_assoc]; linarith
    have h2 : 0 < (2 * Real.sqrt (lensQ z.re) +
        (2 * Real.sqrt (lensQ z.re) - 4 * z.im / Real.sqrt (lensQ z.re))) := by simp only [mul_div_assoc]; linarith
    nlinarith [mul_pos h1 h2]
  have hn : ‖stripF z‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply]
    dsimp [stripF]
    nlinarith
  nlinarith [norm_nonneg (stripF z)]

theorem original_image_in_round_disk (n : ℕ) {z : ℂ} (hz : z ∈ interior complexLens) :
    (FiniteKinkPorts.outerRadius n) • stripF z ∈ Metric.ball 0 (FiniteKinkPorts.outerRadius n) := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le]
  nlinarith [norm_stripF_lt_one hz, FiniteKinkPorts.outerRadius_pos n]

theorem standard_centers_inside (n : ℕ) (l : FiniteKinkPorts.Label n) :
    FiniteKinkPorts.center l ∈ Metric.ball 0 (FiniteKinkPorts.outerRadius n) := by
  have h := FiniteKinkPorts.norm_center_le l
  rw [Metric.mem_ball, dist_zero_right]
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

theorem standard_centers_injective (n : ℕ) : Injective (@FiniteKinkPorts.center n) := by
  intro i j h
  by_contra hn
  have hs := FiniteKinkPorts.center_separation i j hn
  rw [h, dist_self] at hs
  norm_num at hs

/-- An actual finite smooth relocation of the images of the original centers, with all
translation germs and compact support. This does not claim the original rooms are rectified. -/
theorem actual_original_center_image_transport (n : ℕ)
    (p : FiniteKinkPorts.Label n → ℂ) (hp : Injective p)
    (hpint : ∀ l, p l ∈ interior complexLens) (A : ℝ) (hA : 0 < A) :
    ∃ (a : ℝ) (f : ℂ ≃ₘ[ℝ] ℂ) (J : Set ℂ),
      0 < a ∧ a < A ∧ IsCompact J ∧ J ⊆ Metric.ball 0 (FiniteKinkPorts.outerRadius n) ∧
      EqOn f id Jᶜ ∧ EqOn f.symm id Jᶜ ∧
      ∀ l u, ‖u‖ ≤ a →
        f ((FiniteKinkPorts.outerRadius n) • stripF (p l) + u) = FiniteKinkPorts.center l + u := by
  classical
  let e := Fintype.equivFin (FiniteKinkPorts.Label n)
  let q : FiniteKinkPorts.Label n → ℂ := fun l => (FiniteKinkPorts.outerRadius n) • stripF (p l)
  obtain ⟨h, _, _, hi, _⟩ := actual_scaled_original_comparison n
  have hq : Injective q := by
    intro i j hij
    have hh : h ⟨p i, interior_subset (hpint i)⟩ = h ⟨p j, interior_subset (hpint j)⟩ := by
      apply Subtype.ext
      rw [hi _ (hpint i), hi _ (hpint j)]
      exact hij
    exact hp (congrArg Subtype.val (h.injective hh))
  obtain ⟨a, f, J, ha, haA, hJ, hJU, hout, hinv, hmove, _, _, _, _⟩ :=
    ActualFiniteRoundRoomTransport.rawFiniteRoundRoomTransportConsumer
      (Fintype.card (FiniteKinkPorts.Label n)) (FiniteKinkPorts.outerRadius n) A
      (FiniteKinkPorts.outerRadius_pos n) hA (q ∘ e.symm) (FiniteKinkPorts.center ∘ e.symm)
      (hq.comp e.symm.injective) ((standard_centers_injective n).comp e.symm.injective)
      (fun i => original_image_in_round_disk n (hpint (e.symm i)))
      (fun i => standard_centers_inside n (e.symm i))
  refine ⟨a, f, J, ha, haA, hJ, hJU, hout, hinv, ?_⟩
  intro l u hu
  simpa only [Function.comp_apply, e.symm_apply_apply] using hmove (e l) u hu
end Poincare4D.ActualOriginalLensRoundRooms
