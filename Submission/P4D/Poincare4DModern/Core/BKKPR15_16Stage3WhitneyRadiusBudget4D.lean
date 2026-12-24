import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CassonReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyCircleControl4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact radius arithmetic for the mixed Whitney boundary, neighborhood
and collar-filling construction. These are prerequisites for the actual
local move, not a geometric cancellation theorem. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- For a radius that is already 1-Lipschitz the chain inf-convolution
does not further alter its shape: it divides its value by the exact factor
`4 * N`. -/
lemma chainControlRadius_eq_div_of_one_lipschitz (ε : ControlRadius)
    (hLip : ∀ x y : HalfLine, |ε x - ε y| ≤ dist x y)
    {N : ℕ} (hN : 1 ≤ N) (t : HalfLine) :
    chainControlRadius ε N hN t = ε t / (4 * (N : ℝ)) := by
  apply le_antisymm
  · exact chainControlRadius_le ε hN t
  · unfold chainControlRadius lipschitzControlRadius
    change ε t / (4 * (N : ℝ)) ≤
      infConvFun ε (4 * (N : ℝ)) (1 / (4 * (N : ℝ))) t
    unfold infConvFun
    refine le_ciInf fun z => ?_
    change ε t / (4 * (N : ℝ)) ≤
      ε z / (4 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * dist t z
    have hNpos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    have h := (le_abs_self (ε t - ε z)).trans (hLip t z)
    have hsum : ε z / (4 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * dist t z =
        (ε z + dist t z) / (4 * (N : ℝ)) := by ring
    rw [hsum]
    exact (div_le_div_iff_of_pos_right hNpos).2 (by linarith)

/-- Every output of a chain-radius choice for a positive number of links is
1-Lipschitz, directly from its sharper Lipschitz bound. -/
lemma chainControlRadius_one_lipschitz (ε : ControlRadius)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ x y : HalfLine, |chainControlRadius ε N hN x - chainControlRadius ε N hN y| ≤ dist x y := by
  intro x y
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hL : (1 / (4 * (N : ℝ))) ≤ 1 := (div_le_iff₀ hC).2 (by linarith)
  exact (chainControlRadius_lipschitz ε hN x y).trans
    (mul_le_of_le_one_left dist_nonneg hL)

lemma p1aFineStage3Radius_one_lipschitz (η : ControlRadius) :
    ∀ x y : HalfLine, |p1aFineStage3Radius η x - p1aFineStage3Radius η y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma p1aCassonRadius_eq_div (η : ControlRadius) (t : HalfLine) :
    p1aCassonRadius η t = p1aFineStage3Radius η t / 8 := by
  unfold p1aCassonRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (p1aFineStage3Radius_one_lipschitz η)]
  norm_num

lemma p1aBalancedRadius_eq_div (η : ControlRadius) (t : HalfLine) :
    p1aBalancedRadius η t = p1aFineStage3Radius η t / 32 := by
  unfold p1aBalancedRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (p1aFineStage3Radius_one_lipschitz η)]
  norm_num

lemma p1aGeometricRadius_eq_div (η : ControlRadius) (t : HalfLine) :
    p1aGeometricRadius η t = p1aFineStage3Radius η t / 1024 := by
  unfold p1aGeometricRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz
    (p1aBalancedRadius η) (chainControlRadius_one_lipschitz _ (by omega)),
    p1aBalancedRadius_eq_div]
  norm_num <;> ring

/-- The current Stage 2 radius bounds alone are insufficient to apply the
proved mixed-loop filling theorem at the current Casson target scale.
This is an exact route obstruction, not a claim that particular loops
cannot be filled: those loops might be much smaller than their certificate. -/
theorem p1aBalancedRadius_not_le_cassonLoopBudget
    (η : ControlRadius) (t : HalfLine) :
    ¬ p1aBalancedRadius η t ≤
      chainControlRadius (chainControlRadius (p1aCassonRadius η) 2 (by omega)) 2 (by omega) t := by
  have hLip : ∀ x y : HalfLine, |p1aCassonRadius η x - p1aCassonRadius η y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  rw [chainControlRadius_eq_div_of_one_lipschitz (chainControlRadius (p1aCassonRadius η) 2 (by omega))
      (chainControlRadius_one_lipschitz _ (by omega)),
    chainControlRadius_eq_div_of_one_lipschitz _ hLip,
    p1aBalancedRadius_eq_div, p1aCassonRadius_eq_div]
  norm_num <;> linarith [(p1aFineStage3Radius η).pos t]

/-- The precise Whitney source radius is sufficiently small to weaken to
the original balanced radius requirement, while leaving the mixed Whitney
collar and disc framing headroom in reserve. -/
lemma stage3WhitneySourceRadius_eq_div (δ_W : ControlRadius)
    (hLip : ∀ x y : HalfLine, |δ_W x - δ_W y| ≤ dist x y)
    (t : HalfLine) :
    stage3WhitneySourceRadius δ_W t = δ_W t / 49152 := by
  unfold stage3WhitneySourceRadius stage3WhitneyLoopRadius stage3WhitneyFillRadius
    stage3WhitneyInnerRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _ hLip]
  norm_num <;> ring

lemma stage3WhitneyInputRadius_eq_div (δ_W : ControlRadius)
    (hLip : ∀ x y : HalfLine, |δ_W x - δ_W y| ≤ dist x y)
    (t : HalfLine) :
    stage3WhitneyInputRadius δ_W t = δ_W t / 1572864 := by
  unfold stage3WhitneyInputRadius
  have hSourceLip : ∀ x y : HalfLine, |stage3WhitneySourceRadius δ_W x -
      stage3WhitneySourceRadius δ_W y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  rw [chainControlRadius_eq_div_of_one_lipschitz _ hSourceLip,
    stage3WhitneySourceRadius_eq_div _ hLip]
  norm_num <;> ring

lemma stage3WhitneySourceRadius_casson_le_balanced (η : ControlRadius) (t : HalfLine) :
    stage3WhitneySourceRadius (p1aCassonRadius η) t ≤ p1aBalancedRadius η t := by
  have hLip : ∀ x y : HalfLine, |p1aCassonRadius η x - p1aCassonRadius η y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  rw [stage3WhitneySourceRadius_eq_div _ hLip, p1aCassonRadius_eq_div,
    p1aBalancedRadius_eq_div]
  norm_num <;> linarith [(p1aFineStage3Radius η).pos t]

lemma stage3WhitneyInputRadius_casson_le_geometric (η : ControlRadius) (t : HalfLine) :
    stage3WhitneyInputRadius (p1aCassonRadius η) t ≤ p1aGeometricRadius η t := by
  have hLip : ∀ x y : HalfLine, |p1aCassonRadius η x - p1aCassonRadius η y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  rw [stage3WhitneyInputRadius_eq_div _ hLip, p1aCassonRadius_eq_div,
    p1aGeometricRadius_eq_div]
  norm_num <;> linarith [(p1aFineStage3Radius η).pos t]

section FineInitial
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}

/-- The existential geometric scale can be chosen much finer before Stage 1
and Stage 2. Their genuine geometric constructors then produce balanced
families at the source radius needed for the actual mixed Whitney
boundaries, not just at the old coarser balanced radius. -/
theorem stage3_fine_initial_balanced_data
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δ_W : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyInputRadius δ_W t) :
    Nonempty (Stage2BalancedDETData P (stage3WhitneySourceRadius δ_W)) := by
  obtain ⟨S1⟩ := stage1_generic_position_det_input P P.orient.chartSign_locallyConstant
  exact stage2_tube_disc_intersections_into_duals hgeom P S1

/-- Initial balanced geometry, global paired mixed Whitney arcs and
separated neighborhoods are all available simultaneously at the new
smaller geometric input scale. -/
theorem stage3_fine_initial_mixed_neighborhoods
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δ_W : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyInputRadius δ_W t) :
    ∃ S : Stage2BalancedDETData P (stage3WhitneySourceRadius δ_W),
      ∃ D : Stage3MixedWhitneyArcs S, ∃ N : D.κ → Set M,
        (∀ k, IsCompact (N k)) ∧
        (∀ k, D.image k ⊆ interior (N k)) ∧
        (∀ k, Disjoint (N k) (K ∪ ⋃ i, Set.range (P.boundary i).map)) ∧
        Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
        (∀ k, HasControlDiameter r (stage3WhitneyLoopRadius δ_W) (N k)) := by
  obtain ⟨S⟩ := stage3_fine_initial_balanced_data P δ_W hgeom
  obtain ⟨D⟩ := exists_stage3_mixed_whitney_arcs S
  obtain ⟨N, hN⟩ := D.exists_control_neighborhoods δ_W (fun _ => le_rfl)
  exact ⟨S, D, N, hN⟩

end FineInitial

#print axioms p1aBalancedRadius_not_le_cassonLoopBudget
#print axioms stage3_fine_initial_balanced_data
#print axioms stage3_fine_initial_mixed_neighborhoods

end Poincare4DModern.Core
