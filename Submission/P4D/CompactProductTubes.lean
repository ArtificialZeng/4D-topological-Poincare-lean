import Submission.P4D.Port436
import Submission.P4D.RadialTubeCompression
import Mathlib.Topology.CompactOpen

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Topology
open scoped ContinuousMap

namespace EdwardsKirbyExpandedDerivedChart

theorem inv_smul_mem_unit {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ℝ} (ha : 0 < a) (z : Z) (hz : ‖z‖ ≤ a) : a⁻¹ • z ∈ closedBall (0 : Z) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  exact (inv_mul_le_one₀ ha).mpr hz

variable {N P X : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace X]

/-- A genuine compact-time/tube choice. The two tubes are tracked separately:
one surrounds the whole closed product, the other its whole attaching side. -/
theorem exists_compact_product_tube (F : C(N × P, X))
    (W V : Set X) (hW : IsOpen W) (hV : IsOpen V)
    (hunit : ∀ p : N × P, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 → F p ∈ W)
    (hside : ∀ p : N × P, ‖p.1‖ = 1 → ‖p.2‖ ≤ 1 → F p ∈ V) :
    ∃ a : ℝ, 1 < a ∧
      (∀ p : N × P, ‖p.1‖ ≤ a → ‖p.2‖ ≤ a → F p ∈ W) ∧
      (∀ p : N × P, ‖p.1‖ = 1 → ‖p.2‖ ≤ a → F p ∈ V) := by
  let B := closedBall (0 : N) 1 × closedBall (0 : P) 1
  let S := sphere (0 : N) 1 × closedBall (0 : P) 1
  let _ : CompactSpace (closedBall (0 : N) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace (closedBall (0 : P) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace (sphere (0 : N) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let H : C(ℝ × B, X) :=
    ⟨fun q => F (q.1 • q.2.1.val, q.1 • q.2.2.val),
      F.continuous.comp ((continuous_fst.smul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).prodMk
        (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))⟩
  let J : C(ℝ × S, X) :=
    ⟨fun q => F (q.2.1.val, q.1 • q.2.2.val),
      F.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))⟩
  let T : Set ℝ := {t | MapsTo (H.curry t) univ W} ∩ {t | MapsTo (J.curry t) univ V}
  have hT : IsOpen T :=
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW).preimage H.curry.continuous).inter
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).preimage J.curry.continuous)
  have hT1 : (1 : ℝ) ∈ T := by
    constructor
    · intro p _
      change F ((1 : ℝ) • p.1.val, (1 : ℝ) • p.2.val) ∈ W
      simp only [one_smul]
      exact hunit _ (mem_closedBall_zero_iff.mp p.1.property) (mem_closedBall_zero_iff.mp p.2.property)
    · intro p _
      change F (p.1.val, (1 : ℝ) • p.2.val) ∈ V
      simp only [one_smul]
      exact hside _ (mem_sphere_zero_iff_norm.mp p.1.property) (mem_closedBall_zero_iff.mp p.2.property)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT 1 hT1
  let a := 1 + ε / 2
  have ha : 1 < a := by dsimp only [a]; linarith
  have ha0 : 0 < a := zero_lt_one.trans ha
  have haT : a ∈ T := hball (by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by dsimp only [a]; linarith : 0 ≤ a - 1)]
    dsimp only [a]
    linarith)
  refine ⟨a, ha, ?_, ?_⟩
  · intro p hp1 hp2
    have h := haT.1 (mem_univ (⟨a⁻¹ • p.1, inv_smul_mem_unit ha0 _ hp1⟩, ⟨a⁻¹ • p.2, inv_smul_mem_unit ha0 _ hp2⟩))
    change F (a • (a⁻¹ • p.1), a • (a⁻¹ • p.2)) ∈ W at h
    simpa only [smul_inv_smul₀ ha0.ne'] using h
  · intro p hp1 hp2
    have h := haT.2 (mem_univ (⟨p.1, mem_sphere_zero_iff_norm.mpr hp1⟩, ⟨a⁻¹ • p.2, inv_smul_mem_unit ha0 _ hp2⟩))
    change F (p.1, a • (a⁻¹ • p.2)) ∈ V at h
    simpa only [smul_inv_smul₀ ha0.ne'] using h

end EdwardsKirbyExpandedDerivedChart
