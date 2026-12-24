import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open DifferentialGeometry.Topology

namespace LashofCoreNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Param := Icc (0 : ℝ) 1

private theorem continuous_deformation :
    Continuous (fun q : Param × E => radialStretch 1 q.1.val q.2) := by
  unfold radialStretch
  exact ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_const.max continuous_snd.norm).sub continuous_const))).div
      (continuous_const.max continuous_snd.norm)
      (fun q => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
        (le_max_left 1 ‖q.2‖)).ne')).smul continuous_snd

private theorem deformation_zero (x : E) :
    radialStretch 1 0 x ∈ closedBall (0:E) 1 := by
  rw [mem_closedBall_zero_iff]
  by_cases hx : ‖x‖ ≤ 1
  · rw [radialStretch_of_norm_le (by norm_num) hx]
    exact hx
  · have hn : 0 < ‖x‖ := lt_trans (by norm_num) (lt_of_not_ge hx)
    rw [radialStretch_of_le_norm (le_of_not_ge hx), norm_smul]
    simp only [zero_mul, add_zero, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x‖)]
    rw [div_mul_cancel₀ _ hn.ne']

variable [ProperSpace E]

/-- A true ambient homeomorphism fixes the entire unit core and sends the
whole radius-two source into any prescribed open neighborhood of that core. -/
theorem exists_compression (V : TopologicalSpace.Opens E)
    (hV : closedBall (0:E) 1 ⊆ V) :
    ∃ e : E ≃ₜ E,
      (∀ x ∈ closedBall (0:E) 1, e x = x) ∧
      MapsTo e (ball (0:E) 2) V := by
  let z : Param := ⟨0,by norm_num⟩
  have ho : IsOpen ((fun q : Param × E => radialStretch 1 q.1.val q.2) ⁻¹'
      (V : Set E)) := V.isOpen.preimage continuous_deformation
  obtain ⟨A,B,hA,_hB,hzA,hKB,hAB⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({z} : Set Param))
    (isCompact_closedBall (0:E) 2) ho (by
      rintro ⟨c,x⟩ ⟨hc,_hx⟩
      have : c=z := by simpa only [mem_singleton_iff] using hc
      subst c
      exact hV (deformation_zero x))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hA z (hzA (mem_singleton z))
  let c : ℝ := min (ε/2) (1/2)
  have hc : 0 < c := lt_min (half_pos hε) (by norm_num)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let p : Param := ⟨c,hc.le,hc1⟩
  have hp : p ∈ A := hball (by
    change dist c 0 < ε
    rw [dist_zero_right,Real.norm_of_nonneg hc.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  refine ⟨radialStretchHomeomorph 1 c (by norm_num) hc, ?_, ?_⟩
  · intro x hx
    exact radialStretch_of_norm_le (by norm_num) (mem_closedBall_zero_iff.mp hx)
  · intro x hx
    exact hAB (show (p,x) ∈ A ×ˢ B from ⟨hp,hKB (ball_subset_closedBall hx)⟩)

/-- Coordinate transport gives the actual compression on the original
physical space; the coordinate map does not need to preserve its metric. -/
theorem exists_compression_in_coordinates {M : Type*} [TopologicalSpace M]
    (c : M ≃ₜ E) (V : TopologicalSpace.Opens M)
    (hV : c ⁻¹' closedBall (0:E) 1 ⊆ V) :
    ∃ e : M ≃ₜ M,
      (∀ x ∈ c ⁻¹' closedBall (0:E) 1, e x = x) ∧
      MapsTo e (c ⁻¹' ball (0:E) 2) V := by
  let W : TopologicalSpace.Opens E := ⟨c '' (V : Set M),c.isOpenMap _ V.isOpen⟩
  have hW : closedBall (0:E) 1 ⊆ W := by
    intro x hx
    exact ⟨c.symm x,hV (by simpa using hx),c.apply_symm_apply x⟩
  obtain ⟨e,hfix,hmap⟩ := exists_compression W hW
  refine ⟨(c.trans e).trans c.symm,?_,?_⟩
  · intro x hx
    change c.symm (e (c x)) = x
    rw [hfix (c x) hx,c.symm_apply_apply]
  · intro x hx
    obtain ⟨y,hy,he⟩ := hmap hx
    change c.symm (e (c x)) ∈ V
    rw [← he,c.symm_apply_apply]
    exact hy

end LashofCoreNeighborhood
