import I4XCoreBoundary
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton DifferentialGeometry.Topology

private def coord : Disk 2 →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
private theorem fc_two (x : Disk 2) : fc x = coord x := rfl
private def axis (i : Fin 2) : Disk 2 := PiLp.single 2 i (1 : ℝ)
private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
private theorem axis_first : coord (axis 0) = 1 := by
  change (axis 0) (0 : Fin 2) = 1
  simp [axis]
private theorem axis_second : coord (axis 1) = 0 := by
  change (axis 1) (0 : Fin 2) = 0
  simp [axis, show (0 : Fin 2) ≠ 1 by decide]

private theorem halfArc_pathConnected (s : Side) : IsPathConnected (attachArc (.mixed s) 2) := by
  have hmem₀ : axis 0 ∈ attachArc (.mixed s) 2 := by
    change axis 0 ∈ sphere 0 1 ∧ 0 ≤ fc (axis 0)
    constructor
    · simp [axis_norm]
    · simp [fc_two, axis_first]
  refine ⟨axis 0, hmem₀, ?_⟩
  intro x hx
  have hnx : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx.1
  have hcx : 0 ≤ coord x := by simpa only [fc_two, mem_ofPred_eq] using hx.2
  let w (t : unitInterval) : Disk 2 := (1 - (t : ℝ)) • axis 0 + (t : ℝ) • x
  have hwc (t : unitInterval) : coord (w t) = 1 - (t : ℝ) + (t : ℝ) * coord x := by
    dsimp [w]
    simp only [map_add, map_smul, axis_first, smul_eq_mul, mul_one]
  have hwpos (t : unitInterval) : 0 < ‖w t‖ := by
    have hmul := mul_nonneg t.property.1 hcx
    by_cases he : (t : ℝ) = 1
    · simp [w, he, hnx]
    · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 he
      apply norm_pos_iff.mpr
      intro hz
      have hc : coord (w t) = 0 := by rw [hz, map_zero]
      rw [hwc] at hc
      linarith
  let v (t : unitInterval) := ‖w t‖⁻¹ • w t
  have hwcont : Continuous w := by dsimp [w]; fun_prop
  have hvcont : Continuous v :=
    (hwcont.norm.inv₀ (fun t => (hwpos t).ne')).smul hwcont
  let γ : Path (axis 0) x :=
    { toFun := v
      continuous_toFun := hvcont
      source' := by simp [v, w, axis_norm]
      target' := by simp [v, w, hnx] }
  refine ⟨γ, fun t => ?_⟩
  change v t ∈ sphere 0 1 ∧ 0 ≤ fc (v t)
  constructor
  · rw [mem_sphere, dist_zero_right]
    change ‖‖w t‖⁻¹ • w t‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hwpos t).ne'
  · rw [fc_two]
    change 0 ≤ coord (‖w t‖⁻¹ • w t)
    rw [map_smul, smul_eq_mul, hwc]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 hcx))

private theorem face_convex (s : Side) : Convex ℝ (coreFace (.mixed s) 2) := by
  have he : {x : Disk 2 | fc x = 0} =
      {x | 0 ≤ coord x} ∩ {x | coord x ≤ 0} := by
    ext x
    simp only [fc_two, mem_ofPred_eq, mem_inter_iff, le_antisymm_iff, and_comm]
  change Convex ℝ ((closedBall 0 1 : Set (Disk 2)) ∩ {x | fc x = 0})
  rw [he]
  exact (convex_closedBall (0 : Disk 2) 1).inter
    ((convex_halfSpace_ge coord.isLinear 0).inter (convex_halfSpace_le coord.isLinear 0))

private theorem face_hits_arc (s : Side) :
    (attachArc (.mixed s) 2 ∩ coreFace (.mixed s) 2).Nonempty := by
  refine ⟨axis 1, ?_, ?_⟩
  · change axis 1 ∈ sphere 0 1 ∧ 0 ≤ fc (axis 1)
    simp [axis_norm, fc_two, axis_second]
  · change axis 1 ∈ closedBall 0 1 ∧ fc (axis 1) = 0
    simp [mem_closedBall, dist_zero_right, axis_norm, fc_two, axis_second]

private theorem coreDom_two_convex (p : Placement) : Convex ℝ (coreDom p 2) := by
  cases p with
  | mixed s =>
    exact (convex_closedBall (0 : Disk 2) 1).inter
      (show Convex ℝ {x | 0 ≤ fc (k := 2) x} from by
        simp only [fc_two]
        exact convex_halfSpace_ge coord.isLinear 0)
  | interior | half => exact convex_closedBall (0 : Disk 2) 1

private theorem coreDom_two_nonempty (p : Placement) : (coreDom p 2).Nonempty := by
  use 0
  cases p with
  | mixed s => simp [coreDom, fc_two, mem_closedBall]
  | interior | half => simp [coreDom, mem_closedBall]

private theorem coreBoundary_two_pathConnected (n : ℕ) (p : Placement) (hp : MinusPlacement n p) :
    PathConnectedSpace (coreBoundary p 2) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  change IsPathConnected (Subtype.val ⁻¹' (attachArc p 2 ∪ coreFace p 2) : Set (coreDom p 2))
  have hsubset : attachArc p 2 ∪ coreFace p 2 ⊆ coreDom p 2 := by
    rcases hp with rfl | rfl
    · simpa [attachArc, coreFace, coreDom] using
        (sphere_subset_closedBall : sphere (0 : Disk 2) 1 ⊆ closedBall 0 1)
    · rintro x (hx | hx)
      · exact ⟨sphere_subset_closedBall hx.1, hx.2⟩
      · exact ⟨hx.1, le_of_eq hx.2.symm⟩
  apply IsPathConnected.preimage_coe _ hsubset
  rcases hp with rfl | rfl
  · simpa [attachArc, coreFace] using
      (isPathConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Disk])) (0 : Disk 2)
        (r := 1) zero_le_one)
  · have hmeet := face_hits_arc (minusSide n)
    exact (halfArc_pathConnected _).union
      ((face_convex _).isPathConnected (hmeet.mono inter_subset_right)) hmeet

theorem relativeH1_of_contractible_connected_base (Z : Type) [TopologicalSpace Z]
    [ContractibleSpace Z] (A : Set Z) [PathConnectedSpace A] :
    Subsingleton (integralRelativeHomology 1 A) := by
  let i := singularSubspaceInclusion A
  have hinj : Injective (integralSingularHomologyMap 0 i) :=
    (integralSingularHomologyZeroMapEquiv i).injective
  have hZ := integralSingularHomology_subsingleton_of_contractible 1 (by decide) Z
  have hz (x : integralRelativeHomology 1 A) : x = 0 := by
    have hδ : integralRelativeConnecting 0 A x = 0 := by
      apply hinj
      rw [map_zero]
      exact (integralRelative_exact_subspace 0 A _).mpr ⟨x, rfl⟩
    obtain ⟨a, h⟩ := (integralRelative_exact_relative 0 A x).mp hδ
    rw [hZ.allEq a 0, map_zero] at h
    exact h.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem localCoreH1_subsingleton (n : ℕ) (p : Placement) (hp : MinusPlacement n p) :
    Subsingleton (integralRelativeHomology 1 (coreBoundary p 2)) := by
  have := (coreDom_two_convex p).contractibleSpace (coreDom_two_nonempty p)
  have := coreBoundary_two_pathConnected n p hp
  exact relativeH1_of_contractible_connected_base _ _

theorem localCoreH1_subsingleton_of_index (n : ℕ) (p : Placement)
    (hp : MinusPlacement n p) {k : ℕ} (hk : k = 2) :
    Subsingleton (integralRelativeHomology 1 (coreBoundary p k)) := by
  subst k
  exact localCoreH1_subsingleton n p hp

end Poincare4D.H1.Handle.I4X
