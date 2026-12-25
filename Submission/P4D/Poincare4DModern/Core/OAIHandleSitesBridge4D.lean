import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAITowerWhitneyBridge4D
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2
import Submission.P4D.OAI.DifferentialTopology.Handles.PuncturedSurface

set_option maxSynthPendingDepth 3

noncomputable section


/-! The native puncture centers determine OAI HandleSites after halving the
radius. The factor two is important: OAI requires disjoint *closed doubled*
disks, and the native spacing bound is only four native radii. This module
constructs the sites, with exact site/parameter/range dictionaries. It does
not yet shrink the holes by a smooth ambient reparametrization. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology.Handles

/-- The OAI site associated to one native puncture: same center, half radius. -/
def oaiHandleSite_halfRadius (g : ℕ) (hg : 1 ≤ g) (j : Fin g) : ScaledDisk :=
  ⟨oaiEuc2Iso (punctureCenter g j), punctureRadius g / 2,
    div_pos (punctureRadius_pos hg) (by norm_num)⟩

@[simp] theorem oaiHandleSite_halfRadius_center (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    (oaiHandleSite_halfRadius g hg j).center = oaiEuc2Iso (punctureCenter g j) := rfl

@[simp] theorem oaiHandleSite_halfRadius_radius (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    (oaiHandleSite_halfRadius g hg j).radius = punctureRadius g / 2 := rfl

/-- The placement parameter is precisely the corresponding native affine map. -/
theorem oaiHandleSite_halfRadius_parametrize
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (u : Euc2) :
    (oaiHandleSite_halfRadius g hg j).parametrize (oaiEuc2Iso u) =
      oaiEuc2Iso (punctureCenter g j + (punctureRadius g / 2) • u) := by
  simp [ScaledDisk.parametrize]

private theorem scaledDisk_inverse_parametrize_norm (D : ScaledDisk) (z : ℂ) :
    ‖D.inverse.parametrize z‖ = ‖z - D.center‖ / D.radius := by
  have heq : D.inverse.parametrize z = D.radius⁻¹ • (z - D.center) := by
    change (-D.radius⁻¹) • D.center + D.radius⁻¹ • z = _
    rw [neg_smul, smul_sub]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr D.radius_pos)]
  exact (div_eq_inv_mul _ _).symm

theorem oaiHandleSite_halfRadius_inverse_norm
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (u : Euc2) :
    ‖(oaiHandleSite_halfRadius g hg j).inverse.parametrize (oaiEuc2Iso u)‖ =
      ‖u - punctureCenter g j‖ / (punctureRadius g / 2) := by
  rw [scaledDisk_inverse_parametrize_norm, oaiHandleSite_halfRadius_center,
    oaiHandleSite_halfRadius_radius, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The OAI *doubled* disk is exactly the original native closed puncture disk. -/
theorem oaiHandleSite_halfRadius_mem_doubleDisk_iff
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSite_halfRadius g hg j).doubleDisk ↔
      ‖u - punctureCenter g j‖ ≤ punctureRadius g := by
  rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem,
    oaiHandleSite_halfRadius_inverse_norm,
    div_le_iff₀ (div_pos (punctureRadius_pos hg) (by norm_num : (0 : ℝ) < 2))]
  constructor <;> intro h <;> linarith

theorem oaiHandleSite_halfRadius_mem_openDisk_iff
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSite_halfRadius g hg j).openDisk ↔
      ‖u - punctureCenter g j‖ < punctureRadius g / 2 := by
  rw [ScaledDisk.openDisk, ScaledDisk.mem_image_iff, mem_ball_zero_iff,
    oaiHandleSite_halfRadius_inverse_norm,
    div_lt_iff₀ (div_pos (punctureRadius_pos hg) (by norm_num : (0 : ℝ) < 2)), one_mul]

theorem oaiHandleSite_halfRadius_mem_closedDisk_iff
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSite_halfRadius g hg j).closedDisk ↔
      ‖u - punctureCenter g j‖ ≤ punctureRadius g / 2 := by
  rw [ScaledDisk.closedDisk, ScaledDisk.mem_image_iff, mem_closedUnitDisk_iff,
    oaiHandleSite_halfRadius_inverse_norm,
    div_le_iff₀ (div_pos (punctureRadius_pos hg) (by norm_num : (0 : ℝ) < 2)), one_mul]

theorem oaiHandleSite_halfRadius_injective (g : ℕ) (hg : 1 ≤ g) :
    Injective (oaiHandleSite_halfRadius g hg) := by
  intro i j h
  by_contra hne
  have hcent : punctureCenter g i = punctureCenter g j :=
    oaiEuc2Iso.injective (congrArg ScaledDisk.center h)
  have hs := punctureCenter_sep hg hne
  rw [hcent, sub_self, norm_zero] at hs
  linarith [punctureRadius_pos hg]

/-- A genuine OAI HandleSites structure, with no extra separation hypotheses. -/
def oaiHandleSites_halfRadius (g : ℕ) (hg : 1 ≤ g) : HandleSites where
  sites := range (oaiHandleSite_halfRadius g hg)
  finite := finite_range _
  disjoint := by
    intro p hp q hq hpq
    rcases hp with ⟨i, rfl⟩
    rcases hq with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hpq (congrArg (oaiHandleSite_halfRadius g hg) h)
    change Disjoint (oaiHandleSite_halfRadius g hg i).doubleDisk
      (oaiHandleSite_halfRadius g hg j).doubleDisk
    rw [Set.disjoint_left]
    intro z hi hj
    obtain ⟨u, rfl⟩ := oaiEuc2Iso.surjective z
    have hi' := (oaiHandleSite_halfRadius_mem_doubleDisk_iff g hg i u).mp hi
    have hj' := (oaiHandleSite_halfRadius_mem_doubleDisk_iff g hg j u).mp hj
    have hs := punctureCenter_sep hg hij
    have ht := norm_add_le (punctureCenter g i - u) (u - punctureCenter g j)
    rw [sub_add_sub_cancel, norm_sub_rev (punctureCenter g i) u] at ht
    linarith [punctureRadius_pos hg]
  contained := by
    intro p hp z hz
    rcases hp with ⟨j, rfl⟩
    obtain ⟨u, rfl⟩ := oaiEuc2Iso.surjective z
    have hquarter := punctureBall_norm_lt_quarter hg j
      ((oaiHandleSite_halfRadius_mem_doubleDisk_iff g hg j u).mp hz)
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact hquarter.trans (by norm_num)

/-- No sites are lost or duplicated by the passage to OAI placements. -/
def oaiHandleSites_halfRadius_equiv (g : ℕ) (hg : 1 ≤ g) :
    Fin g ≃ (oaiHandleSites_halfRadius g hg).sites :=
  Equiv.ofInjective _ (oaiHandleSite_halfRadius_injective g hg)

@[simp] theorem oaiHandleSites_halfRadius_equiv_val
    (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    ((oaiHandleSites_halfRadius_equiv g hg j).val : ScaledDisk) =
      oaiHandleSite_halfRadius g hg j := rfl

/-- Exact base-core domain after reducing the site radii. -/
theorem oaiHandleSites_halfRadius_mem_puncturedDisk_iff
    (g : ℕ) (hg : 1 ≤ g) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSites_halfRadius g hg).puncturedDisk ↔
      ‖u‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g / 2 ≤ ‖u - punctureCenter g j‖ := by
  rw [HandleSites.puncturedDisk, mem_inter_iff, mem_closedUnitDisk_iff,
    LinearIsometryEquiv.norm_map, HandleSites.mem_puncturedPlane_iff]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h j
    have hj := h (oaiHandleSite_halfRadius g hg j) ⟨j, rfl⟩
    rw [oaiHandleSite_halfRadius_inverse_norm,
      le_div_iff₀ (div_pos (punctureRadius_pos hg) (by norm_num : (0 : ℝ) < 2)),
      one_mul] at hj
    exact hj
  · intro h p hp
    rcases hp with ⟨j, rfl⟩
    rw [oaiHandleSite_halfRadius_inverse_norm,
      le_div_iff₀ (div_pos (punctureRadius_pos hg) (by norm_num : (0 : ℝ) < 2)), one_mul]
    exact h j

#print axioms oaiHandleSites_halfRadius
#print axioms oaiHandleSites_halfRadius_equiv
#print axioms oaiHandleSites_halfRadius_mem_puncturedDisk_iff

end Poincare4DModern.Core

