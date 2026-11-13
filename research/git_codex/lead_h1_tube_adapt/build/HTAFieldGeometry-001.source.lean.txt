import HTAShrinkGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

theorem hta_fc_add {k : ℕ} (x y : Disk k) : fc (x + y) = fc x + fc y := by
  unfold fc
  split_ifs <;> simp [PiLp.add_apply]

theorem hta_fc_continuous (k : ℕ) : Continuous (fc : Disk k → ℝ) := by
  unfold fc
  split_ifs with h
  · exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨0, h⟩
  · exact continuous_const

theorem hta_modelDomain_convex (p : Placement) (k : ℕ) : Convex ℝ (modelDomain p k) := by
  cases p with
  | interior => exact convex_univ
  | half e =>
    intro u hu v hv a b ha hb _
    change 0 ≤ fc (a • u.2 + b • v.2)
    rw [hta_fc_add, hta_fc_smul, hta_fc_smul]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  | mixed e =>
    intro u hu v hv a b ha hb _
    change 0 ≤ fc (a • u.1 + b • v.1)
    rw [hta_fc_add, hta_fc_smul, hta_fc_smul]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

theorem hta_modelRegion_convex (p : Placement) (k : ℕ) : Convex ℝ (modelRegion p k) := by
  have heq : modelRegion p k = modelDomain p k ∩
      (closedBall (0 : Disk k) 40 ×ˢ closedBall (0 : Disk (5 - k)) 40) := by
    ext w
    simp [modelRegion, mem_closedBall, dist_zero_right]
  rw [heq]
  exact (hta_modelDomain_convex p k).inter
    ((convex_closedBall (0 : Disk k) 40).prod (convex_closedBall (0 : Disk (5 - k)) 40))

/-- Unique derivatives remain available on the physical half-space face. -/
theorem hta_modelRegion_uniqueDiff {k : ℕ} (hk : k ≤ 2) (p : Placement)
    (hp : ∀ e, p ≠ .mixed e) : UniqueDiffOn ℝ (modelRegion p k) := by
  apply uniqueDiffOn_convex (hta_modelRegion_convex p k)
  cases p with
  | interior =>
    let A : Set (MS k) := {w | ‖w.1‖ < 40 ∧ ‖w.2‖ < 40}
    have ho : IsOpen A := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
    have hA : A ⊆ modelRegion .interior k := fun _ hw =>
      ⟨mem_univ _, hw.1.le, hw.2.le⟩
    refine ⟨0, interior_mono hA ?_⟩
    rw [ho.interior_eq]
    simp [A]
  | half e =>
    have hn : 0 < 5 - k := by omega
    let i : Fin (5 - k) := ⟨0, hn⟩
    let z : Disk (5 - k) := PiLp.single 2 i 1
    have hzn : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
    have hzf : fc z = 1 := by simp [fc, z, i, hn, PiLp.single_apply]
    let A : Set (MS k) := {w | ‖w.1‖ < 40 ∧ ‖w.2‖ < 40 ∧ 0 < fc w.2}
    have ho : IsOpen A := (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_const ((hta_fc_continuous _).comp continuous_snd)))
    have hA : A ⊆ modelRegion (.half e) k := fun _ hw =>
      ⟨hw.2.2.le, hw.1.le, hw.2.1.le⟩
    have hw : ((0 : Disk k), z) ∈ A := by
      change ‖(0 : Disk k)‖ < 40 ∧ ‖z‖ < 40 ∧ 0 < fc z
      rw [norm_zero, hzn, hzf]
      norm_num
    refine ⟨(0, z), interior_mono hA ?_⟩
    rwa [ho.interior_eq]
  | mixed e => exact False.elim (hp e rfl)

end Poincare4D.H1.Handle
