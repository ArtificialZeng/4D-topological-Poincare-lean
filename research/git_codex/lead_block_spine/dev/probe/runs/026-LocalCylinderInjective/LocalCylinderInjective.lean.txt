import LocalCylinder

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open LocalPlumbingRetraction

 theorem localCylinder_time_eq (t u : I) (p q : KinkyPlumbing.Ambient)
    (hp : p ∈ localRim) (hq : q ∈ localRim) (he : localCylinder t p = localCylinder u q) : t = u := by
  have hh := congrArg (fun z : KinkyPlumbing.Ambient => min ‖z.1‖ ‖z.2‖) he
  rw [localCylinder_min t p hp, localCylinder_min u q hq] at hh
  apply Subtype.ext
  exact mul_right_cancel₀ (by norm_num [normalRadius] : normalRadius ≠ 0) hh

 theorem localCylinder_radii_eq (t : I) (p q : KinkyPlumbing.Ambient)
    (hp : p ∈ localRim) (hq : q ∈ localRim) (he : localCylinder t p = localCylinder t q) :
    ‖p.1‖ = ‖q.1‖ ∧ ‖p.2‖ = ‖q.2‖ := by
  have hn := localCylinder_norms t p hp
  have hm := localCylinder_norms t q hq
  have h1 := congrArg (fun z : KinkyPlumbing.Ambient => ‖z.1‖) he
  have h2 := congrArg (fun z : KinkyPlumbing.Ambient => ‖z.2‖) he
  rw [hn.1,hm.1] at h1
  rw [hn.2,hm.2] at h2
  constructor <;> nlinarith [t.2.2]

 theorem localCylinder_coordinates (t : I) (p : KinkyPlumbing.Ambient) :
    localCylinder t p =
      (((t : ℝ)+(1-(t : ℝ))*coefficient 2 ‖p.1‖ ‖p.2‖) • p.1,
       ((t : ℝ)+(1-(t : ℝ))*coefficient 2 ‖p.2‖ ‖p.1‖) • p.2) := by
  unfold localCylinder homotopyAmbient retractionAmbient scaled
  rw [AffineMap.lineMap_apply_module]
  apply Prod.ext
  · change (1 - (unitInterval.symm t : ℝ)) • p.1 +
      (unitInterval.symm t : ℝ) • (coefficient 2 ‖p.1‖ ‖p.2‖ • p.1) = _
    rw [smul_smul, ← add_smul]
    congr 1
    rw [unitInterval.coe_symm_eq]
    ring
  · change (1 - (unitInterval.symm t : ℝ)) • p.2 +
      (unitInterval.symm t : ℝ) • (coefficient 2 ‖p.2‖ ‖p.1‖ • p.2) = _
    rw [smul_smul, ← add_smul]
    congr 1
    rw [unitInterval.coe_symm_eq]
    ring

 theorem localCylinder_injective_pos (t : I) (ht : 0 < (t : ℝ))
    (p q : KinkyPlumbing.Ambient) (hp : p ∈ localRim) (hq : q ∈ localRim)
    (he : localCylinder t p = localCylinder t q) : p = q := by
  have hr := localCylinder_radii_eq t p q hp hq he
  rw [localCylinder_coordinates,localCylinder_coordinates,← hr.1,← hr.2] at he
  have hc1 : 0 < (t : ℝ)+(1-(t : ℝ))*coefficient 2 ‖p.1‖ ‖p.2‖ :=
    add_pos_of_pos_of_nonneg ht (mul_nonneg (sub_nonneg.mpr t.2.2) (coefficient_nonneg _ _ _))
  have hc2 : 0 < (t : ℝ)+(1-(t : ℝ))*coefficient 2 ‖p.2‖ ‖p.1‖ :=
    add_pos_of_pos_of_nonneg ht (mul_nonneg (sub_nonneg.mpr t.2.2) (coefficient_nonneg _ _ _))
  exact Prod.ext (smul_right_injective (M := Plane) hc1.ne' (congrArg Prod.fst he))
    (smul_right_injective (M := Plane) hc2.ne' (congrArg Prod.snd he))

end Poincare4D.BlockSpineConstruction
