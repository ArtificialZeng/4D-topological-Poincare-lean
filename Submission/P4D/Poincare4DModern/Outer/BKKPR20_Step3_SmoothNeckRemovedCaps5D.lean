import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckSourceBounds5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapInverse5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Source core bounds at the original neck bands, and the exact excluded
caps in the original spheres. In particular the enlarged blend cylinder
is not used to bound a source core collision: its actual core horizontal
radius is at most 7/4. -/

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

theorem neckModelMapZ_core_radius {c ε : ℝ} (hc : c=1/2 ∨ c= -1/2)
    (w : SphereS2) (hw : |w.1 2-c|≤1/8) :
    let z := neckModelMapZ c ε (w.1,0)
    z 2 = 0 ∧ |z 3|≤1 ∧ ‖(euc4ToEuc2Prod z).1‖≤7/4 := by
  intro z
  let s := 2*(w.1 2-c)
  let ρ := Real.sqrt (w.1 0^2+w.1 1^2)
  have hs : |s|≤1/4 := by
    dsimp [s];rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  have hwsq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hwlat : |w.1 2|<1 := by
    have h := abs_le.mp hw
    rcases hc with h0|h0 <;> rw [h0] at h <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by
    nlinarith [hwsq,mul_pos (show 0<1-w.1 2 by linarith [(abs_lt.mp hwlat).2])
      (show 0<1+w.1 2 by linarith [(abs_lt.mp hwlat).1])])
  have hρsq : ρ^2 = w.1 0^2+w.1 1^2 := Real.sq_sqrt (by positivity)
  have hR : neckR s≤7/4 := by
    unfold neckR
    nlinarith [sq_abs s,abs_nonneg s]
  have hu : ‖(WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)‖=1 := by
    have hh : ‖(WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)‖^2=1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
      field_simp [hρ.ne']; nlinarith [hρsq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)]
  have hnorm : ‖(euc4ToEuc2Prod z).1‖=neckR s := by
    have hxy : (euc4ToEuc2Prod z).1 = neckR s • (WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2) := by
      ext i;fin_cases i <;> simp [z,s,ρ,neckModelMapZ,euc4ToEuc2Prod]
    rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [neckR_ge s] : 0<neckR s),hu,mul_one]
  refine ⟨?_,?_,hnorm ▸ hR⟩
  · simp [z,neckModelMapZ]
  · have hh : z 3=neckH s := by simp [z,s,neckModelMapZ]
    rw [hh]
    apply abs_le.mpr
    unfold neckH
    constructor <;> linarith [Real.smoothTransition.nonneg (4*(1/8-s)),Real.smoothTransition.le_one (4*(1/8-s))]

private lemma neckRemoved_sq {u : Euc 2} (hu : ‖u‖≤7/4) :
    u 0^2+u 1^2≤(7/4:ℝ)^2 := by
  have h : ‖u‖^2≤(7/4:ℝ)^2 := by nlinarith [norm_nonneg u]
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs,sq_abs] using h

/-- South cap covered by the neck lies entirely in the removed G cap. -/
theorem smoothSouthCapDisk_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    (smoothSouthCapDisk u) 2≤ -1/4 := by
  let t := u 0^2+u 1^2
  have ht : t ∈ Icc (0:ℝ) 9 := ⟨by dsimp [t]; positivity,(neckRemoved_sq hu).trans (by norm_num)⟩
  have hM : StrictMonoOn smoothSouthCapLat (Ico (0:ℝ) 9) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro x hx
      exact (contDiffAt_smoothSouthCapLat hx.2).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0:ℝ) 9 := interior_subset hx
      exact deriv_smoothSouthCapLat_pos hx'.1 hx'.2
  have h49 : smoothSouthCapLat ((7/4:ℝ)^2)=-1/4 := by
    rw [smoothSouthCapLat_of_ge (by norm_num),Real.sqrt_sq (by norm_num)]
    norm_num
  change smoothSouthCapLat t≤ -1/4
  rw [← h49]
  exact hM.monotoneOn ⟨ht.1,(neckRemoved_sq hu).trans_lt (by norm_num)⟩ (by constructor <;> norm_num) (neckRemoved_sq hu)

/-- Northern cap covered by the neck lies in the removed L polar cap. -/
theorem smoothNorthCapDiskL_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    3/4≤(smoothNorthCapDiskL u) 2 := by
  let t := u 0^2+u 1^2
  have ht : t ∈ Ico (0:ℝ) 9 := ⟨by dsimp [t]; positivity,(neckRemoved_sq hu).trans_lt (by norm_num)⟩
  have hM : StrictAntiOn smoothNorthCapLatL (Ico (0:ℝ) 9) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    · intro x hx
      exact (contDiffAt_smoothNorthCapLatL hx.2).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0:ℝ) 9 := interior_subset hx
      exact deriv_smoothNorthCapLatL_neg hx'.1 hx'.2
  have h49 : smoothNorthCapLatL ((7/4:ℝ)^2)=3/4 := by
    rw [smoothNorthCapLatL_of_ge (by norm_num),Real.sqrt_sq (by norm_num)]
    norm_num
  change 3/4≤smoothNorthCapLatL t
  rw [← h49]
  exact hM.antitoneOn ht (by constructor <;> norm_num) (neckRemoved_sq hu)

theorem smoothSouthCapDiskL_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    (smoothSouthCapDiskL u) 2≤ -3/4 := by
  have h := smoothNorthCapDiskL_removed_zone hu
  change -(smoothNorthCapDiskL u) 2 ≤ _
  linarith

#print axioms neckModelMapZ_core_radius
#print axioms smoothSouthCapDisk_removed_zone
#print axioms smoothNorthCapDiskL_removed_zone
#print axioms smoothSouthCapDiskL_removed_zone
end Poincare4DModern.Outer
