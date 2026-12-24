import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapInverse5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Fixed old endpoint-coordinate patches. These are selected before the
neck scale and have compact complement in the old sphere. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

private lemma capPatch_sphere_sq (w : SphereS2) :
    w.1 0^2+w.1 1^2+w.1 2^2=1 := by
  have h := congrArg (fun t : ℝ=>t^2) (mem_sphere_zero_iff_norm.mp w.2)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs,sq_abs] using h

/-- A fixed spherical south-cap latitude patch lies in any prescribed
positive doubled-stereographic coordinate ball. -/
theorem exists_neckSouthStereo_patch {a : ℝ} (ha : 0<a) :
    ∃ η>0, η≤1/4 ∧ ∀ w : SphereS2, w.1 2< -1+η →
      ‖neckSouthStereo w.1‖<a ∧ neckSouthStereoInv (neckSouthStereo w.1)=w.1 := by
  let η := min (1/4:ℝ) (a^2/8)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hηle : η≤1/4 := min_le_left _ _
  have hηa : η≤a^2/8 := min_le_right _ _
  refine ⟨η,hη,hηle,fun w hw => ?_⟩
  have hsq := capPatch_sphere_sq w
  have hzabs : |w.1 2|≤1 := by
    simpa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le w.1 (2:Fin 3)
  have hzlo : -1≤w.1 2 := (abs_le.mp hzabs).1
  have hzhi : w.1 2<1 := by linarith
  have hd : 0<1-w.1 2 := by linarith
  have hden : 1≤1-w.1 2 := by linarith
  have hn : ‖neckSouthStereo w.1‖^2 = 4*(1+w.1 2)/(1-w.1 2) := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [neckSouthStereo,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
    field_simp [hd.ne']
    nlinarith
  have hh : 4*(1+w.1 2)/(1-w.1 2)≤4*(1+w.1 2) := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0≤1+w.1 2 by linarith) (show 0≤(1-w.1 2)-1 by linarith)]
  refine ⟨?_,neckSouthStereoInv_roundtrip w hzhi⟩
  have hb : ‖neckSouthStereo w.1‖^2<a^2 := by rw [hn]; linarith [sq_pos_of_pos ha]
  nlinarith [norm_nonneg (neckSouthStereo w.1)]

/-- Fixed north and south latitude patches lie inside any desired gnomonic
coordinate ball; all their complements are closed latitude conditions. -/
theorem exists_neckGnomonic_patch {a : ℝ} (ha : 0<a) :
    ∃ η>0, η≤1/4 ∧
      (∀ w : SphereS2, 1-η<w.1 2 →
        ‖neckPolarGnomonic w.1‖<a ∧ neckGnomonicInv 1 (neckPolarGnomonic w.1)=w.1) ∧
      (∀ w : SphereS2, w.1 2< -1+η →
        ‖neckPolarGnomonic w.1‖<a ∧ neckGnomonicInv (-1) (neckPolarGnomonic w.1)=w.1) := by
  let η := min (1/4:ℝ) (a^2/16)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hηle : η≤1/4 := min_le_left _ _
  have hηa : η≤a^2/16 := min_le_right _ _
  have hbound (w : SphereS2) (hw : 1-η < |w.1 2|) : ‖neckPolarGnomonic w.1‖<a := by
    have hsq := capPatch_sphere_sq w
    have hz : |w.1 2|≤1 := by
      simpa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le w.1 (2:Fin 3)
    have hzpos : 0 < |w.1 2| := by linarith
    have hzsq : (w.1 2)^2=|w.1 2|^2 := (sq_abs _).symm
    have hzden : (1/4:ℝ)≤|w.1 2|^2 := by nlinarith [sq_nonneg (|w.1 2|-1/2)]
    have hn : ‖neckPolarGnomonic w.1‖^2 = (1-|w.1 2|^2)/|w.1 2|^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [neckPolarGnomonic,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
      rw [div_pow,div_pow,← add_div]
      rw [sq_abs]
      congr 1
      linarith [hsq]
    have hnum : 0≤1 - |w.1 2|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0≤1+|w.1 2| by positivity)]
    have hfrac : (1-|w.1 2|^2)/|w.1 2|^2≤4*(1-|w.1 2|^2) := by
      apply (div_le_iff₀ (sq_pos_of_pos hzpos)).mpr
      nlinarith [mul_nonneg hnum (show 0≤4*|w.1 2|^2-1 by linarith)]
    have hnumsmall : 1-|w.1 2|^2≤2*η := by
      nlinarith [sq_nonneg (1-|w.1 2|)]
    have hb : ‖neckPolarGnomonic w.1‖^2<a^2 := by
      rw [hn]; linarith [sq_pos_of_pos ha]
    nlinarith [norm_nonneg (neckPolarGnomonic w.1)]
  refine ⟨η,hη,hηle,?_,?_⟩
  · intro w hw
    have hp : 0<w.1 2 := by linarith
    exact ⟨hbound w (by rwa [abs_of_pos hp]),neckGnomonicInv_roundtrip_north w hp⟩
  · intro w hw
    have hp : w.1 2<0 := by linarith
    exact ⟨hbound w (by rw [abs_of_neg hp]; linarith),neckGnomonicInv_roundtrip_south w hp⟩

#print axioms exists_neckSouthStereo_patch
#print axioms exists_neckGnomonic_patch
end Poincare4DModern.Outer
