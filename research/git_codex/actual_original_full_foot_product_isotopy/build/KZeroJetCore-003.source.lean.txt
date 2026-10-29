import FootIsotopyTarget
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootProductIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualNativeNormalLinearization
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}


variable (E : FullFootNormalData F e N center r coordRadius right) (K : FootProductReparam E)

omit [T2Space X] in
lemma k_normal_formula (z : ℂ) (hz : z∈K.base) (w : ℂ) :
    kNormal K.K z w=(E.normal ⟨z,K.base_subset hz⟩).symm (centerNormal E w) := by
  change (fderiv ℝ K.K (z,0) (0,w)).2=_
  rw [K.zero_derivative z hz]
  change ((E.derivative ⟨z,K.base_subset hz⟩).symm (0,centerNormal E w)).2=_
  exact (E.inverse_eq ⟨z,K.base_subset hz⟩ (centerNormal E w)).symm

omit [T2Space X] in
lemma k_center_normal : kNormal K.K center=ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [k_normal_formula E K center (K.foot_inside (mem_closedBall_self E.room.radius_pos.le))]
  exact (centerNormal E).symm_apply_apply w

omit [T2Space X] in
lemma k_horizontal (z : ℂ) (hz : z∈K.base) (a : ℂ) :
    fderiv ℝ K.K (z,0) (a,0)=(a,0) := by
  have ht : ∀ z∈K.base,K.K (z,0)=nativeAxis 0 z := by
    intro z hz;simpa [nativeAxis] using K.zero z hz
  exact congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L a)
    (native_horizontal_jet K.base_open K.radius_pos K.smooth_K ht hz)

omit [T2Space X] in
lemma k_zero_invertible (z : ℂ) (hz : z∈K.base) : (fderiv ℝ K.K (z,0)).IsInvertible := by
  let A := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (centerNormal E)
  let L := A.trans (E.derivative ⟨z,K.base_subset hz⟩).symm
  refine ⟨L,?_⟩
  rw [K.zero_derivative z hz]
  rfl

omit [T2Space X] in
lemma k_derivative_smooth : ContDiffOn ℝ ∞ (fun z : ℂ => fderiv ℝ K.K (z,0)) K.base := by
  have hd := K.smooth_K.fderiv_of_isOpen (K.base_open.prod isOpen_ball) (m := ∞) (by simp)
  exact hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_ball_self K.radius_pos⟩)

omit [T2Space X] in
lemma k_normal_smooth : ContDiffOn ℝ ∞ (kNormal K.K) K.base :=
  contDiffOn_const.clm_comp ((k_derivative_smooth E K).clm_comp contDiffOn_const)

omit [T2Space X] in
lemma k_shear_smooth : ContDiffOn ℝ ∞ (kShear K.K) K.base :=
  contDiffOn_const.clm_comp ((k_derivative_smooth E K).clm_comp contDiffOn_const)

lemma gauge_time_bounds (t : ℝ) : 0≤gaugeTime t ∧ gaugeTime t≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma radial_source_ball {c : ℂ} {R : ℝ} {z : ℂ} (t : ℝ) (hz : z∈ball c R) :
    radialSource c t z∈ball c R := by
  rw [mem_ball,dist_eq_norm] at hz ⊢
  have he : radialSource c t z-c=gaugeTime t • (z-c) := by simp [radialSource]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (gauge_time_bounds t).1]
  exact (mul_le_of_le_one_left (norm_nonneg (z-c)) (gauge_time_bounds t).2).trans_lt hz

omit [T2Space X] in
theorem produce_k_zero_jet : Nonempty (KZeroJetData E K) := by
  obtain ⟨eps,heps,hroom⟩ := (isCompact_closedBall center r).exists_thickening_subset_open K.base_open K.foot_inside
  rw [_root_.thickening_closedBall heps E.room.radius_pos.le] at hroom
  exact ⟨{
    normal_formula := k_normal_formula E K
    center_normal := k_center_normal E K
    horizontal := k_horizontal E K
    invertible := k_zero_invertible E K
    normal_smooth := k_normal_smooth E K
    shear_smooth := k_shear_smooth E K
    expanded := eps+r
    expanded_gt := by linarith
    expanded_in := hroom
    radial_in := fun t z hz => radial_source_ball t hz }⟩

theorem kZeroJetTarget_holds : kZeroJetTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E K
  exact produce_k_zero_jet E K

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.kZeroJetTarget_holds
