import UnitPolarTwistTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs

lemma scale_eq_affine (epsilon : ℝ) (q : Four) : centeredScale epsilon q=
    ActualNativeTwistFitting.affine (1/2) epsilon q := by
  rw [ActualNativeTwistFitting.affine_eq]
  rfl

lemma scale_smooth (epsilon : ℝ) : ContDiff ℝ ∞ (centeredScale epsilon) := by
  unfold centeredScale
  fun_prop

lemma scale_hasFDerivAt (epsilon : ℝ) (q : Four) :
    HasFDerivAt (centeredScale epsilon) (epsilon • ContinuousLinearMap.id ℝ Four) q := by
  exact (((hasFDerivAt_id (𝕜 := ℝ) q).sub_const ActualNativeTwistRoom.center).const_smul
    epsilon).const_add ActualNativeTwistRoom.center

lemma scale_injective {epsilon : ℝ} (he : 0<epsilon) : Injective (centeredScale epsilon) := by
  intro p q hpq
  rw [scale_eq_affine,scale_eq_affine] at hpq
  exact ActualNativeTwistFitting.affine_injective he hpq

lemma scale_baseline (epsilon : ℝ) (q : Plane) :
    centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)=
      ![1/2+epsilon*(q.1-1/2),0,epsilon*q.2,0] := by
  rw [scale_eq_affine,ActualNativeTwistFitting.affine_baseline]
  rfl

lemma scale_ray (epsilon u r : ℝ) : centeredScale epsilon ![u,r,0,0]=
    ![1/2+epsilon*(u-1/2),epsilon*r,0,0] := by
  rw [scale_eq_affine]
  ext i
  fin_cases i <;> simp [ActualNativeTwistFitting.affine]

lemma clock_cast (epsilon u : ℝ) :
    (((1/2+epsilon*(u-1/2) : ℝ) : ℂ)-1/2)=((epsilon*(u-1/2) : ℝ) : ℂ) := by
  push_cast
  ring

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma actual_baseline (E : PolarRoom cap c theta0 beta a U) (epsilon : ℝ) (q : Plane)
    (hs : centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)∈E.chart.source) :
    physicalBaseline E epsilon q=cap (unitSource theta0 epsilon q) := by
  rw [scale_baseline] at hs
  have h := E.baseline (1/2+epsilon*(q.1-1/2)) (epsilon*q.2) hs
  change E.chart (centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q))=_
  rw [scale_baseline]
  simpa only [unitSource,clock_cast] using h

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma actual_ray (E : PolarRoom cap c theta0 beta a U) (epsilon u r : ℝ)
    (hs : centeredScale epsilon ![u,r,0,0]∈E.chart.source) :
    E.chart (centeredScale epsilon ![u,r,0,0])=oldPrescribedRay c theta0 beta epsilon u r := by
  rw [scale_ray] at hs ⊢
  have h := E.prescribed_ray (1/2+epsilon*(u-1/2)) (epsilon*r) hs
  simpa only [oldPrescribedRay,unitSource,Prod.fst,Prod.snd,mul_zero,Complex.ofReal_zero,
    sub_zero,mul_one,clock_cast] using h

lemma unitSource_norm {epsilon : ℝ} (he : 0<epsilon) (heq : epsilon<1/4)
    (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    ‖unitSource theta0 epsilon q‖=1-epsilon*q.2 := by
  have hp : 0≤1-epsilon*q.2 := by
    have ht := mul_le_mul_of_nonneg_left hq.2.2 he.le
    nlinarith
  have hr : (1-((epsilon*q.2 : ℝ) : ℂ))=((1-epsilon*q.2 : ℝ) : ℂ) := by
    push_cast
    rfl
  unfold unitSource
  rw [norm_mul,norm_mul,Circle.norm_coe,Complex.norm_exp_I_mul_ofReal,one_mul,one_mul,hr]
  exact Complex.norm_of_nonneg hp

lemma unitSource_in_disk {epsilon : ℝ} (he : 0<epsilon) (heq : epsilon<1/4)
    (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    unitSource theta0 epsilon q∈closedBall (0 : ℂ) 1 := by
  apply mem_closedBall_zero_iff.mpr
  rw [unitSource_norm he heq q hq]
  have hp := mul_nonneg he.le hq.2.1
  linarith

lemma unitSource_interior {epsilon : ℝ} (he : 0<epsilon) (heq : epsilon<1/4)
    (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) (hv : 0<q.2) :
    unitSource theta0 epsilon q∈interior (closedBall (0 : ℂ) 1) := by
  rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ)≠0)]
  apply mem_ball_zero_iff.mpr
  rw [unitSource_norm he heq q hq]
  have hp := mul_pos he hv
  linarith

lemma unitSource_boundary {epsilon : ℝ} (he : 0<epsilon) (heq : epsilon<1/4)
    (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    unitSource theta0 epsilon q∈sphere (0 : ℂ) 1 ↔ q.2=0 := by
  rw [mem_sphere_zero_iff_norm,unitSource_norm he heq q hq]
  constructor
  · intro h
    have hp : epsilon*q.2=0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_left he.ne'
  · intro hv
    simp only [hv,mul_zero,sub_zero]
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.actual_ray
#print axioms Poincare4D.ActualUnitPolarTwistPatch.unitSource_boundary
