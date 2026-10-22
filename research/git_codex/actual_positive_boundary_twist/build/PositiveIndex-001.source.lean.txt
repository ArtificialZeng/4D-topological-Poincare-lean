import PositiveQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualPositiveBoundaryTwist
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality ActualNegativeLocalWinding

theorem positive_section_hasFDerivAt {τ : ℝ} (ht : flatTime τ=1/4) :
    HasFDerivAt sectionReadingPlus (J.comp (zeroDerivative τ)) (τ,1/4) :=
  J.hasFDerivAt.comp _ ((local_hasFDerivAt ht).congr_of_eventuallyEq (local_section_eq ht))
theorem positive_section_derivative {τ : ℝ} (ht : flatTime τ=1/4) (A B : ℝ) :
    fderiv ℝ sectionReadingPlus (τ,1/4) (A,B)=
      (2*Real.pi*deriv flatTime τ*A,Real.pi*deriv flatTime τ*A+2*B) := by
  rw [(positive_section_hasFDerivAt ht).fderiv]
  simp [zeroDerivative]; ring

theorem positive_section_bijective {τ : ℝ} (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    Bijective (fderiv ℝ sectionReadingPlus (τ,1/4)) := by
  have he : fderiv ℝ sectionReadingPlus (τ,1/4)=J.comp (fderiv ℝ sectionReading (τ,1/4)) := by
    rw [(positive_section_hasFDerivAt ht).fderiv,
      ((local_hasFDerivAt ht).congr_of_eventuallyEq (local_section_eq ht)).fderiv]
  rw [he]; exact J_bijective.comp (section_derivative_bijective ht hp)

theorem positive_orientation {τ : ℝ} (ht : flatTime τ=1/4) :
    Matrix.det (orientedMatrixPlus (τ,1/4))=1 := by
  have hs := crossing_trig ht
  unfold orientedMatrixPlus
  rw [Matrix.det_transpose]
  simp only [uColumn,vColumn,patch_fderiv]
  dsimp
  rw [amplitude_low (by norm_num : (1/4:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),hs.1,hs.2]
  norm_num [T,ClosedBoundaryTwistPatch.e2,ClosedBoundaryTwistPatch.e3,Matrix.det_succ_row_zero,Fin.sum_univ_succ]

theorem positive_determinant (τ : ℝ) :
    Matrix.det (!![2*Real.pi*deriv flatTime τ,0;Real.pi*deriv flatTime τ,2]) =
      4*Real.pi*deriv flatTime τ := by rw [Matrix.det_fin_two]; dsimp; ring

theorem positive_joint_smooth :
    ContDiffOn ℝ ∞ (fun z : Plane × Four => readingPlus z.1 z.2) {z | aCoeff z.1≠0} := by
  have hpre : ContDiff ℝ ∞ (fun z : Plane × Four => (z.1,T z.2)) := by fun_prop
  have h := joint_reading_smooth.comp hpre.contDiffOn
    (show MapsTo (fun z : Plane × Four => (z.1,T z.2)) {z | aCoeff z.1≠0} {z | aCoeff z.1≠0} from fun _ h=>h)
  exact C.contDiff.comp_contDiffOn h

theorem complexify_J (p : Plane) : complexify (J p)=(starRingEnd ℂ) (complexify p) := by
  apply Complex.ext <;> simp [complexify,Complex.equivRealProdCLM_symm_apply]

theorem positive_circle {τ : ℝ} (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) : positiveCircleAt τ := by
  obtain ⟨_,_,ε,he,hh⟩ := negativePatchCircleTarget_holds τ h0 h1 ht hp
  refine ⟨ε,he,?_⟩
  intro r hr hre
  obtain ⟨hd,c,hval,hw⟩ := hh r hr hre
  refine ⟨hd,conjugateLoop c,?_,?_⟩
  · intro z
    change (starRingEnd ℂ) (c z).val=_
    rw [hval z,readingPlus_e1]
    exact (complexify_J _).symm
  · rw [integerWinding_conjugateLoop,hw]; norm_num
end Poincare4D.ActualPositiveBoundaryTwist
