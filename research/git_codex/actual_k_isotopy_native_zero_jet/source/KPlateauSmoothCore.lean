import KIsotopyNativeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKIsotopyNativeZeroJet
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy ActualNativeNormalLinearization
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
variable (E : FullFootNormalData F e N center r coordRadius right)
  (K : FootProductReparam E) (J : KZeroJetData E K)

lemma gaugeTime_smooth : ContDiff ℝ ∞ gaugeTime :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

lemma nonlinearTime_smooth : ContDiff ℝ ∞ nonlinearTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma gaugeTime_late {t : ℝ} (ht : 1/2 ≤ t) : gaugeTime t = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma nonlinearTime_early {t : ℝ} (ht : t ≤ 1/2) : nonlinearTime t = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma radialSource_smooth (c : ℂ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℂ => radialSource c q.1 q.2) :=
  contDiff_const.add ((gaugeTime_smooth.comp contDiff_fst).smul
    (contDiff_snd.sub contDiff_const))

omit [T2Space X] in
lemma k_jet_path_joint_smooth : ContDiffOn ℝ ∞ (kJetPath K.K center)
    (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) := by
  have hshear : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => kShear K.K q.2.1)
      (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) :=
    J.shear_smooth.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      (fun _ hq => J.expanded_in hq.2.1)
  have hrad : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => radialSource center q.1 q.2.1) :=
    (radialSource_smooth center).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hnormal : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) =>
      kNormal K.K (radialSource center q.1 q.2.1))
      (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) :=
    J.normal_smooth.comp hrad.contDiffOn
      (fun q hq => J.expanded_in (J.radial_in q.1 q.2.1 hq.2.1))
  exact ((contDiff_fst.comp contDiff_snd).contDiffOn.add
      ((gaugeTime_smooth.comp contDiff_fst).contDiffOn.smul
        (hshear.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))).prodMk
    (hnormal.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn)

omit [T2Space X] in
lemma k_isotopy_joint_smooth : ContDiffOn ℝ ∞ (kIsotopy K.K center)
    (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) := by
  have hK : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => K.K q.2)
      (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) :=
    K.smooth_K.comp contDiff_snd.contDiffOn (fun _ hq => ⟨J.expanded_in hq.2.1,hq.2.2⟩)
  have hn := (nonlinearTime_smooth.comp contDiff_fst).contDiffOn
    (s := univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius))
  exact ((contDiffOn_const.sub hn).smul (k_jet_path_joint_smooth E K J)).add (hn.smul hK)

omit [T2Space X] in
lemma k_isotopy_zero (t : ℝ) {z : ℂ} (hz : z ∈ ball center J.expanded) :
    kIsotopy K.K center (t,(z,0)) = (z,0) := by
  have hk := K.zero z (J.expanded_in hz)
  simp only [kIsotopy,kJetPath,map_zero,smul_zero,add_zero,hk]
  module

include J in
omit [T2Space X] in
lemma k_isotopy_start (p : ℂ × ℂ) : kIsotopy K.K center (0,p) = p := by
  have hgt : gaugeTime 0 = 0 := by simp [gaugeTime]
  have hnt : nonlinearTime 0 = 0 := nonlinearTime_early (by norm_num)
  simp [kIsotopy,kJetPath,radialSource,hgt,hnt,J.center_normal]

omit [T2Space X] in
lemma k_isotopy_finish (p : ℂ × ℂ) : kIsotopy K.K center (1,p) = K.K p := by
  have hnt : nonlinearTime 1 = 1 := by
    apply Real.smoothTransition.one_of_one_le
    norm_num
  simp [kIsotopy,hnt]

omit [T2Space X] in
lemma k_isotopy_slice_smooth (t : ℝ) : ContDiffOn ℝ ∞
    (fun p => kIsotopy K.K center (t,p))
    (ball center J.expanded ×ˢ ball (0:ℂ) K.radius) :=
  (k_isotopy_joint_smooth E K J).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hp => ⟨mem_univ _,hp⟩)

omit [T2Space X] in
lemma k_isotopy_horizontal (t : ℝ) {z : ℂ} (hz : z ∈ ball center J.expanded) (a : ℂ) :
    fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) (a,0) = (a,0) := by
  have htrace : ∀ z ∈ ball center J.expanded,
      kIsotopy K.K center (t,(z,0)) = nativeAxis 0 z := by
    intro z hz
    simpa [nativeAxis] using k_isotopy_zero E K J t hz
  have hh := native_horizontal_jet isOpen_ball K.radius_pos (k_isotopy_slice_smooth E K J t) htrace hz
  exact congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L a) hh

end Poincare4D.ActualKIsotopyNativeZeroJet
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_joint_smooth
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_horizontal
