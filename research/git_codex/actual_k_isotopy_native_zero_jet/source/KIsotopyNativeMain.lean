import KTriangularJetCore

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

lemma radialSource_late (t : ℝ) (ht : 1/2 ≤ t) (z : ℂ) :
    radialSource center t z = z := by
  rw [radialSource,gaugeTime_late ht,one_smul]
  abel

omit [T2Space X] in
lemma k_jet_path_late (t : ℝ) (ht : 1/2 ≤ t) (p : ℂ × ℂ) :
    kJetPath K.K center (t,p) = nativeLinear K.K 0 p := by
  apply Prod.ext <;>
    simp [kJetPath,gaugeTime_late ht,radialSource_late t ht,nativeLinear,nativeAxis,kShear,kNormal]

omit [T2Space X] in
lemma k_isotopy_late (t : ℝ) (ht : 1/2 ≤ t) (p : ℂ × ℂ) :
    kIsotopy K.K center (t,p) = nativeInterpolation K.K 0 (nonlinearTime t,p) := by
  change (1-nonlinearTime t) • kJetPath K.K center (t,p) + nonlinearTime t • K.K p = _
  rw [k_jet_path_late E K t ht p]
  rfl

omit [T2Space X] in
lemma k_isotopy_late_zero_jet (t : ℝ) (ht : 1/2 ≤ t)
    {z : ℂ} (hz : z ∈ ball center J.expanded) :
    fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) = fderiv ℝ K.K (z,0) := by
  have htrace : ∀ y∈K.base,K.K (y,0) = nativeAxis 0 y := by
    intro y hy
    simpa [nativeAxis] using K.zero y hy
  have hfun : (fun p => kIsotopy K.K center (t,p)) =
      (fun p => nativeInterpolation K.K 0 (nonlinearTime t,p)) :=
    funext (k_isotopy_late E K t ht)
  rw [hfun]
  exact native_interpolation_jet K.base_open K.radius_pos K.smooth_K htrace
    (nonlinearTime t) (J.expanded_in hz)

omit [T2Space X] in
lemma k_isotopy_zero_invertible (t : ℝ) {z : ℂ} (hz : z ∈ ball center J.expanded) :
    (fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0)).IsInvertible := by
  rcases le_total t (1/2) with ht | ht
  · rw [k_isotopy_early_zero_jet E K J t ht hz]
    exact triangularJet_invertible _ _ (k_radial_normal_invertible E K J t hz)
  · rw [k_isotopy_late_zero_jet E K J t ht hz]
    exact J.invertible z (J.expanded_in hz)

omit [T2Space X] in
theorem produce_k_isotopy_native_zero_jet : Nonempty (KIsotopyNativeZeroJet E K J) :=
  ⟨{
    joint_smooth := k_isotopy_joint_smooth E K J
    zero := fun t _ hz => k_isotopy_zero E K J t hz
    invertible := fun t _ hz => k_isotopy_zero_invertible E K J t hz
    horizontal := fun t _ hz a => k_isotopy_horizontal E K J t hz a
    start := k_isotopy_start E K J
    finish := k_isotopy_finish E K
  }⟩

theorem kIsotopyNativeZeroJetTarget_holds : kIsotopyNativeZeroJetTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E K J
  exact produce_k_isotopy_native_zero_jet E K J

omit [T2Space X] in
/-- An actual E/K consumer closes the real root zero-jet producer through the
literal native isotopy fields, without a free zero-jet premise. -/
theorem actual_k_isotopy_native_zero_jet :
    ∃ J : KZeroJetData E K, Nonempty (KIsotopyNativeZeroJet E K J) := by
  obtain ⟨J⟩ := produce_k_zero_jet E K
  exact ⟨J,produce_k_isotopy_native_zero_jet E K J⟩

end Poincare4D.ActualKIsotopyNativeZeroJet
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget_holds
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.actual_k_isotopy_native_zero_jet
