import SourceTimeJetMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualZeroFixedSourceTimeJet
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  {E : FullFootNormalData F e N center r coordRadius right}
  {K : FootProductReparam E} {V : Set (ℂ × ℂ)}
variable (P : FootProductIsotopy E K V) (kappa : ℝ × ℂ → ℝ)

omit [T2Space X] in
/-- Specialization uses the actual OPEN P.time and SAME literal K isotopy.
The source-time function is an input; no global cutoff is constructed. -/
theorem foot_source_time_zero_jet
    (hk : ContDiffOn ℝ ∞ kappa (univ ×ˢ P.base))
    (hmap : MapsTo kappa (univ ×ˢ P.base) P.time) :
    Nonempty (SourceTimeZeroJet (kIsotopy K.K center) kappa P.time P.base P.radius) :=
  sourceTimeZeroJetTarget_holds P.time P.base P.radius (kIsotopy K.K center) kappa
    P.time_open P.base_open P.radius_pos P.joint_smooth P.zero hk hmap

omit [T2Space X] in
theorem foot_source_time_zero_invertible
    (hk : ContDiffOn ℝ ∞ kappa (univ ×ˢ P.base))
    (hmap : MapsTo kappa (univ ×ˢ P.base) P.time) :
    ∀ (s : ℝ), ∀ z ∈ P.base,
      (fderiv ℝ (fun p => sourceTimeSubstitution (kIsotopy K.K center) kappa (s,p)) (z,0)).IsInvertible := by
  obtain ⟨Z⟩ := foot_source_time_zero_jet P kappa hk hmap
  exact Z.derivative_invertible
    (fun t ht z hz => P.invertible t ht (z,0) ⟨hz,mem_ball_self P.radius_pos⟩)

omit [T2Space X] in
theorem foot_source_time_horizontal
    (hk : ContDiffOn ℝ ∞ kappa (univ ×ˢ P.base))
    (hmap : MapsTo kappa (univ ×ˢ P.base) P.time) :
    ∀ (s : ℝ), ∀ z ∈ P.base, ∀ a : ℂ,
      fderiv ℝ (fun p => sourceTimeSubstitution (kIsotopy K.K center) kappa (s,p)) (z,0) (a,0) = (a,0) := by
  obtain ⟨Z⟩ := foot_source_time_zero_jet P kappa hk hmap
  exact Z.horizontal P.horizontal

end Poincare4D.ActualZeroFixedSourceTimeJet
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.foot_source_time_zero_invertible
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.foot_source_time_horizontal
