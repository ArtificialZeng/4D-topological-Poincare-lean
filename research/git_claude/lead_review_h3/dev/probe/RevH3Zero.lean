import H3TargetR2
open Poincare4D Set
open scoped Manifold ContDiff
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
  (R : OriginalCountableMorseDecomposition.OriginalRealization U)
#check @CappedBoundary.cappedChartedSpace
noncomputable def zeroFlow : ThreadingContract.LocalMorseFlow R where
  height := fun _ => 0
  field := fun _ => 0
  map := fun _ w => w
  domain := univ
  domain_open := isOpen_univ
  continuous := continuous_snd.continuousOn
  zero := fun _ _ => rfl
  add := fun _ _ _ _ _ _ => rfl
  integral := fun w => by
    letI := @CappedBoundary.cappedChartedSpace Euclidean4 _ P _ _ U
    exact (isMIntegralCurve_const (I := NativeComparisonTransport.nativeModel) (M := ↥(ThreadingContract.RealW U)) (x := w) (v := fun _ => 0) rfl).isMIntegralCurveOn _
