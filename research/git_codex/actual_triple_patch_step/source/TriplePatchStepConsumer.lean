import FixedTriplePatchStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTriplePatchStep
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
open ActualLocalTripleExclusion

theorem exact_expanded_fixed_triple_step_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (ρ η : ℂ → ℝ) (_hρ : ContDiff ℝ ∞ ρ) (_hη : ContDiff ℝ ∞ η)
    (_hρc : HasCompactSupport ρ) (_hηc : HasCompactSupport η)
    (_hbounds : ∀ z, ρ z∈Icc (0 : ℝ) 1 ∧ η z∈Icc (0 : ℝ) 1)
    (_hdisjoint : Disjoint (tsupport ρ) (tsupport η))
    (_hρs : tsupport ρ⊆d ⁻¹' e.source) (_hηs : tsupport η⊆d ⁻¹' e.source)
    (U : Set ℂ) (_hρU : tsupport ρ⊆U) (_hηU : tsupport η⊆U)
    (W : Set Triple) (_hW : IsOpen W)
    (_hchart : ∀ q∈W, d q.1∈e.source ∧ d q.2.1∈e.source ∧ d q.2.2∈e.source)
    (_hplateau : ∀ q∈W, ρ q.1=1 ∧ η q.1=0 ∧ ρ q.2.1=0 ∧ η q.2.1=1 ∧
      ρ q.2.2=0 ∧ η q.2.2=0)
    (L : Set Triple) (_hL : IsCompact L) (_hold : NoTriplesOn d L)
    (G : Set TripleParameters) (_hG : IsOpen G) (_h0G : (0 : TripleParameters)∈G)
    (ε : ℝ) (_hε : 0<ε),
    ∃ (p : TripleParameters) (β : ℂ → X), ‖p‖<ε ∧ p∈G ∧
      β=triplePatch e d ρ η p ∧ ContMDiff IPlane JFour ∞ β ∧
      RelativeReplacement d β U ∧ NoTriplesOn β (L∪W) :=
  fixedTriplePatchStepTarget_holds

#print axioms exact_expanded_fixed_triple_step_consumer
end Poincare4D.ActualTriplePatchStep
