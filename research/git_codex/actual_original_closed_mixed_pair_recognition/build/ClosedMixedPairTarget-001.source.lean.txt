import OriginalFiniteMixedMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalClosedMixedPairs
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The two full closed model core disks, with their actual native source order. -/
def leftCore (r : ℝ) : Set Ambient := {z | z∈closedPolydisk r ∧ z.2=0}
def rightCore (r : ℝ) : Set Ambient := {z | z∈closedPolydisk r ∧ z.1=0}

/-- WHOLE-source setwise pair recognition, under the ACTUAL original chart.
The source preimage laws exclude all hidden branches in the physical cell.
This gives no prescribed oriented normal/Whitney framing. -/
structure ClosedMixedPairRecognition {f g : ℂ → X} {S K : Set ℂ}
    {x y : ℂ} {q : X} (P : IsolatedMixedPlumbing f g S K x y q) where
  toModel : {z : X // z∈mixedCell P} ≃ₜ
    {z : Ambient // z∈closedPolydisk P.plumbing.radius}
  toModel_apply : ∀ z, (toModel z).val=P.plumbing.normalForm.chart z.val
  left_source_preimage : S∩f ⁻¹' mixedCell P=closedBall x P.plumbing.radius
  right_source_preimage : K∩g ⁻¹' mixedCell P=closedBall y P.plumbing.radius
  left_model_image : P.plumbing.normalForm.chart '' (f '' S∩mixedCell P)=leftCore P.plumbing.radius
  right_model_image : P.plumbing.normalForm.chart '' (g '' K∩mixedCell P)=rightCore P.plumbing.radius
  common_image : (f '' S∩g '' K)∩mixedCell P={q}

/-- No successful pair homeomorphism, preimage identity, or framing is an input. -/
def closedMixedPairRecognitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (S K : Set ℂ) (x y : ℂ) (q : X)
    (P : IsolatedMixedPlumbing f g S K x y q), Nonempty (ClosedMixedPairRecognition P)

/-- Recognition for every cell of the SAME simultaneous family; do not
reselect its radii or neighborhoods and thereby lose simultaneous separation. -/
def finiteMixedPairRecognitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (S K : Set ℂ) (Q : FiniteMixedPlumbingFamily f g S K),
    ∀ p : MixedPairs f g S K, Nonempty (ClosedMixedPairRecognition (Q.localData p))

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixedPairRecognitionTarget
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.finiteMixedPairRecognitionTarget
