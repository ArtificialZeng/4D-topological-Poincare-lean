import FixedSheetFiniteCoverConsumer
import FixedTriplePatchStep
import FiniteTripleExclusionFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualLocalTripleExclusion
open ActualFiniteTripleExclusion FiniteNativePatchFamily

abbrev MixedTriple := ℂ × ℂ × CellBoundary 3
abbrev MixedTripleVector := ℂ × ℂ × EuclideanSpace ℝ (Fin 2)
abbrev MixedTripleModel := IPlane.prod (IPlane.prod SphereModel)

def NoMixedTriplesOn {X : Type} (d : ℂ → X) (g : CellBoundary 3 → X)
    (L : Set MixedTriple) : Prop :=
  ∀ q∈L, ¬(d q.1=d q.2.1 ∧ d q.1=g q.2.2)

def mixedTriples {X : Type} (d : ℂ → X) (g : CellBoundary 3 → X)
    (S : Set ℂ) : Set MixedTriple :=
  {q | q.1∈S ∧ q.2.1∈S ∧ q.1≠q.2.1 ∧ d q.1=d q.2.1 ∧ d q.1=g q.2.2}

/-- Exact finite successor, not claimed proved by the local Sard leaf below.
Movability concerns actual OLD mixed triples, not successful final avoidance.
The separate compact C records where mixed transversality is already meaningful;
in the original application the prescribed boundary is not mixed transverse. -/
def fixedSheetMixedTripleExclusionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C U : Set ℂ), IsCompact S → IsCompact C → C⊆S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    selfTriples d S=∅ → NativeMixedSurjectiveOn d g (C ×ˢ univ) →
    (∀ q∈mixedTriples d g S, q.1∈U ∧ q.2.1∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧
      RelativeReplacement d β U ∧ selfTriples β S=∅ ∧
      NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧ mixedTriples β g S=∅

/-- Fixed genuine two-bump local step. The sphere map is unchanged. The
source chart is only a chart on the actual six-dimensional mixed source;
neither a regular value nor a successful mixed-triple-free patch is input. -/
def fixedMixedTriplePatchTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedTripleModel 𝓘(ℝ,MixedTripleVector)
      MixedTriple MixedTripleVector ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (ρ η : ℂ → ℝ), ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ η →
    HasCompactSupport ρ → HasCompactSupport η →
    (∀ z, ρ z∈Icc (0:ℝ) 1 ∧ η z∈Icc (0:ℝ) 1) →
    Disjoint (tsupport ρ) (tsupport η) →
    tsupport ρ⊆d ⁻¹' e.source → tsupport η⊆d ⁻¹' e.source →
    ∀ U : Set ℂ, tsupport ρ⊆U → tsupport η⊆U →
    ∀ W : Set MixedTriple, IsOpen W →
    (∀ q∈W, d q.1∈e.source ∧ d q.2.1∈e.source ∧ g q.2.2∈e.source) →
    (∀ q∈W, ρ q.1=1 ∧ η q.1=0 ∧ ρ q.2.1=0 ∧ η q.2.1=1) →
    ∀ L : Set MixedTriple, IsCompact L → NoMixedTriplesOn d g L →
    ∀ G : Set TripleParameters, IsOpen G → (0:TripleParameters)∈G →
    ∀ ε : ℝ, 0<ε →
    ∃ (p : TripleParameters) (β : ℂ → X), ‖p‖<ε ∧ p∈G ∧
      β=triplePatch e d ρ η p ∧ ContMDiff IPlane JFour ∞ β ∧
      RelativeReplacement d β U ∧ NoMixedTriplesOn β g (L∪(W∩a.source))

end Poincare4D.ActualMixedTripleExclusion
