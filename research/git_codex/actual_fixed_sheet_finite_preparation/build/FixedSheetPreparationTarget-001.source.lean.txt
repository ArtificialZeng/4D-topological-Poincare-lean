import FixedSheetFiniteCoverConsumer
import TripleMasterBall
import MasterRelativeReplacement

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFinitePreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- A genuine finite mixed-position preparation on a compact residual C.
The original second sheet is fixed, the replacement is relative to U, and the
old native rank/interiority/self transversality on S are retained. The final
mixed-pair finiteness and complementary tangent planes are outputs. This does
not assert exclusion of mixed triples or construct the entire protected disk. -/
def fixedSheetPreparationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C U : Set ℂ), IsCompact S → IsCompact C → C⊆S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    (∀ q∈originalMixedCoincidences d g C, q.1∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧
      RelativeReplacement d β U ∧
      NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧
      {q : MixedSpace | q.1∈C ∧ β q.1=g q.2}.Finite ∧
      (∀ q∈C ×ˢ (univ : Set (CellBoundary 3)), ∀ h : g q.2=β q.1,
        IsCompl (mfderiv IPlane JFour β q.1).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv SphereModel JFour g q.2)).range)) ∧
      ∃ ε>0, ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y

end Poincare4D.ActualFixedSheetFinitePreparation
