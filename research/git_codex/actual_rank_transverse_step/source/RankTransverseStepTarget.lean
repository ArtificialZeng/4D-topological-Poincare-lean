import RelativePairCover
import LocalPairPerturbation
import ParametricRankStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRankTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
open ActualRelativePairCover ActualLocalPairTransversality

/-- Fixed-chart/fixed-bump actual Sard step. Raw rank, old transversality,
finite open source constraints and an arbitrary open gate are hypotheses;
no successful parameter ball, already regular perturbation or boundaryless
target is a hypothesis. The bump and chart are never reselected. -/
def rankTransverseStepTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Finite ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (ρ : ℂ → ℝ) (_hρ : ContMDiff IPlane 𝓘(ℝ) ∞ ρ)
    (_hcompact : HasCompactSupport ρ) (_hsupport : tsupport ρ⊆d ⁻¹' e.source)
    (_hbound : ∀ z, ‖ρ z‖≤1)
    (U : Set ℂ) (_hsuppU : tsupport ρ⊆U)
    (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (L V : Set (ℂ × ℂ)) (_hL : IsCompact L)
    (_hold : NativePairSurjectiveOn d L) (_hV : IsOpen V)
    (_hpairs : ∀ q∈V, d q.1∈e.source ∧ d q.2∈e.source)
    (b : Bool) (_hleft : ∀ q∈V, ρ (pairLeft b q)=1)
    (_hright : ∀ q∈V, ρ (pairRight b q)=0)
    (C : ι → Set ℂ) (O : ι → Set X)
    (_hC : ∀ j, IsCompact (C j)) (_hO : ∀ j, IsOpen (O j))
    (_hdCO : ∀ j, MapsTo d (C j) (O j))
    (G : Set Ambient) (_hG : IsOpen G) (_h0G : (0 : Ambient)∈G)
    (ε : ℝ) (_hε : 0<ε),
    ∃ (v : Ambient) (β : ℂ → X), ‖v‖<ε ∧ v∈G ∧
      β=e.patchMap d (fun z => e (d z)-ρ z • v) ∧
      ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ j, MapsTo β (C j) (O j)) ∧
      NativePairSurjectiveOn β (L∪V) ∧
      (∀ z, z∉tsupport ρ → β z=d z) ∧ RelativeReplacement d β U ∧
      ∀ z, d z∈e.source → β z∈e.source ∧
        e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε

end Poincare4D.ActualRankTransverseStep
