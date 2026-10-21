import SmoothSphereNetwork
import EndpointNetworkLemmas
import FiniteMatchingRepresentatives

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u v w

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (V : Type w) [TopologicalSpace V] [ChartedSpace H V]

/-- Two smooth regular extensions of the two arcs of a genuine clean pair.
No claim of a smooth closed curve at its two sheet-switching corners is made. -/
structure SmoothCleanArcPair where
  pair : CleanArcPair V
  leftExtension : ℝ → V
  rightExtension : ℝ → V
  left_smooth : ContMDiff 𝓘(ℝ,ℝ) J ∞ leftExtension
  right_smooth : ContMDiff 𝓘(ℝ,ℝ) J ∞ rightExtension
  left_regular : ∀ t∈Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) J leftExtension t)
  right_regular : ∀ t∈Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) J rightExtension t)
  left_agrees : ∀ t : unitInterval, pair.left t=leftExtension (t:ℝ)
  right_agrees : ∀ t : unitInterval, pair.right t=rightExtension (t:ℝ)

/-- CP3 original smooth injective immersions, actual full intersection and
one smooth regular clean boundary per matching orbit. Boundary disjointness
is output, with no disk/nullhomotopy/framing producer hidden in the input. -/
def smoothOriginalSheetsTarget [T2Space V] [IsManifold J ∞ V] : Prop :=
  ∀ f g : C(SphereTwo,V), Injective f → Injective g →
    ContMDiff (𝓡 2) J ∞ f → ContMDiff (𝓡 2) J ∞ g →
    (∀ x, Injective (mfderiv (𝓡 2) J f x)) →
    (∀ x, Injective (mfderiv (𝓡 2) J g x)) →
    (range f ∩ range g).Finite →
    ∀ mate : ↥(range f ∩ range g : Set V) → ↥(range f ∩ range g : Set V),
      Involutive mate → (∀ x, mate x≠x) →
      ∃ R : Set ↥(range f ∩ range g : Set V),
        (∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) ∧
        ∃ A : R → SmoothCleanArcPair J V,
          (∀ i, SphereSheetArcConclusion f g i.val.val (mate i.val).val (A i).pair) ∧
          Pairwise (fun i j => Disjoint
            (SimultaneousSphereArcs.boundaryTrace (A i).pair)
            (SimultaneousSphereArcs.boundaryTrace (A j).pair))

end Poincare4D.SmoothDisjointSphereArcs
