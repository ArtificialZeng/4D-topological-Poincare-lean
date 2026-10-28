import OriginalIsolatedMixedMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal actual mixed source pairs, preserving BOTH original source labels. -/
abbrev MixedPairs (f g : ℂ → X) (S K : Set ℂ) :=
  {p : ℂ × ℂ // p.1∈S ∧ p.2∈K ∧ f p.1=g p.2}

/-- BOTH inverse/swap parametrizations of the actual CLOSED plumbing cell. -/
def mixedCell {f g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g S K x y q) : Set X :=
  (H0 P.plumbing.normalForm '' closedPolydisk P.plumbing.radius) ∪
  (H1 P.plumbing.normalForm '' closedPolydisk P.plumbing.radius)

/-- ACTUAL simultaneous finite plumbing with full closed target and source
separation, not merely a family of charts at distinct center points. -/
structure FiniteMixedPlumbingFamily (f g : ℂ → X) (S K : Set ℂ) where
  finite_pairs : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ f p.1=g p.2}.Finite
  physical_image_injective : Injective (fun p : MixedPairs f g S K => f p.val.1)
  localData : ∀ p : MixedPairs f g S K,
    IsolatedMixedPlumbing f g S K p.val.1 p.val.2 (f p.val.1)
  neighborhoods_disjoint : Pairwise (fun p p' =>
    Disjoint (localData p).neighborhood (localData p').neighborhood)
  cells_disjoint : Pairwise (fun p p' => Disjoint (mixedCell (localData p)) (mixedCell (localData p')))
  left_source_disjoint : Pairwise (fun p p' =>
    Disjoint (closedBall p.val.1 (localData p).plumbing.radius)
      (closedBall p'.val.1 (localData p').plumbing.radius))
  right_source_disjoint : Pairwise (fun p p' =>
    Disjoint (closedBall p.val.2 (localData p).plumbing.radius)
      (closedBall p'.val.2 (localData p').plumbing.radius))
  compact_support : IsCompact (⋃ p : MixedPairs f g S K, mixedCell (localData p))

/-- Actually shrink an existing physical plumbing, keeping the SAME normal
form and genuine subcells while entering a caller's open neighborhood. -/
def mixedPlumbingShrinkTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ContMDiff IPlane JFour ∞ g →
    ∀ (S K : Set ℂ) (x y : ℂ) (q : X)
      (P : IsolatedMixedPlumbing f g S K x y q) (U : Set X), IsOpen U → q∈U →
    ∃ P' : IsolatedMixedPlumbing f g S K x y q,
      P'.plumbing.normalForm=P.plumbing.normalForm ∧
      P'.plumbing.radius<P.plumbing.radius ∧
      P'.neighborhood⊆P.neighborhood∩U ∧ mixedCell P'⊆mixedCell P

/-- Finite actual source-pair adapter. Original consumer must SUPPLY all its
finite/injective/pointwise inputs from the actual preceding original theorem.
No successful disjoint family is an input; the empty pair set is included. -/
def finiteMixedPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ContMDiff IPlane JFour ∞ g →
    ∀ (S K : Set ℂ),
    {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ f p.1=g p.2}.Finite →
    Injective (fun p : MixedPairs f g S K => f p.val.1) →
    (∀ p : MixedPairs f g S K, Nonempty (IsolatedMixedPlumbing f g S K p.val.1 p.val.2 (f p.val.1))) →
    Nonempty (FiniteMixedPlumbingFamily f g S K)

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedPlumbingShrinkTarget
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget
