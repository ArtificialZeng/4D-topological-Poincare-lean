import OriginalBoundaryCleanForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalInteriorSelfPlumbing ActualOriginalBoundarySelfCleaning
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual physical double images, so exchanging source order never doubles
an index. An empty self-image set is permitted. -/
abbrev SelfCenters (f : ℂ → X) (S : Set ℂ) := {q : X // q∈doublePointImages f S}

def selfCell {f : ℂ → X} {S : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedSelfPlumbing f S x y q) : Set X := mixedCell P.localData

def selfFootprints {f : ℂ → X} {S : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedSelfPlumbing f S x y q) : Set ℂ :=
  closedBall x P.localData.plumbing.radius∪closedBall y P.localData.plumbing.radius

/-- SAME existing mixed Q, unchanged original maps; simultaneous actual SELF
models indexed by physical images. Full closed cells and BOTH-footprint unions
are separated, and neighborhoods avoid the entire old mixed compact support. -/
structure FiniteSelfPlumbingFamily (f g : ℂ → X) (S K : Set ℂ)
    (Q : FiniteMixedPlumbingFamily f g S K) where
  finite_images : (doublePointImages f S).Finite
  leftPoint : SelfCenters f S → ℂ
  rightPoint : SelfCenters f S → ℂ
  left_mem : ∀ q, leftPoint q∈S
  right_mem : ∀ q, rightPoint q∈S
  source_distinct : ∀ q, leftPoint q≠rightPoint q
  left_value : ∀ q, f (leftPoint q)=q.val
  right_value : ∀ q, f (rightPoint q)=q.val
  all_preimages : ∀ q, ∀ z∈S, f z=q.val → z=leftPoint q ∨ z=rightPoint q
  localData : ∀ q, IsolatedSelfPlumbing f S (leftPoint q) (rightPoint q) q.val
  neighborhoods_disjoint : Pairwise (fun q q' =>
    Disjoint (localData q).localData.neighborhood (localData q').localData.neighborhood)
  cells_disjoint : Pairwise (fun q q' => Disjoint (selfCell (localData q)) (selfCell (localData q')))
  source_unions_disjoint : Pairwise (fun q q' =>
    Disjoint (selfFootprints (localData q)) (selfFootprints (localData q')))
  avoids_existing_mixed : ∀ q, Disjoint (localData q).localData.neighborhood
    (⋃ p : MixedPairs f g S K, mixedCell (Q.localData p))
  compact_support : IsCompact (⋃ q : SelfCenters f S, selfCell (localData q))

/-- Shrink an actual SELF model, preserving its two source branches and native
normal form, whole-source UNION laws and recognition, not just pointwise charts. -/
def selfPlumbingShrinkTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X), ContMDiff IPlane JFour ∞ f → ∀ (S : Set ℂ) (x y : ℂ) (q : X)
      (P : IsolatedSelfPlumbing f S x y q) (U : Set X), IsOpen U → q∈U →
    ∃ P' : IsolatedSelfPlumbing f S x y q,
      P'.leftSource=P.leftSource ∧ P'.rightSource=P.rightSource ∧
      P'.localData.plumbing.normalForm=P.localData.plumbing.normalForm ∧
      P'.localData.plumbing.radius<P.localData.plumbing.radius ∧
      P'.localData.neighborhood⊆P.localData.neighborhood∩U ∧ selfCell P'⊆selfCell P

/-- Finite actual SELF producer with an arbitrary EXISTING mixed family.
The mixed isolation fields must supply avoidance of old support, not an extra
self/mixed separation hypothesis. Original consumers supply all generic inputs. -/
def finiteSelfPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ∀ (S K : Set ℂ)
      (Q : FiniteMixedPlumbingFamily f g S K),
      (doublePointImages f S).Finite → selfTriples f S=∅ → FullSelfPlumbingOn f S →
      Nonempty (FiniteSelfPlumbingFamily f g S K Q)

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.selfPlumbingShrinkTarget
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget
