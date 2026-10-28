import OriginalRadiusCutForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalFiniteSelfPlumbing ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalOpposingCleanRadius
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual physical-image-indexed self models, avoiding a real compact obstacle.
No auxiliary mixed family or empty-index vacuity in this output record. -/
structure FiniteSelfAvoidingAtlas (f : ℂ → X) (S : Set ℂ) (M : Set X) where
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
  avoids_obstacle : ∀ q, Disjoint (localData q).localData.neighborhood M
  compact_support : IsCompact (⋃ q : SelfCenters f S, selfCell (localData q))

/-- Cut boundary cleanliness supplies both interior sources of EVERY
actual cut-disk self-pair; pairwise native data alone is not enough. -/
def cutFullSelfPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X), ContMDiff IPlane JFour ∞ g → ∀ (r : ℝ), 0<r →
    ∀ K : Set ℂ, closedBall (0:ℂ) r⊆K →
      (∀ z∈K,JFour.IsInteriorPoint (g z)) → NativeSelfTransverse g K →
      selfTriples g K=∅ → CutBoundaryClean g r K →
      ActualOriginalBoundarySelfCleaning.FullSelfPlumbingOn g (closedBall (0:ℂ) r)

def finiteSelfAvoidingAtlasTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X), ContMDiff IPlane JFour ∞ f → ∀ (S : Set ℂ) (M : Set X),
      IsCompact M → (doublePointImages f S).Finite → selfTriples f S=∅ →
      ActualOriginalBoundarySelfCleaning.FullSelfPlumbingOn f S →
      Disjoint (doublePointImages f S) M → Nonempty (FiniteSelfAvoidingAtlas f S M)

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cutFullSelfPlumbingTarget
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.finiteSelfAvoidingAtlasTarget
