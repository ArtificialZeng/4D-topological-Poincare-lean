import SimplyConnectedSourceComparison
import SphereArcLift
import WhitneyCircleFilling

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.WhiskeredWhitney
universe w
open CleanSphereArcs ActualWhitneyCircle

def cleanLeftPath {V : Type w} [TopologicalSpace V] (A : CleanArcPair V) :
    Path (A.left 0) (A.left 1) where
  toContinuousMap := A.left
  source' := rfl
  target' := rfl

def cleanRightPath {V : Type w} [TopologicalSpace V] (A : CleanArcPair V) :
    Path (A.left 0) (A.left 1) where
  toContinuousMap := A.right
  source' := A.start.symm
  target' := A.finish.symm

/-- The literal old clean arcs, traversing the right one backwards. -/
def cleanWhitneyLoop {V : Type w} [TopologicalSpace V] (A : CleanArcPair V) :
    Path (A.left 0) (A.left 0) := (cleanLeftPath A).trans (cleanRightPath A).symm

def arcConjugatingPath {V : Type w} [TopologicalSpace V]
    {f g : C(SphereTwo,V)} (W : SheetWhiskers f g) (A : CleanArcPair V)
    {a : SphereTwo} (ha : f a = A.left 0) (p : Path W.leftAnchor a) :
    Path W.base (A.left 0) := (leftApproach W p).cast rfl ha.symm

/-- Exact old Circle map and exact old closed-disk boundary, from the literal
two-arc loop. This is an adapter target, not the geometric producer premise. -/
def whitneyCircleLoopAdapterTarget : Prop :=
  ∀ (V : Type w) [TopologicalSpace V] (A : CleanArcPair V),
    (cleanWhitneyLoop A).Homotopic (Path.refl (A.left 0)) →
    (circleMap A).Nullhomotopic ∧
      ∃ D : C(ClosedDisk,V), ∀ z : Circle,
        D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z

/-- Frozen geometric consumer. The sole group input is equality of two
independently defined ACTUAL intersection labels in π₁(V,W.base). Neither an
ambient-SC assumption nor any loop-nullhomotopy/disk input occurs. -/
def sphereWhiskeredWhitneyTarget : Prop :=
  ∀ (V : Type w) [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)), Injective f → Injective g →
    ∀ (W : SheetWhiskers f g) (A : CleanArcPair V),
    (∀ t, A.left t ∈ range f) → (∀ t, A.right t ∈ range g) →
    ∀ (aₓ aᵧ bₓ bᵧ : SphereTwo)
      (hf₀ : f aₓ = A.left 0) (hf₁ : f aᵧ = A.left 1)
      (hg₀ : g bₓ = A.left 0) (hg₁ : g bᵧ = A.left 1)
      (pₓ : Path W.leftAnchor aₓ) (pᵧ : Path W.leftAnchor aᵧ)
      (qₓ : Path W.rightAnchor bₓ) (qᵧ : Path W.rightAnchor bᵧ),
    whiskeredIntersectionLabel W (hf₀.trans hg₀.symm) pₓ qₓ =
      whiskeredIntersectionLabel W (hf₁.trans hg₁.symm) pᵧ qᵧ →
    (cleanWhitneyLoop A).Homotopic (Path.refl (A.left 0)) ∧
    (conjugateLoop (arcConjugatingPath W A hf₀ pₓ) (cleanWhitneyLoop A)).Homotopic
      (Path.refl W.base) ∧
    (circleMap A).Nullhomotopic ∧ IsClosedEmbedding (circleMap A) ∧
      ∃ D : C(ClosedDisk,V), ∀ z : Circle,
        D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z

end Poincare4D.WhiskeredWhitney
