import SmoothMatchedSheets
import SimultaneousSignedWhitneyFillings
import TransverseCurveVelocities

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
open SmoothDisjointSphereArcs TransverseSphereIntersections
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {V : Type w} [TopologicalSpace V] [ChartedSpace H V]

/-- Source lifts are retained to compute the ACTUAL sheet tangent velocities
of the SAME smooth extensions used by the disk boundary adapter. -/
structure LiftedSmoothPair (f g : C(SphereTwo,V)) where
  smooth : SmoothCleanArcPair J V
  leftSource : ℝ → SphereTwo
  rightSource : ℝ → SphereTwo
  left_source_smooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ leftSource
  right_source_smooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ rightSource
  left_factor : smooth.leftExtension=f ∘ leftSource
  right_factor : smooth.rightExtension=g ∘ rightSource

/-- Actual velocities, equality-transported to the SAME original point x.
The equality proofs certify the base point; arbitrary fiber identification
between different points is not used. -/
def CornerVelocitiesAt (α β : ℝ → V) (x : V) (t : ℝ) : Prop :=
  ∃ (hα : α t=x) (hβ : β t=x),
    equalTangentFiber J hα (mfderiv 𝓘(ℝ,ℝ) J α t (1:ℝ))≠0 ∧
    equalTangentFiber J hβ (mfderiv 𝓘(ℝ,ℝ) J β t (1:ℝ))≠0 ∧
    LinearIndependent ℝ ![
      equalTangentFiber J hα (mfderiv 𝓘(ℝ,ℝ) J α t (1:ℝ)),
      equalTangentFiber J hβ (mfderiv 𝓘(ℝ,ℝ) J β t (1:ℝ))]

/-- Genuine tangent-range complementarity for the actual metric SphereTwo.
DS100's MeetTransverseAt uses the distinct norm-sphere CellBoundary subtype;
this definition keeps the SAME geometric condition on the supplied source. -/
def SphereMeetTransverseAt (f g : C(SphereTwo,V)) (a b : SphereTwo) (h : f a=g b) : Prop :=
  IsCompl (mfderiv (𝓡 2) J f a).range
    (((equalTangentFiber J h.symm).toContinuousLinearMap).comp
      (mfderiv (𝓡 2) J g b)).range

/-- CP1 raw signed-label zero input. Matching, positive representatives,
smooth regular lifted arcs and SAME-arc exact continuous disk fillings are
all outputs. No ambient simple connectivity is assumed. -/
def smoothSignedBoundaryTarget (V : Type w) [TopologicalSpace V] [ChartedSpace H V]
    [T2Space V] [IsManifold J ∞ V] : Prop :=
  ∀ f g : C(SphereTwo,V), Injective f → Injective g →
    ContMDiff (𝓡 2) J ∞ f → ContMDiff (𝓡 2) J ∞ g →
    (∀ x, Injective (mfderiv (𝓡 2) J f x)) →
    (∀ x, Injective (mfderiv (𝓡 2) J g x)) →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
      (sign : ActualIntersection f g → ℤ),
    (∀ x, sign x=1 ∨ sign x= -1) →
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x)=
        (0 : FundamentalGroup V W.base →₀ ℤ)) →
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, sign (mate x)= -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x=p.val ∨ x=mate p.val) ∧
      ∃ (A : PositiveIndex sign → LiftedSmoothPair J f g)
        (D : PositiveIndex sign → C(ClosedDisk,V)),
        SignedFamilyGeometry f g mate sign (fun p => (A p).smooth.pair) D ∧
        Pairwise (fun p q => Disjoint (range (circleMap (A p).smooth.pair))
          (range (circleMap (A q).smooth.pair)))

/-- CP2 uses the actual four-dimensional model-with-boundary interface.
Its true transversality hypothesis is tangent-range complementarity at every
actual meeting of the original sheets, not a desired corner conclusion. -/
def transverseSmoothSignedBoundaryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X)),
    Injective f → Injective g →
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f x)) →
    (∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g x)) →
    (∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h) →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
      (sign : ActualIntersection f g → ℤ),
    (∀ x, sign x=1 ∨ sign x= -1) →
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x)=
        (0 : FundamentalGroup X W.base →₀ ℤ)) →
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, sign (mate x)= -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x=p.val ∨ x=mate p.val) ∧
      ∃ (A : PositiveIndex sign → LiftedSmoothPair (𝓡∂ 4) f g)
        (D : PositiveIndex sign → C(ClosedDisk,X)),
        SignedFamilyGeometry f g mate sign (fun p => (A p).smooth.pair) D ∧
        Pairwise (fun p q => Disjoint (range (circleMap (A p).smooth.pair))
          (range (circleMap (A q).smooth.pair))) ∧
        (∀ p, CornerVelocitiesAt (𝓡∂ 4) (A p).smooth.leftExtension
          (A p).smooth.rightExtension p.val.val 0 ∧
          CornerVelocitiesAt (𝓡∂ 4) (A p).smooth.leftExtension
            (A p).smooth.rightExtension (mate p.val).val 1)

end Poincare4D.SmoothSignedWhitneyBoundaries
