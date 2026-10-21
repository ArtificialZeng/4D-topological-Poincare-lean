import ActualIntersectionLabelTarget
import GroupRingSignPairingTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped BigOperators

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle

/-- Positive original intersections, with no inhabitance requirement. -/
abbrev PositiveIndex {J : Type*} (sign : J → ℤ) := {x : J // sign x = 1}

/-- Whole original arcs, their original Circle maps and exact disk boundaries.
This is an OUTPUT property, never a raw geometric input. No disjointness is
asserted by the Core result. -/
def SignedFamilyGeometry {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V))
    (σ : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g → ℤ)
    (A : PositiveIndex sign → CleanArcPair V) (D : PositiveIndex sign → C(ClosedDisk,V)) : Prop :=
  ∀ p, SphereSheetArcConclusion f g p.val.val (σ p.val).val (A p) ∧
    IsClosedEmbedding (circleMap (A p)) ∧ ∀ z : Circle,
      D p ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap (A p) z

/-- CP2: the true finite sum of the CANONICAL ACTUAL labels is zero.
DS204 must PRODUCE the matching; prior geometry must PRODUCE arcs and disks.
The actual intersection, and hence the positive representative type, may be empty. -/
def signedWhitneyFillingsCoreTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)), Injective f → Injective g →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
      (sign : ActualIntersection f g → ℤ),
    (∀ x, sign x = 1 ∨ sign x = -1) →
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x) =
        (0 : FundamentalGroup V W.base →₀ ℤ)) →
    ∃ σ : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ x, actualIntersectionLabel W (σ x) = actualIntersectionLabel W x) ∧
      (∀ x, sign (σ x) = -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair V) (D : PositiveIndex sign → C(ClosedDisk,V)),
        SignedFamilyGeometry f g σ sign A D

/-- CP3 Final specification. It has the SAME raw inputs; simultaneous boundary
disjointness must be constructed using CLI4's actual supplier, not assumed.
This target remains pending until that supplier is genuinely available. -/
def signedWhitneyFillingsFinalTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)), Injective f → Injective g →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
      (sign : ActualIntersection f g → ℤ),
    (∀ x, sign x = 1 ∨ sign x = -1) →
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x) =
        (0 : FundamentalGroup V W.base →₀ ℤ)) →
    ∃ σ : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ x, actualIntersectionLabel W (σ x) = actualIntersectionLabel W x) ∧
      (∀ x, sign (σ x) = -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair V) (D : PositiveIndex sign → C(ClosedDisk,V)),
        SignedFamilyGeometry f g σ sign A D ∧
          Pairwise (fun p q => Disjoint (range (circleMap (A p))) (range (circleMap (A q))))

end Poincare4D.SignedWhitneyFillings
