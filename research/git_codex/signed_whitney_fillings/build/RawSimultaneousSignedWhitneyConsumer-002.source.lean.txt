import SimultaneousSignedWhitneyFillings
import RawSignedWhitneyConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped BigOperators

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle

theorem signedFinalRawConsumer : signedWhitneyFillingsFinalTarget.{u} :=
  signedWhitneyFillingsFinalTarget_holds

/-- Full raw Final signature: actual signed zero is the input. No pairing,
simultaneous network, loop nullhomotopy or disk is supplied by the caller. -/
theorem signedFinalExpandedConsumer {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
    (sign : ActualIntersection f g → ℤ) (hsign : ∀ x, sign x = 1 ∨ sign x = -1)
    (hzero : let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x) =
        (0 : FundamentalGroup V W.base →₀ ℤ)) :
    ∃ σ : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ x, actualIntersectionLabel W (σ x) = actualIntersectionLabel W x) ∧
      (∀ x, sign (σ x) = -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair V) (D : PositiveIndex sign → C(ClosedDisk,V)),
        (∀ p, SphereSheetArcConclusion f g p.val.val (σ p.val).val (A p) ∧
          IsClosedEmbedding (circleMap (A p)) ∧ ∀ z : Circle,
            D p ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap (A p) z) ∧
        Pairwise (fun p q => Disjoint (range (circleMap (A p))) (range (circleMap (A q)))) :=
  signedWhitneyFillingsFinalTarget_holds V f g hf hg hfinite W sign hsign hzero

end Poincare4D.SignedWhitneyFillings

#print Poincare4D.SignedWhitneyFillings.signedWhitneyFillingsFinalTarget
#print Poincare4D.SignedWhitneyFillings.SignedFamilyGeometry
#print Poincare4D.SignedWhitneyFillings.signedFinalExpandedConsumer
#check Poincare4D.SignedWhitneyFillings.native_signed_whitney_final
#print axioms Poincare4D.SignedWhitneyFillings.signedFinalRawConsumer
#print axioms Poincare4D.SignedWhitneyFillings.native_signed_whitney_final
