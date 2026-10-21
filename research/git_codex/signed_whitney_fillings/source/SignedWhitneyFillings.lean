import ActualIntersectionLabels
import PositivePairRepresentatives
import GroupRingSignPairing
import CleanSphereSheetArcs

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped BigOperators

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle

/-- Fill GIVEN actual clean arcs using canonical label equality. This
helper lets the Final keep CLI4's simultaneous network unchanged. No ambient
SC or supplied loop/disk nullhomotopy is used. -/
theorem fill_chosen_actual_arcs {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (W : SheetWhiskers f g) (x y : ActualIntersection f g)
    (he : actualIntersectionLabel W x = actualIntersectionLabel W y)
    (A : CleanArcPair V) (hA : SphereSheetArcConclusion f g x.val y.val A) :
    ∃ D : C(ClosedDisk,V), IsClosedEmbedding (circleMap A) ∧
      ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z := by
  have hf₀ : f (leftPreimage f g x).val = A.left 0 :=
    (leftPreimage f g x).property.trans hA.1.symm
  have hf₁ : f (leftPreimage f g y).val = A.left 1 :=
    (leftPreimage f g y).property.trans hA.2.1.symm
  have hg₀ : g (rightPreimage f g x).val = A.left 0 :=
    (rightPreimage f g x).property.trans hA.1.symm
  have hg₁ : g (rightPreimage f g y).val = A.left 1 :=
    (rightPreimage f g y).property.trans hA.2.1.symm
  have hlabelx := actual_label_eq_any_choices f g hf hg W x
    (leftPreimage f g x).val (rightPreimage f g x).val
    (hf₀.trans hA.1) (hg₀.trans hA.1)
    (canonicalLeftSourcePath W x) (canonicalRightSourcePath W x)
  have hlabely := actual_label_eq_any_choices f g hf hg W y
    (leftPreimage f g y).val (rightPreimage f g y).val
    (hf₁.trans hA.2.1) (hg₁.trans hA.2.1)
    (canonicalLeftSourcePath W y) (canonicalRightSourcePath W y)
  have hlabels : whiskeredIntersectionLabel W (hf₀.trans hg₀.symm)
      (canonicalLeftSourcePath W x) (canonicalRightSourcePath W x) =
    whiskeredIntersectionLabel W (hf₁.trans hg₁.symm)
      (canonicalLeftSourcePath W y) (canonicalRightSourcePath W y) :=
    hlabelx.symm.trans (he.trans hlabely)
  have hfill := sphereWhiskeredWhitneyTarget_holds V f g hf hg W A
    hA.2.2.2.2.1 hA.2.2.2.2.2.1
    (leftPreimage f g x).val (leftPreimage f g y).val
    (rightPreimage f g x).val (rightPreimage f g y).val hf₀ hf₁ hg₀ hg₁
    (canonicalLeftSourcePath W x) (canonicalLeftSourcePath W y)
    (canonicalRightSourcePath W x) (canonicalRightSourcePath W y) hlabels
  obtain ⟨D,hD⟩ := hfill.2.2.2.2
  exact ⟨D,hfill.2.2.2.1,hD⟩

/-- The individual-pair Core chooses its arcs through the prior producer.
The simultaneous Final below instead retains CLI4's whole network. -/
theorem actual_pair_filling {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
    (x y : ActualIntersection f g) (hxy : x ≠ y)
    (he : actualIntersectionLabel W x = actualIntersectionLabel W y) :
    ∃ (A : CleanArcPair V) (D : C(ClosedDisk,V)),
      SphereSheetArcConclusion f g x.val y.val A ∧ IsClosedEmbedding (circleMap A) ∧
        ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z := by
  have hxyval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨A,hA⟩ := cleanSphereSheetArcsTarget_holds V f g hf hg hfinite
    x.val y.val x.property y.property hxyval
  obtain ⟨D,hD⟩ := fill_chosen_actual_arcs f g hf hg W x y he A hA
  exact ⟨A,D,hA,hD⟩

/-- The true actual signed group-ring zero is the only pairing input.
The matching, positive orbit representatives, clean arcs, original embedded
circles and exact continuous fillings are all produced internally. -/
theorem signedWhitneyFillingsCoreTarget_holds : signedWhitneyFillingsCoreTarget.{u} := by
  intro V _ _ f g hf hg hfinite W sign hsign hzero
  classical
  let _ : Fintype (ActualIntersection f g) := hfinite.fintype
  obtain ⟨σ,hi,hfixed,hlabel,hreverse⟩ :=
    GroupRingSignPairing.exists_label_preserving_opposite_pairing
      (actualIntersectionLabel W) sign hsign hzero
  have hrep := positive_representatives_unique σ hi sign hsign hreverse
  have hex : ∀ p : PositiveIndex sign,
      ∃ (A : CleanArcPair V) (D : C(ClosedDisk,V)),
        SphereSheetArcConclusion f g p.val.val (σ p.val).val A ∧
          IsClosedEmbedding (circleMap A) ∧ ∀ z : Circle,
            D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z := by
    intro p
    exact actual_pair_filling f g hf hg hfinite W p.val (σ p.val)
      (fun h => hfixed p.val h.symm) (hlabel p.val).symm
  choose A D hfamily using hex
  exact ⟨σ,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily⟩

end Poincare4D.SignedWhitneyFillings
