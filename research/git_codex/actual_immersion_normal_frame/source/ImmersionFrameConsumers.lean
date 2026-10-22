import CompactFrameAtlas
import DoublePointConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Exact expanded ORIGINAL raw local consumer: no normal columns, chart or frame premise. -/
theorem exact_original_immersed_disk_consumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (x : ℂ)
    (himm : Injective (mfderiv IPlane JFour d x)) (hint : JFour.IsInteriorPoint (d x)) :
    Nonempty (ImmersionNormalFrame d x) :=
  immersionNormalFrameTarget_holds X d hd x himm hint

/-- Consumes the SAME actual immersed generic disk's raw rank/interiority on a compact set.
Any existing no-triple, finite-pair or boundary information about this d remains about d;
this theorem chooses local patches and does not replace the map. -/
theorem actual_generic_disk_local_normal_atlas
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) :
    Nonempty (CompactImmersionNormalAtlas d S) :=
  compact_immersion_normal_atlas d hd S hS himm hint

/-- The original continuous-input generic-disk producer now supplies both its actual
finite double-point straightening and a finite local normal atlas of that SAME output. -/
theorem continuous_generic_disk_with_local_normal_atlas
    (δ : ℂ → X) (hδ : Continuous δ) (S N U : Set ℂ)
    (hS : IsCompact S) (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (δ z)) (hprotected : InjOn δ (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement δ β U ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
      (∀ p∈selfPairs β S, Nonempty (DoublePointNormalForm β β p.1 p.2 (β p.1))) ∧
      Nonempty (CompactImmersionNormalAtlas β S) := by
  obtain ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg,hnf⟩ :=
    continuous_finite_generic_disk_with_normal_forms δ hδ S N U hS hN hU hNU hUS hsmooth himm hint hprotected
  exact ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg,hnf,
    compact_immersion_normal_atlas β hβ S hS hi hintβ⟩

#print axioms exact_original_immersed_disk_consumer
#print axioms actual_generic_disk_local_normal_atlas
#print axioms continuous_generic_disk_with_local_normal_atlas
end Poincare4D.ActualImmersionNormalFrame
