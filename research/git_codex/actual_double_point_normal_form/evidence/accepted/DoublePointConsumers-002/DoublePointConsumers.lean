import DoublePointNormalForm
import FiniteSelfTransversalityConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteSelfTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Codisjoint ACTUAL tangent ranges imply surjectivity of the native difference map.
Only the equality-certified common-fibre transport from the existing self-pair API is used. -/
theorem self_pair_native_difference_surjective (d : ℂ → X) (S : Set ℂ)
    (ht : NativeSelfTransverse d S) (x y : ℂ) (hx : x∈S) (hy : y∈S)
    (hne : x≠y) (heq : d x=d y) :
    Surjective (nativeDifference d d x y (d x) rfl heq.symm) := by
  have hc := (ht x hx y hy hne heq).2
  let A := (mfderiv IPlane JFour d x).toLinearMap
  let B := ((tangentTransport heq.symm).toContinuousLinearMap.comp
    (mfderiv IPlane JFour d y)).toLinearMap
  change A.range ⊔ B.range = ⊤ at hc
  intro w
  have hw : w ∈ A.range ⊔ B.range := hc.symm ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hw
  obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp ha
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hb
  refine ⟨(u,-v),?_⟩
  convert! hab using 1 <;> simp [nativeDifference,A,B,transport_apply]
  change (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d x) u -
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d y) (-v) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d x) u +
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d y) v
  rw [map_neg,sub_neg_eq_add]

/-- Every actual distinct transverse self-pair has the full two-original-branch normal form.
This makes NO assertion that a third sheet cannot meet this image. -/
theorem normal_form_of_actual_self_pair (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hint : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (ht : NativeSelfTransverse d S) (p : Ambient) (hp : p∈selfPairs d S) :
    Nonempty (DoublePointNormalForm d d p.1 p.2 (d p.1)) :=
  doublePointTarget_holds X d d hd hd p.1 p.2 (d p.1) rfl hp.2.2.2.symm (hint p.1 hp.1)
    (self_pair_native_difference_surjective d S ht p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)

/-- Exact expanded raw consumer; no chart or inverse is supplied as a premise. -/
theorem exact_original_raw_consumer
    (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f) (hg : ContMDiff IPlane JFour ∞ g)
    (x y : ℂ) (q : X) (hx : f x=q) (hy : g y=q) (hint : JFour.IsInteriorPoint q)
    (ht : Surjective (nativeDifference f g x y q hx hy)) :
    Nonempty (DoublePointNormalForm f g x y q) :=
  doublePointTarget_holds X f g hf hg x y q hx hy hint ht

/-- Actual smooth finite-genericity producer followed by per-pair ambient straightening. -/
theorem smooth_finite_generic_disk_with_normal_forms
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S U : Set ℂ)
    (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (hprotected : InjOn d (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement d β U ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
      ∀ p∈selfPairs β S, Nonempty (DoublePointNormalForm β β p.1 p.2 (β p.1)) := by
  obtain ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg⟩ :=
    exact_original_expanded_consumer X d hd S U hS hU himm hint hprotected
  exact ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg,
    normal_form_of_actual_self_pair β hβ S hintβ ht⟩

/-- ORIGINAL continuous raw disk producer, retaining its literal relative replacement and
finite actual self-pair evidence, now with ambient normal forms for every actual pair. -/
theorem continuous_finite_generic_disk_with_normal_forms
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
      ∀ p∈selfPairs β S, Nonempty (DoublePointNormalForm β β p.1 p.2 (β p.1)) := by
  obtain ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg⟩ :=
    exact_original_continuous_expanded_consumer X δ hδ S N U hS hN hU hNU hUS hsmooth himm hint hprotected
  exact ⟨β,hβ,hi,hintβ,hr,ht,hfin,hiv,himg,
    normal_form_of_actual_self_pair β hβ S hintβ ht⟩

#print axioms doublePointTarget_holds
#print axioms continuous_finite_generic_disk_with_normal_forms
end Poincare4D.ActualDoublePointNormalForm
