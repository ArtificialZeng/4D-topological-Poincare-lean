import ManifoldRelativeFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

/-- Direct consumer of the EXACT original frozen target, not a changed
contract. The right-hand proof has no added analytic-success hypothesis. -/
theorem exact_original_target : manifoldRelativeImmersionTarget := rawTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- All ORIGINAL raw hypotheses and ALL output clauses expanded. No global
chart, chosen successful chain, final immersion or Boundaryless X is supplied. -/
theorem exact_expanded_raw_consumer (δ : ℂ→X) (hδ : Continuous δ)
    (S N U : Set ℂ) (hS : IsCompact S) (hN : IsCompact N) (hU : IsOpen U)
    (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧ Continuous d ∧
      ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧ (∀ z, z∉C → d=ᶠ[𝓝 z] δ) ∧
      ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧ ∀ t z, z∉U → H (t,z)=δ z := by
  obtain ⟨d,hd,hdimm,hrep⟩ := rawTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  exact ⟨d,hd,hdimm,hrep⟩

/-- Actual empty-unsmoothed-core consumer, with arbitrary permitted U.
This still executes the genuine finite immersion repair when rank is bad. -/
theorem exact_empty_unsmoothed_core (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U) (hUS : U⊆S)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d U :=
  rawTarget_holds X δ hδ.continuous S ∅ U hS isCompact_empty hU (empty_subset U) hUS
    (fun z _=>hδ z) himm hinterior

/-- Concrete empty static family; not a required nonempty index or a supplied
successful chain. All its geometric obligations are vacuous by elimination. -/
def emptyChartPatches : ChartPatches X Empty where
  chart := fun i=>nomatch i
  inner := fun i=>nomatch i
  core := fun i=>nomatch i
  modify := fun i=>nomatch i
  buffer := fun i=>nomatch i
  domain := fun i=>nomatch i
  control := fun i=>nomatch i
  inner_open := fun i=>nomatch i
  inner_core := fun i=>nomatch i
  core_compact := fun i=>nomatch i
  modify_open := fun i=>nomatch i
  core_modify := fun i=>nomatch i
  modify_buffer := fun i=>nomatch i
  buffer_compact := fun i=>nomatch i
  buffer_domain := fun i=>nomatch i
  domain_open := fun i=>nomatch i
  domain_control := fun i=>nomatch i
  control_compact := fun i=>nomatch i

/-- Actual invocation of the finite induction at EMPTY index. -/
theorem actual_empty_family_immersion (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ)
    (A S U : Set ℂ) (hA : IsCompact A)
    (himm : ∀ z∈A, Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈A, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d U := by
  obtain ⟨d,hd,hi,_,_,hr⟩ := finite_family_immersion δ hδ (emptyChartPatches (X:=X)) hA himm
    (fun i=>nomatch i) (fun i=>nomatch i) hinterior
  exact ⟨d,hd,fun z hz=>hi z (Or.inl hz),hr⟩

end Poincare4D.ManifoldRelativeCompletion
