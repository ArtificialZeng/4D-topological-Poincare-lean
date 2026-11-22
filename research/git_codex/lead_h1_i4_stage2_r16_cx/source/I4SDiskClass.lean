import I4CH0Injective
import I4CSubExcision

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Excision into the contractible ambient manifold makes the absolute
boundary map injective. This identifies a represented class from its boundary. -/
theorem minusBoundary_connecting_injective (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X)) :
    Injective (integralRelativeConnecting 1 (minusBoundary n X)) := by
  let inc : C(X,W U) := singularSubspaceInclusion X
  let H := mapsTo_minusBoundary_complMinus n X
  have hEx := (i4CollarExcisionTail_holds n 2 X N hK).1
  let : ContractibleSpace (W U) := R.contractible
  have hAbs : Subsingleton (integralSingularHomology 2 (W U)) :=
    integralSingularHomology_subsingleton_of_contractible 2 (by decide) (W U)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply hEx
  have hNat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 inc H) x
  simp only [LinearMap.comp_apply, hx, map_zero] at hNat
  have hmem := (integralRelative_exact_relative 1 (complMinus n X)
    (integralRelativeHomologyMap 2 inc H x)).mp hNat.symm
  obtain ⟨a,ha⟩ := hmem
  rw [hAbs.allEq a 0,map_zero] at ha
  rw [map_zero]
  exact ha.symm

/-- Homotopic attaching boundaries produce the same relative homology class
in this particular tail, even when the fillings themselves differ. -/
theorem relative_class_eq_of_attaching_homotopy (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    {D : Type} [TopologicalSpace D] {A : Set D} (f g : C(D,X))
    (hf : MapsTo f A (minusBoundary n X)) (hg : MapsTo g A (minusBoundary n X))
    (h : (singularPairRestriction f hf).Homotopic (singularPairRestriction g hg))
    (c : integralRelativeHomology 2 A) :
    integralRelativeHomologyMap 2 f hf c = integralRelativeHomologyMap 2 g hg c := by
  apply minusBoundary_connecting_injective R n N hK
  have hf' := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) c
  have hg' := LinearMap.congr_fun (integralRelativeConnecting_natural 1 g hg) c
  simp only [LinearMap.comp_apply] at hf' hg'
  rw [← hf',← hg',integralSingularHomologyMap_homotopic 1 h]

/-- A disk contained in the trace represents zero after passing to the
subtraction quotient. The quotient factors through the pair `(D,D)`. -/
theorem trace_quotient_kills_supported_class (n : ℕ) {X Y : Set (W U)} (hYX : Y ⊆ X)
    {D : Type} [TopologicalSpace D] {A : Set D} (f : C(D,X))
    (hf : MapsTo f A (minusBoundary n X))
    (hTrace : ∀ z, f z ∈ traceMinus n X Y) (c : integralRelativeHomology 2 A) :
    integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n hYX) (integralRelativeHomologyMap 2 f hf c) = 0 := by
  have hId : MapsTo (ContinuousMap.id D) A (univ : Set D) := fun _ _ => mem_univ _
  have hAll : MapsTo f (univ : Set D) (traceMinus n X Y) := fun z _ => hTrace z
  have hSub : Subsingleton (integralRelativeHomology 2 (univ : Set D)) :=
    integralRelativeHomology_subsingleton_of_homotopyEquiv _
      ⟨(Homeomorph.Set.univ D).toHomotopyEquiv, rfl⟩ 2
  have hcomp :
      (integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n hYX)).comp
        (integralRelativeHomologyMap 2 f hf) =
      (integralRelativeHomologyMap 2 f hAll).comp
        (integralRelativeHomologyMap 2 (ContinuousMap.id D) hId) := by
    rw [← integralRelativeHomologyMap_comp,← integralRelativeHomologyMap_comp]
    rfl
  have h := LinearMap.congr_fun hcomp c
  simp only [LinearMap.comp_apply] at h
  rw [h,hSub.allEq (integralRelativeHomologyMap 2 (ContinuousMap.id D) hId c) 0,map_zero]

end Poincare4D.H1.Handle.I4S
