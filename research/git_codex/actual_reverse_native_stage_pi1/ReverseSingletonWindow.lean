import DeepRetractionStagePi1

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition SameOriginalSingletonDynamics
open ActualReverseLocalJointFamily HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Actual same-original singleton data for the REVERSE function. The local
negative family is genuinely constructed, with complementary index, empty
physical cells and exact original q, not a hypothetical global negative D. -/
structure ReverseSingletonWindow (R : OriginalRealization U)
    (q : CappedCylinder (U:Set P)) (a b : ℝ) where
  window : SameCriticalWindow R q a b
  family : JointFamily U (fun x=>-R.function x)
    (fun x=>-R.bottom_function x) (fun x=>-R.top_function x)
    (-window.upper) (-window.lower) R.data.neighborhood
  point : {x:CappedCylinder (U:Set P) | -R.function x∈Icc (-window.upper) (-window.lower) ∧
    IsCriticalPointAt nativeModel (fun y=>-R.function y) x}
  point_eq : point.val=q
  interior : -R.function point.val∈Ioo (-window.upper) (-window.lower)
  only_critical : ∀x,-R.function x∈Icc (-window.upper) (-window.lower)→
    IsCriticalPointAt nativeModel (fun y=>-R.function y) x→x=point.val
  high_index : 3≤family.interior.k point
  ends_regular : RegularEndpoints (U:=U) (g:=fun x=>-R.function x)
    (f₀:=fun x=>-R.bottom_function x) (f₁:=fun x=>-R.top_function x)
    (u:= -window.upper) (v:= -window.lower)
  bottom_regular : ∀x:P,-R.bottom_function x∈Icc (-window.upper) (-window.lower)→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-R.bottom_function y) x
  top_regular : ∀x:U,-R.top_function x∈Icc (-window.upper) (-window.lower)→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-R.top_function y) x
  no_end_region : endRegion U family.bottom family.top=∅

/-- SAME actual original Rgood, its intrinsic native low index and existing
physical-value separation internally produce a true reverse singleton window
and index-aware family. No chart-index, family or regular window is input. -/
theorem exists_reverse_singleton_window (R : OriginalRealization U)
    (hinj : InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (q : CappedCylinder (U:Set P)) (hq : IsCriticalPointAt nativeModel R.function q)
    (hphysical : (∀y:P,R.bottom_function y=R.function q→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function q→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (hk : morseIndex nativeModel R.function q≤2)
    (a b : ℝ) (hqab : R.function q∈Ioo a b) :
    Nonempty (ReverseSingletonWindow R q a b) := by
  obtain ⟨S⟩:=exists_same_original_critical_window R hinj q hq hphysical hqab
  obtain ⟨F,_hband,hE,hsum,_hindex,_hcenter⟩:=
    exists_actual_reverse_indexed_joint_family R.data S.lower S.upper
      (S.point_in_window.1.trans S.point_in_window.2)
      S.lower_regular.1 S.upper_regular.1 S.bottom_regular S.top_regular
  let p:{x:CappedCylinder (U:Set P)| -R.function x∈Icc (-S.upper) (-S.lower) ∧
      IsCriticalPointAt nativeModel (fun y=>-R.function y) x}:=
    ⟨q,NegDual.neg_mem_Icc_iff.mpr (Ioo_subset_Icc_self S.point_in_window),
      (NegDual.isCriticalPointAt_neg_iff nativeModel R.function q).mpr hq⟩
  have hkp:3≤F.interior.k p:=by have h:=hsum p;change _+morseIndex nativeModel R.function q=5 at h;omega
  have hB : ∀x:P,-R.bottom_function x∈Icc (-S.upper) (-S.lower)→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-R.bottom_function y) x:=by
    intro x hx hc
    exact S.bottom_regular x (NegDual.neg_mem_Icc_iff.mp hx)
      ((NegDual.isCriticalPointAt_neg_iff _ R.bottom_function x).mp hc)
  have hT : ∀x:U,-R.top_function x∈Icc (-S.upper) (-S.lower)→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-R.top_function y) x:=by
    intro x hx hc
    exact S.top_regular x (NegDual.neg_mem_Icc_iff.mp hx)
      ((NegDual.isCriticalPointAt_neg_iff _ R.top_function x).mp hc)
  have hwindow : -S.upper≤-S.lower:=by linarith [S.point_in_window.1,S.point_in_window.2]
  refine ⟨{
    window := S
    family := F
    point := p
    point_eq := by rfl
    interior := NegDual.neg_mem_Ioo_iff.mpr S.point_in_window
    only_critical := ?_
    high_index := hkp
    ends_regular := ?_
    bottom_regular := hB
    top_regular := hT
    no_end_region := hE }⟩
  · intro x hx hc
    exact S.only_critical x (NegDual.neg_mem_Icc_iff.mp hx)
      ((NegDual.isCriticalPointAt_neg_iff _ R.function x).mp hc)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x hx hc
      exact S.upper_regular.1 x (neg_inj.mp hx)
        ((NegDual.isCriticalPointAt_neg_iff _ R.function x).mp hc)
    · intro x hx hc
      exact S.lower_regular.1 x (neg_inj.mp hx)
        ((NegDual.isCriticalPointAt_neg_iff _ R.function x).mp hc)
    · intro x hx
      dsimp only at hx
      exact hB x (by rw [hx];exact ⟨le_rfl,hwindow⟩)
    · intro x hx
      dsimp only at hx
      exact hB x (by rw [hx];exact ⟨hwindow,le_rfl⟩)
    · intro x hx
      dsimp only at hx
      exact hT x (by rw [hx];exact ⟨le_rfl,hwindow⟩)
    · intro x hx
      dsimp only at hx
      exact hT x (by rw [hx];exact ⟨hwindow,le_rfl⟩)

end Poincare4D.ActualReverseNativeStagePi1
