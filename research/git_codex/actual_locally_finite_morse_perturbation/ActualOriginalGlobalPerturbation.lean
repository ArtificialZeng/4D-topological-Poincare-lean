import NativePatchMorseData
import BandPatchValues
import ActualFiniteCriticalValueSeparation
import OriginalMorseSlabPartition

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition OriginalSmoothBufferTransport
open ActualFiniteCriticalValueSeparation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Actual original R produces all local perturbations and their LF global
assembly internally. The new global native Morse function has globally distinct
critical values, unchanged critical locations/indices and exact physical ends.
No desired pieces, supports, smoothness, properness, coverage or LF certificate
is a premise. This constructs OriginalMorseData, not a silently reused old R. -/
theorem exists_original_global_morse_perturbation (R : OriginalRealization U) :
    ∃ (g' : CappedCylinder (U:Set P)→ℝ)
      (D' : OriginalMorseData U g' R.bottom_function R.top_function)
      (K : ℕ→Set (CappedCylinder (U:Set P))),
      (∀n,IsCompact (K n)) ∧
      (∀n,K n⊆R.function ⁻¹' Ioo (slabLevel R n) (slabLevel R (n+1))) ∧
      (∀n x,x∈K n → nativeModel.IsInteriorPoint x) ∧ LocallyFinite K ∧
      IsClosed (⋃n,K n) ∧ EqOn g' R.function (⋃n,K n)ᶜ ∧
      (∀x,IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel R.function x) ∧
      (∀x,IsCriticalPointAt nativeModel R.function x →
        morseIndex nativeModel g' x=morseIndex nativeModel R.function x) ∧
      Set.InjOn g' {x | IsCriticalPointAt nativeModel g' x} ∧
      (∀n,MapsTo g' (R.function ⁻¹' Ioo (slabLevel R n) (slabLevel R (n+1)))
        (Ioo (slabLevel R n) (slabLevel R (n+1)))) ∧
      (∀x,slabLevel R 0<g' x) ∧
      (∀x:P,g' (bottom (U:Set P) x)=R.bottom_function x) ∧
      (∀x:U,g' (top (U:Set P) x)=R.top_function x) ∧
      D'.neighborhood=R.data.neighborhood ∧
      D'.bottom_neighborhood=R.data.bottom_neighborhood \ ⋃n,K n ∧
      D'.top_neighborhood=R.data.top_neighborhood \ ⋃n,K n := by
  classical
  have hex (n : ℕ) := exists_actual_finite_critical_value_separation_with_support R.data
    ((slabLevel_strictMono R) (Nat.lt_succ_self n))
    (slabLevel_regular R n) (slabLevel_regular R (n+1))
  choose piece DP K hK hsub hKi heq hmod hcrit hindex hinjold hinjnew
    hrA hrB hbottom htop hN hBN hTN using hex
  let a : ℕ→ℝ := slabLevel R
  let b : ℕ→ℝ := fun n=>slabLevel R (n+1)
  have hband : Pairwise (fun n m=>Disjoint (Ioo (a n) (b n)) (Ioo (a m) (b m))) :=
    slab_open_intervals_disjoint R
  have hLF : LocallyFinite K := slab_supports_locallyFinite R K hsub
  have hclosed : ∀n,IsClosed (K n) := fun n=>(hK n).isClosed
  have hdis := supports_disjoint_of_value_bands R.function K a b hsub hband
  let G := patchFunction R.function piece K
  let DG := nativePatchMorseData R.data piece DP K a b hK hLF hband hsub hKi heq hmod hcrit
    (slab_upper_bound R)
  have hcc := patchFunction_critical_iff R.function piece K hLF hclosed hdis heq hcrit
  have hindexG := patchFunction_index_eq R.function piece K hLF hclosed hdis heq hindex
  have hfix : EqOn G R.function (⋃n,K n)ᶜ := by
    intro x hx
    exact patchFunction_of_not_mem R.function piece K (fun n hn=>hx (mem_iUnion.mpr ⟨n,hn⟩))
  have hmaps : ∀n,MapsTo G (R.function ⁻¹' Ioo (a n) (b n)) (Ioo (a n) (b n)) := by
    intro n x hx
    change patchFunction R.function piece K x∈Ioo (a n) (b n)
    rw [patchFunction_of_value_band R.function piece K a b hsub hband heq hx]
    exact (hmod n).mapsTo hx
  have hinjG : Set.InjOn G {x | IsCriticalPointAt nativeModel R.function x} :=
    patchFunction_injOn_of_bandwise R.function piece K a b hsub hband heq hmod
      {x | IsCriticalPointAt nativeModel R.function x}
      (fun x hx=>(critical_in_unique_slab R x hx).exists) hinjold
  have hlower : ∀x,slabLevel R 0<G x := by
    intro x
    by_cases hx : ∃n,x∈K n
    · obtain ⟨n,hn⟩ := hx
      exact lt_of_le_of_lt ((slabLevel_strictMono R).monotone (Nat.zero_le n))
        (hmaps n (hsub n hn)).1
    · have hzero : G x=R.function x :=
        patchFunction_of_not_mem R.function piece K (fun n hn=>hx ⟨n,hn⟩)
      rw [hzero]
      exact slabLevel_initial_below R x
  refine ⟨G,DG,K,hK,hsub,hKi,hLF,supportUnion_closed K hLF hclosed,hfix,hcc,hindexG,
    hinjG.mono (fun x hx=>(hcc x).mp hx),hmaps,hlower,?_,?_,rfl,rfl,rfl⟩
  · exact congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq DG)
  · exact congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq DG)

end Poincare4D.ActualLocallyFiniteMorsePerturbation
