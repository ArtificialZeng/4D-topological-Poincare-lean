import NativeDistinctAssembly
import NativeDistinctFinite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctFamilyTargets NativeDistinctAssembly
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exact_raw_final_target :
    nativeDistinctCriticalValuesTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  nativeDistinctCriticalValuesTarget_holds

theorem exact_raw_finite_target :
    nativeFiniteDistinctTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  NativeDistinctFinite.nativeFiniteDistinctTarget_holds

theorem exact_raw_countability_target :
    nativeCriticalCountabilityTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  NativeDistinctCountable.nativeCriticalCountabilityTarget_holds

theorem exact_raw_spatial_family_target :
    nativeSpatialFamilyTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  NativeDistinctFamily.nativeSpatialFamilyTarget_holds

/-- Actual common regular endpoints and a true native Morse window around
each unique critical height. Both original physical-end functions participate
in RegularAt; a distinctness-only certificate does not replace this output. -/
theorem unique_critical_regular_window {h : CappedCylinder (U:Set P)→ℝ}
    (Dh : OriginalMorseData U h f₀ f₁) (hinj : InjOn h (criticalSet h))
    (p : CappedCylinder (U:Set P)) (hp : IsCriticalPointAt nativeModel h p) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧
      RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p-δ/2) ∧
      RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p+δ/2) ∧
      MorseStrip nativeModel h (h p-δ/2) (h p+δ/2) ∧
      ∀ x,h x∈Icc (h p-δ/2) (h p+δ/2)→IsCriticalPointAt nativeModel h x→x=p := by
  obtain ⟨δ,hδ,hδ1,H⟩ := ActualIsolatedCriticalValueGap.exists_original_morse_punctured_gap Dh (h p)
  have hlo : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p-δ/2) :=
    H _ (abs_lt.mpr ⟨by linarith,by linarith⟩) (by linarith)
  have hhi : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p+δ/2) :=
    H _ (abs_lt.mpr ⟨by linarith,by linarith⟩) (by linarith)
  refine ⟨δ,hδ,hδ1,hlo,hhi,ActualRelativeIndexOrdering.original_morse_strip Dh (by linarith) hlo hhi,?_⟩
  intro x hx hc
  have he : h x=h p := by
    by_contra hn
    exact (H (h x) (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) hn).1 x rfl hc
  exact hinj hc hp he

/-- Expanded original-data consumer: full proper/Morse/sublevel data,
actual critical and index equality, distinct heights, uniform smallness,
literal old record neighbourhoods and true unique-critical regular windows.
No finite critical set, desired correction, good pair or Boundaryless W input. -/
theorem expanded_original_distinct_and_regular_gaps [_resident : Nonempty P]
    (D₀ : OriginalMorseData U g f₀ f₁) :
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁),
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧ IsProperMap h ∧
      (∀ c : ℝ,IsCompact {x | h x≤c}) ∧
      (∀ x,IsCriticalPointAt nativeModel h x↔IsCriticalPointAt nativeModel g x) ∧
      (∀ x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel h x=morseIndex nativeModel g x) ∧
      (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g) ∧
      (∀ p,IsCriticalPointAt nativeModel g p→∃ δ : ℝ,0<δ ∧ δ≤1 ∧
        RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p-δ/2) ∧
        RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p+δ/2) ∧
        MorseStrip nativeModel h (h p-δ/2) (h p+δ/2) ∧
        ∀ x,h x∈Icc (h p-δ/2) (h p+δ/2)→IsCriticalPointAt nativeModel h x→x=p) ∧
      ∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
        range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O ∧
        Dh.neighborhood=D₀.neighborhood ∧
        Dh.bottom_neighborhood=D₀.bottom_neighborhood∩O ∧
        Dh.top_neighborhood=D₀.top_neighborhood∩O := by
  obtain ⟨A⟩ := exact_raw_spatial_family_target D₀
  have hinj : InjOn (assembled A) (criticalSet (assembled A)) := by
    intro x hx y hy he
    exact assembled_injective A ((assembled_critical A x).mp hx) ((assembled_critical A y).mp hy) he
  refine ⟨assembled A,assembledData A,assembled_smooth A,assembled_proper A,assembled_sublevels A,
    assembled_critical A,assembled_index A,assembled_small A,assembled_injective A,?_,
    endOpen A,endOpen_open A,ends_in_open A,eqOn_endOpen A,rfl,rfl,rfl⟩
  intro p hp
  exact unique_critical_regular_window (assembledData A) hinj p ((assembled_critical A p).mpr hp)

#print axioms exact_raw_final_target
#print axioms exact_raw_finite_target
#print axioms exact_raw_countability_target
#print axioms exact_raw_spatial_family_target
#print axioms expanded_original_distinct_and_regular_gaps
end Poincare4D.NativeDistinctConsumers
