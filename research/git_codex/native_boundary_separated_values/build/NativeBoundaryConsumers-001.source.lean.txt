import NativeBoundaryNumeric

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctAssembly
open NativeBoundaryTargets NativeBoundaryShift NativeBoundaryFamily NativeBoundaryMain
open NativeBoundaryNumericTargets NativeBoundaryNumeric
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exact_raw_finite_forbidden_target :
    nativeFiniteForbiddenShiftTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  nativeFiniteForbiddenShiftTarget_holds

theorem exact_raw_final_target :
    nativeBoundarySeparatedValuesTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  nativeBoundarySeparatedValuesTarget_holds

theorem exact_raw_three_stratum_windows_target :
    nativeBoundaryIsolatedWindowsTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  nativeBoundaryIsolatedWindowsTarget_holds

theorem exact_raw_numeric_windows_target :
    nativeBoundaryNumericWindowsTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  nativeBoundaryNumericWindowsTarget_holds

/-- Literal original-data consumer: the actual h/Dh, SAME end functions,
one open whole-end equality set, no-end-collision and all genuine isolated
windows (including numerical disjointness/local finiteness) are produced here.
No desired isolated-window or perturbation success is a premise. -/
theorem expanded_original_three_stratum_consumer [_resident : Nonempty P]
    (D₀ : OriginalMorseData U g f₀ f₁) :
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁)
      (N : NumericWindows h f₀ f₁),
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧ IsProperMap h ∧
      (∀ c : ℝ,IsCompact {x | h x≤c}) ∧
      (∀ x,IsCriticalPointAt nativeModel h x↔IsCriticalPointAt nativeModel g x) ∧
      (∀ x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel h x=morseIndex nativeModel g x) ∧
      (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g) ∧ EndSeparated g h f₀ f₁ ∧
      (∀ x : P,h (bottom (U:Set P) x)=f₀ x) ∧
      (∀ x : U,h (top (U:Set P) x)=f₁ x) ∧
      (∀ p : criticalSet h,IsolatedEventWindow h f₀ f₁ p.val (N.radius p)) ∧
      ∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
        range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O ∧
        Dh.neighborhood=D₀.neighborhood ∧
        Dh.bottom_neighborhood=D₀.bottom_neighborhood∩O ∧
        Dh.top_neighborhood=D₀.top_neighborhood∩O := by
  obtain ⟨A,ha⟩ := exists_separated_family D₀
  have Hsep := assembled_end_separated A ha
  have hinj : InjOn (assembled A) (criticalSet (assembled A)) := by
    intro x hx y hy he
    exact assembled_injective A ((assembled_critical A x).mp hx) ((assembled_critical A y).mp hy) he
  have he : EndSeparated (assembled A) (assembled A) f₀ f₁ :=
    fun p hp=>Hsep p ((assembled_critical A p).mp hp)
  obtain ⟨N⟩ := exists_numeric_windows (assembledData A) hinj he
  exact ⟨assembled A,assembledData A,N,assembled_smooth A,assembled_proper A,assembled_sublevels A,
    assembled_critical A,assembled_index A,assembled_small A,assembled_injective A,Hsep,
    fun x=>congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq (assembledData A)) x,
    fun x=>congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq (assembledData A)) x,
    N.window,endOpen A,endOpen_open A,ends_in_open A,eqOn_endOpen A,rfl,rfl,rfl⟩

#print axioms exact_raw_finite_forbidden_target
#print axioms exact_raw_final_target
#print axioms exact_raw_three_stratum_windows_target
#print axioms exact_raw_numeric_windows_target
#print axioms expanded_original_three_stratum_consumer
end Poincare4D.NativeBoundaryConsumers
