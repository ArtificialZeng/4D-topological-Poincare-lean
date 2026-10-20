import OriginalSmoothBufferTransport
import ActualOriginalGlobalPerturbation
import ActualMorseHeightTranslation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothBufferTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition CountableBufferedAttachments
open ActualNativeCriticalValueShift ActualLocallyFiniteMorsePerturbation MorseHeightTranslation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A real new Morse function requires a real new source construction.
The constant height normalization also translates both physical functions;
it is not claimed to keep their original numerical values. -/
theorem exists_actual_distinct_original_realization (R : OriginalRealization U) :
    ∃R' : OriginalRealization U,
      Set.InjOn R'.function {x | IsCriticalPointAt nativeModel R'.function x} ∧
      R'.bottom_retraction=R.bottom_retraction ∧
      R'.top_retraction=R.top_retraction ∧
      R'.original_exhaustion=R.original_exhaustion ∧
      R'.bottom_function=(fun x=>R.bottom_function x+(-2-slabLevel R 0)) ∧
      R'.top_function=(fun x=>R.top_function x+(-2-slabLevel R 0)) ∧
      (∀x,IsCriticalPointAt nativeModel R'.function x ↔
        IsCriticalPointAt nativeModel R.function x) ∧
      (∀x,IsCriticalPointAt nativeModel R.function x →
        morseIndex nativeModel R'.function x=morseIndex nativeModel R.function x) := by
  obtain ⟨g,D,_K,_hK,_hband,_hKi,_hLF,_hClosed,_hEq,hCrit,hIndex,hInj,
    _hMaps,hLower,_hBottom,_hTop,_hN,_hBN,_hTN⟩ :=
    exists_original_global_morse_perturbation R
  let d : ℝ := -2-slabLevel R 0
  let G := fun x=>g x+d
  let f₀ := fun x=>R.bottom_function x+d
  let f₁ := fun x=>R.top_function x+d
  let D' : OriginalMorseData U G f₀ f₁ := originalMorseDataAddConst D d
  have hbound : ∀x,-3<G x :=
    normalized_height_bounded_below g (slabLevel R 0) hLower
  have hbottom : ∀x:P,G (bottom (U:Set P) x)=f₀ x :=
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D')
  have htop : ∀x:U,G (top (U:Set P) x)=f₁ x :=
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D')
  have hcritG : ∀x,IsCriticalPointAt nativeModel G x ↔
      IsCriticalPointAt nativeModel R.function x := by
    intro x
    exact (critical_add_const_iff D.smooth d x).trans (hCrit x)
  have hindexG : ∀x,IsCriticalPointAt nativeModel R.function x →
      morseIndex nativeModel G x=morseIndex nativeModel R.function x := by
    intro x hx
    exact (index_add_const g d x).trans (hIndex x hx)
  have hinjG : Set.InjOn G {x | IsCriticalPointAt nativeModel G x} := by
    intro x hx y hy hxy
    apply hInj ((critical_add_const_iff D.smooth d x).mp hx)
      ((critical_add_const_iff D.smooth d y).mp hy)
    exact add_right_cancel hxy
  obtain ⟨A,hAN,Q,hQ,hKQ,hctrl,E,hE,hpoint,hends,hclosed⟩ :=
    exists_actual_countable_decomposition_from_original_morse_data D' hbottom htop
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap
      R.original_exhaustion R.original_control
  let R' : OriginalRealization U := { R with
    function := G
    bottom_function := f₀
    top_function := f₁
    data := D'
    function_bounded_below := hbound
    bottom_baseline := hbottom
    top_baseline := htop
    inputs := A
    neighborhood_eq := hAN
    exhaustion := Q
    exhaustion_eq := hQ
    original_exhaustion_inside := hKQ
    control := hctrl
    realization := E
    realization_eq := hE
    point := hpoint
    ends := hends
    closed_stages := hclosed }
  exact ⟨R',hinjG,rfl,rfl,rfl,rfl,rfl,hcritG,hindexG⟩

end Poincare4D.OriginalSmoothBufferTransport
