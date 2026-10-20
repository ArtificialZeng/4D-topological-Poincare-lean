import OriginalSmoothBufferTransport
import ActualBoundaryAvoidingMorsePerturbation
import ActualMorseHeightTranslation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.BoundarySeparatedOriginalRealization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition CountableBufferedAttachments OriginalSmoothBufferTransport
open ActualNativeCriticalValueShift ActualLocallyFiniteMorsePerturbation MorseHeightTranslation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Rebuild a genuine original countable realization for the NEW globally
boundary-avoiding native Morse function. Both physical source functions are
translated by the same actual constant; native critical values remain regular
for both translated physical functions. No old source or family is reused. -/
theorem exists_actual_boundary_separated_original_realization (R : OriginalRealization U) :
    ∃R' : OriginalRealization U,
      Set.InjOn R'.function {x | IsCriticalPointAt nativeModel R'.function x} ∧
      (∀x,IsCriticalPointAt nativeModel R'.function x →
        (∀y:P,R'.bottom_function y=R'.function x →
          ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.bottom_function y) ∧
        (∀y:U,R'.top_function y=R'.function x →
          ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.top_function y)) ∧
      R'.bottom_retraction=R.bottom_retraction ∧
      R'.top_retraction=R.top_retraction ∧
      R'.original_exhaustion=R.original_exhaustion ∧
      R'.bottom_function=(fun x=>R.bottom_function x+(-2-slabLevel R 0)) ∧
      R'.top_function=(fun x=>R.top_function x+(-2-slabLevel R 0)) ∧
      (∀x,IsCriticalPointAt nativeModel R'.function x ↔
        IsCriticalPointAt nativeModel R.function x) ∧
      (∀x,IsCriticalPointAt nativeModel R.function x →
        morseIndex nativeModel R'.function x=morseIndex nativeModel R.function x) := by
  obtain ⟨g,D,_K,_hK,_hband,_hKi,_hLF,_hClosed,_hEq,hCrit,hIndex,hInj,hAvoid,
    _hMaps,hLower,_hBottom,_hTop,_hN,_hBN,_hTN⟩ :=
    exists_original_global_boundary_avoiding_morse_perturbation R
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
  have hphysical : ∀x,IsCriticalPointAt nativeModel G x →
      (∀y:P,f₀ y=G x → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y) ∧
      (∀y:U,f₁ y=G x → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y) := by
    intro x hx
    have havoid := hAvoid x ((critical_add_const_iff D.smooth d x).mp hx)
    constructor
    · intro y hy hcy
      apply havoid
      apply Or.inl
      apply Or.inr
      refine ⟨y,(critical_add_const_iff D.bottom_smooth d y).mp hcy,?_⟩
      exact add_right_cancel hy
    · intro y hy hcy
      apply havoid
      apply Or.inr
      refine ⟨y,(critical_add_const_iff D.top_smooth d y).mp hcy,?_⟩
      exact add_right_cancel hy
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
  exact ⟨R',hinjG,hphysical,rfl,rfl,rfl,rfl,rfl,hcritG,hindexG⟩

end Poincare4D.BoundarySeparatedOriginalRealization
