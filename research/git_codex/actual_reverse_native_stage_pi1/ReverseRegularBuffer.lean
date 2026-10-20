import OriginalNegationProperness
import ActualRegularSuperlevelPi1

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition SameOriginalSingletonDynamics
open AllStrataCommonCut ActualJointRoundingContract ActualNativeStageInclusionPi1
open ActualSuperlevelRegularDeformation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)
  {q:CappedCylinder (U:Set P)} {a b ρ:ℝ}
  (S : ReverseSingletonWindow R q a b)
  (A : JointRoundings S.family (-R.function q) ρ)

/-- The actual deep reverse buffer SDR is internally supplied from ORIGINAL
positive-g complete dynamics. No compact superlevel, negative D, desired flow
or retraction is a premise. The same original q and same original function
are retained. -/
theorem exists_reverse_regular_deep_retraction
    (hupper : R.function q+A.b<S.window.upper) :
    Nonempty (StrongSublevelRetraction (fun x=>-R.function x)
      (-R.function q-A.b) (-R.function q-A.cut.δ)
      (by rw [A.cut_eq];linarith [A.positive])) := by
  let α : ℝ:=R.function q+A.cut.δ
  let β : ℝ:=R.function q+A.b
  have hlt : α<β:=by dsimp [α,β];rw [A.cut_eq];linarith [A.positive]
  have hband (t:ℝ) (ht:t∈Icc α β) : t∈Icc S.window.lower S.window.upper:=by
    dsimp [α,β] at ht
    constructor
    · linarith [S.window.point_in_window.1,A.cut.δ_pos,ht.1]
    · exact ht.2.trans hupper.le
  have hreg (x) (hx:R.function x∈Icc α β) :
      ¬IsCriticalPointAt nativeModel R.function x:=by
    intro hcx
    have heq:=S.window.only_critical x (hband _ hx) hcx
    rw [heq] at hx
    dsimp [α] at hx
    linarith [hx.1,A.cut.δ_pos]
  obtain ⟨H⟩:=exists_actual_regular_superlevel_retraction R.data hlt hreg
    (fun x hx=>S.window.bottom_regular x (hband _ hx))
    (fun x hx=>S.window.top_regular x (hband _ hx))
  refine ⟨?_⟩
  convert H using 1 <;> dsimp [α,β] <;> ring

end Poincare4D.ActualReverseNativeStagePi1
