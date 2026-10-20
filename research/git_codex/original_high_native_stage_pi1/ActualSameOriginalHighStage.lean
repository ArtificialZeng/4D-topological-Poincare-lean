import IndexedOriginalJointFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalHighNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition SameOriginalSingletonDynamics
open ActualNativeStageInclusionPi1 AllStrataCommonCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- All window/family/rounding/comparison/index-transfer data are internally
produced. Only intrinsic native index>=3 is assumed, never a selected-chart
index certificate. The result is a LITERAL symmetric original sublevel map. -/
theorem exists_same_original_high_native_stage_pi1 (R : OriginalRealization U)
    (hinj : InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical : ∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (q : CappedCylinder (U:Set P)) (hq : IsCriticalPointAt nativeModel R.function q)
    (hk : 3≤morseIndex nativeModel R.function q)
    (a b : ℝ) (hqab : R.function q∈Ioo a b) (η : ℝ) (hη : 0<η) :
    ∃ℓ r:ℝ,∃hℓ:ℓ<R.function q,∃hr:R.function q<r,
      a<ℓ ∧ r<b ∧ r-ℓ≤η ∧ ℓ+r=2*R.function q ∧
      ∀_hPC:PathConnectedSpace (SublevelSpace R.function ℓ),
        ∀x:SublevelSpace R.function ℓ,
          Bijective (FundamentalGroup.map
            (sublevelInclusion (g:=R.function) (hℓ.trans hr).le) x) := by
  obtain ⟨S⟩:=exists_same_original_critical_window R hinj q hq (hphysical q hq) hqab
  obtain ⟨F,hindex⟩:=exists_indexed_original_joint_family R.data S.lower S.upper
    S.lower_regular S.upper_regular
  let p:{x:CappedCylinder (U:Set P)|R.function x∈Icc S.lower S.upper ∧
      IsCriticalPointAt nativeModel R.function x}:=
    ⟨q,Ioo_subset_Icc_self S.point_in_window,hq⟩
  have hkp:3≤F.interior.k p:=by rw [hindex p];exact hk
  let c:=R.function q
  let η₀:ℝ:=min η (min (c-a) (b-c))
  have hη₀:0<η₀:=lt_min hη (lt_min (sub_pos.mpr hqab.1) (sub_pos.mpr hqab.2))
  have hηη:η₀≤η:=min_le_left _ _
  have hηa:η₀≤c-a:=(min_le_right _ _).trans (min_le_left _ _)
  have hηb:η₀≤b-c:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,_hρ,hρη,A,hstage⟩:=exists_actual_native_stage_inclusion_pi1
    R.data F p S.point_in_window S.only_critical S.bottom_regular S.top_regular hkp η₀ hη₀
  let ℓ:ℝ:=c-A.cut.δ
  let r:ℝ:=c+A.b/4
  have hℓ:ℓ<c:=by dsimp [ℓ];linarith [A.cut.δ_pos]
  have hr:c<r:=by dsimp [r];linarith [A.positive]
  have hℓa:a<ℓ:=by dsimp [ℓ];rw [A.cut_eq];have hb:=A.small;linarith [A.positive]
  have hrb:r<b:=by dsimp [r];have hb:=A.small;linarith [A.positive]
  have hwidth:r-ℓ≤η:=by dsimp [r,ℓ];rw [A.cut_eq];have hb:=A.small;linarith
  have hsym:ℓ+r=2*c:=by dsimp [ℓ,r];rw [A.cut_eq];ring
  refine ⟨ℓ,r,hℓ,hr,hℓa,hrb,hwidth,hsym,?_⟩
  exact hstage

end Poincare4D.OriginalHighNativeStagePi1
