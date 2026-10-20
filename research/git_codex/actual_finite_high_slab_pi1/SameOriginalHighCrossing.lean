import ActualSingletonStageConnectivity
import RegularStageConnectivity
import IndexedOriginalJointFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualFiniteHighSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition SameOriginalSingletonDynamics
open OriginalHighNativeStagePi1 ActualNativeStageInclusionPi1 AllStrataCommonCut
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {a b:ℝ}

/-- One genuine SAME-original high crossing supplies internally selected
regular cutpoints, exact singleton isolation, target path connectedness and
the LITERAL natural inclusion's pi1 bijection, jointly for the SAME rounding. -/
theorem exists_same_original_connected_high_crossing (R:OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y)∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (q:CappedCylinder (U:Set P)) (hq:IsCriticalPointAt nativeModel R.function q)
    (hk:3≤morseIndex nativeModel R.function q) (hqab:R.function q∈Ioo a b) :
    ∃ℓ r:ℝ,∃hℓr:ℓ<r,a<ℓ ∧ ℓ<R.function q ∧ R.function q<r ∧ r<b ∧
      (∀x,R.function x∈Icc ℓ r→IsCriticalPointAt nativeModel R.function x→x=q) ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) ℓ ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) r ∧
      ∀_hPC:PathConnectedSpace (SublevelSpace R.function ℓ),
        PathConnectedSpace (SublevelSpace R.function r) ∧
        ∀x:SublevelSpace R.function ℓ,
          Bijective (FundamentalGroup.map (sublevelInclusion (g:=R.function)
            hℓr.le) x) := by
  obtain ⟨S⟩:=exists_same_original_critical_window R hinj q hq (hphysical q hq) hqab
  obtain ⟨F,hindex⟩:=exists_indexed_original_joint_family R.data S.lower S.upper
    S.lower_regular S.upper_regular
  let p:{x:CappedCylinder (U:Set P)|R.function x∈Icc S.lower S.upper∧
      IsCriticalPointAt nativeModel R.function x}:=
    ⟨q,Ioo_subset_Icc_self S.point_in_window,hq⟩
  have hkp:3≤F.interior.k p:=by rw [hindex p];exact hk
  let c:=R.function q
  let η:=min (c-S.lower) (S.upper-c)
  have hη:0<η:=lt_min (sub_pos.mpr S.point_in_window.1) (sub_pos.mpr S.point_in_window.2)
  have hηlower:η≤c-S.lower:=min_le_left _ _
  have hηupper:η≤S.upper-c:=min_le_right _ _
  obtain ⟨ρ,hρ,hρη,A,hstage⟩:=exists_actual_native_stage_connected_inclusion_pi1
    R.data F p S.point_in_window S.only_critical S.bottom_regular S.top_regular hkp η hη
  let ℓ:ℝ:=c-A.cut.δ
  let r:ℝ:=c+A.b/4
  have hlower:S.lower<ℓ:=by
    dsimp [ℓ]
    rw [A.cut_eq]
    have hb:=A.small
    linarith [A.positive]
  have hupper:r<S.upper:=by
    dsimp [r]
    have hb:=A.small
    linarith [A.positive]
  have hℓc:ℓ<c:=by dsimp [ℓ];linarith [A.cut.δ_pos]
  have hcr:c<r:=by dsimp [r];linarith [A.positive]
  have hwindow:Icc ℓ r⊆Icc S.lower S.upper:=
    fun _ hx=>⟨hlower.le.trans hx.1,hx.2.trans hupper.le⟩
  have honly:∀x,R.function x∈Icc ℓ r→IsCriticalPointAt nativeModel R.function x→x=q:=
    fun x hx hc=>S.only_critical x (hwindow hx) hc
  have hℓband:ℓ∈Ioo a b:=S.window_in_band ⟨hlower.le,(hℓc.trans hcr).le.trans hupper.le⟩
  have hrband:r∈Ioo a b:=S.window_in_band ⟨hlower.le.trans (hℓc.trans hcr).le,hupper.le⟩
  have hℓreg:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) ℓ := by
    refine ⟨?_,?_,?_⟩
    · intro x hx hc
      have hxq:=honly x (by rw [hx];exact ⟨le_rfl,(hℓc.trans hcr).le⟩) hc
      have hcℓ:c=ℓ:=by change R.function q=ℓ;simpa only [hxq] using hx
      exact (ne_of_lt hℓc) hcℓ.symm
    · intro x hx
      exact S.bottom_regular x (by rw [hx];exact ⟨hlower.le,(hℓc.trans hcr).le.trans hupper.le⟩)
    · intro x hx
      exact S.top_regular x (by rw [hx];exact ⟨hlower.le,(hℓc.trans hcr).le.trans hupper.le⟩)
  have hrreg:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) r := by
    refine ⟨?_,?_,?_⟩
    · intro x hx hc
      have hxq:=honly x (by rw [hx];exact ⟨(hℓc.trans hcr).le,le_rfl⟩) hc
      have hcr':c=r:=by change R.function q=r;simpa only [hxq] using hx
      exact (ne_of_lt hcr) hcr'
    · intro x hx
      exact S.bottom_regular x (by rw [hx];exact ⟨hlower.le.trans (hℓc.trans hcr).le,hupper.le⟩)
    · intro x hx
      exact S.top_regular x (by rw [hx];exact ⟨hlower.le.trans (hℓc.trans hcr).le,hupper.le⟩)
  refine ⟨ℓ,r,hℓc.trans hcr,hℓband.1,hℓc,hcr,hrband.2,honly,hℓreg,hrreg,?_⟩
  intro hPC
  exact hstage hPC

end Poincare4D.ActualFiniteHighSlabPi1
