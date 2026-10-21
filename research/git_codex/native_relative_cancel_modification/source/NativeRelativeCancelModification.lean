import NativeRelativeCancelModificationTarget
import NativeRelativeCancelTransit
import NativeCancelModificationCore
import NativeCancelEndHeights
import NativeBottomFinal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelModification
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeCancelTimeCalculus NativeCancelCollars NativeCancelModificationTargets

/-- Stronger raw modification on the SAME original capped W. Physical-end
agreement is produced even at points whose original height lies in (a,b).
The supplied Flow remains arbitrary and is never replaced. -/
theorem nativeRelativeCancelModificationTarget_holds [T2Space P] :
    NativeRelativeCancelModificationTargets.nativeRelativeCancelModificationTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨h,hh,hhgap,hm⟩ := exists_collar_margin D F hg hp hq hε hchart hlt C K
  have hreg : ∀ x, g x=a ∨ g x=b → ¬ IsCriticalPointAt fiveModel g x := by
    intro x hx hc
    have hz : dfV fiveModel g k.field x=0 := by
      change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
      change (mfderiv fiveModel 𝓘(ℝ,ℝ) g x) (k.field x)=0
      rw [hc,zero_apply]
    rcases hx with hx|hx
    · have H := unit_lower D F hg hp hq k h hm (x:=x) (by linarith) (by linarith)
      change dfV fiveModel g k.field x = -1 at H
      linarith
    · have H := unit_upper D F hg hp hq k h hm (x:=x) (by linarith) (by linarith)
      change dfV fiveModel g k.field x = -1 at H
      linarith
  have hpab := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  let c : SourceData fiveModel g a b := {
    hfs := hg
    lt := hpab.1.trans hpab.2
    compact := NativeCompactGradientSlab.isCompact_heightSlab D hg le_rfl le_rfl
    regular := hreg
    η₀ := h
    η₀_pos := hh
    two_η₀_lt := hhgap }
  let T : Transit c := {
    cancellationField := k.field
    cancellationFlow := Φ
    isMIntegralCurve_cancellationFlow := hcurve
    smoothTime := fun t => hg.comp (NativeCancelGivenSmooth.nativeGivenFlowSmooth D F hg hp hq hε hchart hlt C K G Φ hcurve t)
    f_cancellationFlow_le_b' := fun {x} hx {t} ht => forward_le_top D F hg hp hq k Φ hcurve h hh hm hx ht
    f_cancellationFlow_neg_ge_a' := fun {x} hx {t} ht => backward_ge_bottom D F hg hp hq k Φ hcurve h hh hm hx ht
    lower_bounds := fun {x} hx {t} ht => lower_bounds D F hg hp hq k Φ hcurve h hm hx ht
    upper_bounds := fun {x} hx {t} ht => upper_bounds D F hg hp hq k Φ hcurve h hm hx ht
    f_cancellationFlow_lower_collar := fun {x} {t} ht hs => lower_exact D F hg hp hq k Φ hcurve h hm ht hs
    f_cancellationFlow_upper_collar := fun {x} {t} ht hs => upper_exact D F hg hp hq k Φ hcurve h hm ht hs
    f_cancellationFlow_lt_of_le_a' := fun {x} {t₀} {s} hx hs => strict_bottom D F hg hp hq k Φ hcurve h hh hm hx hs
    b'_lt_f_cancellationFlow_of_le := fun {x} {t₀} {s} hx hs => strict_top D F hg hp hq k Φ hcurve h hh hm hx hs
    reaches_bottom := fun {x} hx => NativeBottomFinal.nativeReachBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve _ hx
    reaches_top := fun {x} hx => (NativeBottomFinal.nativeReachTopTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).1 _ hx }
  refine ⟨NativeRelativeCancelTransit.calibrated T,
    NativeRelativeCancelTransit.calibrated_modifiedWithin T,
    NativeRelativeCancelTransit.calibrated_morseStrip T,
    fun _ hx=>NativeRelativeCancelTransit.calibrated_not_critical T hx,?_⟩
  intro x hx
  by_cases hxi : g x∈Ioo a b
  · have hband : g x∈Icc a b := Ioo_subset_Icc_self hxi
    obtain ⟨ht₀,hbottom,_⟩ := T.τ₀_spec hband
    obtain ⟨ht₁,htop,_⟩ := T.τ₁_spec hband
    have htime₀ : T.τ₀ x=g x-a := NativeCancelPhysicalEnds.bottom_hit_time_on_physical_end
      k Φ hcurve hx hband ht₀ hbottom
    have htime₁ : T.τ₁ x=b-g x := NativeCancelPhysicalEnds.top_hit_time_on_physical_end
      k Φ hcurve hx hband ht₁ htop
    exact NativeRelativeCancelTransit.calibrated_eq_of_times T hxi htime₀ htime₁
  · exact NativeRelativeCancelTransit.calibrated_of_notMem T hxi

#print axioms nativeRelativeCancelModificationTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelModification
