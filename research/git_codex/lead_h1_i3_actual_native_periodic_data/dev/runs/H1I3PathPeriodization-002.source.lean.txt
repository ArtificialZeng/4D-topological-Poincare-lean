import H1I3PreparedTipPair
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section
open Set Function Topology Filter
namespace Poincare4D.H1.Handle.I3NativePeriodic
open I3Middle

abbrev Circle1 := AddCircle (1 : ℝ)

def circleParam (t : ℝ) : Circle1 := t

theorem circleParam_continuous : Continuous circleParam := AddCircle.continuous_mk' 1

theorem circleParam_periodic : Periodic circleParam 1 := AddCircle.coe_add_period 1

theorem circleParam_open : IsOpenMap circleParam := QuotientAddGroup.isOpenMap_coe

variable {M : Type*} [TopologicalSpace M] {x : M}

def periodicPath (c : Path x x) (t : ℝ) : M := AddCircle.liftIco 1 0 c.extend (circleParam t)

theorem periodicPath_periodic (c : Path x x) : Periodic (periodicPath c) 1 :=
  fun t => congrArg (AddCircle.liftIco (1 : ℝ) 0 c.extend) (circleParam_periodic t)

theorem periodicPath_continuous (c : Path x x) : Continuous (periodicPath c) := by
  have h : c.extend 0 = c.extend 1 := by simp
  exact (AddCircle.liftIco_zero_continuous h c.continuous_extend.continuousOn).comp
    circleParam_continuous

theorem periodicPath_agrees (c : Path x x) (t : I) (ht : (t : ℝ) < 1) :
    periodicPath c t = c t := by
  rw [periodicPath, circleParam, AddCircle.liftIco_zero_coe_apply ⟨t.2.1, ht⟩, Path.extend_apply]

theorem periodicPath_circle_fiber (c : Path x x) {t u : ℝ}
    (h : circleParam t = circleParam u) : periodicPath c t = periodicPath c u := congrArg (AddCircle.liftIco (1 : ℝ) 0 c.extend) h

theorem periodicPath_range (c : Path x x) (t : ℝ) :
    periodicPath c t ∈ range c := by
  let u := AddCircle.equivIco (1 : ℝ) 0 (circleParam t)
  have hu : ((u : ℝ) : Circle1) = circleParam t :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (circleParam t)
  have h' : (u : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa using u.property
  let v : I := ⟨u, ⟨h'.1,h'.2.le⟩⟩
  exact ⟨v, (periodicPath_agrees c v h'.2).symm.trans (periodicPath_circle_fiber c hu)⟩

def periodicWindow (S : Set ℝ) : Set ℝ := circleParam ⁻¹' (circleParam '' S)

theorem periodicWindow_open {S : Set ℝ} (hS : IsOpen S) : IsOpen (periodicWindow S) :=
  (circleParam_open S hS).preimage circleParam_continuous

theorem periodicWindow_closed {S : Set ℝ} (hS : IsCompact S) : IsClosed (periodicWindow S) :=
  ((hS.image circleParam_continuous).isClosed).preimage circleParam_continuous

theorem periodicWindow_periodic (S : Set ℝ) (t : ℝ) :
    t ∈ periodicWindow S ↔ t + 1 ∈ periodicWindow S := by
  change circleParam t ∈ circleParam '' S ↔ circleParam (t + 1) ∈ circleParam '' S
  rw [circleParam_periodic]

theorem subset_periodicWindow (S : Set ℝ) : S ⊆ periodicWindow S :=
  fun t ht => ⟨t, ht, rfl⟩

theorem periodicWindow_mono {S T : Set ℝ} (h : S ⊆ T) :
    periodicWindow S ⊆ periodicWindow T := preimage_mono (image_mono h)

theorem circleParam_translate {t u : ℝ} (h : circleParam t = circleParam u) (v : ℝ) :
    circleParam (v + (u - t)) = circleParam v := by
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) t =
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) u at h
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (v + (u - t)) =
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) v
  rw [map_add, map_sub, h, sub_self, add_zero]

end Poincare4D.H1.Handle.I3NativePeriodic
