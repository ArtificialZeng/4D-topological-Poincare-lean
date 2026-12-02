import H1I3NativePhysicalInterior
import H1I3PathPeriodization

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

def firstTime : ℝ := T.ε / 4

def lastTime : ℝ := 1 - T.ε / 4

def forwardTime (u : ℝ) : ℝ := T.firstTime + (T.lastTime - T.firstTime) * (2 * u)

def sampleTime (t : ℝ) : ℝ := (t - T.firstTime) / (2 * (T.lastTime - T.firstTime))

theorem first_lt_last : T.firstTime < T.lastTime := by
  have h := T.ε_small
  dsimp [firstTime, lastTime]
  linarith

theorem forwardTime_sampleTime (t : ℝ) : T.forwardTime (T.sampleTime t) = t := by
  have hh := T.first_lt_last.ne'
  unfold forwardTime sampleTime
  field_simp <;> ring

theorem sampleTime_forwardTime (t : ℝ) : T.sampleTime (T.forwardTime t) = t := by
  have hh := T.first_lt_last.ne'
  unfold forwardTime sampleTime
  field_simp <;> ring

theorem sampleTime_mono : StrictMono T.sampleTime :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _)
    (mul_pos (by norm_num) (sub_pos.mpr T.first_lt_last))

theorem sampleTime_first : T.sampleTime T.firstTime = 0 := by simp [sampleTime]

theorem sampleTime_last : T.sampleTime T.lastTime = 1/2 := by
  have hh := T.first_lt_last.ne'
  unfold sampleTime
  field_simp

theorem forwardTime_mono : StrictMono T.forwardTime := by
  intro u v huv
  exact add_lt_add_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left huv (show (0 : ℝ) < 2 by norm_num))
    (sub_pos.mpr T.first_lt_last)) _

def restrictTime (t : I) : I := by
  have ht := t.property
  have h₀ := T.ε_pos
  have hΔ := (sub_pos.mpr T.first_lt_last).le
  have hlo : T.firstTime ≤ T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg hΔ ht.1)
  have hhi : T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ) ≤ T.lastTime := by
    have h := mul_le_mul_of_nonneg_left ht.2 hΔ
    linarith
  refine ⟨T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ),⟨?_,?_⟩⟩
  · exact (show 0 ≤ T.firstTime by unfold firstTime; linarith).trans hlo
  · exact hhi.trans (show T.lastTime ≤ 1 by unfold lastTime; linarith)

theorem restrictTime_continuous : Continuous T.restrictTime := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I => T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ))
  fun_prop

theorem restrictTime_ne_zero (t : I) : T.restrictTime t ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  have h₀ := T.ε_pos
  have hΔ := mul_nonneg (sub_pos.mpr T.first_lt_last).le t.property.1
  change T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ) = 0 at hh
  unfold firstTime at hh hΔ
  linarith

theorem restrictTime_ne_one (t : I) : T.restrictTime t ≠ 1 := by
  intro h
  have hh := congrArg Subtype.val h
  have h₀ := T.ε_pos
  have hΔ := mul_le_mul_of_nonneg_left t.property.2 (sub_pos.mpr T.first_lt_last).le
  change T.firstTime + (T.lastTime - T.firstTime) * (t : ℝ) = 1 at hh
  unfold firstTime lastTime at hh hΔ
  linarith

def forwardLift (t : I) : PhysicalInterior U := by
  refine ⟨T.lower (T.restrictTime t), ?_⟩
  change T.lower (T.restrictTime t) ∈ nativeModel.interior (W U)
  rw [← physical_interior_native]
  have h := T.lower_interior 1 (T.restrictTime t) (T.restrictTime_ne_zero t) (T.restrictTime_ne_one t)
  rw [T.lowerHom.apply_one] at h
  exact h

theorem forwardLift_continuous : Continuous T.forwardLift :=
  (T.lower.continuous.comp T.restrictTime_continuous).subtype_mk _

def forwardPath : Path (T.forwardLift 0) (T.forwardLift 1) :=
  ⟨⟨T.forwardLift,T.forwardLift_continuous⟩,rfl,rfl⟩

def nativeLoop : Path (T.forwardLift 0) (T.forwardLift 0) := T.forwardPath.trans T.forwardPath.symm

def nativeCurve (u : ℝ) : PhysicalInterior U := periodicPath T.nativeLoop u

theorem nativeCurve_continuous : Continuous T.nativeCurve := periodicPath_continuous T.nativeLoop

theorem nativeCurve_periodic : Periodic T.nativeCurve 1 := periodicPath_periodic T.nativeLoop

theorem nativeCurve_forward {u : ℝ} (hu : u ∈ Ioo 0 (1/2)) :
    ∃ t : I, (t : ℝ) = T.forwardTime u ∧ (T.nativeCurve u).val = T.lower t := by
  let v : I := ⟨u,⟨hu.1.le,by linarith [hu.2]⟩⟩
  have hv : (v : ℝ) < 1 := by change u < 1; linarith [hu.2]
  change (∃ t : I, (t : ℝ) = T.forwardTime u ∧ (periodicPath T.nativeLoop v).val = T.lower t)
  rw [periodicPath_agrees T.nativeLoop v hv, nativeLoop, Path.trans_apply, dite_eq_left hu.2.le]
  exact ⟨_,rfl,rfl⟩

theorem nativeCurve_sample {t : I} (ht : t ∈ Icc T.a T.d) :
    (T.nativeCurve (T.sampleTime t)).val = T.lower t := by
  have hε := T.ε_pos
  have ha : T.firstTime < (t : ℝ) := by
    have h : (T.a : ℝ) ≤ (t : ℝ) := ht.1
    rw [T.a_exact] at h
    unfold firstTime
    linarith
  have hd : (t : ℝ) < T.lastTime := by
    have h : (t : ℝ) ≤ (T.d : ℝ) := ht.2
    rw [T.d_exact] at h
    unfold lastTime
    linarith
  have h₀ := T.sampleTime_mono ha
  have h₁ := T.sampleTime_mono hd
  rw [T.sampleTime_first] at h₀
  rw [T.sampleTime_last] at h₁
  obtain ⟨v,hv,he⟩ := T.nativeCurve_forward ⟨h₀,h₁⟩
  rw [T.forwardTime_sampleTime] at hv
  simpa only [Subtype.ext hv] using he

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair

