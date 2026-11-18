import H1I3NativePeriodicGerms
import H1I3AuxiliarySlice
import H1I3OriginalTipClasses

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic I3SmoothMiddle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

theorem nativeCurve_in_strict_band (u : ℝ) :
    (T.nativeCurve u).val ∈ {w | N.c < N.ρ w} ∩ H1.band R m b := by
  have hu := periodicPath_range T.nativeLoop u
  change T.nativeCurve u ∈ range (T.forwardPath.trans T.forwardPath.symm) at hu
  rw [Path.trans_range] at hu
  obtain ⟨t,ht⟩ : T.nativeCurve u ∈ range T.forwardPath := by
    rcases hu with hu | ⟨t,ht⟩
    · exact hu
    · exact ⟨unitInterval.symm t,ht⟩
  have h : T.lowerHom (1,T.restrictTime t) = T.lower (T.restrictTime t) :=
    T.lowerHom.apply_one _
  rw [← ht]
  change T.lower (T.restrictTime t) ∈ _
  rw [← h]
  exact T.lower_strict _

theorem nativeCurve_return_unprotected {u : ℝ} (hu : u ∈ Icc (1/2) 1) :
    u ∉ T.protectedOpen := by
  intro h
  obtain ⟨v,hv,he⟩ := h
  have hv' := T.tipWindows_forward hv
  have hv'' : v ∈ Ico (0 : ℝ) (0+1) := ⟨hv'.1.le,by linarith [hv'.2]⟩
  by_cases hu1 : u < 1
  · have hu' : u ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith [hu.1],by simpa using hu1⟩
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico hv'' hu').mp he
    linarith [hv'.2,hu.1]
  · have h1 : u = 1 := le_antisymm hu.2 (le_of_not_gt hu1)
    rw [h1,show (1 : ℝ) = 0+1 by simp,circleParam_periodic] at he
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0+1) := by simp
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico hv'' h0).mp he
    linarith [hv'.1]

/-- The actual periodic reference input on the intrinsic interior of the unchanged W. -/
theorem native_periodic_data :
    let _ := physicalAtlas U
    Continuous T.nativeCurve ∧ Periodic T.nativeCurve 1 ∧
      IsOpen T.protectedOpen ∧ (∀ u, u ∈ T.protectedOpen ↔ u+1 ∈ T.protectedOpen) ∧
      IsClosed T.protectedClosed ∧ (∀ u, u ∈ T.protectedClosed ↔ u+1 ∈ T.protectedClosed) ∧
      T.protectedClosed ⊆ T.protectedOpen ∧
      ContMDiffOn 𝓘(ℝ) physicalModel ∞ T.nativeCurve T.protectedOpen ∧
      (∀ u ∈ T.protectedOpen, mfderiv 𝓘(ℝ) physicalModel T.nativeCurve u 1 ≠ 0) ∧
      (∀ u v, u ∈ T.protectedOpen → v ∈ T.protectedOpen →
        T.nativeCurve u = T.nativeCurve v → ∃ k : ℤ, v = u+k) ∧
      (∀ t ∈ Icc T.a T.d, (T.nativeCurve (T.sampleTime t)).val = T.lower t) := by
  let _ := physicalAtlas U
  exact ⟨T.nativeCurve_continuous,T.nativeCurve_periodic,T.protectedOpen_isOpen,
    T.protectedOpen_periodic,T.protectedClosed_isClosed,T.protectedClosed_periodic,
    T.protectedClosed_subset,T.nativeCurve_protected_smooth,T.nativeCurve_protected_regular,
    T.nativeCurve_protected_inj,fun _ ht => T.nativeCurve_sample ht⟩

/-- Smooth in the actual five-atlas, fixed on the protected windows, with the
accepted parameter-dependent graph condition for the original lower path. -/
theorem native_periodic_smoothing :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g T.nativeCurve T.protectedClosed ∧
      ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  exact smooth_loop_read_in_middle_window (IM := physicalModel) isClosed_Icc T.middle Subtype.val
    continuous_subtype_val (fun t => T.sampleTime t) T.nativeCurve_continuous
    T.nativeCurve_periodic T.protectedOpen_isOpen T.protectedOpen_periodic
    T.nativeCurve_protected_smooth T.protectedClosed_isClosed T.protectedClosed_periodic
    T.protectedClosed_subset (fun _ ht => T.nativeCurve_sample ht)

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
