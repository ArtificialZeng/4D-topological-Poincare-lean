import H1I3NativePeriodicRead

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

def leftWindow : Set ℝ := Ioo (T.sampleTime (3*T.ε/8)) (T.sampleTime (7*T.ε/8))

def rightWindow : Set ℝ := Ioo (T.sampleTime (1-7*T.ε/8)) (T.sampleTime (1-3*T.ε/8))

def closedWindows : Set ℝ :=
  Icc (T.sampleTime (T.ε/2)) (T.sampleTime (3*T.ε/4)) ∪
  Icc (T.sampleTime (1-3*T.ε/4)) (T.sampleTime (1-T.ε/2))

def protectedOpen : Set ℝ := periodicWindow (T.leftWindow ∪ T.rightWindow)

def protectedClosed : Set ℝ := periodicWindow T.closedWindows

theorem protectedOpen_isOpen : IsOpen T.protectedOpen :=
  periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)

theorem protectedClosed_isClosed : IsClosed T.protectedClosed :=
  periodicWindow_closed (isCompact_Icc.union isCompact_Icc)

theorem protectedOpen_periodic (u : ℝ) : u ∈ T.protectedOpen ↔ u+1 ∈ T.protectedOpen :=
  periodicWindow_periodic _ u

theorem protectedClosed_periodic (u : ℝ) : u ∈ T.protectedClosed ↔ u+1 ∈ T.protectedClosed :=
  periodicWindow_periodic _ u

theorem protectedClosed_subset : T.protectedClosed ⊆ T.protectedOpen := by
  apply periodicWindow_mono
  have hε := T.ε_pos
  intro u hu
  rcases hu with hu | hu
  · exact Or.inl ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩
  · exact Or.inr ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩

theorem left_samples_protected {t : ℝ} (ha : T.ε/2 ≤ t) (hd : t ≤ 3*T.ε/4) :
    T.sampleTime t ∈ T.protectedClosed :=
  subset_periodicWindow _ (Or.inl ⟨T.sampleTime_mono.monotone ha,T.sampleTime_mono.monotone hd⟩)

theorem right_samples_protected {t : ℝ} (ha : 1-3*T.ε/4 ≤ t) (hd : t ≤ 1-T.ε/2) :
    T.sampleTime t ∈ T.protectedClosed :=
  subset_periodicWindow _ (Or.inr ⟨T.sampleTime_mono.monotone ha,T.sampleTime_mono.monotone hd⟩)

theorem leftWindow_read {u : ℝ} (hu : u ∈ T.leftWindow) :
    T.forwardTime u ∈ Ioo (3*T.ε/8) (7*T.ε/8) := by
  change T.sampleTime _ < u ∧ u < T.sampleTime _ at hu
  exact ⟨by simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono hu.1,
    by simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono hu.2⟩

theorem rightWindow_read {u : ℝ} (hu : u ∈ T.rightWindow) :
    T.forwardTime u ∈ Ioo (1-7*T.ε/8) (1-3*T.ε/8) := by
  change T.sampleTime _ < u ∧ u < T.sampleTime _ at hu
  exact ⟨by simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono hu.1,
    by simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono hu.2⟩

theorem tipWindows_forward {u : ℝ} (hu : u ∈ T.leftWindow ∪ T.rightWindow) :
    u ∈ Ioo 0 (1/2) := by
  have hε := T.ε_pos
  have hsmall := T.ε_small
  have h : T.forwardTime u ∈ Ioo T.firstTime T.lastTime := by
    rcases hu with hu | hu
    · obtain ⟨h₁,h₂⟩ := T.leftWindow_read hu
      exact ⟨by unfold firstTime; linarith,by unfold lastTime; linarith⟩
    · obtain ⟨h₁,h₂⟩ := T.rightWindow_read hu
      exact ⟨by unfold firstTime; linarith,by unfold lastTime; linarith⟩
  exact ⟨by simpa only [T.sampleTime_first,T.sampleTime_forwardTime] using T.sampleTime_mono h.1,
    by simpa only [T.sampleTime_last,T.sampleTime_forwardTime] using T.sampleTime_mono h.2⟩

def leftSigned (u : ℝ) : ℝ := T.forwardTime u / (2*T.ε)

def rightSigned (u : ℝ) : ℝ := -((1-T.forwardTime u)/(2*T.ε))

theorem leftSigned_mem {u : ℝ} (hu : u ∈ T.leftWindow) :
    T.leftSigned u ∈ Ioo (-2) 2 := by
  obtain ⟨h₀,h₁⟩ := T.leftWindow_read hu
  have hε := T.ε_pos
  unfold leftSigned
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem rightSigned_mem {u : ℝ} (hu : u ∈ T.rightWindow) :
    T.rightSigned u ∈ Ioo (-2) 2 := by
  obtain ⟨h₀,h₁⟩ := T.rightWindow_read hu
  have hε := T.ε_pos
  have h : (1-T.forwardTime u)/(2*T.ε) ∈ Ioo (-2) 2 :=
    ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  exact ⟨by unfold rightSigned; linarith [h.2], by unfold rightSigned; linarith [h.1]⟩

theorem nativeCurve_left {u : ℝ} (hu : u ∈ T.leftWindow) :
    (T.nativeCurve u).val = tipGerm T.leftBox T.leftTangent true (T.leftSigned u) := by
  obtain ⟨t,ht,he⟩ := T.nativeCurve_forward (T.tipWindows_forward (Or.inl hu))
  have h₁ := (T.leftWindow_read hu).2
  have hε := T.ε_pos
  have h := T.left_lower t (by rw [ht]; linarith)
  rw [he,h]
  simp only [insertedTipTime,tipSigned,ite_true,leftSigned,ht]

theorem nativeCurve_right {u : ℝ} (hu : u ∈ T.rightWindow) :
    (T.nativeCurve u).val = tipGerm T.rightBox T.rightTangent false (T.rightSigned u) := by
  obtain ⟨t,ht,he⟩ := T.nativeCurve_forward (T.tipWindows_forward (Or.inr hu))
  have h₀ := (T.rightWindow_read hu).1
  have hε := T.ε_pos
  have h := T.right_lower (unitInterval.symm t) (by rw [unitInterval.coe_symm_eq,ht]; linarith)
  simp only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm] at h
  rw [he,h]
  simp only [insertedTipTime,tipSigned,Bool.false_eq_true,ite_false,ite_true,
    rightSigned,unitInterval.coe_symm_eq,ht]

theorem nativeCurve_left_support {u : ℝ} (hu : u ∈ T.leftWindow) :
    (T.nativeCurve u).val ∈ T.leftSupport :=
  T.nativeCurve_left hu ▸ T.leftBox.map_write
    (tipCoord_mem T.leftBox T.left_norm true (abs_lt.mpr (T.leftSigned_mem hu)))

theorem nativeCurve_right_support {u : ℝ} (hu : u ∈ T.rightWindow) :
    (T.nativeCurve u).val ∈ T.rightSupport :=
  T.nativeCurve_right hu ▸ T.rightBox.map_write
    (tipCoord_mem T.rightBox T.right_norm false (abs_lt.mpr (T.rightSigned_mem hu)))

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
