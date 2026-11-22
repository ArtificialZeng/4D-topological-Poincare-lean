import H1I3UpperSideSampler

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
open FullLowerWindows (baseOpen baseClosed baseClosed_subset_baseOpen denominator denominator_pos)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A)

def upperWideBase : Set ℝ := baseOpen T (-T.ε/16) (7*T.ε/8)
def upperWide : Set ℝ := periodicWindow (upperWideBase T)
def upperEnvelope : Set ℝ := periodicWindow (baseClosed T (-T.ε/32) (13*T.ε/16))
def upperSlice : Set ℝ := periodicWindow (baseOpen T (-T.ε/32) (13*T.ε/16))
def upperFixed : Set ℝ := periodicWindow (baseClosed T 0 (3*T.ε/4))

theorem upperWide_open : IsOpen (upperWide T) := periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)
theorem upperSlice_open : IsOpen (upperSlice T) := periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)
theorem upperEnvelope_closed : IsClosed (upperEnvelope T) :=
  periodicWindow_closed (isCompact_Icc.union isCompact_Icc)
theorem upperFixed_closed : IsClosed (upperFixed T) := periodicWindow_closed (isCompact_Icc.union isCompact_Icc)

theorem upperEnvelope_subset_wide : upperEnvelope T ⊆ upperWide T :=
  periodicWindow_mono (baseClosed_subset_baseOpen (by linarith [T.ε_pos]) (by linarith [T.ε_pos]))

theorem upperFixed_subset_slice : upperFixed T ⊆ upperSlice T :=
  periodicWindow_mono (baseClosed_subset_baseOpen (by linarith [T.ε_pos]) (by linarith [T.ε_pos]))

theorem upperSlice_subset_envelope : upperSlice T ⊆ upperEnvelope T :=
  periodicWindow_mono (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem upperPhase_fixed_left {t : I} (ht : (t:ℝ) ≤ 3*T.ε/4) :
    T.sampleTime t ∈ upperFixed T :=
  subset_periodicWindow _ (Or.inl ⟨T.sampleTime_mono.monotone t.property.1,T.sampleTime_mono.monotone ht⟩)

theorem upperPhase_fixed_right {t : I} (ht : 1-3*T.ε/4 ≤ (t:ℝ)) :
    T.sampleTime t ∈ upperFixed T := by
  apply subset_periodicWindow
  exact Or.inr ⟨T.sampleTime_mono.monotone ht,T.sampleTime_mono.monotone (by simpa using t.property.2)⟩

theorem upperBase_read {θ : ℝ} (hθ : θ ∈ upperWideBase T) :
    (T.forwardTime θ ∈ leftRealWindow T ∪ rightRealWindow T) ∧
    sideIn U s (upperCurve T θ) = upperExt T (T.forwardTime θ) := by
  have ht : T.forwardTime θ ∈ leftRealWindow T ∪ rightRealWindow T ∧ T.forwardTime θ ∈ upperDomain T := by
    rcases hθ with h | h
    · have h₀ := T.forwardTime_mono h.1
      have h₁ := T.forwardTime_mono h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨Or.inl ⟨by linarith [T.ε_pos],h₁⟩,
        ⟨by unfold startTime; linarith [T.ε_pos],by unfold endTime; linarith [T.ε_small]⟩⟩
    · have h₀ := T.forwardTime_mono h.1
      have h₁ := T.forwardTime_mono h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨Or.inr ⟨h₀,by linarith [T.ε_pos]⟩,
        ⟨by unfold startTime; linarith [T.ε_small],by unfold endTime; linarith [T.ε_pos]⟩⟩
  exact ⟨ht.1,by simpa only [T.sampleTime_forwardTime] using upperCurve_forward T ht.2⟩

theorem upperExt_injOn_windows : InjOn (upperExt T) (leftRealWindow T ∪ rightRealWindow T) := by
  intro t ht w hw e
  have hd : 2*T.ε ≠ 0 := mul_ne_zero (by norm_num) T.ε_pos.ne'
  have hL {t : ℝ} (h : t ∈ leftRealWindow T) : upperExt T t ∈ T.leftSupport := by
    rw [upperExt_left T h]
    exact (sideLine_mem T.leftBox T.left_norm (leftArgument_mem T h)).2
  have hR {t : ℝ} (h : t ∈ rightRealWindow T) : upperExt T t ∈ T.rightSupport := by
    rw [upperExt_right T h]
    exact (sideLine_mem T.rightBox T.right_norm (rightArgument_mem T h)).2
  rcases ht with ht | ht <;> rcases hw with hw | hw
  · rw [upperExt_left T ht,upperExt_left T hw] at e
    have h := sideLine_inj T.leftBox T.left_norm (leftArgument_mem T ht) (leftArgument_mem T hw) e
    exact (div_left_inj' hd).mp (neg_inj.mp h)
  · exact False.elim (Set.disjoint_left.mp T.supports_disjoint (hL ht) (e.symm ▸ hR hw))
  · exact False.elim (Set.disjoint_left.mp T.supports_disjoint (hL hw) (e ▸ hR ht))
  · rw [upperExt_right T ht,upperExt_right T hw] at e
    have h := sideLine_inj T.rightBox T.right_norm (rightArgument_mem T ht) (rightArgument_mem T hw) e
    have h' := (div_left_inj' hd).mp h
    linarith

theorem upperCurve_germ {θ : ℝ} (hθ : θ ∈ upperWide T) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (sideIn U s ∘ upperCurve T) θ ∧
      mfderiv 𝓘(ℝ) nativeModel (sideIn U s ∘ upperCurve T) θ 1 ≠ 0 := by
  obtain ⟨v,hv,hEq⟩ := hθ
  let tr : ℝ → ℝ := fun w => w+(v-θ)
  have htr : Continuous tr := by fun_prop
  have htrθ : tr θ = v := by dsimp [tr]; ring
  have hfib (w : ℝ) : upperCurve T w = upperCurve T (tr w) :=
    upperCurve_fiber T (circleParam_translate hEq.symm w).symm
  let c := T.forwardTime (v-θ)
  have hc (w : ℝ) : T.forwardTime (tr w) = c+denominator (T := T)*w := by
    dsimp [c,tr,PreparedTipPair.forwardTime,denominator]
    ring
  have hpt : c+denominator (T := T)*θ ∈ leftRealWindow T ∪ rightRealWindow T := by
    rw [← hc,htrθ]
    exact (upperBase_read T hv).1
  have h := hpt.elim (upperExt_left_germ T) (upperExt_right_germ T)
  refine regular_affine_germ (denominator_pos (T := T)).ne' h.1 h.2 ?_
  have hw : tr ⁻¹' upperWideBase T ∈ 𝓝 θ :=
    ((isOpen_Ioo.union isOpen_Ioo : IsOpen (upperWideBase T)).preimage htr).mem_nhds
      (show tr θ ∈ upperWideBase T by rwa [htrθ])
  filter_upwards [hw] with w hw
  change sideIn U s (upperCurve T w) = upperExt T (c+denominator (T := T)*w)
  rw [hfib w,(upperBase_read T hw).2,hc]

theorem upperCurve_smooth : ContMDiffOn 𝓘(ℝ) sideModel ∞ (upperCurve T) (upperWide T) :=
  side_curve_smooth _ (fun _ h => (upperCurve_germ T h).1.contMDiffWithinAt)

theorem upperCurve_regular {θ : ℝ} (hθ : θ ∈ upperWide T) :
    mfderiv 𝓘(ℝ) sideModel (upperCurve T) θ 1 ≠ 0 :=
  side_curve_regular _ (upperWide_open T)
    (fun _ h => (upperCurve_germ T h).1.contMDiffWithinAt) hθ (upperCurve_germ T hθ).2

theorem upperCurve_protected_inj (θ θ' : ℝ) (hθ : θ ∈ upperWide T) (hθ' : θ' ∈ upperWide T)
    (e : upperCurve T θ = upperCurve T θ') : ∃ k : ℤ, θ' = θ+k := by
  obtain ⟨u,hu,eu⟩ := hθ
  obtain ⟨v,hv,ev⟩ := hθ'
  have et := upperExt_injOn_windows T (upperBase_read T hu).1 (upperBase_read T hv).1
    ((upperBase_read T hu).2.symm.trans ((congrArg (sideIn U s)
      ((upperCurve_fiber T eu).trans (e.trans (upperCurve_fiber T ev).symm))).trans
      (upperBase_read T hv).2))
  have e' := T.forwardTime_mono.injective et
  exact circleParam_eq_implies_integer (eu.symm.trans (e' ▸ ev))

theorem upperCurve_side_sample (t : I) : upperCurve T (T.sampleTime t) = upperSidePath T t :=
  sideIn_injective U s ((upperCurve_sample T t).trans (upperTrace_eq T t).symm)

theorem actual_upper_graph
    (D : MiddleWindows (upperSidePath T).toContinuousMap (sideBand R m b s) (Icc T.a T.d))
    (t : I) : (t,upperCurve T (T.sampleTime t)) ∈ D.control.domain := by
  rw [upperCurve_side_sample]
  exact D.control.graph_mem t

end Poincare4D.H1.Handle.I3UpperSide
