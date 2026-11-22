import H1I3FullLowerResample

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  (B : FullLowerWindows D)

def baseOpen (T : PreparedTipPair R m b N s L A) (l r : ℝ) : Set ℝ :=
  Ioo (T.sampleTime l) (T.sampleTime r) ∪ Ioo (T.sampleTime (1-r)) (T.sampleTime (1-l))

def baseClosed (T : PreparedTipPair R m b N s L A) (l r : ℝ) : Set ℝ :=
  Icc (T.sampleTime l) (T.sampleTime r) ∪ Icc (T.sampleTime (1-r)) (T.sampleTime (1-l))

def wideBase : Set ℝ := baseOpen T (3*B.η/4) (3*T.ε/4+B.β)
def wide : Set ℝ := periodicWindow B.wideBase
def envelope : Set ℝ := periodicWindow (baseClosed T (7*B.η/8) (3*T.ε/4+B.β/2))
def slice : Set ℝ := periodicWindow (baseOpen T (7*B.η/8) (3*T.ε/4+B.β/2))
def fixed : Set ℝ := periodicWindow (baseClosed T B.η (3*T.ε/4))

theorem wide_open : IsOpen B.wide := periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)
theorem envelope_closed : IsClosed B.envelope := periodicWindow_closed (isCompact_Icc.union isCompact_Icc)
theorem slice_open : IsOpen B.slice := periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)
theorem fixed_closed : IsClosed B.fixed := periodicWindow_closed (isCompact_Icc.union isCompact_Icc)

theorem baseClosed_subset_baseOpen {l r l' r' : ℝ} (hl : l' < l) (hr : r < r') :
    baseClosed T l r ⊆ baseOpen T l' r' := by
  intro u hu
  rcases hu with hu | hu
  · exact Or.inl ⟨(T.sampleTime_mono hl).trans_le hu.1,hu.2.trans_lt (T.sampleTime_mono hr)⟩
  · exact Or.inr ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩

theorem envelope_subset_wide : B.envelope ⊆ B.wide :=
  periodicWindow_mono (baseClosed_subset_baseOpen (by linarith [B.η_pos]) (by linarith [B.β_pos]))

theorem fixed_subset_slice : B.fixed ⊆ B.slice :=
  periodicWindow_mono (baseClosed_subset_baseOpen (by linarith [B.η_pos]) (by linarith [B.β_pos]))

theorem slice_subset_envelope : B.slice ⊆ B.envelope :=
  periodicWindow_mono (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem fixed_contains_protected : T.protectedClosed ⊆ B.fixed := by
  apply periodicWindow_mono
  intro θ h
  rcases h with h | h
  · exact Or.inl ⟨(T.sampleTime_mono.monotone (by linarith [B.η_small,T.ε_pos])).trans h.1,h.2⟩
  · exact Or.inr ⟨h.1,h.2.trans (T.sampleTime_mono.monotone (by linarith [B.η_small,T.ε_pos]))⟩

theorem phase_fixed_left {t : ℝ} (h₀ : B.η ≤ t) (h₁ : t ≤ 3*T.ε/4) :
    T.sampleTime t ∈ B.fixed :=
  subset_periodicWindow _ (Or.inl ⟨T.sampleTime_mono.monotone h₀,T.sampleTime_mono.monotone h₁⟩)

theorem phase_fixed_right {t : ℝ} (h₀ : 1-3*T.ε/4 ≤ t) (h₁ : t ≤ 1-B.η) :
    T.sampleTime t ∈ B.fixed :=
  subset_periodicWindow _ (Or.inr ⟨T.sampleTime_mono.monotone h₀,T.sampleTime_mono.monotone h₁⟩)

theorem base_read {θ : ℝ} (hθ : θ ∈ B.wideBase) :
    ∃ t : I, (t:ℝ) = T.forwardTime θ ∧
      t ∈ enlargedTipParameters T B.β ∧ (B.doubledCurve θ).val = D.lower t := by
  have ht : B.η/2 ≤ T.forwardTime θ ∧ T.forwardTime θ ≤ 1-B.η/2 ∧
      (T.forwardTime θ ≤ 3*T.ε/4+B.β ∨ 1-3*T.ε/4-B.β ≤ T.forwardTime θ) := by
    rcases hθ with h | h
    · have h₀ := T.forwardTime_mono h.1
      have h₁ := T.forwardTime_mono h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨by linarith [B.η_pos],by linarith [B.η_small,B.β_small,T.ε_small],Or.inl h₁.le⟩
    · have h₀ := T.forwardTime_mono h.1
      have h₁ := T.forwardTime_mono h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨by linarith [B.η_small,B.β_small,T.ε_small],by linarith [B.η_pos],Or.inr (by linarith)⟩
  let t : I := ⟨T.forwardTime θ,⟨by linarith [ht.1,B.η_pos],by linarith [ht.2.1,B.η_pos]⟩⟩
  have h := B.doubledCurve_sample (t := t) ht.1 ht.2.1
  change (B.doubledCurve (T.sampleTime (T.forwardTime θ))).val = D.lower t at h
  rw [T.sampleTime_forwardTime] at h
  exact ⟨t,rfl,ht.2.2,h⟩

theorem doubledCurve_germ {θ : ℝ} (hθ : θ ∈ B.wide) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (Subtype.val ∘ B.doubledCurve) θ ∧
      mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ B.doubledCurve) θ 1 ≠ 0 := by
  obtain ⟨v,hv,he⟩ := hθ
  let tr : ℝ → ℝ := fun w => w + (v-θ)
  have htr : Continuous tr := by fun_prop
  have htrθ : tr θ = v := by dsimp [tr]; ring
  have hfib (w : ℝ) : B.doubledCurve w = B.doubledCurve (tr w) :=
    B.doubledCurve_fiber (circleParam_translate he.symm w).symm
  let c := T.forwardTime (v-θ)
  have hc (w : ℝ) : T.forwardTime (tr w) = c+denominator (T := T)*w := by
    dsimp [c,tr,PreparedTipPair.forwardTime,denominator]
    ring
  obtain ⟨t,ht,_,_⟩ := B.base_read hv
  have hpt : c+denominator (T := T)*θ ∈ T.lowerOpenInterval := by
    rw [← hc,htrθ,← ht]
    exact T.lowerOpenInterval_contains t.property
  have hopen : IsOpen T.lowerOpenInterval := isOpen_Ioo
  refine regular_affine_germ (denominator_pos (T := T)).ne'
    (D.real_read_smooth.contMDiffAt (hopen.mem_nhds hpt)) (D.real_read_regular _ hpt) ?_
  have hw : tr ⁻¹' B.wideBase ∈ 𝓝 θ :=
    ((isOpen_Ioo.union isOpen_Ioo : IsOpen B.wideBase).preimage htr).mem_nhds
      (show tr θ ∈ B.wideBase by rwa [htrθ])
  filter_upwards [hw] with w hw
  obtain ⟨u,hu,_,hval⟩ := B.base_read hw
  change (B.doubledCurve w).val = D.real_read (c+denominator (T := T)*w)
  rw [hfib w,hval,← hc,← hu,D.real_read_path]

theorem doubledCurve_smooth :
    let _ := physicalAtlas U
    ContMDiffOn 𝓘(ℝ) physicalModel ∞ B.doubledCurve B.wide :=
  physicalInterior_curve_smooth _ (fun _ h => (B.doubledCurve_germ h).1.contMDiffWithinAt)

theorem doubledCurve_regular :
    let _ := physicalAtlas U
    ∀ θ ∈ B.wide, mfderiv 𝓘(ℝ) physicalModel B.doubledCurve θ 1 ≠ 0 := by
  let _ := physicalAtlas U
  change ∀ θ ∈ B.wide, mfderiv 𝓘(ℝ) physicalModel B.doubledCurve θ 1 ≠ 0
  intro θ hθ
  exact physicalInterior_curve_regular _ B.wide_open
    (fun _ hv => (B.doubledCurve_germ hv).1.contMDiffWithinAt) hθ (B.doubledCurve_germ hθ).2

theorem doubledCurve_inj (θ θ' : ℝ) (hθ : θ ∈ B.wide) (hθ' : θ' ∈ B.wide)
    (e : B.doubledCurve θ = B.doubledCurve θ') : ∃ k : ℤ, θ' = θ+k := by
  obtain ⟨u,hu,heu⟩ := hθ
  obtain ⟨v,hv,hev⟩ := hθ'
  obtain ⟨t,ht,htI,het⟩ := B.base_read hu
  obtain ⟨r,hr,hrI,her⟩ := B.base_read hv
  have e₀ := (B.doubledCurve_fiber heu).trans (e.trans (B.doubledCurve_fiber hev).symm)
  have etr := B.tip_inj htI hrI (het.symm.trans ((congrArg Subtype.val e₀).trans her))
  have euv : u = v := T.forwardTime_mono.injective (ht.symm.trans ((congrArg Subtype.val etr).trans hr))
  exact circleParam_eq_implies_integer (heu.symm.trans (euv ▸ hev))

theorem doubledCurve_eq_original_on_protected : EqOn B.doubledCurve T.nativeCurve T.protectedClosed := by
  intro θ hθ
  obtain ⟨u,hu,heu⟩ := hθ
  have hup : u ∈ T.protectedClosed := subset_periodicWindow _ hu
  obtain ⟨t,ht,_,hread⟩ := B.base_read
    (by rcases hu with h | h
        · exact Or.inl ⟨(T.sampleTime_mono (by linarith [B.η_small,T.ε_pos])).trans_le h.1,
            h.2.trans_lt (T.sampleTime_mono (by linarith [B.β_pos]))⟩
        · exact Or.inr ⟨(T.sampleTime_mono (by linarith [B.β_pos])).trans_le h.1,
            h.2.trans_lt (T.sampleTime_mono (by linarith [B.η_small,T.ε_pos]))⟩)
  have hτ : T.sampleTime t = u := by rw [ht,T.sampleTime_forwardTime]
  have hmid : t ∈ Icc T.a T.d := by
    have hε := T.ε_small
    change (T.a:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ (T.d:ℝ)
    rw [T.a_exact,T.d_exact,ht]
    rcases hu with h | h
    · have h₀ := T.forwardTime_mono.monotone h.1
      have h₁ := T.forwardTime_mono.monotone h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨h₀,by linarith⟩
    · have h₀ := T.forwardTime_mono.monotone h.1
      have h₁ := T.forwardTime_mono.monotone h.2
      rw [T.forwardTime_sampleTime] at h₀ h₁
      exact ⟨by linarith,h₁⟩
  have e : B.doubledCurve u = T.nativeCurve u := by
    apply Subtype.ext
    rw [hread,D.middle_read t hmid,hτ,D.loop_protected hup]
  exact (B.doubledCurve_fiber heu).symm.trans
    (e.trans (periodicPath_circle_fiber T.nativeLoop heu))

end Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
