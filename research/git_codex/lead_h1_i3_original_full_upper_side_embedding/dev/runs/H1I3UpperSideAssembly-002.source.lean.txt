import H1I3UpperSideApproximation

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q}

theorem sideIn_derivative_inj (x : sideBase U s) :
    Injective (mfderiv sideModel nativeModel (sideIn U s) x) := by
  let e := openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) (sideBase U s) ⟨x⟩
  let f := e.symm ∘ haPi U
  have hs (y : sideBase U s) : y ∈ e.source := by
    rw [show e.source = univ from openSubtypePartialDiffeomorph_source _ _ _]
    trivial
  have hval (y : sideBase U s) : e y = haPi U (sideIn U s y) :=
    (openSubtypePartialDiffeomorph_apply _ _ _ y).trans (sideIn_base U s y).symm
  have hf : f ∘ sideIn U s = id := by
    funext y
    change e.symm (haPi U (sideIn U s y)) = y
    rw [← hval y]
    exact e.left_inv (hs y)
  have ht : haPi U (sideIn U s x) ∈ e.symm.source := by
    rw [← hval x]
    exact e.map_source (hs x)
  have ha : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ f (sideIn U s x) :=
    (e.symm.contMDiffOn.contMDiffAt (e.symm.open_source.mem_nhds ht)).comp _
      haPi_smooth.contMDiffAt
  have h'a : ContMDiffAt nativeModel sideModel ∞ f (sideIn U s x) := by
    simpa only [sideModel,ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right] using ha
  have hc := mfderiv_comp x (h'a.mdifferentiableAt (by simp))
    ((sideIn_model_smooth U s).mdifferentiableAt (by simp))
  rw [hf,mfderiv_id] at hc
  have hleft : LeftInverse (mfderiv nativeModel sideModel f (sideIn U s x))
      (mfderiv sideModel nativeModel (sideIn U s) x) := fun v =>
    (congrArg (fun D => D v) hc).symm
  exact hleft.injective

theorem side_read_smooth_regular (T : PreparedTipPair R m b N s L A)
    (g : ℝ → sideBase U s) (hg : ContMDiff 𝓘(ℝ) sideModel ∞ g)
    (hr : ∀ θ, mfderiv 𝓘(ℝ) sideModel g θ 1 ≠ 0) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (fun t : ℝ => sideIn U s (g (T.sampleTime t))) ∧
    ∀ t, mfderiv 𝓘(ℝ) nativeModel (fun t : ℝ => sideIn U s (g (T.sampleTime t))) t 1 ≠ 0 := by
  let k := sideIn U s ∘ g
  have hk := (sideIn_model_smooth U s).comp hg
  have hreg (t : ℝ) : mfderiv 𝓘(ℝ) nativeModel k t 1 ≠ 0 := by
    intro h
    have hc := mfderiv_comp_apply t ((sideIn_model_smooth U s).mdifferentiableAt (by simp) (x := g t))
      (hg.mdifferentiableAt (by simp) (x := t)) (1:ℝ)
    change mfderiv 𝓘(ℝ) nativeModel k t 1 =
      mfderiv sideModel nativeModel (sideIn U s) (g t) (mfderiv 𝓘(ℝ) sideModel g t 1) at hc
    rw [h] at hc
    apply hr t
    apply sideIn_derivative_inj (g t)
    rw [← hc,map_zero]
  have hτ : ContDiff ℝ ∞ T.sampleTime := by unfold PreparedTipPair.sampleTime; fun_prop
  refine ⟨hk.comp hτ.contMDiff,?_⟩
  let c := (-T.firstTime) / (2 * (T.lastTime - T.firstTime))
  let slope := 1 / (2 * (T.lastTime - T.firstTime))
  have hn : slope ≠ 0 :=
    (one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr T.first_lt_last))).ne'
  intro t
  have ht : T.sampleTime t = c+slope*t := T.sampleTime_affine t
  exact (regular_affine_germ hn (ht ▸ hk.contMDiffAt (x := T.sampleTime t))
    (ht ▸ hreg (T.sampleTime t))
    (Filter.Eventually.of_forall (fun u => congrArg k (T.sampleTime_affine u)))).2

/-- Full upper read in the true side. Both fixed windows retain their original
values, and the homotopy has the original endpoints in the same band. -/
structure FullUpperEmbedding (T : PreparedTipPair R m b N s L A) where
  upper : Path p q
  homotopy : T.upper.Homotopy upper
  track : ∀ z, homotopy z ∈ sideSet U s ∩ H1.band R m b
  fixed_track : ∀ u t, t ∉ Ioo T.a T.d → homotopy (u,t) = T.upper t
  fixed_outer : EqOn upper T.upper (Icc T.a T.d)ᶜ
  left_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → upper t =
    tipGerm T.leftBox T.leftTangent true (insertedTipTime true false T.ε t)
  right_tip : ∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → upper.symm t =
    tipGerm T.rightBox T.rightTangent false (insertedTipTime false false T.ε t)
  embedded : IsEmbedding (upper : I → W U)
  real_read : ℝ → W U
  real_path : ∀ t : I, real_read t = upper t
  smooth : ContMDiff 𝓘(ℝ) nativeModel ∞ real_read
  regular : ∀ t : ℝ, mfderiv 𝓘(ℝ) nativeModel real_read t 1 ≠ 0

variable (T : PreparedTipPair R m b N s L A)

theorem upper_read_fixed (g : ℝ → sideBase U s)
    (he : EqOn g (upperCurve T) (upperFixed T))
    (t : I) (ht : (t:ℝ) ≤ 3*T.ε/4 ∨ 1-3*T.ε/4 ≤ (t:ℝ)) :
    sideIn U s (g (T.sampleTime t)) = T.upper t := by
  rcases ht with ht | ht
  · rw [he (upperPhase_fixed_left T ht),upperCurve_sample]
  · rw [he (upperPhase_fixed_right T ht),upperCurve_sample]

theorem upper_read_fixed_outer (g : ℝ → sideBase U s)
    (he : EqOn g (upperCurve T) (upperFixed T)) (t : I) (ht : t ∉ Icc T.a T.d) :
    sideIn U s (g (T.sampleTime t)) = T.upper t := by
  apply upper_read_fixed T g he
  by_cases ha : T.a ≤ t
  · right
    have hd : (T.d:ℝ) < (t:ℝ) := lt_of_not_ge (fun hd => ht ⟨ha,hd⟩)
    linarith [T.d_exact,T.ε_pos]
  · left
    have h : (t:ℝ) < (T.a:ℝ) := lt_of_not_ge ha
    linarith [T.a_exact,T.ε_pos]

theorem original_full_upper_embedding : Nonempty (FullUpperEmbedding T) := by
  obtain ⟨D⟩ := actual_upper_middle_windows T
  obtain ⟨g,hg,hper,he,hr,hi,hgraph⟩ := upperCurve_embedded_approx T D
  let read : ℝ → W U := fun t => sideIn U s (g (T.sampleTime t))
  have hfix (t : I) (ht : (t:ℝ) ≤ 3*T.ε/4 ∨ 1-3*T.ε/4 ≤ (t:ℝ)) :
      read t = T.upper t := upper_read_fixed T g he t ht
  have h₀ : g (T.sampleTime 0) = upperTrace T 0 :=
    sideIn_injective U s ((hfix 0 (Or.inl (by change (0:ℝ) ≤ _; linarith [T.ε_pos]))).trans (upperTrace_eq T 0).symm)
  have h₁ : g (T.sampleTime 1) = upperTrace T 1 :=
    sideIn_injective U s ((hfix 1 (Or.inr (by change _ ≤ (1:ℝ); linarith [T.ε_pos]))).trans (upperTrace_eq T 1).symm)
  let K₀ : Path (upperTrace T 0) (upperTrace T 1) :=
    ⟨⟨fun t => g (T.sampleTime t),hg.continuous.comp
      (T.sampleTime_continuous.comp continuous_subtype_val)⟩,h₀,h₁⟩
  have hnear : K₀.toContinuousMap ∈ D.neighborhood := hgraph
  have hOuter : EqOn K₀ (upperSidePath T) (Icc T.a T.d)ᶜ := by
    intro t ht
    exact sideIn_injective U s ((upper_read_fixed_outer T g he t ht).trans (upperTrace_eq T t).symm)
  obtain ⟨H,hfixH,hband⟩ := D.relative_homotopy (upperSidePath T) K₀ T.a_pos T.a_lt_d.le T.d_lt_one
    hnear hOuter
  let K : Path p q :=
    ⟨⟨fun t => sideIn U s (K₀ t),(sideIn_continuous U s).comp K₀.continuous⟩,
      (congrArg (sideIn U s) h₀).trans ((upperTrace_eq T 0).trans T.upper.source),
      (congrArg (sideIn U s) h₁).trans ((upperTrace_eq T 1).trans T.upper.target)⟩
  have hfixW (u t : I) (ht : t ∉ Ioo T.a T.d) : sideIn U s (H (u,t)) = T.upper t :=
    (congrArg (sideIn U s) (hfixH u t ht)).trans (upperTrace_eq T t)
  let F : T.upper.Homotopy K :=
    { toFun := sideIn U s ∘ H
      continuous_toFun := (sideIn_continuous U s).comp H.continuous
      map_zero_left := fun t => (congrArg (sideIn U s) (H.apply_zero t)).trans (upperTrace_eq T t)
      map_one_left := fun t => congrArg (sideIn U s) (H.apply_one t)
      prop' := by
        intro u t ht
        apply hfixW
        rintro ⟨h₁',h₂'⟩
        rcases ht with ht | ht
        · have et : t = 0 := ht
          exact (not_lt_of_ge T.a_pos.le) (et ▸ h₁')
        · have et : t = 1 := ht
          exact (not_lt_of_ge T.d_lt_one.le) (et ▸ h₂') }
  have htrack (z : I × I) : F z ∈ sideSet U s ∩ H1.band R m b :=
    ⟨sideIn_mem U s _,hband z.1 z.2 (upperSidePath_band T z.2)⟩
  have hI : Injective K := by
    intro t u e
    exact FullLowerWindows.sample_injective_of_mod_integer (hi _ _ (sideIn_injective U s e))
  obtain ⟨hs,hreg⟩ := side_read_smooth_regular T g hg hr
  refine ⟨⟨K,F,htrack,hfixW,upper_read_fixed_outer T g he,?_,?_,
    (K.continuous.isClosedEmbedding hI).isEmbedding,read,fun _ => rfl,hs,hreg⟩⟩
  · intro t ht
    exact (hfix t (Or.inl ht)).trans (T.left_upper t (by linarith [T.ε_pos]))
  · intro t ht
    change read (unitInterval.symm t : ℝ) =
      tipGerm T.rightBox T.rightTangent false (insertedTipTime false false T.ε t)
    apply (hfix _ (Or.inr _)).trans (T.right_upper t (by linarith [T.ε_pos]))
    rw [reverse_time_depth]
    linarith

end Poincare4D.H1.Handle.I3UpperSide
