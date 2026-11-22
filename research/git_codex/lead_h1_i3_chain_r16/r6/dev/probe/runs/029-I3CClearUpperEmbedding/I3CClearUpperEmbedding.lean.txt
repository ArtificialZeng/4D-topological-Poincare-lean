import I3CClearUpperRead
import H1I3UpperSideAssembly

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3C
open I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q}

theorem full_upper_embedding_clear {AP : Presentation X} (F : AnchoredCollarBatch R m b N AP)
    (T : PreparedTipPair R m b N s L A)
    (hL : T.leftSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ)
    (hR : T.rightSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ) :
    ∃ K : FullUpperEmbedding T, ∀ t, haPi U (K.upper t) ∉ F.projectedBoundaries := by
  obtain ⟨D⟩ := actual_upper_middle_windows T
  obtain ⟨g,hg,hper,he,hr,hi,hgraph,hClear⟩ := upper_clear_embedded_read F T hL hR D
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
  let HFinal : T.upper.Homotopy K :=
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
  have htrack (z : I × I) : HFinal z ∈ sideSet U s ∩ H1.band R m b :=
    ⟨sideIn_mem U s _,hband z.1 z.2 (upperSidePath_band T z.2)⟩
  have hI : Injective K := by
    intro t u e
    exact FullLowerWindows.sample_injective_of_mod_integer (hi _ _ (sideIn_injective U s e))
  obtain ⟨hs,hreg⟩ := side_read_smooth_regular T g hg hr
  refine ⟨⟨K,HFinal,htrack,hfixW,upper_read_fixed_outer T g he,?_,?_,
    (K.continuous.isClosedEmbedding hI).isEmbedding,read,fun _ => rfl,hs,hreg⟩,?_⟩
  · intro t ht
    exact (hfix t (Or.inl ht)).trans (T.left_upper t (by linarith [T.ε_pos]))
  · intro t ht
    change read (unitInterval.symm t : ℝ) =
      tipGerm T.rightBox T.rightTangent false (insertedTipTime false false T.ε t)
    apply (hfix _ (Or.inr _)).trans (T.right_upper t (by linarith [T.ε_pos]))
    rw [reverse_time_depth]
    linarith

  · intro t
    change haPi U (sideIn U s (g (T.sampleTime t))) ∉ F.projectedBoundaries
    rw [sideIn_base]
    exact hClear t

end Poincare4D.H1.Handle.I3C
