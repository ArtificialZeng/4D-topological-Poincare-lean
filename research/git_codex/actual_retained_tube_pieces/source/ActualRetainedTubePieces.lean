import RetainedTubePieces
import ActualForcedTailExcursion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualRetainedTubePieces
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes RegularArcSubtube ActualForcedTailExcursion
  ActualRetainedComplementIntervals
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- ONE j/k for BOTH actual ends. Distinct middle physical retained components
produce positive finite COMPLETE outside-retained interval lists on the SAME
pushed parent tubes. Feet lie in the actual retained set at the original
height, original derivative signs survive the normalized affine clock, all
open core points are outside, and all closed subtube images are disjoint.
The final input contains no interval list, desired path, frame/radius choice,
negative point, smooth mask, or retained-complement certificate. -/
theorem exists_original_retained_complement_tube_pieces (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      (∀ n : ℕ, j n < k n ∧ k n < j (n + 1)) ∧ ∀ n : ℕ,
      (∀ {N : ℕ} (p q : Fin N → P),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, bottom (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (bottom (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin N → ℝ → P) (V : Fin N → Set P)
          (T : ∀ i, RegularArcTube
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T),
          Nonempty (RetainedTubeFamily B
            {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)})) ∧
      (∀ {N : ℕ} (p q : Fin N → U),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, top (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (top (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : U | top (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin N → ℝ → U) (V : Fin N → Set U)
          (T : ∀ i, RegularArcTube
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T),
          Nonempty (RetainedTubeFamily B
            {z : U | top (U : Set P) z ∈ retainedSet R (k n)})) := by
  classical
  obtain ⟨j, k, hj0, hjmono, hjcofinal, hjk, hfamilies⟩ :=
    exists_original_interleaved_transverse_end_tubes R
  have hlevels : StrictMono R.inputs.level := strictMono_nat_of_lt_succ
    (fun m => (R.inputs.lower m).trans (R.inputs.upper m))
  refine ⟨j, k, hj0, hjmono, hjcofinal, hjk, ?_⟩
  intro n
  have hlt : R.inputs.level (k n) < R.inputs.level (j (n + 1)) :=
    hlevels (hjk n).2
  have hsub : retainedSet R (j (n + 1)) ⊆ retainedSet R (k n) :=
    original_retained_antitone R (hjk n).2.le
  constructor
  · intro N p q hend hp hq hsep
    obtain ⟨γ, V, T, ⟨B⟩⟩ := (hfamilies n).1 p q hend hp hq
    let S := fun i => (B.push i).outgoing (B.regions i).2.2
    have hheight (x : P) (hx : bottom (U : Set P) x ∈ retainedSet R (j (n + 1))) :
        R.inputs.level (k n) < R.bottom_function x := by
      have hlo : R.inputs.level (j (n + 1)) ≤ R.function (bottom (U : Set P) x) := hx.1
      rw [R.bottom_baseline] at hlo
      exact hlt.trans_le hlo
    have hex (i : Fin N) : Nonempty (RetainedTubePieces
        R.bottom_function (R.inputs.level (k n))
        {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} (V i) (S i)) := by
      obtain ⟨m, l, r, hprops, hsep', hunion⟩ :=
        exists_bottom_retained_complement_intervals R (k n) (S i).center (S i).smooth
          (by rw [(S i).initial]; exact hsub (hp i))
          (by rw [(S i).terminal]; exact hsub (connectedComponentIn_subset _ _ (hq i)))
          (by rw [(S i).initial]; exact hheight _ (hp i))
          (by rw [(S i).terminal]; exact hheight _ (connectedComponentIn_subset _ _ (hq i)))
          ((B.push i).outgoing_transverse (B.regions i).2.2)
      have houtside : ∃ t ∈ Ioo (0 : ℝ) 1,
          (S i).center t ∉ {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} := by
        obtain ⟨t, ht, hneg⟩ := exists_bottom_negative_excursion R (k n)
          (p i) (q i) (S i).center (S i).smooth.continuous
          (S i).initial (S i).terminal (hsub (hp i))
          (hsub (connectedComponentIn_subset _ _ (hq i))) (hsep i)
        refine ⟨t, ht, ?_⟩
        intro hmem
        have hlo : R.inputs.level (k n) ≤ R.function
            (bottom (U : Set P) ((S i).center t)) := hmem.1
        rw [R.bottom_baseline] at hlo
        exact (not_le_of_gt hneg) hlo
      exact exists_retained_tube_pieces_from_intervals (S i) (B.outgoing_ranges i)
        m l r hprops hsep' hunion houtside
    exact ⟨γ, V, T, B, ⟨⟨fun i => (hex i).some⟩⟩⟩
  · intro N p q hend hp hq hsep
    obtain ⟨γ, V, T, ⟨B⟩⟩ := (hfamilies n).2 p q hend hp hq
    let S := fun i => (B.push i).outgoing (B.regions i).2.2
    have hheight (x : U) (hx : top (U : Set P) x ∈ retainedSet R (j (n + 1))) :
        R.inputs.level (k n) < R.top_function x := by
      have hlo : R.inputs.level (j (n + 1)) ≤ R.function (top (U : Set P) x) := hx.1
      rw [R.top_baseline] at hlo
      exact hlt.trans_le hlo
    have hex (i : Fin N) : Nonempty (RetainedTubePieces
        R.top_function (R.inputs.level (k n))
        {z : U | top (U : Set P) z ∈ retainedSet R (k n)} (V i) (S i)) := by
      obtain ⟨m, l, r, hprops, hsep', hunion⟩ :=
        exists_top_retained_complement_intervals R (k n) (S i).center (S i).smooth
          (by rw [(S i).initial]; exact hsub (hp i))
          (by rw [(S i).terminal]; exact hsub (connectedComponentIn_subset _ _ (hq i)))
          (by rw [(S i).initial]; exact hheight _ (hp i))
          (by rw [(S i).terminal]; exact hheight _ (connectedComponentIn_subset _ _ (hq i)))
          ((B.push i).outgoing_transverse (B.regions i).2.2)
      have houtside : ∃ t ∈ Ioo (0 : ℝ) 1,
          (S i).center t ∉ {z : U | top (U : Set P) z ∈ retainedSet R (k n)} := by
        obtain ⟨t, ht, hneg⟩ := exists_top_negative_excursion R (k n)
          (p i) (q i) (S i).center (S i).smooth.continuous
          (S i).initial (S i).terminal (hsub (hp i))
          (hsub (connectedComponentIn_subset _ _ (hq i))) (hsep i)
        refine ⟨t, ht, ?_⟩
        intro hmem
        have hlo : R.inputs.level (k n) ≤ R.function
            (top (U : Set P) ((S i).center t)) := hmem.1
        rw [R.top_baseline] at hlo
        exact (not_le_of_gt hneg) hlo
      exact exists_retained_tube_pieces_from_intervals (S i) (B.outgoing_ranges i)
        m l r hprops hsep' hunion houtside
    exact ⟨γ, V, T, B, ⟨⟨fun i => (hex i).some⟩⟩⟩

end Poincare4D.ActualRetainedTubePieces
