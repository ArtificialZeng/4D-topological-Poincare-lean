import DGPLevelWindow
import H1HandleReduce

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Push a compact subset of the closed tail into the open tail, fixing points
whose defining scalar exceeds a given positive margin. -/
theorem compact_push_into_interior {X O K : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) (hK : IsCompact K) (hKX : K ⊆ X) (hKO : K ⊆ O)
    {a : ℝ} (ha : 0 < a) :
    ∃ f : C(K, W U), (∀ x, f x ∈ O ∩ interior X) ∧
      ∀ x : K, N.c + a ≤ N.ρ x.val → f x = x.val := by
  classical
  let L := K ∩ {x | N.ρ x = N.c}
  have hL : IsCompact L := hK.inter_right (isClosed_eq N.smooth.continuous continuous_const)
  obtain ⟨V, ε, F, hV, hLV, hε, hFs, hF0, hFρ, hFO⟩ :=
    DGP.compact_native_level_window N hL inter_subset_right hO (inter_subset_left.trans hKO)
  have hKρ (w : W U) (hw : w ∈ K) : N.c ≤ N.ρ w := by
    have := hKX hw
    rwa [N.eq] at this
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < a ∧
      ∀ w ∈ K, N.ρ w ≤ N.c + δ → w ∈ V := by
    by_cases hn : (K \ V).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hK.diff hV).exists_isMinOn hn N.smooth.continuous.continuousOn
      have hpρ : N.c < N.ρ p := lt_of_le_of_ne (hKρ p hp.1)
        (fun he => hp.2 (hLV ⟨hp.1, he.symm⟩))
      let δ := min (ε / 2) (min (a / 2) ((N.ρ p - N.c) / 2))
      refine ⟨δ, lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_⟩
      · have := min_le_left (ε / 2) (min (a / 2) ((N.ρ p - N.c) / 2))
        linarith
      · have h := (min_le_right (ε / 2) _).trans (min_le_left (a / 2) ((N.ρ p - N.c) / 2))
        linarith
      · intro w hw hwρ
        by_contra hwV
        have hwmin : N.ρ p ≤ N.ρ w := hmin ⟨hw, hwV⟩
        have h := (min_le_right (ε / 2) _).trans (min_le_right (a / 2) ((N.ρ p - N.c) / 2))
        linarith
    · let δ := min (ε / 2) (a / 2)
      refine ⟨δ, lt_min (by linarith) (by linarith), ?_, ?_, fun w hw _ => ?_⟩
      · have := min_le_left (ε / 2) (a / 2)
        linarith
      · have := min_le_right (ε / 2) (a / 2)
        linarith
      · by_contra hwV
        exact hn ⟨w, hw, hwV⟩
  obtain ⟨δ, hδ, hδε, hδa, hWV⟩ := hδ
  let level : K → ℝ := N.ρ ∘ Subtype.val
  have hc : Continuous level := N.smooth.continuous.comp continuous_subtype_val
  let D : Set K := {w | level w ≤ N.c + δ}
  let E : Set K := {w | N.c + δ ≤ level w}
  have hD : IsClosed D := isClosed_le hc continuous_const
  have hE : IsClosed E := isClosed_le continuous_const hc
  let t : K → ℝ := fun w => N.c + δ - level w
  let q : K → W U × ℝ := fun w => (w.val, t w)
  have hq : Continuous q := continuous_subtype_val.prodMk (continuous_const.sub hc)
  have hqW : MapsTo q D (V ×ˢ Ioo (-ε) ε) := by
    intro w hw
    have hwρ : N.ρ w.val ≤ N.c + δ := hw
    have hlow := hKρ w.val w.property
    refine ⟨hWV w.val w.property hwρ, ?_, ?_⟩
    · change -ε < N.c + δ - N.ρ w.val
      linarith
    · change N.c + δ - N.ρ w.val < ε
      linarith
  let f : K → W U := D.piecewise (F ∘ q) Subtype.val
  have hcompl : closure Dᶜ ⊆ E := closure_minimal
    (fun w hw => le_of_lt (lt_of_not_ge (show ¬ level w ≤ N.c + δ from hw))) hE
  have hf : Continuous f := by
    apply continuousOn_univ.mp
    apply ContinuousOn.piecewise
    · intro w hw
      have hwD : w ∈ D := hD.closure_eq ▸ hw.2.1
      have hwE : w ∈ E := hcompl (by rw [closure_compl]; exact hw.2.2)
      have ht : t w = 0 := sub_eq_zero.mpr (le_antisymm hwE hwD)
      change F (w.val, t w) = w.val
      rw [ht]
      exact hF0 _ (hqW hwD).1
    · rw [hD.closure_eq]
      exact (hFs.continuousOn.comp hq.continuousOn hqW).mono inter_subset_right
    · exact continuous_subtype_val.continuousOn
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · intro w
    change f w ∈ O ∩ interior X
    rw [neat_interior_eq N]
    by_cases hw : w ∈ D
    · have hmem := hqW hw
      change D.piecewise (F ∘ q) Subtype.val w ∈ _
      rw [piecewise_eq_of_mem _ _ _ hw]
      refine ⟨hFO hmem, ?_⟩
      change N.c < N.ρ (F (w.val, t w))
      rw [hFρ w.val hmem.1 (t w) hmem.2]
      change N.c < N.ρ w.val + (N.c + δ - N.ρ w.val)
      linarith
    · change D.piecewise (F ∘ q) Subtype.val w ∈ _
      rw [piecewise_eq_of_notMem _ _ _ hw]
      have hwρ : N.c + δ < N.ρ w.val := lt_of_not_ge hw
      exact ⟨hKO w.property, by change N.c < N.ρ w.val; linarith⟩
  · intro w hw
    apply piecewise_eq_of_notMem
    intro hwD
    have hw' : N.ρ w.val ≤ N.c + δ := hwD
    linarith

end Poincare4D.H1.Handle.I4S
