import H1I3SqueezedFamily
import HLFMain
import HTPFlow
import CompactFlowLocalization

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

/-- The compact two-time localization for an entire family of starting points.
A nonstrict candidate forces every intervening small-time point into the
normalized open patch. -/
theorem uniform_nonstrict_candidate_localization {M : Type} [TopologicalSpace M]
    (Φ : M → ℝ → M) (hΦ : Continuous (fun z : ℝ × M => Φ z.2 z.1))
    (hzero : ∀ w, Φ w 0 = w) (f : M → ℝ) (hf : Continuous f)
    (c : ℝ) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O)
    (hKlow : ∀ w ∈ K, c ≤ f w) (hKO : ∀ w ∈ K, f w = c → w ∈ O) :
    ∃ a > 0, ∀ w ∈ K, ∀ s t : ℝ, |s| < a → |t| < a →
      f (Φ w s) ≤ c → Φ w t ∈ O := by
  have hfst : Continuous (fun z : (ℝ × ℝ) × M => Φ z.2 z.1.1) :=
    hΦ.comp (continuous_fst.fst.prodMk continuous_snd)
  have hsnd : Continuous (fun z : (ℝ × ℝ) × M => Φ z.2 z.1.2) :=
    hΦ.comp (continuous_fst.snd.prodMk continuous_snd)
  let G : Set ((ℝ × ℝ) × M) := {z | c < f (Φ z.2 z.1.1) ∨ Φ z.2 z.1.2 ∈ O}
  have hG : IsOpen G := (isOpen_lt continuous_const (hf.comp hfst)).union (hO.preimage hsnd)
  have hG0 (w : M) (hw : w ∈ K) : (((0,0) : ℝ × ℝ),w) ∈ G := by
    change c < f (Φ w 0) ∨ Φ w 0 ∈ O
    rw [hzero]
    by_cases ht : c < f w
    · exact Or.inl ht
    · exact Or.inr (hKO _ hw (le_antisymm (le_of_not_gt ht) (hKlow _ hw)))
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ∀ w ∈ K, (z,w) ∈ G :=
    hK.eventually_forall_of_forall_eventually (fun w hw => hG.mem_nhds (hG0 w hw))
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨a,ha,?_⟩
  intro w hw s t hs ht hns
  have hb : (s,t) ∈ ball (0,0) a := by
    simpa [mem_ball,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using And.intro hs ht
  rcases hball hb w hw with h | h
  · exact (not_lt_of_ge hns h).elim
  · exact h

theorem uniform_flow_in_open {M : Type} [TopologicalSpace M]
    (Φ : M → ℝ → M) (hΦ : Continuous (fun z : ℝ × M => Φ z.2 z.1))
    (hzero : ∀ w, Φ w 0 = w) {K B : Set M} (hK : IsCompact K)
    (hB : IsOpen B) (hKB : K ⊆ B) :
    ∃ a > 0, ∀ w ∈ K, ∀ t : ℝ, |t| < a → Φ w t ∈ B := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ K, Φ w t ∈ B :=
    hK.eventually_forall_of_forall_eventually (fun w hw =>
      (hB.preimage hΦ).mem_nhds (by
        change Φ w 0 ∈ B
        rw [hzero]
        exact hKB hw))
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨a,ha,?_⟩
  intro w hw t ht
  exact hball (by simpa [mem_ball,Real.dist_eq] using ht) w hw

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem actual_normalized_flow_push
    {X K B : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact K)
    (hKX : K ⊆ X) (hB : IsOpen B) (hKB : K ⊆ B) :
    ∃ Φ : W U → ℝ → W U, (∀ w, Φ w 0 = w) ∧
      Continuous (fun z : ℝ × W U => Φ z.2 z.1) ∧
      ∃ a > 0, ∀ w ∈ K, ∀ t ∈ Ico 0 a,
        Φ w t ∈ X ∩ B ∧ (0 < t → N.c < N.ρ (Φ w t)) := by
  let L : Set (W U) := {w | N.ρ w = N.c}
  have hL : IsClosed L := isClosed_eq N.smooth.continuous continuous_const
  obtain ⟨D⟩ := ha_levelFieldTarget_holds X N (K ∩ L) (hK.inter_right hL) inter_subset_right
  obtain ⟨Φ,hzero,hcurve,_,_,_,_,hΦ⟩ :=
    ha_flowRegularityTarget_holds D.V D.smooth D.tangent D.compact
  have hc := hΦ.continuous
  have hlow (w : W U) (hw : w ∈ K) : N.c ≤ N.ρ w := (Set.ext_iff.mp N.eq w).mp (hKX hw)
  obtain ⟨a,ha,hloc⟩ := uniform_nonstrict_candidate_localization Φ hc hzero N.ρ
    N.smooth.continuous N.c hK D.N0_open hlow (fun w hw h => D.K_sub ⟨hw,h⟩)
  obtain ⟨b,hb,hstay⟩ := uniform_flow_in_open Φ hc hzero hK hB hKB
  refine ⟨Φ,hzero,hc,min a b,lt_min ha hb,?_⟩
  intro w hw t ht
  have ht_abs : |t| < a := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _)
  have ht_abs' : |t| < b := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_right _ _)
  have hband := hstay w hw t ht_abs'
  by_cases hs : N.c < N.ρ (Φ w t)
  · exact ⟨⟨(Set.ext_iff.mp N.eq _).mpr hs.le,hband⟩,fun _ => hs⟩
  have hnorm (v : ℝ) (hv : v ∈ Ioo (-a) a) : Φ w v ∈ D.N0 :=
    hloc w hw t v ht_abs (abs_lt.mpr hv) (le_of_not_gt hs)
  have hlevel := ha_flow_affine (hcurve w) N.ρ
    (fun y _ => N.smooth.mdifferentiableAt (by simp)) hnorm D.rate t (abs_lt.mp ht_abs)
  rw [hzero,one_mul] at hlevel
  refine ⟨⟨(Set.ext_iff.mp N.eq _).mpr ?_,hband⟩,?_⟩
  · change N.c ≤ N.ρ (Φ w t)
    rw [hlevel]
    linarith [hlow w hw,ht.1]
  · intro hp
    rw [hlevel]
    linarith [hlow w hw]

end Poincare4D.H1.Handle.I3StrictLower
