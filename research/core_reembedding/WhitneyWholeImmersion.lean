import WhitneyChartTransport
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Whole-source Whitney surgery for the actual connected-finger map.
The geometric clean-neighborhood and seam-avoidance inputs are explicit;
their concrete polynomial construction is the ConnectedWhitneyMove consumer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyWholeImmersion
open Set Metric Topology KinkyPlumbing Filter
open scoped ContDiff Manifold

def moved (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient) (t : ℝ) (z : Plane) : Ambient := by
  classical
  exact if 0 < z.re then Φ t (ConnectedFinger.map (s ^ 2) z)
    else ConnectedFinger.map (s ^ 2) z

theorem moved_initial (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient)
    (hzero : ∀ t, t ≤ 0 → ∀ x, Φ t x = x) (t : ℝ) (ht : t ≤ 0) (z : Plane) :
    moved s Φ t z = ConnectedFinger.map (s ^ 2) z := by
  unfold moved
  split_ifs <;> simp [hzero t ht]

theorem moved_fixed (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient) {C : Set Ambient}
    (hfix : ∀ t x, x ∉ C → Φ t x = x) (t : ℝ) (z : Plane)
    (hz : ConnectedFinger.map (s ^ 2) z ∉ C) :
    moved s Φ t z = ConnectedFinger.map (s ^ 2) z := by
  unfold moved
  split_ifs <;> simp [hfix t _ hz]

theorem contDiff_moved (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × Ambient => Φ p.1 p.2))
    {C : Set Ambient} (hC : IsClosed C) (hfix : ∀ t x, x ∉ C → Φ t x = x)
    (hseam : ∀ z : Plane, z.re = 0 → ConnectedFinger.map (s ^ 2) z ∉ C) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => moved s Φ p.1 p.2) := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × Plane => ConnectedFinger.map (s ^ 2) p.2) :=
    (ConnectedFinger.contDiff_map (s ^ 2)).comp contDiff_snd
  have hpos : ContDiff ℝ ∞ (fun p : ℝ × Plane => Φ p.1 (ConnectedFinger.map (s ^ 2) p.2)) :=
    hΦ.comp (contDiff_fst.prodMk hF)
  have hre : Continuous (fun p : ℝ × Plane => p.2.re) := Complex.continuous_re.comp continuous_snd
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : 0 < p.2.re
  · apply hpos.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hre).mem_nhds hp] with q hq
    exact ite_eq_left hq
  · by_cases hn : p.2.re < 0
    · apply hF.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt hre continuous_const).mem_nhds hn] with q hq
      exact ite_eq_right (not_lt.mpr (le_of_lt hq))
    · have hz : p.2.re = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      apply hF.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(hC.isOpen_compl.preimage hF.continuous).mem_nhds (hseam p.2 hz)] with q hq
      exact moved_fixed s Φ hfix q.1 q.2 hq

theorem positive_inj (s : ℝ) : InjOn (ConnectedFinger.map (s ^ 2)) {z : Plane | 0 < z.re} := by
  intro z hz w hw he
  change 0 < z.re at hz
  change 0 < w.re at hw
  rcases (ConnectedFinger.map_eq_iff (s ^ 2) z w).mp he with h | h
  · exact h
  · rcases h.2.2 with h | h
    · linarith [h.2]
    · linarith [h.1]

theorem isImmersionAt_moved (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient)
    {C : Set Ambient} (hC : IsClosed C) (hfix : ∀ t x, x ∉ C → Φ t x = x)
    (hseam : ∀ z : Plane, z.re = 0 → ConnectedFinger.map (s ^ 2) z ∉ C)
    (t : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (moved s Φ t) z := by
  have hF := ConnectedFinger.isImmersionAt_map (s ^ 2) z
  by_cases hp : 0 < z.re
  · apply (hF.comp_diffeomorph (Φ t)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp] with w hw
    exact (ite_eq_left hw).symm
  · by_cases hn : z.re < 0
    · apply hF.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hn] with w hw
      exact (ite_eq_right (not_lt.mpr (le_of_lt hw))).symm
    · have hz : z.re = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      apply hF.congr_of_eventuallyEq
      filter_upwards [(hC.isOpen_compl.preimage (ConnectedFinger.contDiff_map (s ^ 2)).continuous).mem_nhds
        (hseam z hz)] with w hw
      exact (moved_fixed s Φ hfix t w hw).symm

theorem nonpositive_inj (s : ℝ) : InjOn (ConnectedFinger.map (s ^ 2)) {z : Plane | z.re ≤ 0} := by
  intro z hz w hw he
  change z.re ≤ 0 at hz
  change w.re ≤ 0 at hw
  rcases (ConnectedFinger.map_eq_iff (s ^ 2) z w).mp he with h | h
  · exact h
  · rcases h.2.2 with h | h
    · linarith [h.1]
    · linarith [h.2]

theorem compact_support_invariant (Φ : Ambient ≃ₘ[ℝ] Ambient) {C : Set Ambient}
    (hfix : ∀ x, x ∉ C → Φ x = x) : MapsTo Φ C C := by
  intro x hx
  by_contra hn
  have he : Φ x = x := Φ.injective (hfix (Φ x) hn)
  exact hn (he.symm ▸ hx)

/-- Compact ambient support pulls back to genuine compact SOURCE support
for this immersion. Thus the surgery fixes its entire remote boundary. -/
theorem compact_preimage (s : ℝ) {C : Set Ambient} (hC : IsCompact C) :
    IsCompact (ConnectedFinger.map (s ^ 2) ⁻¹' C) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨hC.isClosed.preimage (ConnectedFinger.contDiff_map (s ^ 2)).continuous,?_⟩
  obtain ⟨M,hM⟩ := hC.isBounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2*M+1,fun z hz => ?_⟩
  have hn : ‖(ConnectedFinger.map (s ^ 2) z).1‖ ≤ M :=
    (norm_fst_le _).trans (hM _ hz)
  have hx2 : z.re ^ 2 ≤ M := by
    have hh := (Complex.re_le_norm (ConnectedFinger.map (s ^ 2) z).1).trans hn
    simpa only [ConnectedFinger.map_fst_re] using hh
  have hy : |z.im| ≤ M := by
    have hh := (Complex.abs_im_le_norm (ConnectedFinger.map (s ^ 2) z).1).trans hn
    simpa only [ConnectedFinger.map_fst_im] using hh
  have hx : |z.re| ≤ M+1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (z.re+1/2)],
    by nlinarith [sq_nonneg (z.re-1/2)]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem proper_moved (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient)
    {C : Set Ambient} (hC : IsCompact C) (hfix : ∀ t x, x ∉ C → Φ t x = x)
    (t : ℝ) (hcont : Continuous (moved s Φ t)) : IsProperMap (moved s Φ t) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcont,fun {K} hK => ?_⟩
  apply (compact_preimage s (hK.union hC)).of_isClosed_subset
    (hK.isClosed.preimage hcont)
  intro z hz
  by_cases hc : ConnectedFinger.map (s ^ 2) z ∈ C
  · exact Or.inr hc
  · exact Or.inl (by simpa only [mem_preimage, moved_fixed s Φ hfix t z hc] using hz)

theorem injective_moved_final (s : ℝ) (Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient)
    {C A B : Set Ambient} (hfix : ∀ t x, x ∉ C → Φ t x = x)
    (hpos : ∀ z : Plane, 0 < z.re → ConnectedFinger.map (s ^ 2) z ∈ C →
      ConnectedFinger.map (s ^ 2) z ∈ A)
    (hneg : ∀ z : Plane, z.re ≤ 0 → ConnectedFinger.map (s ^ 2) z ∈ C →
      ConnectedFinger.map (s ^ 2) z ∈ B)
    (hcross : ∀ z w : Plane, 0 < z.re → w.re ≤ 0 →
      ConnectedFinger.map (s ^ 2) z = ConnectedFinger.map (s ^ 2) w →
        ConnectedFinger.map (s ^ 2) z ∈ A ∧ ConnectedFinger.map (s ^ 2) w ∈ B)
    (hdisj : Disjoint (Φ 1 '' A) B) : Function.Injective (moved s Φ 1) := by
  classical
  have hsep (z w : Plane) (hz : 0 < z.re) (hw : w.re ≤ 0) :
      Φ 1 (ConnectedFinger.map (s ^ 2) z) ≠ ConnectedFinger.map (s ^ 2) w := by
    intro he
    by_cases hc : ConnectedFinger.map (s ^ 2) z ∈ C
    · have hc' : ConnectedFinger.map (s ^ 2) w ∈ C :=
        he ▸ compact_support_invariant (Φ 1) (hfix 1) hc
      exact disjoint_left.mp hdisj ⟨_,hpos z hz hc,he⟩ (hneg w hw hc')
    · have hzw : ConnectedFinger.map (s ^ 2) z = ConnectedFinger.map (s ^ 2) w :=
        (hfix 1 _ hc).symm.trans he
      have ha := hcross z w hz hw hzw
      exact disjoint_left.mp hdisj ⟨_,ha.1,he⟩ ha.2
  intro z w he
  by_cases hz : 0 < z.re
  · by_cases hw : 0 < w.re
    · apply positive_inj s hz hw
      apply (Φ 1).injective
      change Φ 1 (ConnectedFinger.map (s ^ 2) z) = Φ 1 (ConnectedFinger.map (s ^ 2) w)
      simpa only [moved,ite_eq_left hz,ite_eq_left hw] using he
    · exact False.elim (hsep z w hz (le_of_not_gt hw)
        (by simpa only [moved,ite_eq_left hz,ite_eq_right hw] using he))
  · by_cases hw : 0 < w.re
    · exact False.elim (hsep w z hw (le_of_not_gt hz)
        (by simpa only [moved,ite_eq_left hw,ite_eq_right hz] using he.symm))
    · apply nonpositive_inj s (le_of_not_gt hz) (le_of_not_gt hw)
      simpa only [moved,ite_eq_right hz,ite_eq_right hw] using he

end Poincare4D.CoreReembedding.WhitneyWholeImmersion
