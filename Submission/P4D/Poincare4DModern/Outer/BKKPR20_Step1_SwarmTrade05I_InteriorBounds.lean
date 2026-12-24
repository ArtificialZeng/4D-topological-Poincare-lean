import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_ActualCancellations

set_option maxSynthPendingDepth 3

noncomputable section


/-! A bounded-spread edit agreeing at the ends of a positive old band
cannot create a nonpositive excursion inside it without a low critical.
This supplies the interior-range certificate without presuming detailed
support data from the cancellation engine. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

omit [SecondCountableTopology M] [LocallyCompactSpace M] in
theorem w2_swarm_no_low_excursion_5d
    {F g r : M → ℝ} (hF : Continuous F)
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g) (_hr : Continuous r)
    {X : SmoothVectorField 5 M} {R : ℝ} (hR : 0 ≤ R)
    (hnn : ∀ x, 0 ≤ X.lieDeriv g x)
    (hpos : ∀ x, 0 < X.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (hgb : ∀ x, -(1/2:ℝ) < g x)
    (hcrit : ∀ x, IsCriticalPt 5 g x → 0 < g x)
    {l u : ℝ} (hl : 0 < l) (_hlu : l < u)
    (hK : ∀ s, IsCompact {z | l ≤ F z ∧ F z ≤ u ∧ r z ≤ s})
    (hagree : ∀ x, F x ≤ l ∨ u ≤ F x → g x = F x) :
    ∀ x, 0 < F x → 0 < g x := by
  intro x hx
  by_contra! hbad
  have hxl : l < F x := by by_contra! hn; linarith [hagree x (.inl hn)]
  have hxu : F x < u := by by_contra! hn; linarith [hagree x (.inr hn)]
  let K₀ := {z | l ≤ F z ∧ F z ≤ u ∧ r z ≤ r x+R}
  let K := K₀ ∩ {z | g z ≤ 0}
  have hK₀ : IsCompact K₀ := hK _
  have hKc : IsCompact K := hK₀.inter_right (isClosed_le hg.continuous continuous_const)
  obtain ⟨Y,W,_,Φ,hW,hKW,_,_,_,hYW,_,⟨η,hη,hηrng,hηsmul⟩,hΦ0,hΦadd,hΦsm,hΦ⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK₀ isOpen_univ (Set.subset_univ _)
  have hyn : ∀ z, 0 ≤ Y.lieDeriv g z := by
    intro z
    unfold SmoothVectorField.lieDeriv
    rw [hηsmul z,map_smul,smul_eq_mul]
    exact mul_nonneg (hηrng z).1 (hnn z)
  have hmono : Monotone (fun t => g (Φ t x)) := monotone_of_deriv_nonneg
    (fun t => ((hΦ x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).differentiableAt)
    (fun t => by rw [((hΦ x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).deriv]; exact hyn _)
  have hval : ∀ t ≤ 0, g (Φ t x) ≤ 0 := fun t ht => by
    have hh := hmono ht
    change g (Φ t x) ≤ g (Φ 0 x) at hh
    rw [hΦ0] at hh
    exact hh.trans hbad
  have hcont : Continuous (fun t => F (Φ t x)) := hF.comp (continuousOn_univ.mp (hΦ x).1)
  have htrap : ∀ t ≥ 0, Φ (-t) x ∈ K := by
    intro t ht
    have hneg : -t ≤ 0 := by linarith
    have hl' : l ≤ F (Φ (-t) x) := by
      by_contra! hh
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hneg hcont.continuousOn
        (show l ∈ Set.Icc (F (Φ (-t) x)) (F (Φ 0 x)) from ⟨hh.le,by rw [hΦ0]; exact hxl.le⟩)
      have he' : F (Φ v x) = l := he
      have he'' := hagree (Φ v x) (.inl he'.le)
      linarith [hval v hv.2]
    have hu' : F (Φ (-t) x) ≤ u := by
      by_contra! hh
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hneg hcont.continuousOn
        (show u ∈ Set.Icc (F (Φ 0 x)) (F (Φ (-t) x)) from ⟨by rw [hΦ0]; exact hxu.le,hh.le⟩)
      have he' : F (Φ v x) = u := he
      have he'' := hagree (Φ v x) (.inr he'.ge)
      linarith [hval v hv.2]
    have hs := w2_nonnegative_smul_flow_spread_5d η (fun z => (hηrng z).1) hηsmul r R hR hspread
      Φ hΦ0 hΦadd hΦ x (-t) 0 hneg
    rw [hΦ0,abs_sub_comm] at hs
    exact ⟨⟨hl',hu',by linarith [(abs_le.mp hs).2]⟩,hval _ hneg⟩
  have hpK : ∀ z ∈ K, ¬ IsCriticalPt 5 g z := fun z hz hc => (not_lt_of_ge hz.2) (hcrit z hc)
  have hfin : {z ∈ K | IsCriticalPt 5 g z}.Finite := by
    apply Set.finite_empty.subset
    intro z hz
    exact False.elim (hpK z hz.1 hz.2)
  obtain ⟨z,hz,hzc,_⟩ := w2_backward_tendsto_critical_of_finite_compact_trap_5d Y g hg hyn
    Φ hΦ0 hΦadd (fun t => hΦsm.continuous.comp (continuous_const.prodMk continuous_id)) hΦ x
    (a := -(1/2:ℝ)) (fun t _ => (hgb (Φ (-t) x)).le) hKc htrap
    (fun z hz hc => by unfold SmoothVectorField.lieDeriv; rw [hYW z (hKW hz.1)]; exact (hpos z).mpr hc)
    hfin
  exact hpK z hz hzc

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

omit [SecondCountableTopology P] in
theorem w2_swarm_survivor_interior_bounds_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (A : W2SwarmUnleveledSurvivors5D T) :
    ∀ x, 0 < T.F_self x.1 → T.F_self x.1 < 5 → 0 < A.g x ∧ A.g x < 5 := by
  let F := T.F_self ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  let r := T.r_sm ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  have hK : ∀ s, IsCompact {z | (0.45:ℝ) ≤ F z ∧ F z ≤ 4.55 ∧ r z ≤ s} := by
    intro s
    convert T.toBoundedSpread.compact_int_band_sublevel s 0.45 4.55 (by norm_num) (by norm_num) using 1
    ext z
    simp only [Set.mem_ofPred_eq,F,r,Function.comp_apply]
    tauto
  have hcritical : ∀ x, IsCriticalPt 5 A.g x → 0 < A.g x ∧ A.g x < 5 := by
    intro x hx
    rcases A.hcharts x hx with ⟨h,_⟩|⟨h,_⟩ <;> rcases h with h|h
    · rw [h]; norm_num
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · rw [h]; norm_num
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hlo := w2_swarm_no_low_excursion_5d T.F_self_smooth_int.continuous A.hg T.r_sm_smooth_int.continuous
    A.hR A.hnn A.hpos A.hspread (fun x => (A.hb x).1) (fun x hx => (hcritical x hx).1)
    (by norm_num : (0:ℝ) < 0.45) (by norm_num : (0.45:ℝ) < 4.55) hK
    (fun x hx => (A.hends x hx).1)
  let F' := fun x => 5-F x
  let g' := fun x => 5-A.g x
  have hK' : ∀ s, IsCompact {z | (0.45:ℝ) ≤ F' z ∧ F' z ≤ 4.55 ∧ r z ≤ s} := by
    intro s
    convert hK s using 1
    ext z
    simp only [Set.mem_ofPred_eq,F']
    constructor <;> intro h <;> exact ⟨by linarith [h.2.1],by linarith [h.1],h.2.2⟩
  have hhi := w2_swarm_no_low_excursion_5d (F := F') (g := g') (X := A.Y.neg)
    (continuous_const.sub T.F_self_smooth_int.continuous) (contMDiff_const.sub A.hg) T.r_sm_smooth_int.continuous
    A.hR (fun x => by dsimp [g']; rw [w2_swarm_reflect_lie_5d A.hg]; exact A.hnn x)
    (fun x => by dsimp [g']; rw [w2_swarm_reflect_lie_5d A.hg,w2_swarm_reflect_crit_5d A.hg]; exact A.hpos x)
    (w2_swarm_neg_spread_5d A.hspread) (fun x => by dsimp [g']; linarith [(A.hb x).2])
    (fun x hx => by dsimp [g']; have h := hcritical x ((w2_swarm_reflect_crit_5d A.hg 5 x).mp hx); linarith [h.2])
    (by norm_num : (0:ℝ) < 0.45) (by norm_num : (0.45:ℝ) < 4.55) hK'
    (fun x hx => by
      have hh : F x ≤ 0.45 ∨ 4.55 ≤ F x := hx.elim (fun h => Or.inr (by dsimp [F'] at h; linarith)) (fun h => Or.inl (by dsimp [F'] at h; linarith))
      dsimp [g',F']; rw [(A.hends x hh).1]; rfl)
  intro x hx hxx
  refine ⟨hlo x hx,?_⟩
  have hh := hhi x (by dsimp [F',F]; linarith)
  dsimp [g'] at hh
  linarith

#print axioms w2_swarm_no_low_excursion_5d
#print axioms w2_swarm_survivor_interior_bounds_5d
end Poincare4DModern.Outer
