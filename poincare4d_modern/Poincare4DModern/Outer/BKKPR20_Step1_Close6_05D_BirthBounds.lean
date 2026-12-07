-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05D_BirthBounds.lean (sha256 29ac02cda045b66dc991915c17693497204943ebdcc3fb27cd732ac2a23ba2e2), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05C_StripBirths

/-!
Critical-set accounting and height confinement for the actual simultaneous
birth data. The bounds concern the edited height function, not just its
values at the birth centers.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

theorem w2_swarm_birth_family_critical_germs_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmBirthData5D F X p₀ W η)
    (hWlf : LocallyFinite W)
    (hWreg : ∀ i x, x ∈ W i → ¬ IsCriticalPt 5 F x) :
    let p₂ := fun i => (B.e_box i).symm (localBirth23_p2 (B.δ i))
    let p₃ := fun i => (B.e_box i).symm (localBirth23_p3 (B.δ i))
    (∀ x, IsCriticalPt 5 B.F_born x ↔
      IsCriticalPt 5 F x ∨ (∃ i, x = p₂ i) ∨ (∃ i, x = p₃ i)) ∧
    (∀ x, IsCriticalPt 5 F x → B.F_born =ᶠ[𝓝 x] F ∧
      ∀ᶠ y in 𝓝 x, B.X_born.toFun y = X.toFun y) ∧
    (∀ i, p₂ i ∈ B.K_box i ∧ p₃ i ∈ B.K_box i) := by
  intro p₂ p₃
  have hKlf := hWlf.subset (fun i => (B.hK_cpt i).2)
  have hKcl := hKlf.isClosed_iUnion (fun i => (B.hK_cpt i).1.isClosed)
  have hev : ∀ x, x ∉ ⋃ i, B.K_box i → B.F_born =ᶠ[𝓝 x] F ∧
      ∀ᶠ y in 𝓝 x, B.X_born.toFun y = X.toFun y := by
    intro x hx
    have he := hKcl.isOpen_compl.mem_nhds hx
    exact ⟨Filter.eventually_of_mem he fun y hy => B.hF_out y (by simpa using hy),
      Filter.eventually_of_mem he fun y hy => B.hX_out y (by simpa using hy)⟩
  have hP2 : ∀ i, localBirth23_p2 (B.δ i) ∈ Metric.ball (0 : Euc5) (B.R i / 2) := fun i => by
    rw [Metric.mem_ball, dist_zero_right]
    have hs : ‖localBirth23_p2 (B.δ i)‖ ^ 2 = (3 * B.δ i / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p2]
    have hp := B.hparams i
    nlinarith [norm_nonneg (localBirth23_p2 (B.δ i)), hp.1, hp.2.1, hp.2.2.1,
      hp.2.2.2.2.2.2.2.2.2, sq_nonneg (B.ρ i)]
  have hP3 : ∀ i, localBirth23_p3 (B.δ i) ∈ Metric.ball (0 : Euc5) (B.R i / 2) := fun i => by
    rw [Metric.mem_ball, dist_zero_right]
    have hs : ‖localBirth23_p3 (B.δ i)‖ ^ 2 = (3 * B.δ i / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p3]
    have hp := B.hparams i
    nlinarith [norm_nonneg (localBirth23_p3 (B.δ i)), hp.1, hp.2.1, hp.2.2.1,
      hp.2.2.2.2.2.2.2.2.2, sq_nonneg (B.ρ i)]
  have hKp : ∀ i, p₂ i ∈ B.K_box i ∧ p₃ i ∈ B.K_box i := by
    intro i
    rw [B.hK_eq i]
    have hle : B.R i / 2 ≤ 3 * B.R i / 4 := by linarith [(B.hparams i).1]
    exact ⟨⟨_, Metric.closedBall_subset_closedBall hle (Metric.ball_subset_closedBall (hP2 i)), rfl⟩,
      ⟨_, Metric.closedBall_subset_closedBall hle (Metric.ball_subset_closedBall (hP3 i)), rfl⟩⟩
  have hOld : ∀ x, IsCriticalPt 5 F x → x ∉ ⋃ i, B.K_box i := fun x hx hc => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    exact hWreg i x ((B.hK_cpt i).2 hi) hx
  refine ⟨fun x => ?_, fun x hx => hev x (hOld x hx), hKp⟩
  constructor
  · intro hx
    by_cases hK : x ∈ ⋃ i, B.K_box i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hK
      rw [B.hK_eq i] at hi
      obtain ⟨z, hz, rfl⟩ := hi
      have hzb : z ∈ Metric.ball (0 : Euc5) (B.R i) :=
        Metric.closedBall_subset_ball (by linarith [(B.hparams i).1]) hz
      rcases (B.hcrit_ball i z hzb).mp hx with h | h
      · exact Or.inr (Or.inl ⟨i, congrArg (B.e_box i).symm h⟩)
      · exact Or.inr (Or.inr ⟨i, congrArg (B.e_box i).symm h⟩)
    · exact Or.inl ((isCriticalPt_congr_of_eventuallyEq (hev x hK).1).mp hx)
  · rintro (hc | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (isCriticalPt_congr_of_eventuallyEq (hev x (hOld x hc)).1).mpr hc
    · exact (B.hcrit_ball i _ (Metric.ball_subset_ball (by linarith [(B.hparams i).1]) (hP2 i))).mpr (Or.inl rfl)
    · exact (B.hcrit_ball i _ (Metric.ball_subset_ball (by linarith [(B.hparams i).1]) (hP3 i))).mpr (Or.inr rfl)

/-- A smooth edit in a compact subset of an open height interval stays in
that interval if all critical values in the edit are strictly inside it. -/
theorem w2_swarm_compact_edit_strict_interval_5d
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {l u : ℝ}
    (hF : ∀ x ∈ W, F x ∈ Set.Ioo l u)
    (hout : ∀ x ∈ W, x ∉ K → g x = F x)
    (hcrit : ∀ x ∈ K, IsCriticalPt 5 g x → g x ∈ Set.Ioo l u) :
    ∀ x ∈ K, g x ∈ Set.Ioo l u := by
  intro x hx
  constructor
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hg.continuous.continuousOn
    suffices h : l < g z from h.trans_le (hmin hx)
    by_contra! hn
    have hall : ∀ y ∈ W, g z ≤ g y := fun y hy => by
      by_cases hk : y ∈ K
      · exact hmin hk
      · rw [hout y hy hk]
        exact hn.trans (hF y hy).1.le
    have hcont : ContinuousAt (extChartAt (𝓘(ℝ, Euc5)) z).symm
        (extChartAt (𝓘(ℝ, Euc5)) z z) :=
      (continuousOn_extChartAt_symm z).continuousAt (extChartAt_target_mem_nhds z)
    have hmem : W ∈ 𝓝 ((extChartAt (𝓘(ℝ, Euc5)) z).symm (extChartAt (𝓘(ℝ, Euc5)) z z)) := by
      rw [(extChartAt (𝓘(ℝ, Euc5)) z).left_inv (mem_extChartAt_source z)]
      exact hW.mem_nhds (hKW hz)
    have hloc : IsLocalMin (localRep 5 g z) (extChartAt (𝓘(ℝ, Euc5)) z z) := by
      filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
      change g ((extChartAt (𝓘(ℝ, Euc5)) z).symm (extChartAt (𝓘(ℝ, Euc5)) z z)) ≤
        g ((extChartAt (𝓘(ℝ, Euc5)) z).symm y)
      rw [(extChartAt (𝓘(ℝ, Euc5)) z).left_inv (mem_extChartAt_source z)]
      exact hall _ hy
    have hc := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
    exact (not_lt_of_ge hn) (hcrit z hz hc).1
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hg.continuous.continuousOn
    suffices h : g z < u from (hmax hx).trans_lt h
    by_contra! hn
    have hall : ∀ y ∈ W, g y ≤ g z := fun y hy => by
      by_cases hk : y ∈ K
      · exact hmax hk
      · rw [hout y hy hk]
        exact (hF y hy).2.le.trans hn
    have hcont : ContinuousAt (extChartAt (𝓘(ℝ, Euc5)) z).symm
        (extChartAt (𝓘(ℝ, Euc5)) z z) :=
      (continuousOn_extChartAt_symm z).continuousAt (extChartAt_target_mem_nhds z)
    have hmem : W ∈ 𝓝 ((extChartAt (𝓘(ℝ, Euc5)) z).symm (extChartAt (𝓘(ℝ, Euc5)) z z)) := by
      rw [(extChartAt (𝓘(ℝ, Euc5)) z).left_inv (mem_extChartAt_source z)]
      exact hW.mem_nhds (hKW hz)
    have hloc : IsLocalMax (localRep 5 g z) (extChartAt (𝓘(ℝ, Euc5)) z z) := by
      filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
      change g ((extChartAt (𝓘(ℝ, Euc5)) z).symm y) ≤
        g ((extChartAt (𝓘(ℝ, Euc5)) z).symm (extChartAt (𝓘(ℝ, Euc5)) z z))
      rw [(extChartAt (𝓘(ℝ, Euc5)) z).left_inv (mem_extChartAt_source z)]
      exact hall _ hy
    have hc := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
    exact (not_lt_of_ge hn) (hcrit z hz hc).2

theorem w2_swarm_birth_family_support_height_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmBirthData5D F X p₀ W η)
    (hWopen : ∀ i, IsOpen (W i))
    (hWpw : Pairwise (Disjoint on W))
    (hWheight : ∀ i x, x ∈ W i → |F x - F (p₀ i)| < η i) :
    ∀ i x, x ∈ B.K_box i → |B.F_born x - F (p₀ i)| < η i := by
  intro i
  have hH := w2_swarm_compact_edit_strict_interval_5d B.hF_sm (B.hK_cpt i).1 (hWopen i)
    (B.hK_cpt i).2 (l := F (p₀ i) - η i) (u := F (p₀ i) + η i)
    (fun x hx => by have hh := abs_lt.mp (hWheight i x hx); exact ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    (fun x hx hn => B.hF_out x fun j hj => by
      by_cases he : j = i
      · exact hn (he ▸ hj)
      · exact Set.disjoint_left.mp (hWpw he) ((B.hK_cpt j).2 hj) hx)
    (fun x hx hc => by
      rw [B.hK_eq i] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hzb : z ∈ Metric.ball (0 : Euc5) (B.R i) :=
        Metric.closedBall_subset_ball (by linarith [(B.hparams i).1]) hz
      rcases (B.hcrit_ball i z hzb).mp hc with rfl | rfl
      · exact ⟨(B.hvals i).1, (B.hvals i).2.1.trans (B.hvals i).2.2⟩
      · exact ⟨(B.hvals i).1.trans (B.hvals i).2.1, (B.hvals i).2.2⟩)
  intro x hx
  have hh := hH x hx
  exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

#print axioms w2_swarm_birth_family_critical_germs_5d
#print axioms w2_swarm_compact_edit_strict_interval_5d
#print axioms w2_swarm_birth_family_support_height_5d
end Poincare4DModern.Outer.Close6
