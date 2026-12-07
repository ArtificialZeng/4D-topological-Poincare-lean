-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_OuterTransits.lean (sha256 09a4401da2ed46a1bebf78e17193686fb7c04c9dd3e6bb0de96eaafd922698de), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_BirthPlacement
import Batteries.Tactic.OpenPrivate

/-!
Outer-height vertical passages of the actual blended birth field.
The straight passages are parametrized by the original local height;
both the old and edited fields have the same positive direction there.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private hasDerivAt_mkEuc5' from Poincare4DModern.Outer.BKKPR20_Step1_Close6_02A_BirthAdapted5D

private theorem w2_swarm_vertical_ray_of_chart
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (e : OpenPartialHomeomorph M Euc5)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (X : SmoothVectorField 5 M)
    (x₀ x₁ x₃ x₄ a b : ℝ)
    (htarget : ∀ t ∈ Set.Icc a b, mkEuc5 x₀ x₁ t x₃ x₄ ∈ e.target)
    (hvert : ∀ t ∈ Set.Ioo a b, ∃ k : ℝ, 0 < k ∧
      chartVec e X.toFun (mkEuc5 x₀ x₁ t x₃ x₄) = k • mkEuc5 0 0 1 0 0) :
    IsPosCollinearCurve X (fun t => e.symm (mkEuc5 x₀ x₁ t x₃ x₄)) a b := by
  let z : ℝ → Euc5 := fun t => mkEuc5 x₀ x₁ t x₃ x₄
  have hd : ∀ t, HasDerivAt z (mkEuc5 0 0 1 0 0) t := fun t =>
    hasDerivAt_mkEuc5' (hasDerivAt_const t _) (hasDerivAt_const t _) (hasDerivAt_id t)
      (hasDerivAt_const t _) (hasDerivAt_const t _)
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : ContinuousOn (fun t => e.symm (z t)) (Set.Icc a b) :=
    e.continuousOn_symm.comp hz.continuousOn htarget
  refine ⟨hg, ?_⟩
  intro t ht
  obtain ⟨k, hk, hv⟩ := hvert t ht
  have hyt := htarget t (Set.Ioo_subset_Icc_self ht)
  have hsrc := e.map_target hyt
  let Y := SmoothVectorField.smul (fun _ : M => k⁻¹) contMDiff_const X
  have heq : ∀ (d : OpenPartialHomeomorph M Euc5), e.symm (z t) ∈ d.source →
      chartVec d Y.toFun (d (e.symm (z t))) =
        k⁻¹ • chartVec d X.toFun (d (e.symm (z t))) := by
    intro d hds
    unfold chartVec Y SmoothVectorField.smul
    rw [d.left_inv hds, map_smul, map_smul]
  have hde : HasDerivAt (fun τ => e (e.symm (z τ)))
      (chartVec e Y.toFun (e (e.symm (z t)))) t := by
    rw [heq e hsrc, e.right_inv hyt]
    change HasDerivAt (fun τ => e (e.symm (z τ))) (k⁻¹ • chartVec e X.toFun (z t)) t
    rw [show chartVec e X.toFun (z t) = k • mkEuc5 0 0 1 0 0 from hv,
      smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    exact (hd t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ =>
        e.right_inv (htarget τ (Set.Ioo_subset_Icc_self hτ)))
  refine ⟨k⁻¹, inv_pos.mpr hk, fun d hdmem hds => ?_⟩
  have hder := Y.hasDerivAt_chart_of_chart he hdmem
    ((hg.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)) hsrc hds hde
  rwa [heq d hds] at hder

/-- Vertical height passages through the blended outer annulus.
In particular, the original and born height functions coincide at every
point of the passage. -/
theorem w2_swarm_birth_outer_vertical_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (i : ι) (x₀ x₁ x₃ x₄ a b : ℝ)
    (hball : ∀ t ∈ Set.Icc a b, mkEuc5 x₀ x₁ t x₃ x₄ ∈ Metric.closedBall (0 : Euc5) (B.R i))
    (hheight : ∀ t ∈ Set.Icc a b, B.ρ i ^ 2 + 7 * B.δ i ≤ |t|) :
    let γ := fun t => (B.e_box i).symm (mkEuc5 x₀ x₁ t x₃ x₄)
    IsPosCollinearCurve X γ a b ∧ IsPosCollinearCurve B.X_born γ a b ∧
    (∀ t ∈ Set.Icc a b, F (γ t) = F (p₀ i) + t ∧ B.F_born (γ t) = F (p₀ i) + t) := by
  intro γ
  have htgt := fun t ht => B.hcb_R i (hball t ht)
  refine ⟨w2_swarm_vertical_ray_of_chart _ (B.he_ma i) X _ _ _ _ _ _ htgt ?_,
    w2_swarm_vertical_ray_of_chart _ (B.he_ma i) B.X_born _ _ _ _ _ _ htgt ?_, ?_⟩
  · intro t ht
    have h := hball t (Set.Ioo_subset_Icc_self ht)
    exact ⟨_, B.hbox_pos i _ h, B.hbox_X i _ h⟩
  · intro t ht
    exact B.houter_X i _ (hball t (Set.Ioo_subset_Icc_self ht)) (by
      simpa using hheight t (Set.Ioo_subset_Icc_self ht))
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa [γ] using B.hbox_F i _ (htgt t ht)
    · have hp := B.hparams i
      have hf := localBirth23Fun_eq_proj2_of_out hp.2.1 hp.2.2.1
        (y := mkEuc5 x₀ x₁ t x₃ x₄) (Or.inr (by
          simp only [mkEuc5_two]
          linarith [hheight t ht, hp.2.2.1]))
      change B.F_born ((B.e_box i).symm (mkEuc5 x₀ x₁ t x₃ x₄)) = _
      rw [B.hF_cb i _ (hball t ht), hf]
      simp

/-- The two actual local attaching circles reach the outside of their
compact birth support by straight, positive-collinear passages with the
same angular parameter. The outside points belong to the unmodified
field of the simultaneous birth family. -/
theorem w2_swarm_birth_circular_outer_transits_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W))
    (i : ι) (top : Bool) :
    let r := if top then B.r_top i else B.r_bot i
    let c := B.ρ i ^ 2 + 7 * B.δ i
    let h := Real.sqrt (B.R i ^ 2 - r ^ 2)
    let z := fun θ t => if top then mkEuc5 0 0 t (r * Real.cos θ) (r * Real.sin θ)
      else mkEuc5 (r * Real.cos θ) (r * Real.sin θ) t 0 0
    let γ := fun θ t => (B.e_box i).symm (z θ t)
    let a := if top then c else -h
    let b := if top then h else -c
    0 < r ∧ 0 < c ∧ c < h ∧
    (∀ θ t, t ∈ Set.Icc a b → z θ t ∈ Metric.closedBall 0 (B.R i)) ∧
    (∀ θ, IsPosCollinearCurve X (γ θ) a b ∧ IsPosCollinearCurve B.X_born (γ θ) a b) ∧
    (∀ θ t, t ∈ Set.Icc a b → γ θ t ∈ W i ∧
      F (γ θ t) = F (p₀ i) + t ∧ B.F_born (γ θ t) = F (p₀ i) + t) ∧
    (∀ θ j, γ θ (if top then h else -h) ∉ B.K_box j) := by
  intro r c h z γ a b
  have hp := B.hparams i
  have hr : 0 < r ∧ r < B.ρ i := by
    cases top
    · exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
    · exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  have hc : 0 < c := by dsimp [c]; nlinarith [hp.2.2.1, sq_nonneg (B.ρ i)]
  have hsmall : r + c < B.R i / 2 := by
    dsimp [c]
    linarith [hr.2, hp.2.2.2.2.2.2.2.2.2, hp.2.2.1]
  have hharg : 0 < B.R i ^ 2 - r ^ 2 := by
    have hlt : r < B.R i := by linarith [hsmall]
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < B.R i + r by linarith [hp.1,hr.1])]
  have hhsq : h ^ 2 = B.R i ^ 2 - r ^ 2 := Real.sq_sqrt hharg.le
  have hhpos : 0 < h := Real.sqrt_pos.2 hharg
  have hch : c < h := by
    have hsum : (r + c)^2 < B.R i ^ 2 := by
      nlinarith [mul_pos (show 0 < B.R i - (r+c) by linarith [hsmall,hp.1])
        (show 0 < B.R i + (r+c) by linarith [hr.1,hc,hp.1])]
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ c+h by linarith),
      mul_pos hr.1 hc]
  have hnorm : ∀ θ t, ‖z θ t‖ ^ 2 = r ^ 2 + t ^ 2 := fun θ t => by
    rw [norm_sq_euc5]
    cases top <;> simp [z]
    all_goals nlinarith [Real.sin_sq_add_cos_sq θ,
      congrArg (fun v : ℝ => r^2 * v) (Real.sin_sq_add_cos_sq θ)]
  have htab : ∀ t ∈ Set.Icc a b, c ≤ |t| ∧ |t| ≤ h := by
    intro t ht
    have h₁ := ht.1
    have h₂ := ht.2
    cases top
    · change -h ≤ t at h₁
      change t ≤ -c at h₂
      rw [abs_of_nonpos (by linarith : t ≤ 0)]
      exact ⟨by linarith, by linarith⟩
    · change c ≤ t at h₁
      change t ≤ h at h₂
      rw [abs_of_nonneg (by linarith : 0 ≤ t)]
      exact ⟨h₁,h₂⟩
  have hball : ∀ θ t, t ∈ Set.Icc a b → z θ t ∈ Metric.closedBall 0 (B.R i) := by
    intro θ t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht' := htab t ht
    have htsq : t^2 ≤ h^2 := by
      rw [← sq_abs t]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (add_nonneg hhpos.le (abs_nonneg t))]
    by_contra! hn
    nlinarith [hnorm θ t, hhsq, mul_pos (sub_pos.mpr hn)
      (show 0 < ‖z θ t‖ + B.R i by linarith [norm_nonneg (z θ t),hp.1])]
  have htrans : ∀ θ, IsPosCollinearCurve X (γ θ) a b ∧
      IsPosCollinearCurve B.X_born (γ θ) a b ∧
      ∀ t ∈ Set.Icc a b, F (γ θ t) = F (p₀ i) + t ∧ B.F_born (γ θ t) = F (p₀ i) + t := by
    intro θ
    cases top
    · exact w2_swarm_birth_outer_vertical_5d B i (r * Real.cos θ) (r * Real.sin θ) 0 0 a b
        (hball θ) (fun t ht => (htab t ht).1)
    · exact w2_swarm_birth_outer_vertical_5d B i 0 0 (r * Real.cos θ) (r * Real.sin θ) a b
        (hball θ) (fun t ht => (htab t ht).1)
  refine ⟨hr.1,hc,hch,hball,fun θ => ⟨(htrans θ).1,(htrans θ).2.1⟩,?_,?_⟩
  · intro θ t ht
    exact ⟨B.hW_R i ⟨_, hball θ t ht, rfl⟩,(htrans θ).2.2 t ht⟩
  · intro θ j
    let t := if top then h else -h
    have ht : t ∈ Set.Icc a b := by
      cases top
      · change -h ≤ -h ∧ -h ≤ -c
        exact ⟨le_rfl, neg_le_neg hch.le⟩
      · change c ≤ h ∧ h ≤ h
        exact ⟨hch.le,le_rfl⟩
    have hy := hball θ t ht
    have hxW : γ θ t ∈ W i := B.hW_R i ⟨_, hy, rfl⟩
    intro hxK
    by_cases hji : j = i
    · subst j
      rw [B.hK_eq i] at hxK
      obtain ⟨w,hw,he⟩ := hxK
      have hw' : w ∈ Metric.closedBall (0:Euc5) (B.R i) :=
        Metric.closedBall_subset_closedBall (by linarith [hp.1]) hw
      have heq := (B.e_box i).symm.injOn (B.hcb_R i hw') (B.hcb_R i hy) he
      have hnormeq : ‖z θ t‖ ^ 2 = B.R i ^ 2 := by
        rw [hnorm]
        have htsq : t^2 = h^2 := by cases top <;> simp [t]
        rw [htsq,hhsq]
        ring
      rw [heq,Metric.mem_closedBall,dist_zero_right] at hw
      nlinarith [sq_nonneg (‖z θ t‖ - 3 * B.R i / 4),
        mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 3 * B.R i / 4 + ‖z θ t‖ by
          linarith [hp.1,norm_nonneg (z θ t)])]
    · exact Set.disjoint_left.mp (hWpw hji) ((B.hK_cpt j).2 hxK) hxW

#print axioms w2_swarm_birth_outer_vertical_5d
#print axioms w2_swarm_birth_circular_outer_transits_5d
end Poincare4DModern.Outer.Close6
