import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A finite collection of disjoint round holes does not obstruct the
base-coordinate continuation of the meridian. Explicit radial retraction
of a polygonal path avoids every removed disk. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

def cdx25B_retainedPush {n : ℕ} (u : Fin n → Euc 2) (δ : Fin n → ℝ) (x : Euc 2) : Euc 2 :=
  x + ∑ j, (max 0 (δ j - ‖x-u j‖) / ‖x-u j‖) • (x-u j)

lemma cdx25B_retainedPush_fix {n : ℕ} {u : Fin n → Euc 2} {δ : Fin n → ℝ} {x : Euc 2}
    (h : ∀ j, δ j ≤ ‖x-u j‖) : cdx25B_retainedPush u δ x = x := by
  unfold cdx25B_retainedPush
  have hsum : (∑ j, (max 0 (δ j - ‖x-u j‖) / ‖x-u j‖) • (x-u j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [max_eq_left (sub_nonpos.mpr (h j)), zero_div, zero_smul]
  rw [hsum, add_zero]

lemma cdx25B_retainedPush_continuousOn {n : ℕ} (u : Fin n → Euc 2) (δ : Fin n → ℝ) :
    ContinuousOn (cdx25B_retainedPush u δ) {x | ∀ j, x ≠ u j} := by
  unfold cdx25B_retainedPush
  refine continuousOn_id.add (continuousOn_finsetSum _ fun j _ => ?_)
  have hdiff : ContinuousOn (fun x : Euc 2 => x - u j) {x | ∀ j, x ≠ u j} :=
    continuousOn_id.sub continuousOn_const
  have hnum : Continuous (fun x : Euc 2 => max 0 (δ j - ‖x-u j‖)) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  exact (hnum.continuousOn.div hdiff.norm
    (fun x hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j)))).smul hdiff

set_option maxHeartbeats 600000 in
theorem cdx25B_retainedPush_mem
    {n : ℕ} {R : ℝ} {u : Fin n → Euc 2} {δ : Fin n → ℝ}
    (hδ : ∀ j, 0 < δ j)
    (hroom : ∀ j, ‖u j‖ + δ j < R)
    (hgap : Pairwise fun i j => δ i + δ j < ‖u i-u j‖)
    {x : Euc 2} (hx : ‖x‖ < R) (hcent : ∀ j, x ≠ u j) :
    ‖cdx25B_retainedPush u δ x‖ < R ∧
      ∀ j, δ j ≤ ‖cdx25B_retainedPush u δ x - u j‖ := by
  by_cases hclear : ∀ j, δ j ≤ ‖x-u j‖
  · rw [cdx25B_retainedPush_fix hclear]
    exact ⟨hx, hclear⟩
  · push Not at hclear
    obtain ⟨j, hj⟩ := hclear
    have hd : 0 < ‖x-u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcent j))
    have hOthers (k : Fin n) (hk : k ≠ j) : δ k ≤ ‖x-u k‖ := by
      have ht : ‖u j-u k‖ ≤ ‖x-u j‖ + ‖x-u k‖ := by
        calc ‖u j-u k‖ = ‖(u j-x)+(x-u k)‖ := by congr 1; abel
          _ ≤ ‖u j-x‖ + ‖x-u k‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      linarith [hgap (Ne.symm hk)]
    have hF : cdx25B_retainedPush u δ x = u j + (δ j / ‖x-u j‖) • (x-u j) := by
      unfold cdx25B_retainedPush
      rw [Finset.sum_eq_single j]
      · rw [max_eq_right (sub_nonneg.mpr hj.le)]
        have hr : 1 + (δ j - ‖x-u j‖) / ‖x-u j‖ = δ j / ‖x-u j‖ := by field_simp; ring
        calc x + ((δ j - ‖x-u j‖) / ‖x-u j‖) • (x-u j)
            = u j + (1 + (δ j - ‖x-u j‖) / ‖x-u j‖) • (x-u j) := by
                rw [add_smul, one_smul]; abel
          _ = _ := by rw [hr]
      · intro k _ hk
        rw [max_eq_left (sub_nonpos.mpr (hOthers k hk)), zero_div, zero_smul]
      · simp
    have hn : ‖(δ j / ‖x-u j‖) • (x-u j)‖ = δ j := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hδ j).le hd.le), div_mul_cancel₀ _ hd.ne']
    have hdist : ‖cdx25B_retainedPush u δ x - u j‖ = δ j := by
      rw [hF, add_sub_cancel_left, hn]
    refine ⟨by rw [hF]; exact (norm_add_le _ _).trans_lt (by rw [hn]; exact hroom j), ?_⟩
    intro k
    by_cases hk : k = j
    · subst k; rw [hdist]
    · have ht : ‖u j-u k‖ ≤ δ j + ‖cdx25B_retainedPush u δ x-u k‖ := by
        calc ‖u j-u k‖ =
            ‖(u j-cdx25B_retainedPush u δ x)+(cdx25B_retainedPush u δ x-u k)‖ := by congr 1; abel
          _ ≤ ‖u j-cdx25B_retainedPush u δ x‖ + ‖cdx25B_retainedPush u δ x-u k‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev, hdist]
      linarith [hgap (Ne.symm hk)]

set_option maxHeartbeats 600000 in
/-- A path between any two points of the inner retained disk, including
points on its puncture seams. Its whole image stays in the inner disk
and avoids every open puncture. -/
theorem cdx25B_exists_retainedBasePath
    {n : ℕ} {R : ℝ} {u : Fin n → Euc 2} {δ : Fin n → ℝ}
    (hR : 0 < R)
    (hδ : ∀ j, 0 < δ j) (hroom : ∀ j, ‖u j‖ + δ j < R)
    (hgap : Pairwise fun i j => δ i + δ j < ‖u i-u j‖)
    {a b : Euc 2}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R)
    (ha_clear : ∀ j, δ j ≤ ‖a-u j‖) (hb_clear : ∀ j, δ j ≤ ‖b-u j‖) :
    ∃ γ : Path a b, ∀ t : unitInterval, ‖γ t‖ < R ∧ ∀ j, δ j ≤ ‖γ t-u j‖ := by
  classical
  let S : Finset (Euc 2) := Finset.univ.image u
  have haS : a ∉ S := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := ha_clear j; rw [hj, sub_self, norm_zero] at hh
    linarith [hδ j]
  have hbS : b ∉ S := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := hb_clear j; rw [hj, sub_self, norm_zero] at hh
    linarith [hδ j]
  obtain ⟨c, hc, hac, hcb⟩ := exists_two_segment_path_avoiding_finset_2d hR S ha hb haS hbS
  let γ₀ := (Path.segment a c).trans (Path.segment c b)
  have hγ₀ (t : unitInterval) : ‖γ₀ t‖ < R ∧ ∀ j, γ₀ t ≠ u j := by
    have ht : γ₀ t ∈ Set.range γ₀ := ⟨t,rfl⟩
    have hh (a' b' : Euc 2) (ha' : ‖a'‖ < R) (hb' : ‖b'‖ < R)
        (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1-s) • a' + s • b' ∉ (S : Set (Euc 2)))
        (v : unitInterval) :
        ‖(Path.segment a' b') v‖ < R ∧ ∀ j, (Path.segment a' b') v ≠ u j := by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      refine ⟨?_, fun j he => h v.1 v.2 ?_⟩
      · exact mem_ball_zero_iff.mp ((convex_ball (0 : Euc 2) R)
          (mem_ball_zero_iff.mpr ha') (mem_ball_zero_iff.mpr hb')
          (sub_nonneg.mpr v.2.2) v.2.1 (by ring))
      · rw [he]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    dsimp only [γ₀] at ht
    rw [Path.trans_range] at ht
    rcases ht with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [← hv]; exact hh a c ha hc hac v
    · rw [← hv]; exact hh c b hc hb hcb v
  let F := cdx25B_retainedPush u δ
  let γ : Path a b :=
    { toFun := F ∘ γ₀
      continuous_toFun := (cdx25B_retainedPush_continuousOn u δ).comp_continuous
        γ₀.continuous (fun t => (hγ₀ t).2)
      source' := by
        change F (γ₀ 0) = a
        rw [γ₀.source]; exact cdx25B_retainedPush_fix ha_clear
      target' := by
        change F (γ₀ 1) = b
        rw [γ₀.target]; exact cdx25B_retainedPush_fix hb_clear }
  refine ⟨γ, fun t => ?_⟩
  exact cdx25B_retainedPush_mem hδ hroom hgap (hγ₀ t).1 (hγ₀ t).2

#print axioms cdx25B_retainedPush_mem
#print axioms cdx25B_exists_retainedBasePath
end Poincare4DModern.Core
