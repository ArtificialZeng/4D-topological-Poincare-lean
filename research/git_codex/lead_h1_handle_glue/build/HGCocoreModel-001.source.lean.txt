import HGZMap

/-! A globally continuous, coordinate-aligned parametrization of the model cocore. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def hg_cocoreInput (p : Placement) {k : ℕ} (q : CD k) : CD k :=
  match p with
  | .half _ => (q.1, max q.2 0)
  | _ => q

lemma hg_cocoreInput_continuous (p : Placement) (k : ℕ) : Continuous (@hg_cocoreInput p k) := by
  cases p <;> unfold hg_cocoreInput <;> fun_prop

lemma hg_cocoreInput_eq (p : Placement) {k : ℕ} {q : CD k} (hq : q ∈ cocoreDom p k) :
    hg_cocoreInput p q = q := by
  cases p with
  | interior => rfl
  | mixed s => rfl
  | half s =>
    have h := hq.2
    change (q.1, max q.2 0) = q
    rw [max_eq_left h]

lemma hg_cocoreDom_subset_ball (p : Placement) (k : ℕ) : cocoreDom p k ⊆ closedBall 0 1 := by
  cases p <;> intro q hq
  · exact hq
  · exact hq.1
  · exact hq

def hg_cocoreParam (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) (r : ℝ) (q : CD k) : MS k :=
  (0, hg_zMap k h1 h2 r (hg_cocoreInput p q))

lemma hg_cocoreParam_continuous (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) : Continuous (hg_cocoreParam p k h1 h2 r) :=
  continuous_const.prodMk ((hg_zMap_continuous k h1 h2 hr).comp (hg_cocoreInput_continuous p k))

lemma hg_cocoreParam_open (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (q : CD k) :
    hg_cocoreParam p k h1 h2 r q ∈ modelOpen p k := by
  have hn : ‖(hg_cocoreParam p k h1 h2 r q).2‖ ≤ r := by
    rw [hg_cocoreParam, hg_zMap_norm k h1 h2 hr.le]
    exact mul_le_of_le_one_right hr.le (min_le_left _ _)
  refine ⟨?_, by simp [hg_cocoreParam], lt_of_le_of_lt (hn.trans hr1) (by norm_num)⟩
  cases p with
  | interior => trivial
  | mixed s => simp [hg_cocoreParam, modelDomain, fc]
  | half s =>
    change 0 ≤ fc (hg_zMap k h1 h2 r (hg_cocoreInput (.half s) q))
    exact (hg_zMap_fc_nonneg_iff k h1 h2 hr _).mpr (le_max_right _ _)

lemma hg_cocoreParam_injOn (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    {r : ℝ} (hr : 0 < r) : InjOn (hg_cocoreParam p k h1 h2 r) (cocoreDom p k) := by
  intro x hx y hy he
  have h := congrArg Prod.snd he
  change hg_zMap k h1 h2 r (hg_cocoreInput p x) = hg_zMap k h1 h2 r (hg_cocoreInput p y) at h
  rw [hg_cocoreInput_eq p hx, hg_cocoreInput_eq p hy] at h
  exact hg_zMap_injOn k h1 h2 hr (hg_cocoreDom_subset_ball p k hx) (hg_cocoreDom_subset_ball p k hy) h

lemma hg_cocoreParam_image (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    {r : ℝ} (hr : 0 < r) (hz : hg_cocoreHeight r = 0) :
    hg_cocoreParam p k h1 h2 r '' cocoreDom p k = modelCocore p k := by
  rw [hg_modelCocore_ball hr hz]
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq1 : ‖q‖ ≤ 1 := by
      simpa [mem_closedBall, dist_zero_right] using hg_cocoreDom_subset_ball p k hq
    have hin := hg_cocoreInput_eq p hq
    have hn : ‖(hg_cocoreParam p k h1 h2 r q).2‖ ≤ r := by
      rw [hg_cocoreParam, hin, hg_zMap_norm k h1 h2 hr.le, min_eq_right hq1, mul_comm]
      exact mul_le_of_le_one_left hr.le hq1
    refine ⟨?_, rfl, hn⟩
    cases p with
    | interior => trivial
    | mixed s => simp [hg_cocoreParam, modelDomain, fc]
    | half s =>
      change 0 ≤ fc (hg_zMap k h1 h2 r (hg_cocoreInput (.half s) q))
      exact (hg_zMap_fc_nonneg_iff k h1 h2 hr _).mpr (le_max_right _ _)
  · rintro ⟨hd, hx, hn⟩
    have hb : w.2 ∈ closedBall (0 : Disk (5-k)) r := by simpa [mem_closedBall, dist_zero_right] using hn
    obtain ⟨q, hq, he⟩ := hg_zMap_surj k h1 h2 hr hb
    have hdom : q ∈ cocoreDom p k := by
      cases p with
      | interior => exact hq
      | mixed s => exact hq
      | half s =>
        refine ⟨hq, ?_⟩
        apply (hg_zMap_fc_nonneg_iff k h1 h2 hr q).mp
        rw [he]
        exact hd
    refine ⟨q, hdom, ?_⟩
    rw [hg_cocoreParam, hg_cocoreInput_eq p hdom, he]
    exact Prod.ext hx.symm rfl

lemma hg_cocoreParam_norm (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) {q : CD k} (hq : q ∈ cocoreDom p k) :
    ‖(hg_cocoreParam p k h1 h2 r q).2‖ = r * ‖q‖ := by
  have hn : ‖q‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hg_cocoreDom_subset_ball p k hq
  rw [hg_cocoreParam, hg_cocoreInput_eq p hq, hg_zMap_norm k h1 h2 hr, min_eq_right hn]

end Poincare4D.H1.Handle
