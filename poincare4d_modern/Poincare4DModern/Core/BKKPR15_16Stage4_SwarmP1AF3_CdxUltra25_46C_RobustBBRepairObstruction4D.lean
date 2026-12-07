import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.TransverseChartAndFramedDisc4D

/-!
# Quantitative local crossing persistence under independent B-side repairs

No global claim: this eliminates arbitrarily small continuous chart-wise
repairs of an individual crossing, even if the repair may leave the old
cap carriers and move local boundary circles. It does not prohibit repairs
that cross the quantitative threshold.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def cdxUltra25CrossClamp (x : Euc2) : ClosedD2 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

private lemma continuous_cdxUltra25CrossClamp : Continuous cdxUltra25CrossClamp :=
  Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀
      (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)))).smul continuous_id) _

private lemma cdxUltra25CrossClamp_eq_of_le {x : Euc2} (h : ‖x‖ ≤ 1) : (cdxUltra25CrossClamp x : Euc2) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

private lemma cdxUltra25CrossClamp_eq_of_norm_lt {x : Euc2} (h : ‖(cdxUltra25CrossClamp x : Euc2)‖ < 1) :
    (cdxUltra25CrossClamp x : Euc2) = x := by
  apply cdxUltra25CrossClamp_eq_of_le
  by_contra! hn
  change ‖(max 1 ‖x‖)⁻¹ • x‖ < 1 at h
  rw [max_eq_right hn.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (zero_lt_one.trans hn)),
    inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hn))] at h
  exact lt_irrefl _ h

/-- Robust four-dimensional crossing lemma. Unlike the exact-coordinate
crossing theorem, boundary circles may move, and the replacements need not
stay in the original immersed cap frame. The sum of each boundary's radial
error and the opposing transverse excursion must be strictly less than one. -/
theorem cdxUltra25_robust_crossing_disks_intersect
    (f g : C(ClosedD2, Euc2 × Euc2)) {a b c d : ℝ}
    (hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → ‖(f u).1 - u.1‖ ≤ a)
    (hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → ‖(g v).2 - v.1‖ ≤ b)
    (hfsmall : ∀ u, ‖(f u).2‖ ≤ c) (hgsmall : ∀ v, ‖(g v).1‖ ≤ d)
    (had : a + d < 1) (hbc : b + c < 1) :
    ∃ u v, f u = g v := by
  let e : ClosedD2 × ClosedD2 → stdDisk 4 := fun p =>
    ⟨(1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1), by
      have h0 : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = 0 := by ext i; fin_cases i <;> rfl
      have hnorm : ‖euc2ProdToEuc4 (p.1.1, p.2.1)‖ ≤ ‖p.1.1‖ + ‖p.2.1‖ := by
        simpa only [h0, sub_zero, norm_zero] using norm_euc2ProdToEuc4_sub_le p.1.1 p.2.1 0 0
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]⟩
  let d : stdDisk 4 → ClosedD2 × ClosedD2 := fun z =>
    (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).1),
     cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).2))
  have he : Continuous e := Continuous.subtype_mk ((continuous_const (y := (1 / 2 : ℝ))).smul
    (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))) _
  have hd : Continuous d :=
    (continuous_cdxUltra25CrossClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_fst.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val)))).prodMk
    (continuous_cdxUltra25CrossClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val))))
  have hde (p : ClosedD2 × ClosedD2) : d (e p) = p := by
    have hz : euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1)) =
        ((1 / 2 : ℝ) • p.1.1, (1 / 2 : ℝ) • p.2.1) := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
    have hc (u : Euc2) : (2 : ℝ) • ((1 / 2 : ℝ) • u) = u := by rw [smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod _).1) : Euc2) = p.1.1
      rw [hz, hc, cdxUltra25CrossClamp_eq_of_le (mem_closedBall_zero_iff.mp p.1.2)]
    · change (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod _).2) : Euc2) = p.2.1
      rw [hz, hc, cdxUltra25CrossClamp_eq_of_le (mem_closedBall_zero_iff.mp p.2.2)]
  let F : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
    (cdxUltra25CrossClamp (p.1.1 - (f p.1).1 + (g p.2).1), cdxUltra25CrossClamp (p.2.1 - (g p.2).2 + (f p.1).2))
  have hF : Continuous F :=
    (continuous_cdxUltra25CrossClamp.comp (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_fst.comp (f.continuous.comp continuous_fst))).add
      (continuous_fst.comp (g.continuous.comp continuous_snd)))).prodMk
    (continuous_cdxUltra25CrossClamp.comp (((continuous_subtype_val.comp continuous_snd).sub
      (continuous_snd.comp (g.continuous.comp continuous_snd))).add
      (continuous_snd.comp (f.continuous.comp continuous_fst))))
  obtain ⟨z, hz⟩ := brouwer_fixed_point_stdDisk 4 ⟨e ∘ F ∘ d, he.comp (hF.comp hd)⟩
  have hp : F (d z) = d z := (hde (F (d z))).symm.trans (congrArg d hz)
  rcases hdz : d z with ⟨u, v⟩
  rw [hdz] at hp
  have h₁ : (cdxUltra25CrossClamp (u.1 - (f u).1 + (g v).1) : Euc2) = u.1 := congrArg (fun p => p.1.1) hp
  have h₂ : (cdxUltra25CrossClamp (v.1 - (g v).2 + (f u).2) : Euc2) = v.1 := congrArg (fun p => p.2.1) hp
  have hu : ‖u.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun hn => by
    have hsmall : ‖u.1 - (f u).1 + (g v).1‖ < 1 := by
      calc
        ‖u.1 - (f u).1 + (g v).1‖ ≤ ‖u.1 - (f u).1‖ + ‖(g v).1‖ := norm_add_le _ _
        _ = ‖(f u).1 - u.1‖ + ‖(g v).1‖ := by rw [norm_sub_rev]
        _ ≤ a + d := add_le_add (hf u hn) (hgsmall v)
        _ < 1 := had
    rw [cdxUltra25CrossClamp_eq_of_le hsmall.le] at h₁
    exact (ne_of_lt hsmall) (by rw [h₁, hn])
  have hv : ‖v.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) fun hn => by
    have hsmall : ‖v.1 - (g v).2 + (f u).2‖ < 1 := by
      calc
        ‖v.1 - (g v).2 + (f u).2‖ ≤ ‖v.1 - (g v).2‖ + ‖(f u).2‖ := norm_add_le _ _
        _ = ‖(g v).2 - v.1‖ + ‖(f u).2‖ := by rw [norm_sub_rev]
        _ ≤ b + c := add_le_add (hg v hn) (hfsmall u)
        _ < 1 := hbc
    rw [cdxUltra25CrossClamp_eq_of_le hsmall.le] at h₂
    exact (ne_of_lt hsmall) (by rw [h₂, hn])
  rw [cdxUltra25CrossClamp_eq_of_norm_lt (h₁.symm ▸ hu)] at h₁
  rw [cdxUltra25CrossClamp_eq_of_norm_lt (h₂.symm ▸ hv)] at h₂
  refine ⟨u, v, Prod.ext ?_ ?_⟩
  · calc (f u).1 = u.1 - (u.1 - (f u).1 + (g v).1) + (g v).1 := by abel
      _ = (g v).1 := by rw [h₁, sub_self, zero_add]
  · calc (f u).2 = v.1 - (g v).2 + (f u).2 - v.1 + (g v).2 := by abel
      _ = (g v).2 := by rw [h₂, sub_self, zero_add]

#print axioms cdxUltra25_robust_crossing_disks_intersect

end Poincare4DModern.Core
