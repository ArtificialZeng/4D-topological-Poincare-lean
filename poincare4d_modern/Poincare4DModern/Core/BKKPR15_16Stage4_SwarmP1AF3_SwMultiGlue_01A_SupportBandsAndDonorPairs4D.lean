/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D

/-!
# Frontier #3 Path Alpha — `SwMultiGlue_01A`: Pairwise-Disjoint Support Balls, Exterior Radial Bands & Reserved Donor Pairs
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A_SupportBandsAndDonorPairs4D`)

Compact (<25 KB) global allocation layer for Path Alpha multi-crossing surgery:
1. **Section 1 (`(i)`)**: `swMultiGlue_alloc_disjoint_support_balls` & `swMultiGlue_actual_branch_crossing_balls`
   — allocates pairwise-disjoint support balls `closedBall (u i) (2 * r i) ⊆ ball 0 R_lim` (`R_lim = 1/2`
   per `#237`) avoiding ALL retained partners (distinct + self-hit) and respecting any per-crossing cutoff.
2. **Section 2 (`(ii)`)**: `swMultiGlue_alloc_exterior_radial_bands` & `swMultiGlue_actual_exterior_bands_global`
   — allocates global pairwise-disjoint exterior radial bands `[R_v - 2*δ_r, R_v + 2*δ_r] ⊂ (1, min (9/8) (1 + ε_ext))`
   per `(p, sgn) : S2BPuncIdx Sel × Bool` matching `#233` (`Sub24Prot_04A`) & `#235` (`SwBBPush_01`).
3. **Section 3 (`(iii)`)**: `SwMultiGlueDonorPairReserve` & `swMultiGlue_reserved_donor_pairs_actual`
   — unified `S2BPuncIdx Sel × Bool` reserved donor pairs `(D_{p,+}, D_{p,-})` inside
   `cdxUltra25B_angularReserveUnion Qv` wrapping compiled `CdxAstraV3B_02.cdxAstraV3B_two_donor_families`,
   with global pairwise-disjoint full tori, `LocallyFinite`, `v6StepDKbB Qv`-clear (`hTor_clear`),
   distinct retained poles, receiving annuli, and full marked-crossing avoidance.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Pairwise-Disjoint Support Balls in `{‖u‖ < R_lim}` & Actual `(G, Sel)` Partition -/

section DisjointSupportBalls

/-- Allocates positive radii `r : Fin N → ℝ` (`r i ≤ cut i`) such that the doubled closed balls
`closedBall (u i) (2 * r i)` lie strictly inside `ball (0 : Euc 2) R_lim`, are strictly pairwise
disjoint (`2 * r i + 2 * r j < ‖u i - u j‖`), and avoid every retained partner point `v_ret j`. -/
theorem swMultiGlue_alloc_disjoint_support_balls {N M : ℕ} {R_lim : ℝ}
    (u : Fin N → Euc 2) (hu_inj : Injective u) (hu_in : ∀ i, ‖u i‖ < R_lim)
    (v_ret : Fin M → Euc 2) (huv : ∀ i j, u i ≠ v_ret j)
    (cut : Fin N → ℝ) (hcut : ∀ i, 0 < cut i) :
    ∃ r : Fin N → ℝ,
      (∀ i, 0 < r i ∧ r i ≤ cut i) ∧
      (∀ i, ‖u i‖ + 2 * r i < R_lim) ∧
      (∀ i, closedBall (u i) (2 * r i) ⊆ ball (0 : Euc 2) R_lim) ∧
      (Pairwise fun i j => 2 * r i + 2 * r j < ‖u i - u j‖) ∧
      (Pairwise fun i j => Disjoint (closedBall (u i) (2 * r i)) (closedBall (u j) (2 * r j))) ∧
      (∀ i j, v_ret j ∉ closedBall (u i) (2 * r i)) := by
  classical
  let d_pair (i : Fin N) : ℝ :=
    if h : (Finset.univ.erase i).Nonempty then
      (Finset.univ.erase i).inf' h (fun j => ‖u i - u j‖)
    else 1
  let d_ret (i : Fin N) : ℝ :=
    if h : (Finset.univ : Finset (Fin M)).Nonempty then
      (Finset.univ : Finset (Fin M)).inf' h (fun j => ‖u i - v_ret j‖)
    else 1
  have hdp_pos : ∀ i, 0 < d_pair i := fun i => by
    dsimp only [d_pair]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun j hj =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (hu_inj.ne (Finset.ne_of_mem_erase hj).symm))
    · exact zero_lt_one
  have hdr_pos : ∀ i, 0 < d_ret i := fun i => by
    dsimp only [d_ret]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun j _ =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (huv i j))
    · exact zero_lt_one
  have hdp_le : ∀ {i j : Fin N}, i ≠ j → d_pair i ≤ ‖u i - u j‖ := fun {i j} hij => by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    dsimp only [d_pair]
    rw [dif_pos ⟨j, hj⟩]
    exact Finset.inf'_le (fun k => ‖u i - u k‖) hj
  have hdr_le : ∀ (i : Fin N) (j : Fin M), d_ret i ≤ ‖u i - v_ret j‖ := fun i j => by
    have hj : j ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ j
    dsimp only [d_ret]
    rw [dif_pos ⟨j, hj⟩]
    exact Finset.inf'_le (fun k => ‖u i - v_ret k‖) hj
  let r (i : Fin N) : ℝ :=
    min (cut i) (min ((R_lim - ‖u i‖) / 4) (min (d_pair i / 8) (d_ret i / 4)))
  have hr_pos : ∀ i, 0 < r i := fun i =>
    lt_min (hcut i) (lt_min (div_pos (sub_pos.mpr (hu_in i)) (by norm_num))
      (lt_min (div_pos (hdp_pos i) (by norm_num)) (div_pos (hdr_pos i) (by norm_num))))
  have hr_cut : ∀ i, r i ≤ cut i := fun i => min_le_left _ _
  have hr_lim : ∀ i, r i ≤ (R_lim - ‖u i‖) / 4 := fun i =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_dp : ∀ i, r i ≤ d_pair i / 8 := fun i =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_dr : ∀ i, r i ≤ d_ret i / 4 := fun i =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hroom : ∀ i, ‖u i‖ + 2 * r i < R_lim := fun i => by linarith [hu_in i, hr_lim i]
  have hsub : ∀ i, closedBall (u i) (2 * r i) ⊆ ball (0 : Euc 2) R_lim := fun i w hw => by
    rw [mem_ball_zero_iff]
    have h1 : ‖w - u i‖ ≤ 2 * r i := mem_closedBall_iff_norm.mp hw
    have h2 : ‖w‖ ≤ ‖w - u i‖ + ‖u i‖ := by simpa [sub_add_cancel] using norm_add_le (w - u i) (u i)
    linarith [hroom i]
  have hsep : Pairwise fun i j => 2 * r i + 2 * r j < ‖u i - u j‖ := fun i j hij => by
    have h1 : r i ≤ ‖u i - u j‖ / 8 := (hr_dp i).trans (div_le_div_of_nonneg_right (hdp_le hij) (by norm_num))
    have h2 : r j ≤ ‖u i - u j‖ / 8 := by
      rw [norm_sub_rev]
      exact (hr_dp j).trans (div_le_div_of_nonneg_right (hdp_le hij.symm) (by norm_num))
    have hpos : 0 < ‖u i - u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hu_inj.ne hij))
    linarith
  have hdisj : Pairwise fun i j => Disjoint (closedBall (u i) (2 * r i)) (closedBall (u j) (2 * r j)) :=
    fun i j hij => by
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : ‖w - u i‖ ≤ 2 * r i := mem_closedBall_iff_norm.mp hwi
      have h2 : ‖w - u j‖ ≤ 2 * r j := mem_closedBall_iff_norm.mp hwj
      have htri : ‖u i - u j‖ ≤ ‖w - u i‖ + ‖w - u j‖ := by
        have := norm_add_le (u i - w) (w - u j)
        rwa [sub_add_sub_cancel, norm_sub_rev (u i) w] at this
      linarith [hsep hij]
  have hret : ∀ i j, v_ret j ∉ closedBall (u i) (2 * r i) := fun i j hmem => by
    have h1 : ‖v_ret j - u i‖ ≤ 2 * r i := mem_closedBall_iff_norm.mp hmem
    rw [norm_sub_rev] at h1
    have h2 : r i ≤ ‖u i - v_ret j‖ / 4 := (hr_dr i).trans (div_le_div_of_nonneg_right (hdr_le i j) (by norm_num))
    have hpos : 0 < ‖u i - v_ret j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (huv i j))
    linarith
  exact ⟨r, fun i => ⟨hr_pos i, hr_cut i⟩, hroom, hsub, hsep, hdisj, hret⟩

/-- Actual `(G, Sel)` branch partition: for ANY branch `x`, radial scale `lam > 0` with
`lam * G.r_col x ≤ R_lim` (e.g. `R_lim = 1/2` after radial compression, or `lam = 1, R_lim = G.r_col x`),
enumerates all selected crossings `Sel.P x` by `Fin N` and allocates pairwise-disjoint interior
support balls `closedBall (lam • (e i).1.1) (2 * r i) ⊆ ball 0 R_lim` avoiding EVERY retained
partner (self-hit AND foreign incoming partners on `x`) and respecting `cut`. -/
theorem swMultiGlue_actual_branch_crossing_balls
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}
    (Sel : Extra05EPunctureSelection G) (x : Idx)
    {lam R_lim : ℝ} (hlam : 0 < lam) (hscale : lam * G.r_col x ≤ R_lim)
    (cut : Sel.P x → ℝ) (hcut : ∀ p, 0 < cut p) :
    ∃ (N : ℕ) (e : Fin N ≃ Sel.P x) (r : Fin N → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ cut (e i)) ∧
      (∀ i, closedBall (lam • (e i).1.1) (2 * r i) ⊆ ball (0 : Euc 2) R_lim) ∧
      (Pairwise fun i j => Disjoint
        (closedBall (lam • (e i).1.1) (2 * r i))
        (closedBall (lam • (e j).1.1) (2 * r j))) ∧
      (∀ (i : Fin N) (z : Idx) (w : Sel.P z),
        (Sel.partner z w).1 = x →
        lam • ((Sel.partner z w).2 : Euc 2) ∉ closedBall (lam • (e i).1.1) (2 * r i)) := by
  classical
  let N := Fintype.card (Sel.P x)
  let e : Fin N ≃ Sel.P x := (Fintype.equivFin (Sel.P x)).symm
  let RetSet : Set ClosedD2 := {v : ClosedD2 | ∃ (z : Idx) (w : Sel.P z), Sel.partner z w = (x, v)}
  let _ : Fintype RetSet := (Sel.partner_set_fin x).fintype
  let M_ret := Fintype.card RetSet
  let eRet : Fin M_ret ≃ RetSet := (Fintype.equivFin RetSet).symm
  let u : Fin N → Euc 2 := fun i => lam • (e i).1.1
  let v_ret : Fin M_ret → Euc 2 := fun j => lam • (eRet j).1.1
  have hu_inj : Injective u := fun i j hij =>
    e.injective (Subtype.ext (Subtype.ext (smul_right_injective (Euc 2) hlam.ne' hij)))
  have hu_in : ∀ i, ‖u i‖ < R_lim := fun i => by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact (mul_lt_mul_of_pos_left (Sel.P_lt_rcol x (e i).1 (e i).2) hlam).trans_le hscale
  have huv : ∀ i j, u i ≠ v_ret j := fun i j heq => by
    have hval : (e i).1 = (eRet j).1 :=
      Subtype.ext (smul_right_injective (Euc 2) hlam.ne' heq)
    obtain ⟨z, w, hzw⟩ := (eRet j).2
    have hnot : (eRet j).1 ∉ Sel.P x := by
      have h1 := Sel.partner_not_P z w; rw [hzw] at h1; exact h1
    exact hnot (hval ▸ (e i).2)
  obtain ⟨r, hr, _, hsub, _, hdisj, hret⟩ :=
    swMultiGlue_alloc_disjoint_support_balls u hu_inj hu_in v_ret huv
      (fun i => cut (e i)) (fun i => hcut (e i))
  refine ⟨N, e, r, hr, hsub, hdisj, fun i z w hzx => ?_⟩
  have hmem : (Sel.partner z w).2 ∈ RetSet := ⟨z, w, Prod.ext hzx rfl⟩
  let j := eRet.symm ⟨(Sel.partner z w).2, hmem⟩
  have hj : v_ret j = lam • ((Sel.partner z w).2 : Euc 2) := by
    dsimp only [v_ret, j]; rw [Equiv.apply_symm_apply]
  rw [← hj]
  exact hret i j

end DisjointSupportBalls

/-! ## Section 2: Pairwise-Disjoint Exterior Radial Bands Matching `#233`/`#235` -/

section ExteriorRadialBands

/-- Explicit `#233`/`#235`-compatible allocation of `m` pairwise-disjoint exterior radial bands
`[R_v i - 2 * δ_r i, R_v i + 2 * δ_r i] ⊂ (1, min (9/8) (1 + ε_ext))` with `δ_r i ≤ (R_v i - 1) / 4`
and flank offset `a i = (R_v i - 1) / 2 ∈ (0, 1/16)`. -/
theorem swMultiGlue_alloc_exterior_radial_bands (m : ℕ) {ε_ext : ℝ} (hε : 0 < ε_ext) :
    let R_max := min (9 / 8 : ℝ) (1 + ε_ext)
    ∃ R_v δ_r : Fin m → ℝ,
      (∀ i, 1 < R_v i - 2 * δ_r i ∧ R_v i + 2 * δ_r i < R_max) ∧
      (∀ i, 0 < δ_r i ∧ δ_r i ≤ (R_v i - 1) / 4) ∧
      (∀ i, (1 / 2 : ℝ) < 1 / 2 + (R_v i - 1) / 2 ∧ 1 / 2 + (R_v i - 1) / 2 < 9 / 16) ∧
      (Pairwise fun i j => Disjoint
        (Icc (R_v i - 2 * δ_r i) (R_v i + 2 * δ_r i))
        (Icc (R_v j - 2 * δ_r j) (R_v j + 2 * δ_r j))) ∧
      (Pairwise fun i j => Disjoint
        (Icc (R_v i - δ_r i) (R_v i + δ_r i))
        (Icc (R_v j - δ_r j) (R_v j + δ_r j))) := by
  intro R_max
  have hRmax_gt : (1 : ℝ) < R_max := lt_min (by norm_num) (by linarith)
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  let Δ : ℝ := (R_max - 1) / (2 * (m : ℝ) + 2)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hRmax_gt) hden_pos
  have hΔ_mul : (2 * (m : ℝ) + 2) * Δ = R_max - 1 := by
    dsimp only [Δ]; field_simp [hden_pos.ne']
  let R_v (i : Fin m) : ℝ := 1 + (2 * (i.val : ℝ) + 2) * Δ
  let δ_r (_ : Fin m) : ℝ := Δ / 4
  have hband : ∀ i : Fin m, 1 < R_v i - 2 * δ_r i ∧ R_v i + 2 * δ_r i < R_max := fun i => by
    have hi_le : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    dsimp only [R_v, δ_r]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.val], by nlinarith⟩
  have hδ : ∀ i : Fin m, 0 < δ_r i ∧ δ_r i ≤ (R_v i - 1) / 4 := fun i => by
    dsimp only [R_v, δ_r]
    exact ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
  have hflank : ∀ i : Fin m, (1 / 2 : ℝ) < 1 / 2 + (R_v i - 1) / 2 ∧
      1 / 2 + (R_v i - 1) / 2 < 9 / 16 := fun i => by
    have h1 := hband i
    have h2 := (hδ i).1
    have hR98 : R_max ≤ 9 / 8 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hdisj2 : Pairwise fun i j => Disjoint
      (Icc (R_v i - 2 * δ_r i) (R_v i + 2 * δ_r i))
      (Icc (R_v j - 2 * δ_r j) (R_v j + 2 * δ_r j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp only [R_v, δ_r] at hxi hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      nlinarith [hxi.2, hxj.1]
    · have hstep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      nlinarith [hxj.2, hxi.1]
  have hdisj1 : Pairwise fun i j => Disjoint
      (Icc (R_v i - δ_r i) (R_v i + δ_r i))
      (Icc (R_v j - δ_r j) (R_v j + δ_r j)) := fun i j hij =>
    (hdisj2 hij).mono
      (Icc_subset_Icc (by linarith [(hδ i).1]) (by linarith [(hδ i).1]))
      (Icc_subset_Icc (by linarith [(hδ j).1]) (by linarith [(hδ j).1]))
  exact ⟨R_v, δ_r, hband, hδ, hflank, hdisj2, hdisj1⟩

/-- Global `(p, sgn) : S2BPuncIdx Sel × Bool` exterior radial band assignment across all Stage-1
`.parallelTorus` components `t`: every crossing flank `(p, sgn)` receives a band inside
`(1, min (9/8) (1 + ε_ext t))`, pairwise disjoint across all distinct `(p, sgn) ≠ (p', sgn')`
targeting the same Stage-1 parallel torus `t`. -/
theorem swMultiGlue_actual_exterior_bands_global
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (ε_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hε_ext : ∀ t, 0 < ε_ext t) :
    ∃ R_v δ_r : S2BPuncIdx Sel → Bool → ℝ,
      (∀ p s,
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        1 < R_v p s - 2 * δ_r p s ∧
        R_v p s + 2 * δ_r p s < min (9 / 8 : ℝ) (1 + ε_ext t) ∧
        0 < δ_r p s ∧ δ_r p s ≤ (R_v p s - 1) / 4) ∧
      (∀ p s p' s',
        s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 =
          s2bParBranchTorusIdx (Sel.partner p'.1 p'.2).1 →
        (p, s) ≠ (p', s') →
        Disjoint
          (Icc (R_v p s - 2 * δ_r p s) (R_v p s + 2 * δ_r p s))
          (Icc (R_v p' s' - 2 * δ_r p' s') (R_v p' s' + 2 * δ_r p' s'))) := by
  classical
  let torOf (q : S2BPuncIdx Sel × Bool) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
    s2bParBranchTorusIdx (Sel.partner q.1.1 q.1.2).1
  have hfin (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      {q : S2BPuncIdx Sel × Bool | torOf q = t}.Finite :=
    ((s2b_inTor_finite Sel t).prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
      (fun ⟨_, _⟩ hp => ⟨hp, trivial⟩)
  let Fib (t : SwarmV5.SwarmStage1ParPunctureIdx S1) := {q : S2BPuncIdx Sel × Bool // torOf q = t}
  let _ (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Fintype (Fib t) := (hfin t).fintype
  let m (t : SwarmV5.SwarmStage1ParPunctureIdx S1) := Fintype.card (Fib t)
  let eqv (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Fib t ≃ Fin (m t) := Fintype.equivFin (Fib t)
  choose RvLoc δLoc hBand hδ _ hDisj2 _ using fun t =>
    swMultiGlue_alloc_exterior_radial_bands (m t) (hε_ext t)
  let R_v (p : S2BPuncIdx Sel) (s : Bool) : ℝ := RvLoc (torOf (p, s)) (eqv _ ⟨(p, s), rfl⟩)
  let δ_r (p : S2BPuncIdx Sel) (s : Bool) : ℝ := δLoc (torOf (p, s)) (eqv _ ⟨(p, s), rfl⟩)
  refine ⟨R_v, δ_r, fun p s => ⟨(hBand _ _).1, (hBand _ _).2, (hδ _ _).1, (hδ _ _).2⟩,
    fun p s p' s' ht hne => ?_⟩
  have hAux : ∀ (t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1) (a : Fib t₁) (b : Fib t₂),
      t₁ = t₂ → a.1 ≠ b.1 →
      Disjoint
        (Icc (RvLoc t₁ (eqv t₁ a) - 2 * δLoc t₁ (eqv t₁ a))
             (RvLoc t₁ (eqv t₁ a) + 2 * δLoc t₁ (eqv t₁ a)))
        (Icc (RvLoc t₂ (eqv t₂ b) - 2 * δLoc t₂ (eqv t₂ b))
             (RvLoc t₂ (eqv t₂ b) + 2 * δLoc t₂ (eqv t₂ b))) := by
    rintro t _ a b rfl hab
    exact hDisj2 t fun h => hab (congrArg Subtype.val ((eqv t).injective h))
  exact hAux (torOf (p, s)) (torOf (p', s')) ⟨(p, s), rfl⟩ ⟨(p', s'), rfl⟩ ht hne

end ExteriorRadialBands

/-! ## Section 3: Pairwise-Disjoint Reserved Donor Pairs `(D_{p,+}, D_{p,-})` inside `cdxUltra25B_angularReserveUnion Qv` -/

section ReservedDonorPairs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

lemma swMultiGlue_v6StepDKbB_subset_v0AllCapBdy :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv :=
  Set.iUnion_mono fun _ => Set.subset_union_right

private lemma swMultiGlue_partnerBase_finite (Sel : Extra05EPunctureSelection G) (k : Qv.Q.S.κ) :
    {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = k}.Finite := by
  classical
  let J := {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
    S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))}
  let f : J → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun i => ⟨k, i⟩
  refine ((Set.finite_range f).biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_
  intro p hp
  have he : (Sel.partner p.1 p.2).1 ∈ Set.range f := by
    generalize h : (Sel.partner p.1 p.2).1 = y
    have hk : y.1 = k := h ▸ hp
    rcases y with ⟨l, i⟩
    change l = k at hk
    subst l
    exact ⟨i, rfl⟩
  exact mem_biUnion he rfl

private lemma swMultiGlue_full_donors_below_point (k : Qv.Q.S.κ) (m : M) :
    ∃ b > (0 : ℝ), ∀ (a w : ℝ) (ha : 0 < a) (hab : a ≤ 1 / 200)
      (hw : 0 < w) (hwb : w ≤ a / 8), a < b →
      m ∉ (SwarmV5.swarmLiftParTorus Qv hLift k false (extra05_abs_le_16_of_le ha hab) hw
        (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D := by
  classical
  by_cases hit : ∃ a w ha hab hw hwb,
      m ∈ (SwarmV5.swarmLiftParTorus Qv hLift k false (extra05_abs_le_16_of_le ha hab) hw
        (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D
  · obtain ⟨a₀, w₀, ha₀, hab₀, hw₀, hwb₀, hm⟩ := hit
    refine ⟨a₀ / 2, half_pos ha₀, fun a w ha hab hw hwb hlt h => ?_⟩
    exact disjoint_left.mp
      (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift k false false
        ha hab hw hwb ha₀ hab₀ hw₀ hwb₀ (by linarith)) h hm
  · exact ⟨1, zero_lt_one, fun a w ha hab hw hwb _ hm => hit ⟨a, w, ha, hab, hw, hwb, hm⟩⟩

set_option genInjectivity false in
set_option genSizeOf false in
/-- Unified `S2BPuncIdx Sel × Bool` reserved donor-pair bank `(D_{p,+}, D_{p,-})` inside
`cdxUltra25B_angularReserveUnion Qv`, built directly over compiled `CdxAstraV3BDonorFamily`. -/
structure SwMultiGlueDonorPairReserve (Sel : Extra05EPunctureSelection G) where
  bank : Bool → CdxAstraV3BDonorFamily Sel
  banks_disj : ∀ p q,
    Disjoint ((bank false |>.torus p).torusMap '' swarmFullThickTorus4D)
      ((bank true |>.torus q).torusMap '' swarmFullThickTorus4D)
  off_marks : ∀ s (p q : S2BPuncIdx Sel),
    cdxAstra25_partnerBase Sel q = cdxAstra25_partnerBase Sel p →
    (G.C q.1).disc.core q.2.1 ∉ ((bank s).torus p).torusMap '' swarmFullThickTorus4D

namespace SwMultiGlueDonorPairReserve

def torus {Sel : Extra05EPunctureSelection G} (R : SwMultiGlueDonorPairReserve Sel)
    (p : S2BPuncIdx Sel) (s : Bool) := (R.bank s).torus p

def thinBody {Sel : Extra05EPunctureSelection G} (R : SwMultiGlueDonorPairReserve Sel)
    (p : S2BPuncIdx Sel) (s : Bool) : Set M :=
  ((R.torus p s).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D

theorem pair_disj_full {Sel : Extra05EPunctureSelection G} (R : SwMultiGlueDonorPairReserve Sel) :
    Pairwise (Disjoint on fun q : S2BPuncIdx Sel × Bool =>
      (R.torus q.1 q.2).torusMap '' swarmFullThickTorus4D) := by
  rintro ⟨p, s⟩ ⟨p', s'⟩ hne
  cases s <;> cases s'
  · exact (R.bank false).properties.1 (fun h => hne (by subst h; rfl))
  · exact R.banks_disj p p'
  · exact (R.banks_disj p' p).symm
  · exact (R.bank true).properties.1 (fun h => hne (by subst h; rfl))

theorem locally_finite_full {Sel : Extra05EPunctureSelection G} (R : SwMultiGlueDonorPairReserve Sel) :
    LocallyFinite (fun q : S2BPuncIdx Sel × Bool =>
      (R.torus q.1 q.2).torusMap '' swarmFullThickTorus4D) := by
  intro x
  obtain ⟨U₀, hU₀, hfin₀⟩ := (R.bank false).properties.2.1 x
  obtain ⟨U₁, hU₁, hfin₁⟩ := (R.bank true).properties.2.1 x
  refine ⟨U₀ ∩ U₁, hU₀.inter hU₁, ?_⟩
  have hsub : {q : S2BPuncIdx Sel × Bool |
      (((R.torus q.1 q.2).torusMap '' swarmFullThickTorus4D) ∩ (U₀ ∩ U₁)).Nonempty} ⊆
      (fun p => (p, false)) '' {p | (((R.bank false).torus p).torusMap '' swarmFullThickTorus4D ∩ U₀).Nonempty} ∪
      (fun p => (p, true)) '' {p | (((R.bank true).torus p).torusMap '' swarmFullThickTorus4D ∩ U₁).Nonempty} := by
    rintro ⟨p, s⟩ ⟨y, hy, hy0, hy1⟩
    cases s
    · exact Or.inl ⟨p, ⟨y, hy, hy0⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨y, hy, hy1⟩, rfl⟩
  exact ((hfin₀.image _).union (hfin₁.image _)).subset hsub

theorem poles_ne {Sel : Extra05EPunctureSelection G} (R : SwMultiGlueDonorPairReserve Sel)
    {p p' : S2BPuncIdx Sel} {s s' : Bool} (hne : (p, s) ≠ (p', s')) :
    (R.torus p s).torusMap (torusChordMap 0) ≠ (R.torus p' s').torusMap (torusChordMap 0) := by
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0 : Euc 2), 0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  intro heq
  exact Set.disjoint_left.mp (R.pair_disj_full hne) ⟨_, hmem, rfl⟩ ⟨_, hmem, heq.symm⟩

theorem recv_annulus_and_bB_clear {Sel : Extra05EPunctureSelection G}
    (R : SwMultiGlueDonorPairReserve Sel) (p : S2BPuncIdx Sel) (s : Bool) :
    let F := (R.torus p s).torusMap ∘ torusNormalScale (1 / 2)
    let D := R.thinBody p s
    let H := F ∘ torusChordMap
    D ⊆ cdxUltra25B_angularReserveUnion Qv ∧
    Disjoint D (v6StepDKbB Qv) ∧
    ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < c ∧ c < 1 / 4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (c • q.1.1.1, q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ D = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) D ∧
      (∀ k, Disjoint (D ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (D ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
      Disjoint (D ∪ A.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        (D ∪ A.F '' cdx25B_annulus) ∧
      (∀ p' s', (p', s') ≠ (p, s) →
        Disjoint (D ∪ A.F '' cdx25B_annulus) ((R.torus p' s').torusMap '' swarmFullThickTorus4D)) ∧
      (∀ k, Disjoint (D ∪ A.F '' cdx25B_annulus)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  intro F D H
  obtain ⟨hres, c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hWall, hSmall, hSub⟩ :=
    cdxAstraV3B_donor_receiving_annulus (R.bank s) p
  refine ⟨hres, (hWall.mono_left subset_union_left).mono_right swMultiGlue_v6StepDKbB_subset_v0AllCapBdy,
    c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hWall,
    hWall.mono_right swMultiGlue_v6StepDKbB_subset_v0AllCapBdy, hSmall,
    fun p' s' hne => (R.pair_disj_full (Ne.symm hne)).mono_left hSub,
    fun k => ((R.bank s).properties.2.2.2.1 p k).mono_left hSub⟩

end SwMultiGlueDonorPairReserve

/-- Unconditional existence of pairwise-disjoint reserved donor pairs `(D_{p,+}, D_{p,-})` inside
`cdxUltra25B_angularReserveUnion Qv` below any positive per-label cutoff, avoiding all marked
crossing points on each receiving label. -/
theorem swMultiGlue_reserved_donor_pairs_actual (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ R : SwMultiGlueDonorPairReserve Sel,
      ∀ s p, (R.bank s).num.offset p ≤ cut (cdxAstra25_partnerBase Sel p) := by
  classical
  let lab := cdxAstra25_partnerBase Sel
  choose d hd hoff using swMultiGlue_full_donors_below_point (Qv := Qv) (hLift := hLift)
  let J (l : Qv.Q.S.κ) := (swMultiGlue_partnerBase_finite Sel l).toFinset
  let b (l : Qv.Q.S.κ) : ℝ :=
    if h : (J l).Nonempty then
      min (cut l) (((J l).inf' h (fun q => d l ((G.C q.1).disc.core q.2.1))) / 2)
    else cut l
  have hb_pos : ∀ l, 0 < b l := fun l => by
    dsimp only [b]
    split_ifs with h
    · exact lt_min (hcut l) (half_pos ((Finset.lt_inf'_iff h).mpr fun q _ => hd l _))
    · exact hcut l
  have hb_le : ∀ l, b l ≤ cut l := fun l => by
    dsimp only [b]; split_ifs; exact min_le_left _ _; exact le_rfl
  obtain ⟨D, E, hD, hE, hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear b hb_pos
  have hOff (F : CdxAstraV3BDonorFamily Sel) (hF : ∀ p, F.num.offset p ≤ b (lab p))
      (p q : S2BPuncIdx Sel) (hqp : lab q = lab p) :
      (G.C q.1).disc.core q.2.1 ∉ (F.torus p).torusMap '' swarmFullThickTorus4D := by
    have hqJ : q ∈ J (lab p) := (swMultiGlue_partnerBase_finite Sel _).mem_toFinset.mpr hqp
    have hlt : F.num.offset p < d (lab p) ((G.C q.1).disc.core q.2.1) := by
      have hinf : b (lab p) ≤ d (lab p) ((G.C q.1).disc.core q.2.1) / 2 := by
        dsimp only [b]
        rw [dif_pos ⟨q, hqJ⟩]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hqJ) (by norm_num))
      linarith [hF p, hd (lab p) ((G.C q.1).disc.core q.2.1)]
    have hcanon : (F.torus p).torusMap =
        (SwarmV5.swarmLiftParTorus Qv hLift (lab p) false
          (extra05_abs_le_16_of_le (F.num.offset_pos p) (F.num.offset_le p))
          (F.num.width_pos p)
          (extra05_rho_le_32_of_le (F.num.offset_le p) (F.num.width_le p))).torusMap :=
      funext (F.torus p).torusMap_eq
    rw [hcanon]
    exact hoff (lab p) _ _ _ (F.num.offset_pos p) (F.num.offset_le p)
      (F.num.width_pos p) (F.num.width_le p) hlt
  let bank : Bool → CdxAstraV3BDonorFamily Sel := fun s => if s then E else D
  refine ⟨⟨bank, hDE, fun s p q hqp => ?_⟩, fun s p => ?_⟩
  · cases s
    · exact hOff D hD p q hqp
    · exact hOff E hE p q hqp
  · cases s
    · exact (hD p).trans (hb_le _)
    · exact (hE p).trans (hb_le _)

end ReservedDonorPairs

#print axioms swMultiGlue_alloc_disjoint_support_balls
#print axioms swMultiGlue_actual_branch_crossing_balls
#print axioms swMultiGlue_alloc_exterior_radial_bands
#print axioms swMultiGlue_actual_exterior_bands_global
#print axioms swMultiGlue_reserved_donor_pairs_actual
#print axioms SwMultiGlueDonorPairReserve.pair_disj_full
#print axioms SwMultiGlueDonorPairReserve.locally_finite_full
#print axioms SwMultiGlueDonorPairReserve.poles_ne
#print axioms SwMultiGlueDonorPairReserve.recv_annulus_and_bB_clear

end Poincare4DModern.Core
