import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C1_CollarPushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` Engine — Part 2: Full-Lens Moved-Point Clearance & LF Narrowing
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03C2_FullLensCollarPushOff4D`)

Provides two foundational tools for Stage-4 `Sub3.3` (`P1AExtraSub3_3_SimultaneousPushOffAndMove`):
1. **`v6attack_exists_lf_narrow_whitney`**: narrows any locally-finite family of framed immersed
   Whitney discs `W : ι_W → FramedWhitneyDiscOnCollar4D` using `P.proper_r` so that their 4D
   thickenings are simultaneously `LocallyFinite` and disjoint from per-disc closed obstacles `L i`
   (such as Stage-1 thickenings, Stage-2 bodyCarriers, outer collars, and Whitney cores).
2. **`v6attack_depth1_push_lf_capB_collar_full`**: sharpens `03C1`'s infinite locally-finite
   full-collar-preserving Fig. 15.9 push-off by additionally certifying that every moved core point
   avoids **all** `(W i).wCore '' parabLens2D` (including every lower boundary arc `L_i`, not only
   `parabLensInt2D`!). This ensures `K_MB'_off(i)` is closed and 100% disjoint from
   `(W i).wCore '' parabLens2D` for the subsequent sequential Stage-2 top-cap Whitney moves.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section LFNarrowing

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Locally finite narrowing of framed immersed Whitney discs: given a locally-finite family of
Whitney cores `(W i).wCore '' parabLens2D`, a proper continuous radial function `r : M → HalfLine`,
and closed per-disc obstacles `L i` disjoint from `(W i).wCore '' parabLens2D`, narrows each `W i`
to `W' i := (W i).narrow a_i` so that all 4D thickenings are `LocallyFinite` and disjoint from `L i`. -/
theorem v6attack_exists_lf_narrow_whitney
    {ι_W : Type*} {r : M → HalfLine} (hr : Continuous r) (hprop : IsProperMap r)
    {δ_W : ι_W → ControlRadius} {K_fill : Set M} {ρ_c : ι_W → ℝ} {Φ_col : ι_W → Euc4 → M}
    (W : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hW_lf : LocallyFinite fun i : ι_W => (W i).wCore '' parabLens2D)
    (L : ι_W → Set M) (hL_cl : ∀ i, IsClosed (L i))
    (hL_disj : ∀ i, Disjoint ((W i).wCore '' parabLens2D) (L i)) :
    ∃ W' : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i),
      (∀ i, (W' i).wCore = (W i).wCore) ∧
      (∀ i, (W' i).Ψ_W = (W i).Ψ_W) ∧
      (∀ i, (W' i).m = (W i).m) ∧
      (∀ i, (W' i).r_W ≤ (W i).r_W) ∧
      (∀ i, (W' i).r_top ≤ (W i).r_top) ∧
      (∀ i, Disjoint ((W' i).Ψ_W '' Metric.thickening (W' i).r_W parabLens4D) (L i)) ∧
      LocallyFinite fun i : ι_W => (W' i).Ψ_W '' Metric.thickening (W' i).r_W parabLens4D := by
  classical
  have hzero_lens : (0 : Euc 2) ∈ parabLens2D := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  have hEach : ∀ i : ι_W, ∃ (m_i : ℝ) (x_i : M) (a_i : ℝ),
      x_i ∈ (W i).wCore '' parabLens2D ∧ (r x_i).1 = m_i ∧
      0 < a_i ∧ a_i ≤ (W i).r_W ∧
      (W i).Ψ_W '' Metric.thickening a_i parabLens4D ⊆ {x : M | m_i - 1 < (r x).1} ∧
      Disjoint ((W i).Ψ_W '' Metric.thickening a_i parabLens4D) (L i) := by
    intro i
    have hK_cpt : IsCompact ((W i).wCore '' parabLens2D) := v6attack_wCore_isCompact (W i)
    have hK_ne : ((W i).wCore '' parabLens2D).Nonempty := ⟨(W i).wCore 0, 0, hzero_lens, rfl⟩
    obtain ⟨x_i, hx_i_mem, hx_i_min⟩ :=
      hK_cpt.exists_isMinOn hK_ne (continuous_subtype_val.comp hr).continuousOn
    let m_i : ℝ := (r x_i).1
    let V_i : Set M := {x : M | m_i - 1 < (r x).1} ∩ (L i)ᶜ
    have hV_open : IsOpen V_i :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp hr)).inter (hL_cl i).isOpen_compl
    let U_i : Set Euc4 := Metric.thickening (W i).r_W parabLens4D ∩ (W i).Ψ_W ⁻¹' V_i
    have hU_open : IsOpen U_i :=
      (W i).contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hV_open
    have hLens_sub : parabLens4D ⊆ U_i := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (W i).hrW_pos _ hz, ?_⟩
      let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
      have hp : p ∈ parabLens2D := ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
      have hz_eq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = z := by
        ext k; fin_cases k <;> simp [p, hz.1, hz.2.1]
      have hw_mem : (W i).Ψ_W z ∈ (W i).wCore '' parabLens2D :=
        ⟨p, hp, by rw [FramedWhitneyDiscOnCollar4D.wCore, hz_eq]⟩
      have hmin : m_i ≤ (r ((W i).Ψ_W z)).1 := hx_i_min hw_mem
      exact ⟨show m_i - 1 < (r ((W i).Ψ_W z)).1 by linarith,
        Set.disjoint_left.mp (hL_disj i) hw_mem⟩
    obtain ⟨d, hd0, hds⟩ := isCompact_parabLens4D.exists_thickening_subset_open hU_open hLens_sub
    let a_i : ℝ := min d (W i).r_W
    have ha0 : 0 < a_i := lt_min hd0 (W i).hrW_pos
    have ha_le : a_i ≤ (W i).r_W := min_le_right _ _
    have hsub_U : Metric.thickening a_i parabLens4D ⊆ U_i :=
      (Metric.thickening_mono (min_le_left _ _) _).trans hds
    refine ⟨m_i, x_i, a_i, hx_i_mem, rfl, ha0, ha_le, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact (hsub_U hz).2.1
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hsub_U hz).2.2
  choose m_i x_i a_i hx_mem hrx_eq ha0 ha_le hsub_rad hdisj_L using hEach
  let W' : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i) :=
    fun i => (W i).narrow (a_i i) (ha0 i) (ha_le i)
  refine ⟨W', fun _ => rfl, fun _ => rfl, fun _ => rfl, ha_le, fun i => min_le_left _ _, hdisj_L, ?_⟩
  intro y
  let R : ℝ := (r y).1 + 2
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith [(r y).2]
  let V : Set M := {x : M | (r x).1 < (r y).1 + 1}
  have hV_nhds : V ∈ 𝓝 y :=
    (isOpen_lt (continuous_subtype_val.comp hr) continuous_const).mem_nhds
      (show (r y).1 < (r y).1 + 1 by linarith)
  let K_R : Set M := r ⁻¹' Set.Iic (⟨R, hR_nn⟩ : HalfLine)
  have hIic_cpt : IsCompact (Set.Iic (⟨R, hR_nn⟩ : HalfLine)) := by
    have hEq : Set.Iic (⟨R, hR_nn⟩ : HalfLine) = (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc 0 R := by
      ext t; constructor
      · intro ht; exact ⟨t.2, ht⟩
      · intro ht; exact ht.2
    rw [hEq]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hKR_cpt : IsCompact K_R := hprop.isCompact_preimage hIic_cpt
  have hFin : {i : ι_W | ((W i).wCore '' parabLens2D ∩ K_R).Nonempty}.Finite :=
    hW_lf.finite_nonempty_inter_compact hKR_cpt
  refine ⟨V, hV_nhds, hFin.subset fun i ⟨z, hzTh, hzV⟩ => ?_⟩
  have hmz : m_i i - 1 < (r z).1 := hsub_rad i hzTh
  have hrz : (r z).1 < (r y).1 + 1 := hzV
  refine ⟨x_i i, hx_mem i, ?_⟩
  change (r (x_i i)).1 ≤ R
  rw [hrx_eq i]; dsimp [R]; linarith

end LFNarrowing

section FullLensCollarPushOff

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Full-Lens Moved-Point Strengthening of Single-Cap Collar Push-Off**:
Identical to `v6attack_push_one_cap_off_whitney_lower_collar` (`03C1`), additionally recording that
every moved core point avoids **all** of `W.wCore '' parabLens2D` (including the lower boundary arc). -/
theorem v6attack_push_one_cap_off_whitney_lower_collar_full
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_D : FramedDiskBoundary M K_D} (D : SmoothCap4D b_D)
    (hKD_cl : IsClosed K_D)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKD_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_D → p ∈ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : Set.range b_D.map ⊆ K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {P_keep : Set (Euc 2)} (hPkeep_cl : IsClosed P_keep)
    (hPkeep_disj_hits : ∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D.disc.core u ≠ W.wCore p)
    (hHits_fin : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p}.Finite)
    (hHits_good : ∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D.disc.core u = W.wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
      (∀ u' : ClosedD2, D.disc.core u' = W.wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D.disc) p u.1) :
    ∃ D' : SmoothCap4D b_D,
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D.disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = D.disc.core u ∨
        (D.disc.core u ∈ U_nbhd ∧ D'.disc.core u ∈ U_nbhd ∧
         D'.disc.core u ∉ K_avoid ∧
         D'.disc.core u ∉ W.wCore '' parabLens2D ∧
         D'.disc.core u ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∪
        ((U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      (∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ W.wCore p) := by
  classical
  let E_box : Set M := (U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)
  suffices hInd : ∀ n : ℕ, ∀ (D : SmoothCap4D b_D),
      (∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D.disc.core u ≠ W.wCore p) →
      ∀ (hfin : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p}.Finite),
      hfin.toFinset.card ≤ n →
      (∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D.disc.core u = W.wCore p →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
        (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
        (∀ u' : ClosedD2, D.disc.core u' = W.wCore p → u' = u) ∧
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D.disc) p u.1) →
      ∃ D' : SmoothCap4D b_D,
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
        (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D.disc.core u) ∧
        (∀ u : ClosedD2, D'.disc.core u = D.disc.core u ∨
          (D.disc.core u ∈ U_nbhd ∧ D'.disc.core u ∉ W.wCore '' parabLens2D ∧ D'.disc.core u ∈ E_box)) ∧
        Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∪ E_box ∧
        (∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ W.wCore p) by
    obtain ⟨D', h1, h2, h3, h4, h5⟩ :=
      hInd hHits_fin.toFinset.card D hPkeep_disj_hits hHits_fin le_rfl hHits_good
    exact ⟨D', h1, h2, fun u => (h3 u).imp id fun ⟨hU, hnoW, ⟨hU', hK'⟩, hW'⟩ => ⟨hU, hU', hK', hnoW, hW'⟩, h4, h5⟩
  intro n
  induction n with
  | zero =>
    intro D _ hfin hcard _
    have hempty : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D.disc.core u ≠ W.wCore p := by
      intro p hp u hEq
      have hpos : 0 < hfin.toFinset.card := Finset.card_pos.mpr ⟨u, hfin.mem_toFinset.mpr ⟨p, hp, hEq⟩⟩
      omega
    exact ⟨D, fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl, Set.subset_union_left, hempty⟩
  | succ n ih =>
    intro D hPkeep hfin hcard hgood
    by_cases hne : hfin.toFinset.Nonempty
    · obtain ⟨u₀, hu₀_mem⟩ := hne
      obtain ⟨p₀, hp₀_int, hEq₀⟩ := hfin.mem_toFinset.mp hu₀_mem
      obtain ⟨hu₀_half, hp₀_Z, hp₀_nodp, hu₀_uniq, htr₀⟩ := hgood u₀ p₀ hp₀_int hEq₀
      let OtherHits : Set (Euc 2) :=
        (fun u : ClosedD2 => (u : Euc 2)) '' ({u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p} \ {u₀})
      have hOther_cl : IsClosed OtherHits := ((hfin.subset sdiff_subset).image _).isClosed
      let BadU : Set (Euc 2) := P_keep ∪ OtherHits ∪ {x : Euc 2 | 1 / 2 ≤ ‖x‖}
      have hBadU_cl : IsClosed BadU :=
        (hPkeep_cl.union hOther_cl).union (isClosed_le continuous_const continuous_norm)
      have hu₀_not_Bad : u₀.1 ∉ BadU := by
        rintro ((hP | ⟨u', ⟨_, hne'⟩, hu'⟩) | hhalf)
        · exact hPkeep u₀ hP p₀ hp₀_int hEq₀
        · exact hne' (Subtype.ext hu')
        · change (1 / 2 : ℝ) ≤ ‖(u₀ : Euc 2)‖ at hhalf; linarith
      obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hBadU_cl.isOpen_compl u₀.1 hu₀_not_Bad
      let a_th : ℝ := (‖(u₀ : Euc 2)‖ + 1 / 2) / 2
      have hath0 : 0 < a_th := by dsimp [a_th]; linarith [norm_nonneg (u₀ : Euc 2)]
      have hath1 : a_th < 1 / 2 := by dsimp [a_th]; linarith
      let r_u0 : ℝ := min (r_b / 4) ((a_th - ‖(u₀ : Euc 2)‖) / 4)
      have hru0_pos : 0 < r_u0 := lt_min (by positivity) (by dsimp [a_th]; linarith)
      have hBall0_notBad : ∀ x ∈ Metric.closedBall u₀.1 (2 * r_u0), x ∉ BadU := fun x hx =>
        hrb_sub (Metric.closedBall_subset_ball (by have : r_u0 ≤ r_b / 4 := min_le_left _ _; linarith) hx)
      have hBall0_a : ∀ x ∈ Metric.closedBall u₀.1 (2 * r_u0), ‖x‖ < a_th := fun x hx => by
        have hd : ‖x - u₀.1‖ ≤ 2 * r_u0 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
        have htri := norm_add_le (x - u₀.1) u₀.1
        rw [sub_add_cancel] at htri
        have hle : r_u0 ≤ (a_th - ‖(u₀ : Euc 2)‖) / 4 := min_le_right _ _
        dsimp [a_th] at hle ⊢; linarith
      have hBall0_open : Metric.closedBall u₀.1 (2 * r_u0) ⊆ OpenD2 := fun x hx =>
        mem_ball_zero_iff.mpr (lt_trans (hBall0_a x hx) (by linarith))
      have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
        D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      obtain ⟨r_u, Ψ_q, K_supp, _, _, _, _, hru_pos, hru_le, hΨ_sm, hΨ_symm_sm,
          hKsupp_cpt, hKsupp_U, hKsupp_disj_all, hKsupp_W, hΨ_out, hKsupp_half, hdisj_W, _⟩ :=
        exists_fig15_9_lower_diffeo_avoiding_upper_4d W hρc0 hρc1 hΦ_inj orient hp₀_int hp₀_nodp
          hDcore_sm ((v6attack_discCoreMap4D_eq_core D u₀).trans hEq₀).symm htr₀
          hZ_fin hp₀_Z (hK_cl.union hKD_cl)
          (fun p hp hbelow hmem => hmem.elim (hK_disj_W p hp hbelow) (hKD_disj_W p hp))
          hF_disj_W hU_open hU_cov_W hru0_pos
      have hKsupp_disjK : Disjoint K_supp K_avoid := Disjoint.mono_right subset_union_left hKsupp_disj_all
      have hKsupp_disjKD : Disjoint K_supp K_D := Disjoint.mono_right subset_union_right hKsupp_disj_all
      have hBall_sub : Metric.closedBall u₀.1 (2 * r_u) ⊆ OpenD2 :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans hBall0_open
      have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - u₀.1‖ → ‖u - u₀.1‖ ≤ r_u →
          D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
        intro u h1 h2 hmem
        have hlt := Metric.mem_ball.mp (hKsupp_half u (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) hmem)
        rw [dist_eq_norm] at hlt; linarith
      obtain ⟨D1_raw, hD1_core, hD1_outF, hD1_rng, hD1_int, hD1_bij⟩ :=
        replaceDiscByGlobalDiffeoOnBall D.disc D.bij_fderiv hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
          hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disjKD hAnn_avoid
      let T_th : Euc4 → Euc4 := preparedThinMap (1 / 2) a_th
      have hTth_cd : ContDiff ℝ ∞ T_th :=
        (contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D (by linarith : 0 < 2 * a_th) (by linarith : 2 * a_th < 1)).comp
            (contDiff_affDisc4D 0 2))
      have hTth_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T_th z) := fun z => by
        have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
        have hB := (contDiff_thinNormalMap4D (ρ := 1 / 2) (by linarith : 0 < 2 * a_th) (by linarith : 2 * a_th < 1)).differentiable (by simp)
        have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
        change Function.Bijective (fderiv ℝ (affDisc4DInv 0 2 ∘ (thinNormalMap4D (1 / 2) (2 * a_th) ∘ affDisc4D 0 2)) z)
        rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
        exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
          ((thinNormalMap4D_bijective_fderiv (by norm_num) (by norm_num) (by linarith) (by linarith) _).comp
            (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))
      let mapH : StandardHandle → StandardHandle := fun p =>
        let s : ℝ := thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖)
        (p.1, ⟨s • p.2.1, by
          have hs0 : 0 ≤ s := le_trans (by norm_num) (thinNormalScale_bounds (by norm_num) _).1
          have hs1 : s ≤ 1 := (thinNormalScale_bounds (by norm_num) _).2
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hmapH_eq : ∀ p : StandardHandle, T_th (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
        change preparedThinMap (1 / 2) a_th (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
        rw [preparedThinMap_product_eq_v3]; rfl
      have hmapH_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → mapH p = p := fun p hp =>
        Prod.ext rfl (Subtype.ext (by
          change thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖) • p.2.1 = p.2.1
          rw [thinNormalScale_eq_one (by linarith) (by linarith), one_smul]))
      have hD1th_ext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D1_raw.extMap ∘ T_th) :=
        D1_raw.contMDiff_extMap.comp hTth_cd.contMDiff
      have hD1th_bij : ∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((D1_raw.extMap ∘ T_th) (handleToEuc4 p)) ∘ (D1_raw.extMap ∘ T_th)) (handleToEuc4 p)) := fun p => by
        have hbijC : Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D1_raw.extMap (T_th (handleToEuc4 p))) ∘ D1_raw.extMap) (T_th (handleToEuc4 p))) := by
          rw [hmapH_eq p]; exact hD1_bij (mapH p)
        exact swarmW04D_bij_comp D1_raw.contMDiff_extMap.contMDiffAt hbijC (hTth_cd.differentiable (by simp) _) (hTth_bij _)
      let D1_disc : CInfFramedDisc b_D := {
        framing := ⟨fun p => (D1_raw.extMap ∘ T_th) (handleToEuc4 p),
          hD1th_ext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          change D1_raw.extMap (T_th (handleToEuc4 p.1)) = b_D.map p
          rw [hmapH_eq p.1, D1_raw.extMap_eq,
            hmapH_half p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
          exact D1_raw.agrees_boundary p
        disjoint_K := D1_raw.disjoint_K.mono_left (by
          rintro _ ⟨p, rfl⟩; change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _
          rw [hmapH_eq p, D1_raw.extMap_eq]; exact ⟨mapH p, rfl⟩)
        locally_injective := locally_injective_of_bij_fderiv_disc hD1th_ext_sm hD1th_bij
        extMap := D1_raw.extMap ∘ T_th
        contMDiff_extMap := hD1th_ext_sm
        extMap_eq := fun _ => rfl
      }
      have hD1_open_bdy : Disjoint
          (D1_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b_D.map) := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp_open, rfl⟩ hb
        change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _ at hb
        rw [hmapH_eq p, D1_raw.extMap_eq] at hb
        by_cases hdist : 2 * r_u ≤ ‖(p.1 : Euc 2) - u₀.1‖
        · rw [hD1_outF (mapH p) hdist] at hb
          exact Set.disjoint_left.mp D.open_disj_bdy ⟨mapH p, hp_open, rfl⟩ hb
        · push Not at hdist
          have hp_a : ‖(p.1 : Euc 2)‖ < a_th := hBall0_a p.1.1
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
          have hmp_int : mapH p ∈ handleInterior := by
            refine ⟨hp_open, mem_ball_zero_iff.mpr ?_⟩
            change ‖thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2)‖ < 1
            rw [thinNormalScale_eq_rho (by linarith) (by linarith), norm_smul,
              Real.norm_of_nonneg (by norm_num)]
            nlinarith [mem_closedBall_zero_iff.mp p.2.2]
          rcases hD1_int ⟨mapH p, hmp_int, rfl⟩ with ⟨q, hq_int, hq_eq⟩ | hK
          · exact Set.disjoint_left.mp D.open_disj_bdy ⟨q, hq_int.1, hq_eq⟩ hb
          · exact Set.disjoint_left.mp hKsupp_disjK hK (hBdy_sub_K hb)
      let D1 : SmoothCap4D b_D := ⟨D1_disc, hD1th_bij, hD1_open_bdy⟩
      have hD1_half_framing : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
          D1.disc.framing p = D.disc.framing p := fun p hp => by
        change D1_raw.extMap (T_th (handleToEuc4 p)) = D.disc.framing p
        rw [hmapH_eq p, D1_raw.extMap_eq, hmapH_half p hp]
        refine hD1_outF p ?_
        by_contra hlt; push Not at hlt
        exact hBall0_notBad p.1.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
          (Or.inr hp)
      have hD1_core_eq : ∀ x : ClosedD2, D1.disc.core x = D1_raw.core x := fun x => by
        change D1_raw.extMap (T_th (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) =
          D1_raw.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hmapH_eq, D1_raw.extMap_eq]
        have hmp0 : mapH (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext (by change _ • (0 : Euc 2) = 0; exact smul_zero _))
        rw [hmp0]
      have hD1_core_out : ∀ x : ClosedD2, r_u ≤ ‖(x : Euc 2) - u₀.1‖ → D1.disc.core x = D.disc.core x := fun x hx => by
        rw [hD1_core_eq x, hD1_core x]; simp only [not_lt.mpr hx, ↓reduceIte]
      have hD1_core_in : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀.1‖ ≤ r_u → D1.disc.core x = Ψ_q (D.disc.core x) := fun x hx => by
        rw [hD1_core_eq x, hD1_core x]
        rcases lt_or_eq_of_le hx with hlt | heq
        · simp only [hlt, ↓reduceIte]
        · simp only [not_lt.mpr heq.ge, ↓reduceIte]
          have hnotK : D.disc.core x ∉ K_supp := by
            rw [← v6attack_discCoreMap4D_eq_core]
            exact hAnn_avoid x.1 (by linarith) heq.le
          exact ((hΨ_out _ hnotK).1).symm
      have hKsupp_Ebox : K_supp ⊆ E_box := fun y hy =>
        ⟨⟨hKsupp_U hy, Set.disjoint_left.mp hKsupp_disjK hy⟩, hKsupp_W hy⟩
      have hD1_noW_ball : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀.1‖ ≤ r_u →
          ∀ p ∈ parabLens2D, D1.disc.core x ≠ W.wCore p := fun x hx p hp => by
        rw [hD1_core_in x hx, ← v6attack_discCoreMap4D_eq_core]
        exact hdisj_W x.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx)) p hp
      have hD1_hits_sub : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p} ⊆
          {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p} \ {u₀} := by
        rintro u ⟨p, hp, hEq⟩
        have hge : r_u ≤ ‖(u : Euc 2) - u₀.1‖ := by
          by_contra hlt; push Not at hlt
          exact hD1_noW_ball u hlt.le p (v6attack_parabLensInt2D_sub hp) hEq
        refine ⟨⟨p, hp, (hD1_core_out u hge).symm.trans hEq⟩, fun hu0 => ?_⟩
        rw [hu0, sub_self, norm_zero] at hge; linarith
      have hfin1 : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p}.Finite :=
        (hfin.subset sdiff_subset).subset hD1_hits_sub
      have hcard1 : hfin1.toFinset.card ≤ n := by
        have hsub_fs : hfin1.toFinset ⊆ hfin.toFinset.erase u₀ := fun u hu => by
          have h1 := hD1_hits_sub (hfin1.mem_toFinset.mp hu)
          exact Finset.mem_erase.mpr ⟨h1.2, hfin.mem_toFinset.mpr h1.1⟩
        have hlt := (Finset.card_le_card hsub_fs).trans_lt (Finset.card_erase_lt_of_mem hu₀_mem)
        omega
      have hD1_P_eq : ∀ u : ClosedD2, u.1 ∈ P_keep → D1.disc.core u = D.disc.core u := fun u hu =>
        hD1_core_out u (by
          by_contra hlt; push Not at hlt
          exact hBall0_notBad u.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)) (Or.inl (Or.inl hu)))
      have hPkeep1 : ∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D1.disc.core u ≠ W.wCore p :=
        fun u hu p hp hEq => hPkeep u hu p hp ((hD1_P_eq u hu).symm.trans hEq)
      have hgood1 : ∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
          (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
          (∀ u' : ClosedD2, D1.disc.core u' = W.wCore p → u' = u) ∧
          IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D1.disc) p u.1 := by
        intro u p hp hEq
        have hgt : r_u < ‖(u : Euc 2) - u₀.1‖ := by
          by_contra hle; push Not at hle
          exact hD1_noW_ball u hle p (v6attack_parabLensInt2D_sub hp) hEq
        have hEq0 : D.disc.core u = W.wCore p := (hD1_core_out u hgt.le).symm.trans hEq
        obtain ⟨h1, h2, h3, h4, h5⟩ := hgood u p hp hEq0
        refine ⟨h1, h2, h3, fun u' hu' => h4 u' ((hD1_core_out u' (by
            by_contra hlt; push Not at hlt
            exact hD1_noW_ball u' hlt.le p (v6attack_parabLensInt2D_sub hp) hu')).symm.trans hu'), ?_⟩
        exact v6attack_transv_congr_of_core_eqOn_closedBall (ε := (‖(u : Euc 2) - u₀.1‖ - r_u) / 2)
          (by linarith) (by linarith) (fun v hv => hD1_core_out v (by
            have hd : ‖v.1 - u.1‖ ≤ (‖u.1 - u₀.1‖ - r_u) / 2 := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv
            have htri := norm_add_le (v.1 - u₀.1) (u.1 - v.1)
            have heq' : (v.1 - u₀.1) + (u.1 - v.1) = u.1 - u₀.1 := by abel
            have hrev : ‖u.1 - v.1‖ = ‖v.1 - u.1‖ := norm_sub_rev u.1 v.1
            rw [heq', hrev] at htri; linarith)) h5
      obtain ⟨D', hD'_half, hD'_P, hD'_or, hD'_rng, hD'_noW⟩ := ih D1 hPkeep1 hfin1 hcard1 hgood1
      have hD1_or_E : ∀ u : ClosedD2, D1.disc.core u = D.disc.core u ∨
          (D.disc.core u ∈ K_supp ∧ D1.disc.core u ∉ W.wCore '' parabLens2D ∧ D1.disc.core u ∈ K_supp) := fun u => by
        by_cases hlt : ‖(u : Euc 2) - u₀.1‖ < r_u
        · have h1 := hD1_core_in u hlt.le
          by_cases hK : D.disc.core u ∈ K_supp
          · right
            refine ⟨hK, fun ⟨p, hp, hpeq⟩ => hD1_noW_ball u hlt.le p hp hpeq.symm, ?_⟩
            rw [h1]; by_contra hnot
            have hinv := (hΨ_out (Ψ_q (D.disc.core u)) hnot).2
            rw [Ψ_q.symm_apply_apply] at hinv; exact hnot (hinv ▸ hK)
          · left; rw [h1, (hΨ_out _ hK).1]
        · left; exact hD1_core_out u (le_of_not_gt hlt)
      refine ⟨D',
        fun p hp => (hD'_half p hp).trans (hD1_half_framing p hp),
        fun u hu => (hD'_P u hu).trans (hD1_P_eq u hu),
        fun u => ?_, ?_, hD'_noW⟩
      · rcases hD'_or u with h1 | ⟨hU1, hnoW1, hE1⟩
        · rcases hD1_or_E u with h2 | ⟨hK1, hnoW2, hK2⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inr ⟨hKsupp_U hK1, h1 ▸ hnoW2, h1 ▸ hKsupp_Ebox hK2⟩
        · rcases hD1_or_E u with h2 | ⟨hK1, _, _⟩
          · exact Or.inr ⟨h2 ▸ hU1, hnoW1, hE1⟩
          · exact Or.inr ⟨hKsupp_U hK1, hnoW1, hE1⟩
      · refine hD'_rng.trans (union_subset ?_ subset_union_right)
        refine (show Set.range D1.disc.framing ⊆ Set.range D1_raw.framing from by
          rintro _ ⟨p, rfl⟩; change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _
          rw [hmapH_eq p, D1_raw.extMap_eq]; exact ⟨mapH p, rfl⟩).trans ?_
        exact hD1_rng.trans (union_subset subset_union_left (hKsupp_Ebox.trans subset_union_right))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D.disc.core u ≠ W.wCore p := fun p hp u hEq => by
        have hmem : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨p, hp, hEq⟩
        rw [hne] at hmem; exact (Finset.notMem_empty u hmem).elim
      exact ⟨D, fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl, subset_union_left, hempty⟩

/-- **Full-Lens Moved-Point Strengthening of Batch Collar Push-Off**:
Every moved core point avoids `K_avoid` AND **every** `(W j).wCore '' parabLens2D` (`∀ j : Fin N`). -/
theorem v6attack_depth1_push_one_cap_off_whitney_batch_collar_full
    {r : M → HalfLine} {N : ℕ} {δ_W : Fin N → ControlRadius} {K_fill K_D : Set M}
    {ρ_c : Fin N → ℝ} {Φ_col : Fin N → Euc4 → M}
    (W : ∀ i : Fin N, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_D : FramedDiskBoundary M K_D} (D₀ : SmoothCap4D b_D)
    (hKD_cl : IsClosed K_D)
    {Z_W : Fin N → Set (Euc 2)} (hZ_fin : ∀ i, (Z_W i).Finite)
    (hKD_disj_W : ∀ i, ∀ p ∈ parabLens2D, (W i).wCore p ∈ K_D → p ∈ Z_W i)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : Set.range b_D.map ⊆ K_avoid)
    (hK_disj_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (W i).wCore p ∈ K_avoid → p ∈ Z_W i)
    (hW_cross : ∀ i j : Fin N, i ≠ j → ∀ p ∈ parabLens2D,
      (W i).wCore p ∈ (W j).wCore '' parabLens2D → p ∈ Z_W i)
    (hF_disj_W : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + (W i).r_top / 8 → |q 1| ≤ (W i).r_top / 8 →
      (W i).wCore p = Φ_col i (parabSheetF q) → p ∈ Z_W i)
    {U_nbhd : Fin N → Set M} (hU_open : ∀ i, IsOpen (U_nbhd i))
    (hU_cov_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W i → (W i).wCore p ∈ U_nbhd i)
    {P_keep : Set (Euc 2)} (hPkeep_cl : IsClosed P_keep)
    (hPkeep_disj_hits : ∀ i (u : ClosedD2), u.1 ∈ P_keep →
      ∀ p ∈ parabLensInt2D, D₀.disc.core u ≠ (W i).wCore p)
    (hHits_fin : ∀ i, {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p}.Finite)
    (hHits_good : ∀ i (u : ClosedD2), ∀ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W i ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p) ∧
      (∀ u' : ClosedD2, D₀.disc.core u' = (W i).wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D D₀.disc) p u.1) :
    let H (i : Fin N) : Set ClosedD2 :=
      {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p}
    ∃ D' : SmoothCap4D b_D,
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D₀.disc.framing p) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D₀.disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = D₀.disc.core u ∨
        ∃ i : Fin N, (H i).Nonempty ∧ D'.disc.core u ∈ U_nbhd i ∧ D'.disc.core u ∉ K_avoid ∧
          (∀ j : Fin N, D'.disc.core u ∉ (W j).wCore '' parabLens2D) ∧
          D'.disc.core u ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
      Set.range D'.disc.framing ⊆ Set.range D₀.disc.framing ∪
        ⋃ i : {i : Fin N // (H i).Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D)) ∧
      (∀ i : Fin N, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ (W i).wCore p) := by
  classical
  intro H
  have hW_cl (j : Fin N) : IsClosed ((W j).wCore '' parabLens2D) :=
    (v6attack_wCore_isCompact (W j)).isClosed
  let allTriples : Finset (Fin N × Fin N × ClosedD2) :=
    Finset.univ.biUnion fun i =>
      (Finset.univ.filter fun j => j ≠ i).biUnion fun j =>
        ((hHits_fin j).toFinset).image fun u => (i, j, u)
  have hTri_rad : ∀ t ∈ allTriples, ∃ δ : ℝ, 0 < δ ∧
      ∀ v : ClosedD2, v.1 ∈ Metric.closedBall t.2.2.1 δ →
        D₀.disc.core v ∉ (W t.1).wCore '' parabLens2D := by
    intro ⟨i, j, u⟩ ht
    rcases Finset.mem_biUnion.mp ht with ⟨i', -, ht1⟩
    rcases Finset.mem_biUnion.mp ht1 with ⟨j', hj', ht2⟩
    rcases Finset.mem_image.mp ht2 with ⟨u', hu', heq⟩
    have hi : i' = i := congrArg Prod.fst heq
    have hj : j' = j := congrArg (fun x => x.2.1) heq
    have hu : u' = u := congrArg (fun x => x.2.2) heq
    rw [← hi, ← hj, ← hu]
    have hji : j' ≠ i' := (Finset.mem_filter.mp hj').2
    obtain ⟨q, hq_int, hqu⟩ := (hHits_fin j').mem_toFinset.mp hu'
    have hnot : D₀.disc.core u' ∉ (W i').wCore '' parabLens2D := fun hmem =>
      (hHits_good j' u' q hq_int hqu).2.1
        (hW_cross j' i' hji q (v6attack_parabLensInt2D_sub hq_int) (hqu ▸ hmem))
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp
      ((hW_cl i').isOpen_compl.preimage D₀.disc.core.continuous) u' hnot
    exact ⟨δ / 2, half_pos hδ0, fun v hv => hball
      (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (by linarith)))⟩
  choose δ_fn hδ_pos hδ_clear using fun t : {t // t ∈ allTriples} => hTri_rad t.1 t.2
  have hMin : ∀ s : Finset {t // t ∈ allTriples}, ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ δ_fn a := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1 / 4, by norm_num, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨ε, hε0, hεs⟩ := ih
      exact ⟨min ε (δ_fn a), lt_min hε0 (hδ_pos a), fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hεs b hbs)⟩
  obtain ⟨ε_g, hεg0, hεg_le⟩ := hMin allTriples.attach
  have hGuard_clear : ∀ (i j : Fin N), j ≠ i → ∀ u ∈ H j, ∀ v : ClosedD2,
      v.1 ∈ Metric.closedBall u.1 ε_g → D₀.disc.core v ∉ (W i).wCore '' parabLens2D := by
    intro i j hji u hu v hv
    have hmem : (i, j, u) ∈ allTriples :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
          Finset.mem_image.mpr ⟨u, (hHits_fin j).mem_toFinset.mpr hu, rfl⟩⟩⟩
    exact hδ_clear ⟨(i, j, u), hmem⟩ v
      (Metric.closedBall_subset_closedBall (hεg_le _ (Finset.mem_attach _ _)) hv)
  let E_i (i : Fin N) : Set M :=
    (U_nbhd i \ K_avoid) ∩ ((W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D)
  suffices hInd : ∀ k : ℕ, k ≤ N →
      ∃ D : SmoothCap4D b_D,
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D.disc.framing p = D₀.disc.framing p) ∧
        (∀ u : ClosedD2, u.1 ∈ P_keep → D.disc.core u = D₀.disc.core u) ∧
        (∀ (j : Fin N), k ≤ j.1 → ∀ u ∈ H j, ∀ v : ClosedD2,
          v.1 ∈ Metric.closedBall u.1 ε_g → D.disc.core v = D₀.disc.core v) ∧
        (∀ u : ClosedD2, D.disc.core u = D₀.disc.core u ∨
          ∃ i : Fin N, i.1 < k ∧ (H i).Nonempty ∧ D.disc.core u ∈ U_nbhd i ∧
            D.disc.core u ∉ K_avoid ∧
            (∀ j : Fin N, D.disc.core u ∉ (W j).wCore '' parabLens2D) ∧
            D.disc.core u ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
        Set.range D.disc.framing ⊆ Set.range D₀.disc.framing ∪
          ⋃ i : {i : Fin N // i.1 < k ∧ (H i).Nonempty}, E_i i.1 ∧
        (∀ i : Fin N, i.1 < k → ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
          D.disc.core u ≠ (W i).wCore p) by
    obtain ⟨D', hhalf, hpk, -, hmov, hfr, hclr⟩ := hInd N le_rfl
    exact ⟨D', hhalf, hpk,
      fun u => (hmov u).imp_right fun ⟨i, _, hne, a2, a3, a4, a5⟩ => ⟨i, hne, a2, a3, a4, a5⟩,
      hfr.trans (union_subset_union_right _ fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨⟨i, _, hne⟩, hi⟩
        exact Set.mem_iUnion.mpr ⟨⟨i, hne⟩, hi⟩),
      fun i => hclr i i.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨D₀, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => Or.inl rfl,
      subset_union_left, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkN
    obtain ⟨D, hhalf, hpk, hguard, hmov, hfr, hclr⟩ := ih (Nat.le_of_succ_le hkN)
    let i : Fin N := ⟨k, hkN⟩
    have hUnmoved_on_Wi : ∀ v : ClosedD2, D.disc.core v ∈ (W i).wCore '' parabLens2D →
        D.disc.core v = D₀.disc.core v := fun v hv => by
      rcases hmov v with heq | ⟨_, _, -, -, -, hnoW, -⟩
      · exact heq
      · exact absurd hv (hnoW i)
    by_cases hHne : (H i).Nonempty
    · let K_av_i : Set M := K_avoid ∪ ⋃ j : {j : Fin N // j ≠ i}, (W j.1).wCore '' parabLens2D
      let P_i : Set (Euc 2) := P_keep ∪ ⋃ j : {j : Fin N // j ≠ i},
        ⋃ u : {u : ClosedD2 // u ∈ (hHits_fin j.1).toFinset}, Metric.closedBall u.1.1 ε_g
      have hKav_cl : IsClosed K_av_i :=
        hK_cl.union (isClosed_iUnion_of_finite fun j : {j : Fin N // j ≠ i} => hW_cl j.1)
      have hPi_cl : IsClosed P_i :=
        hPkeep_cl.union (isClosed_iUnion_of_finite fun _ : {j : Fin N // j ≠ i} =>
          isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall)
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := v6attack_push_one_cap_off_whitney_lower_collar_full
        (W i) (hρc0 i) (hρc1 i) (hΦ_inj i) orient D hKD_cl (hZ_fin i) (hKD_disj_W i)
        hKav_cl
        (hBdy_sub_K.trans subset_union_left)
        (fun p hp hlt hmem => by
          rcases hmem with hK | hW
          · exact hK_disj_W i p hp hlt hK
          · rcases Set.mem_iUnion.mp hW with ⟨⟨j, hji⟩, hj⟩
            exact hW_cross i j hji.symm p hp hj)
        (hF_disj_W i) (hU_open i) (hU_cov_W i)
        hPi_cl
        (fun u hu p hp hEq => by
          have hu0 : D₀.disc.core u = (W i).wCore p :=
            (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq
          rcases hu with hpk_u | hgu
          · exact hPkeep_disj_hits i u hpk_u p hp hu0
          · rcases Set.mem_iUnion.mp hgu with ⟨⟨j, hji⟩, hju⟩
            rcases Set.mem_iUnion.mp hju with ⟨⟨u₀, hu₀⟩, hv_cb⟩
            exact hGuard_clear i j hji u₀ ((hHits_fin j).mem_toFinset.mp hu₀) u hv_cb
              ⟨p, v6attack_parabLensInt2D_sub hp, hu0.symm⟩)
        ((hHits_fin i).subset fun u ⟨p, hp, hEq⟩ =>
          ⟨p, hp, (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq⟩)
        (fun u p hp hEq => by
          have hu0 : D₀.disc.core u = (W i).wCore p :=
            (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq
          obtain ⟨hnorm, hpZ, huniqW, huniqD0, htr0⟩ := hHits_good i u p hp hu0
          exact ⟨hnorm, hpZ, huniqW,
            fun u' hu' => huniqD0 u' ((hUnmoved_on_Wi u' ⟨p, v6attack_parabLensInt2D_sub hp, hu'.symm⟩).symm.trans hu'),
            v6attack_transv_congr_of_core_eqOn_closedBall hεg0 (by linarith)
              (hguard i le_rfl u ⟨p, hp, hu0⟩) htr0⟩)
      refine ⟨D',
        fun p hp => (h1 p hp).trans (hhalf p hp),
        fun u hu => (h2 u (Or.inl hu)).trans (hpk u hu),
        fun j hkj u hu v hv => by
          have hji : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
          exact (h2 v (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩,
            Set.mem_iUnion.mpr ⟨⟨u, (hHits_fin j).mem_toFinset.mpr hu⟩, hv⟩⟩))).trans
            (hguard j (Nat.le_of_succ_le hkj) u hu v hv),
        fun u => by
          rcases h3 u with hsame | ⟨-, hD'u, hD'noK, hD'noWi, hD'th⟩
          · rw [hsame]
            exact (hmov u).imp_right fun ⟨l, hlk, hne, a2, a3, a4, a5⟩ =>
              ⟨l, Nat.lt_succ_of_lt hlk, hne, a2, a3, a4, a5⟩
          · refine Or.inr ⟨i, Nat.lt_succ_self k, hHne, hD'u, fun h => hD'noK (Or.inl h), fun j => ?_, hD'th⟩
            by_cases hji : j = i
            · subst hji; exact hD'noWi
            · exact fun h => hD'noK (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, h⟩)),
        h4.trans (union_subset
          (hfr.trans (union_subset_union_right _ fun _ hx => by
            rcases Set.mem_iUnion.mp hx with ⟨⟨l, hlk, hne⟩, hl⟩
            exact Set.mem_iUnion.mpr ⟨⟨l, Nat.lt_succ_of_lt hlk, hne⟩, hl⟩))
          (fun _ ⟨⟨hxU, hxnoK⟩, hxth⟩ => Or.inr (Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_self k, hHne⟩,
            ⟨⟨hxU, fun h => hxnoK (Or.inl h)⟩, hxth⟩⟩))),
        fun j hj p hp u => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · rcases h3 u with hsame | ⟨-, -, hD'noK, -, -⟩
            · rw [hsame]; exact hclr j hlt p hp u
            · intro hEq
              exact hD'noK (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)⟩,
                ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩))
          · have hjeq : j = i := Fin.ext heq; subst hjeq; exact h5 p hp u⟩
    · refine ⟨D, hhalf, hpk, fun j hkj => hguard j (Nat.le_of_succ_le hkj),
        fun u => (hmov u).imp_right fun ⟨l, hlk, hne, a2, a3, a4, a5⟩ =>
          ⟨l, Nat.lt_succ_of_lt hlk, hne, a2, a3, a4, a5⟩,
        hfr.trans (union_subset_union_right _ fun _ hx => by
          rcases Set.mem_iUnion.mp hx with ⟨⟨l, hlk, hne⟩, hl⟩
          exact Set.mem_iUnion.mpr ⟨⟨l, Nat.lt_succ_of_lt hlk, hne⟩, hl⟩),
        fun j hj p hp u hEq => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hclr j hlt p hp u hEq
          · have hjeq : j = i := Fin.ext heq; subst hjeq
            exact hHne ⟨u, p, hp, (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq⟩⟩

/-- **Full-Lens Moved-Point Strengthening of Infinite Locally-Finite Collar Push-Off**:
Every moved core point avoids `K_avoid` AND **every** `(W i).wCore '' parabLens2D` (`∀ i : ι_W`). -/
theorem v6attack_depth1_push_lf_capB_collar_full
    {ι_B ι_W : Type*} {r : M → HalfLine} {η_in η_W η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_W : ∀ t, η_W t ≤ chainControlRadius η_out 3 (by omega) t)
    {δ_W : ι_W → ControlRadius} (hδ_le : ∀ i t, δ_W i t ≤ η_W t)
    {K_fill K_obs : Set M} {ρ_c : ι_W → ℝ} {Φ_col : ι_W → Euc4 → M}
    (W : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hW_lf : LocallyFinite fun i : ι_W => (W i).wCore '' parabLens2D)
    (hW_th_lf : LocallyFinite fun i : ι_W => (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D)
    (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_B : ι_B → FramedDiskBoundary M K_obs}
    (B₀ : ∀ α : ι_B, SmoothCap4D (b_B α))
    (hB₀_small : ∀ α, HasControlDiameter r η_in (Set.range (B₀ α).disc.framing))
    (hB₀_lf : LocallyFinite fun α : ι_B => Set.range (B₀ α).disc.framing)
    (hKobs_cl : IsClosed K_obs)
    {Z_W : ι_W → Set (Euc 2)} (hZ_fin : ∀ i, (Z_W i).Finite)
    (hKobs_disj_W : ∀ i, ∀ p ∈ parabLens2D, (W i).wCore p ∈ K_obs → p ∈ Z_W i)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : ∀ α, Set.range (b_B α).map ⊆ K_avoid)
    (hK_disj_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (W i).wCore p ∈ K_avoid → p ∈ Z_W i)
    (hW_cross : ∀ i j : ι_W, i ≠ j → ∀ p ∈ parabLens2D,
      (W i).wCore p ∈ (W j).wCore '' parabLens2D → p ∈ Z_W i)
    (hF_disj_W : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + (W i).r_top / 8 → |q 1| ≤ (W i).r_top / 8 →
      (W i).wCore p = Φ_col i (parabSheetF q) → p ∈ Z_W i)
    {U_nbhd : ι_W → Set M} (hU_open : ∀ i, IsOpen (U_nbhd i))
    (hU_cov_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W i → (W i).wCore p ∈ U_nbhd i)
    {P_keep : ι_B → Set (Euc 2)} (hPkeep_cl : ∀ α, IsClosed (P_keep α))
    (hPkeep_disj_hits : ∀ α i (u : ClosedD2), u.1 ∈ P_keep α →
      ∀ p ∈ parabLensInt2D, (B₀ α).disc.core u ≠ (W i).wCore p)
    (hHits_fin : ∀ α i, {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}.Finite)
    (hHits_good : ∀ α i (u : ClosedD2), ∀ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W i ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p) ∧
      (∀ u' : ClosedD2, (B₀ α).disc.core u' = (W i).wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (B₀ α).disc) p u.1) :
    ∃ B' : ∀ α : ι_B, SmoothCap4D (b_B α),
      (∀ α (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → (B' α).disc.framing p = (B₀ α).disc.framing p) ∧
      (∀ α (u : ClosedD2), u.1 ∈ P_keep α → (B' α).disc.core u = (B₀ α).disc.core u) ∧
      (∀ α (u : ClosedD2), (B' α).disc.core u = (B₀ α).disc.core u ∨
        ((B' α).disc.core u ∉ K_avoid ∧ ∀ i : ι_W, (B' α).disc.core u ∉ (W i).wCore '' parabLens2D)) ∧
      (∀ α (i : ι_W), ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (B' α).disc.core u ≠ (W i).wCore p) ∧
      (∀ α, Set.range (B' α).disc.framing ⊆ Set.range (B₀ α).disc.framing ∪
        ⋃ i : {i : ι_W // {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}.Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D))) ∧
      (∀ α, HasControlDiameter r η_out (Set.range (B' α).disc.framing)) ∧
      LocallyFinite (fun α : ι_B => Set.range (B' α).disc.framing) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let H (α : ι_B) (i : ι_W) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}
  have hEach : ∀ α : ι_B, ∃ D' : SmoothCap4D (b_B α),
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = (B₀ α).disc.framing p) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep α → D'.disc.core u = (B₀ α).disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = (B₀ α).disc.core u ∨
        (D'.disc.core u ∉ K_avoid ∧ ∀ i : ι_W, D'.disc.core u ∉ (W i).wCore '' parabLens2D)) ∧
      (∀ i : ι_W, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ (W i).wCore p) ∧
      Set.range D'.disc.framing ⊆ Set.range (B₀ α).disc.framing ∪
        ⋃ i : {i : ι_W // (H α i).Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D)) := by
    intro α
    have hAct_fin : {i : ι_W | ((W i).wCore '' parabLens2D ∩ Set.range (B₀ α).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact (isCompact_range (B₀ α).disc.core.continuous)
    let s : Finset ι_W := hAct_fin.toFinset
    let e : Fin s.card ≃ {i : ι_W // i ∈ s} := s.equivFin.symm
    let idx : Fin s.card → ι_W := fun k => (e k).1
    have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
    let K_far : Set M := ⋃ j : {j : ι_W // j ∉ s}, (W j.1).wCore '' parabLens2D
    have hKfar_cl : IsClosed K_far :=
      (hW_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
        (v6attack_wCore_isCompact (W j.1)).isClosed
    have hKfar_disj_core : Disjoint (Set.range (B₀ α).disc.core) K_far := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨⟨j, hj⟩, hjW⟩
      exact hj (hAct_fin.mem_toFinset.mpr ⟨(B₀ α).disc.core u, hjW, ⟨u, rfl⟩⟩)
    obtain ⟨D', hhalf, hpk, hmov, hfr, hclr⟩ :=
      v6attack_depth1_push_one_cap_off_whitney_batch_collar_full
        (fun k => W (idx k)) (fun k => hρc0 (idx k)) (fun k => hρc1 (idx k))
        (fun k => hΦ_inj (idx k)) orient (B₀ α) hKobs_cl (fun k => hZ_fin (idx k))
        (fun k => hKobs_disj_W (idx k)) (hK_cl.union hKfar_cl)
        ((hBdy_sub_K α).trans subset_union_left)
        (fun k p hp hlt hmem => by
          rcases hmem with hK | hF
          · exact hK_disj_W (idx k) p hp hlt hK
          · rcases Set.mem_iUnion.mp hF with ⟨⟨j, hj⟩, hjW⟩
            exact hW_cross (idx k) j (fun h => hj (h ▸ (e k).2)) p hp hjW)
        (fun a b hab => hW_cross (idx a) (idx b) fun h => hab (hidx_inj h))
        (fun k => hF_disj_W (idx k)) (fun k => hU_open (idx k)) (fun k => hU_cov_W (idx k))
        (hPkeep_cl α) (fun k => hPkeep_disj_hits α (idx k))
        (fun k => hHits_fin α (idx k)) (fun k => hHits_good α (idx k))
    refine ⟨D', hhalf, hpk, fun u => (hmov u).imp_right fun ⟨_, _, _, hnoKF, hnoW, _⟩ =>
      ⟨fun hK => hnoKF (Or.inl hK), fun i => by
        by_cases hi : i ∈ s
        · let k : Fin s.card := e.symm ⟨i, hi⟩
          have hkeq : idx k = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          exact fun ⟨p, hp, hpeq⟩ =>
            hnoW k ⟨p, hp, (congrArg (fun j : ι_W => (W j).wCore p) hkeq).trans hpeq⟩
        · exact fun h => hnoKF (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩))⟩,
      fun i p hp u hEq => ?_,
      hfr.trans (union_subset_union_right _ fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨⟨k, hkne⟩, ⟨⟨hxU, hxnoK⟩, hxth⟩⟩
        exact Set.mem_iUnion.mpr ⟨⟨idx k, hkne⟩, ⟨⟨hxU, fun h => hxnoK (Or.inl h)⟩, hxth⟩⟩)⟩
    by_cases hi : i ∈ s
    · let k : Fin s.card := e.symm ⟨i, hi⟩
      have hkeq : idx k = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      exact hclr k p hp u (by rw [hkeq]; exact hEq)
    · rcases hmov u with hsame | ⟨_, _, _, hnoKF, _, _⟩
      · exact Set.disjoint_left.mp hKfar_disj_core ⟨u, rfl⟩
          (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨p, v6attack_parabLensInt2D_sub hp, (hsame.symm.trans hEq).symm⟩⟩)
      · exact hnoKF (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩,
          ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩))
  choose B' h1 h2 h2b h3 h4 using hEach
  have h5 (α : ι_B) : HasControlDiameter r η_out (Set.range (B' α).disc.framing) :=
    v6attack_depth1_push_cap_small hη_in hη_W hδ_le W (B₀ α) (B' α) (hB₀_small α)
      ((h4 α).trans (union_subset_union_right _ fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi.2⟩))
  have h6 : LocallyFinite (fun α : ι_B => Set.range (B' α).disc.framing) := by
    intro x
    obtain ⟨U₁, hU₁, hfin₁⟩ := hB₀_lf x
    obtain ⟨U₂, hU₂, hfin₂⟩ := hW_th_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ?_⟩
    have hHitCapFin (i : ι_W) : {α : ι_B | (H α i).Nonempty}.Finite :=
      (hB₀_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (W i))).subset
        fun α ⟨u, p, hp, hEq⟩ =>
          ⟨(B₀ α).disc.core u, (B₀ α).disc.range_core_subset ⟨u, rfl⟩,
            ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩
    refine (hfin₁.union (hfin₂.biUnion fun i _ => hHitCapFin i)).subset fun α ⟨y, hyB', hyU₁, hyU₂⟩ => ?_
    rcases h4 α hyB' with hy0 | hyW
    · exact Or.inl ⟨y, hy0, hyU₁⟩
    · rcases Set.mem_iUnion.mp hyW with ⟨⟨i, hne⟩, -, hyth⟩
      exact Or.inr (Set.mem_biUnion ⟨y, hyth, hyU₂⟩ hne)
  exact ⟨B', h1, h2, h2b, h3, h4, h5, h6⟩

end FullLensCollarPushOff

#print axioms v6attack_exists_lf_narrow_whitney
#print axioms v6attack_push_one_cap_off_whitney_lower_collar_full
#print axioms v6attack_depth1_push_one_cap_off_whitney_batch_collar_full
#print axioms v6attack_depth1_push_lf_capB_collar_full

end Poincare4DModern.Core
