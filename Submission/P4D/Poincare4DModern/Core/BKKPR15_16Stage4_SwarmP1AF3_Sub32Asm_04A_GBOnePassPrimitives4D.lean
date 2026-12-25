import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2A_CollarIsolationAndHitFin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 04A: One-Pass `GB` Geometric Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04A_GBOnePassPrimitives4D`)

Modular geometric primitives powering `Sub32Asm_04B_Pass2BGBOnePassClose4D` (closing `P₄`!):

1. **`sub32Asm_collar_B_isolation`**:
   Lightweight `B_surf`-only collar sheet isolation (needing ONLY `φ_F, δ_strip, hΦ_sheetF,
   hF_strip_clean, hG_arc_off_B`, NO `φ_G` / `T_surf`!), yielding `ρ_1 ∈ (0, ρ_c]` so that on
   `Metric.thickening ρ_1 parabLensBdry4D`, `Φ_col z = B_surf k v` forces `k = k_self` and
   `z = parabSheetF !₂[s, t]`.
2. **`sub32Asm_finite_int_MB_hits_of_resmooth`**:
   Injectivity-free finiteness of `{p ∈ parabLensInt2D | W.wCore p ∈ K_MB}` from `03D1B`
   re-smoothing + `sub32Asm_collar_B_isolation` + `collarTwistMap_core_meet_sheets` (works for
   immersed `M_B k` caps with self-double-points!).
3. **`sub32Asm_transverse_local_pullback_4d`**:
   Clean inverse-function-theorem local `C^∞` transverse pullback `(a, b, r_dom)` feeding directly
   into `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`.
4. **`sub32Asm_torusLocal_bij_fderiv_zero`**:
   Bijectivity of `fderiv ℝ (chartAt Euc4 _ ∘ (G ∘ r2bTorusLocalMap θ₀ φ₀)) 0` for any regular 4D
   immersion `G`.
5. **`sub32Asm_foldr_pushout_props`**:
   Composition of finitely many continuous maps `P : Fin K → C(M, M)` supported in pairwise-disjoint
   invariant boxes `S : Fin K → Set M` (`P_all = P k` on `S k`, `P_all = id` outside `⋃ k, S k`,
   `P_all x ∈ Z ↔ x ∈ Z` whenever every `S k` avoids `Z`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Lightweight `B_surf`-Only Collar Isolation & Injectivity-Free Finite `M_B` Hits -/

section CollarAndMBFiniteness

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Lightweight `B_surf`-Only Collar Isolation (`sub32Asm_collar_B_isolation`)**:
Shrinks `ρ_c` to `ρ_1 ∈ (0, ρ_c]` so that on `Metric.thickening ρ_1 parabLensBdry4D`, `Φ_col z`
avoids `K_full`, lies in `< c * η_r2W (r p₀)`, and intersects `B_surf k '' ClosedD2` ONLY on
`parabSheetF` (`k = k_self`). Requires ONLY `(φ_F, δ_strip, hΦ_sheetF, hF_strip_clean, hG_arc_off_B)`. -/
theorem sub32Asm_collar_B_isolation
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c : ℝ} {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cont : ∀ k, Continuous (B_surf k))
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) :
    ∃ ρ_1 : ℝ,
      0 < ρ_1 ∧ ρ_1 ≤ ρ_c ∧ ρ_1 ≤ 8 * δ_strip ∧
      Disjoint (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D) K_full ∧
      (∀ y ∈ Φ_col '' Metric.thickening ρ_1 parabLensBdry4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      (∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ k : Fin N_B,
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = B_surf k v →
          k = k_self ∧ ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
            z = parabSheetF (WithLp.toLp 2 ![s, t]) ∧ v = φ_F (WithLp.toLp 2 ![s, t])) := by
  classical
  let V_F : Set (Euc 2) := φ_F '' {q : Euc 2 | |q 0| < 1 + δ_strip ∧ |q 1| < δ_strip}
  have hVF_open : IsOpen V_F :=
    φ_F.isOpenMap _ <|
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let Z_B : Fin N_B → Set M := fun k =>
    if k = k_self then B_surf k '' (Metric.closedBall (0 : Euc 2) 1 \ V_F)
    else B_surf k '' Metric.closedBall (0 : Euc 2) 1
  have hZB_cl : ∀ k, IsClosed (Z_B k) := fun k => by
    dsimp only [Z_B]; split_ifs
    · exact (((isCompact_closedBall (0 : Euc 2) 1).diff hVF_open).image (hB_cont k)).isClosed
    · exact ((isCompact_closedBall (0 : Euc 2) 1).image (hB_cont k)).isClosed
  let Z_bad : Set M := ⋃ k : Fin N_B, Z_B k
  have hZbad_cl : IsClosed Z_bad := isClosed_iUnion_of_finite hZB_cl
  have hBdry_off_Z : ∀ z ∈ parabLensBdry4D, Φ_col z ∉ Z_bad := by
    intro z hz hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    have hz_case : (∃ s : ℝ, |s| ≤ 1 ∧ z = parabSheetF (WithLp.toLp 2 ![s, 0])) ∨
        (∃ s : ℝ, |s| < 1 ∧ z = parabSheetG (WithLp.toLp 2 ![0, s])) := by
      rcases hz.2.2.2 with hlo | hhi
      · left; refine ⟨z 1, hz.2.2.1, ?_⟩
        ext i; fin_cases i
        · exact hz.1
        · rfl
        · exact hlo
        · exact hz.2.1
      · by_cases hlt : |z 1| < 1
        · right; refine ⟨z 1, hlt, ?_⟩
          ext i; fin_cases i
          · exact hz.1
          · rfl
          · exact hhi
          · exact hz.2.1
        · left
          have habs1 : |z 1| = 1 := le_antisymm hz.2.2.1 (not_lt.mp hlt)
          have hsq1 : z 1 ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
          refine ⟨z 1, hz.2.2.1, ?_⟩
          ext i; fin_cases i
          · exact hz.1
          · rfl
          · simp only [parabSheetF]; change z 2 = z 1 ^ 2 - 1; linarith [hhi, hsq1]
          · exact hz.2.1
    dsimp only [Z_B] at hk
    by_cases hks : k = k_self
    · rw [ite_eq_left hks] at hk
      rcases hk with ⟨v, ⟨hvCB, hvNotVF⟩, hBv⟩
      rcases hz_case with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨_, hv_eq⟩ := hF_strip_clean k v hvCB s 0 (by linarith) (by simp [hδ0.le]) hBv
        exact hvNotVF ⟨WithLp.toLp 2 ![s, 0], ⟨by simpa using (by linarith : |s| < 1 + δ_strip),
          by simpa using hδ0⟩, hv_eq.symm⟩
      · exact hG_arc_off_B k v hvCB s hs hBv
    · rw [ite_eq_right hks] at hk
      rcases hk with ⟨v, hvCB, hBv⟩
      rcases hz_case with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hks (hF_strip_clean k v hvCB s 0 (by linarith) (by simp [hδ0.le]) hBv).1
      · exact hG_arc_off_B k v hvCB s hs hBv
  let U_pre : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' Z_badᶜ
  have hUpre_open : IsOpen U_pre :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hZbad_cl.isOpen_compl
  have hBdry_sub : parabLensBdry4D ⊆ U_pre := fun z hz =>
    ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz, hBdry_off_Z z hz⟩
  obtain ⟨δ_iso, hδiso0, hδiso_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hUpre_open hBdry_sub
  let ρ_1 : ℝ := min ρ_c (min (8 * δ_strip) (δ_iso / 2))
  have hρ10 : 0 < ρ_1 := lt_min hρc0 (lt_min (by linarith) (half_pos hδiso0))
  have hρ1_le_ρc : ρ_1 ≤ ρ_c := min_le_left _ _
  have hρ1_le_8δ : ρ_1 ≤ 8 * δ_strip := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1_lt_iso : ρ_1 < δ_iso :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδiso0)
  have hth1_sub : Metric.thickening ρ_1 parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ1_le_ρc _
  refine ⟨ρ_1, hρ10, hρ1_le_ρc, hρ1_le_8δ,
    hΦ_disj_K.mono_left (Set.image_mono hth1_sub),
    fun y hy => hΦ_shell y (Set.image_mono hth1_sub hy),
    fun z hz k v hvCB hEq => ?_⟩
  have hz_not_bad : Φ_col z ∉ Z_bad :=
    (hδiso_sub (Metric.thickening_mono hρ1_lt_iso.le parabLensBdry4D hz)).2
  have hks : k = k_self := by
    by_contra hne
    exact hz_not_bad (Set.mem_iUnion.mpr ⟨k, by dsimp only [Z_B]; rw [ite_eq_right hne]; exact ⟨v, hvCB, hEq.symm⟩⟩)
  subst hks
  have hv_in_VF : v ∈ V_F := by
    by_contra hnot
    exact hz_not_bad (Set.mem_iUnion.mpr ⟨k, by
      dsimp only [Z_B]; rw [ite_eq_left rfl]; exact ⟨v, ⟨hvCB, hnot⟩, hEq.symm⟩⟩)
  rcases hv_in_VF with ⟨q, ⟨hq0, hq1⟩, rfl⟩
  have hq_mem_th : parabSheetF (WithLp.toLp 2 ![q 0, q 1]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
    v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hq0.le hq1.le
  have hq_eq : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
  have hΦ_eq : Φ_col z = Φ_col (parabSheetF (WithLp.toLp 2 ![q 0, q 1])) := by
    rw [hΦ_sheetF (q 0) (q 1) hq0.le hq1.le, hq_eq]; exact hEq
  have hz_eq : z = parabSheetF (WithLp.toLp 2 ![q 0, q 1]) :=
    hΦ_inj (hth1_sub hz) hq_mem_th hΦ_eq
  exact ⟨rfl, q 0, q 1, hq0, hq1, hz_eq, by rw [hq_eq]⟩

/-- **Injectivity-Free Finite Interior `M_B` Hits from `03D1B` + `sub32Asm_collar_B_isolation`**:
Proves `{p ∈ parabLensInt2D | W.wCore p ∈ K_MB}.Finite` for ANY smooth immersed family `B_surf`
covering `K_MB ∩ W.wCore '' parabLens2D` (NO `InjOn (B_surf k)` needed!). -/
theorem sub32Asm_finite_int_MB_hits_of_resmooth
    {r : M → HalfLine} {η_r2W : ControlRadius} {K_obs : Set M} {ρ_1 : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r η_r2W K_obs ρ_1 Φ_col)
    {τ : ℝ} (hτ2 : τ < 1 - W.ε ^ 2 / 8)
    {K_MB : Set M} {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hB_cover : ∀ p ∈ parabLensInt2D, W.wCore p ∈ K_MB →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u)
    (hB_tr : ∀ k : Fin N_B, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (B_surf k) p u)
    (hBand_miss : ∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
      p ∉ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ → W.wCore p ∉ K_MB)
    (hOuter_th : ∀ p ∈ parabLens2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_1 parabLensBdry4D)
    (hCol_iso_B : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ k : Fin N_B,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = B_surf k v →
        k = k_self ∧ ∃ s t : ℝ, z = parabSheetF (WithLp.toLp 2 ![s, t])) :
    {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}.Finite := by
  classical
  let K_in : Set (Euc 2) := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
  have hSub_in : {p ∈ parabLensInt2D | W.wCore p ∈ K_MB} ⊆ {p ∈ K_in | W.wCore p ∈ K_MB} := by
    intro p ⟨hpInt, hpMB⟩
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · refine ⟨?_, hpMB⟩
      by_contra hnot; exact hBand_miss p hball hnot hpMB
    · exfalso
      obtain ⟨k, v, hvCB, hEq⟩ := hB_cover p hpInt hpMB
      have hpL : p ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hpInt
      have hct := W.core_outer_eq_collarTwist p hpL hball
      have hth := hOuter_th p hpL hball
      obtain ⟨_, s, t, hz_eq⟩ := hCol_iso_B _ hth k v hvCB (hct.symm.trans hEq)
      exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hpInt.1 hpInt.2.1 hpInt.2.2).1
        (WithLp.toLp 2 ![s, t]) hz_eq
  have hτ_le1 : τ ≤ 1 := by
    have hε2 : 0 ≤ W.ε ^ 2 / 8 := by positivity
    linarith
  have hCB_sub_dom : Metric.closedBall (0 : Euc 2) τ ⊆ {u : Euc 2 | u 0 ^ 2 < 1 + W.ε ^ 2} := fun u hu => by
    have h1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans hτ_le1
    have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans h1
    have hu0sq : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
    have hε2 : 0 < W.ε ^ 2 := sq_pos_of_pos W.hε_pos
    change u 0 ^ 2 < 1 + W.ε ^ 2; linarith
  have hKin_cpt : IsCompact K_in :=
    (isCompact_closedBall (0 : Euc 2) τ).image_of_continuousOn
      ((lensInnerMap_contDiffOn W.hε_pos).continuousOn.mono hCB_sub_dom)
  have hKin_sub_int : K_in ⊆ parabLensInt2D := by
    rintro _ ⟨q, hq, rfl⟩
    have hε4 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    exact lensInnerMap_mem_intLens W.hε_pos hε4 (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq).trans hτ_le1))
  have hKin_sub_lens : K_in ⊆ parabLens2D := hKin_sub_int.trans parabLensInt2D_subset_parabLens2D
  obtain ⟨hUW_open, hUW_sub, hW_cd⟩ := r2b_wCore_contMDiffOn W
  have hW_cont : ContinuousOn W.wCore parabLens2D := hW_cd.continuousOn.mono hUW_sub
  have hFin_each : ∀ k : Fin N_B,
      {p ∈ K_in | ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u}.Finite := fun k => by
    let Pair_k : Set (Euc 2 × Euc 2) :=
      {pu ∈ K_in ×ˢ Metric.closedBall (0 : Euc 2) 1 | W.wCore pu.1 = B_surf k pu.2}
    have hPair_cl : IsClosed Pair_k := by
      have hC_cl : IsClosed (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        hKin_cpt.isClosed.prod isClosed_closedBall
      have hcont : ContinuousOn (fun pu : Euc 2 × Euc 2 => (W.wCore pu.1, B_surf k pu.2))
          (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        ((hW_cont.mono hKin_sub_lens).comp continuous_fst.continuousOn fun _ h => (by exact h.1)).prodMk
          ((hB_cd k).continuous.comp continuous_snd).continuousOn
      have hEq : Pair_k = (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) ∩
          (fun pu : Euc 2 × Euc 2 => (W.wCore pu.1, B_surf k pu.2)) ⁻¹' Set.diagonal M := by
        ext pu; simp [Pair_k, Set.mem_diagonal_iff]
      rw [hEq]
      exact hcont.preimage_isClosed_of_isClosed hC_cl isClosed_diagonal
    have hPair_cpt : IsCompact Pair_k :=
      (hKin_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset hPair_cl fun _ h => h.1
    have hPair_iso : ∀ pu ∈ Pair_k, ∃ ρ > 0, Metric.ball pu ρ ∩ Pair_k ⊆ {pu} := by
      rintro ⟨p, u⟩ ⟨⟨hpK, huCB⟩, hEq⟩
      have htr := hB_tr k p hpK u huCB
      have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
        hW_cd.contMDiffAt (hUW_open.mem_nhds (hUW_sub (hKin_sub_lens hpK)))
      have hB_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k) u := (hB_cd k).contMDiffAt
      let e := chartAt Euc4 (W.wCore p)
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      have hF_cd : ContDiffAt ℝ ∞ (e ∘ W.wCore) p :=
        contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp p hW_sm)
      have hG_cd : ContDiffAt ℝ ∞ (e ∘ B_surf k) u :=
        contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt (e.open_source.mem_nhds (hEq ▸ mem_chart_source Euc4 _))).comp u hB_sm)
      let D : Euc 2 × Euc 2 → Euc4 := fun q => e (W.wCore q.1) - e (B_surf k q.2)
      let L1 : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ W.wCore) p
      let L2 : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ B_surf k) u
      let LD : Euc 2 × Euc 2 →L[ℝ] Euc4 :=
        L1.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) -
        L2.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
      have hD_strict : HasStrictFDerivAt D LD (p, u) :=
        ((hF_cd.hasStrictFDerivAt_fderiv (by simp)).comp (p, u) (hasStrictFDerivAt_fst (𝕜 := ℝ))).sub
          ((hG_cd.hasStrictFDerivAt_fderiv (by simp)).comp (p, u) (hasStrictFDerivAt_snd (𝕜 := ℝ)))
      have hLD_surj : Function.Surjective LD.toLinearMap := fun z => by
        have hz : z ∈ LinearMap.range L1.toLinearMap ⊔ LinearMap.range L2.toLinearMap := by
          rw [htr hEq]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩
        exact ⟨(v₁, -v₂), by simp [LD, L1, L2, map_neg, sub_neg_eq_add]⟩
      have hLD_inj : Function.Injective LD.toLinearMap := by
        have hfin : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by simp [Module.finrank_prod]
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hLD_surj
      let eD : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective LD.toLinearMap ⟨hLD_inj, hLD_surj⟩).toContinuousLinearEquiv
      have hD_strict' : HasStrictFDerivAt D (eD : (Euc 2 × Euc 2) →L[ℝ] Euc4) (p, u) := hD_strict
      let φD := hD_strict'.toOpenPartialHomeomorph D
      have hsrc : (p, u) ∈ φD.source := hD_strict'.mem_toOpenPartialHomeomorph_source
      have hnhds : φD.source ∩ ((W.wCore ⁻¹' e.source) ×ˢ (B_surf k ⁻¹' e.source)) ∈ 𝓝 (p, u) :=
        Filter.inter_mem (φD.open_source.mem_nhds hsrc)
          (prod_mem_nhds
            (hW_sm.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source Euc4 _)))
            (hB_sm.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hEq ▸ mem_chart_source Euc4 _))))
      obtain ⟨ρ, hρ0, hρsub⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨ρ, hρ0, fun q ⟨hqB, hqP⟩ => ?_⟩
      exact φD.injOn (hρsub hqB).1 hsrc
        (by show e (W.wCore q.1) - e (B_surf k q.2) = e (W.wCore p) - e (B_surf k u)
            rw [hEq, hqP.2, sub_self, sub_self])
    refine ((s32c_finite_of_compact_isolated hPair_cpt hPair_iso).image Prod.fst).subset ?_
    rintro p ⟨hpK, u, huCB, hEq⟩
    exact ⟨(p, u), ⟨⟨hpK, huCB⟩, hEq⟩, rfl⟩
  refine (Set.finite_iUnion hFin_each).subset fun p hp => ?_
  have hpKin : p ∈ K_in := (hSub_in hp).1
  obtain ⟨k, u, hu, hEq⟩ := hB_cover p hp.1 hp.2
  exact Set.mem_iUnion.mpr ⟨k, hpKin, u, hu, hEq⟩

end CollarAndMBFiniteness

/-! ## Section 2: Local `C^∞` Transverse Pullback & Torus Local Immersion Bijectivity -/

section LocalPullbackAndTorusChart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub32Asm_transverse_normal_block_bij
    (L_Ψ : Euc4 ≃L[ℝ] Euc4) (Df : Euc 2 →L[ℝ] Euc4)
    (hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range Df.toLinearMap = ⊤) :
    Function.Bijective (euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)) := by
  have hsurj : Function.Surjective (euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)) := fun v => by
    have hmem : L_Ψ (euc2ProdToEuc4 (0, v)) ∈
        LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
          LinearMap.range Df.toLinearMap := by rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, hsum⟩
    refine ⟨w, ?_⟩
    have h1 := congrArg (fun z : Euc4 => euc4SndCLM (L_Ψ.symm z)) hsum
    simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] at h1
    change euc4SndCLM (euc2ProdToEuc4 (u, 0)) + euc4SndCLM (L_Ψ.symm (Df w)) =
      euc4SndCLM (euc2ProdToEuc4 (0, v)) at h1
    have hfst0 : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    have hsndv : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), v)) = v :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (0, v))
    rw [hfst0, zero_add, hsndv] at h1
    exact h1
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hsurj, hsurj⟩

/-- **Local `C^∞` Transverse Pullback Extractor (`sub32Asm_transverse_local_pullback_4d`)**:
Extracts `(a, b, r_dom)` directly from `IsManifoldTransverseAt 4 (u ↦ Ψ (u, 0)) f x₀ p₀`, ready to
plug straight into `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`! -/
theorem sub32Asm_transverse_local_pullback_4d
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀) :
    ∃ (a b : Euc 2 → Euc 2) (r_dom : ℝ),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = x₀ ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        euc2ProdToEuc4 (a h, b h) ∈ U_Ψ ∧ Ψ (euc2ProdToEuc4 (a h, b h)) = f (p₀ + h)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz; exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]; exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
      have hcomp := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rwa [hτ_fd] at hcomp
    rw [hb_fd]
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    have hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ f) p₀).toLinearMap = ⊤ := by
      rw [← hcore_fd]; exact htr hhit.symm
    exact sub32Asm_transverse_normal_block_bij L_Ψ (fderiv ℝ (e ∘ f) p₀) hspan
  have hnb : ∀ᶠ h in 𝓝 (0 : Euc 2),
      f (p₀ + h) ∈ e.source ∧ e (f (p₀ + h)) ∈ ph.target ∧
      τ h ∈ U_Ψ ∧ Ψ (τ h) ∈ e.source ∧ ContinuousAt a h ∧ ContinuousAt b h := by
    have h1 : (fun h => f (p₀ + h)) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      (ContinuousAt.comp (g := f) (f := fun h : Euc 2 => p₀ + h)
        (by simpa [add_zero] using hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds hp₀_mem))
        (continuous_const.add continuous_id).continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by simpa [add_zero, hhit] using hΨz₀_src))
    have h2 : (fun h => e (f (p₀ + h))) ⁻¹' ph.target ∈ 𝓝 (0 : Euc 2) :=
      hshift_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds (by
        change e (f (p₀ + 0)) ∈ ph.target; rw [add_zero, hhit]; exact ph.map_source hz₀_ph))
    have h3 : τ ⁻¹' U_Ψ ∈ 𝓝 (0 : Euc 2) :=
      hτ_cd.continuousAt.preimage_mem_nhds (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))
    have h4 : (Ψ ∘ τ) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      ((hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))).comp hτ_cd.continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by change Ψ (τ 0) ∈ e.source; rw [hτ0]; exact hΨz₀_src))
    have h5 : (fun h => p₀ + h) ⁻¹' U_f ∈ 𝓝 (0 : Euc 2) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (hUf_open.mem_nhds (by simpa using hp₀_mem))
    filter_upwards [h1, h2, h3, h4, h5] with h c1 c2 c3 c4 c5
    have hτc : ContinuousAt τ h :=
      ContinuousAt.comp (g := ph.symm) (f := fun k => e (f (p₀ + k)))
        (ph.symm.continuousOn.continuousAt (ph.open_target.mem_nhds c2))
        (ContinuousAt.comp (g := e) (f := fun k => f (p₀ + k))
          (e.continuousOn.continuousAt (e.open_source.mem_nhds c1))
          ((hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds c5)).comp
            (continuous_const.add continuous_id).continuousAt))
    exact ⟨c1, c2, c3, c4, euc4FstCLM.continuous.continuousAt.comp hτc,
      euc4SndCLM.continuous.continuousAt.comp hτc⟩
  obtain ⟨r_dom, hr0, hdom⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨a, b, r_dom, hr0, fun h hh => (hdom hh).2.2.2.2.1.continuousWithinAt, ha0,
    fun h hh => (hdom hh).2.2.2.2.2.continuousWithinAt, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  have hi := hdom hh
  rw [show euc2ProdToEuc4 (a h, b h) = τ h from euc2ProdToEuc4_euc4ToEuc2Prod (τ h)]
  exact ⟨hi.2.2.1, e.injOn hi.2.2.2.1 hi.1 (ph.right_inv hi.2.1)⟩

/-- Regularity of the local torus chart `G ∘ r2bTorusLocalMap θ₀ φ₀` at `0 : Euc4`. -/
lemma sub32Asm_torusLocal_bij_fderiv_zero
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {θ₀ φ₀ : BoundaryS1}
    (hmem : torusThickMap θ₀.1 φ₀.1 0 ∈ UG) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ₀ φ₀)) (euc2ProdToEuc4 (0, 0))) := by
  have h0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [h0_eq]
  have hloc0 : r2bTorusLocalMap θ₀ φ₀ 0 = torusThickMap θ₀.1 φ₀.1 0 := by
    rw [← h0_eq, r2bTorusLocalMap_zero_left]
  let e := chartAt Euc4 (G (r2bTorusLocalMap θ₀ φ₀ 0))
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
  have hG_diff : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ₀ φ₀ 0) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hG_cd.contMDiffAt (hUG_open.mem_nhds (hloc0.symm ▸ hmem))))).differentiableAt (by simp)
  have hloc_diff : DifferentiableAt ℝ (r2bTorusLocalMap θ₀ φ₀) 0 :=
    (contDiff_r2bTorusLocalMap θ₀ φ₀).differentiable (by simp) 0
  have hcomp : fderiv ℝ (e ∘ (G ∘ r2bTorusLocalMap θ₀ φ₀)) 0 =
      (fderiv ℝ (e ∘ G) (r2bTorusLocalMap θ₀ φ₀ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0) := by
    have : e ∘ (G ∘ r2bTorusLocalMap θ₀ φ₀) = (e ∘ G) ∘ r2bTorusLocalMap θ₀ φ₀ := rfl
    rw [this]; exact fderiv_comp 0 hG_diff hloc_diff
  rw [hcomp]
  exact (hG_bij _ (hloc0.symm ▸ hmem)).comp (r2bTorusLocalMap_bij_fderiv_zero θ₀ φ₀)

end LocalPullbackAndTorusChart

/-! ## Section 3: Pairwise-Disjoint Invariant-Box Pushout Composition -/

section FoldrPushout

variable {M : Type} [TopologicalSpace M]

/-- Compose finitely many continuous maps `P : Fin K → C(M, M)` supported inside pairwise-disjoint
invariant boxes `S : Fin K → Set M`: acts as `P k` on `S k` and as `id` outside `⋃ k, S k`! -/
theorem sub32Asm_foldr_pushout_props
    {K : ℕ} (P : Fin K → C(M, M)) (S : Fin K → Set M)
    (hS_pw : Pairwise fun i j : Fin K => Disjoint (S i) (S j))
    (hP_out : ∀ k, ∀ x ∉ S k, P k x = x)
    (hP_in : ∀ k, ∀ x ∈ S k, P k x ∈ S k) :
    ∃ P_all : C(M, M),
      (∀ x ∉ ⋃ k : Fin K, S k, P_all x = x) ∧
      (∀ k : Fin K, ∀ x ∈ S k, P_all x = P k x) ∧
      (∀ (U : Set M), (∀ k, S k ⊆ U) → ∀ x ∈ U, P_all x ∈ U) ∧
      (∀ (Z : Set M), (∀ k, Disjoint (S k) Z) → ∀ x : M, P_all x ∈ Z ↔ x ∈ Z) := by
  have hInd : ∀ n : ℕ, n ≤ K →
      ∃ Pn : C(M, M),
        (∀ x ∉ ⋃ (k : Fin K) (_ : k.1 < n), S k, Pn x = x) ∧
        (∀ (k : Fin K), k.1 < n → ∀ x ∈ S k, Pn x = P k x) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨ContinuousMap.id M, fun _ _ => rfl, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨Pn, hPn_out, hPn_in⟩ := ih (Nat.le_of_succ_le hn)
      let k₀ : Fin K := ⟨n, hn⟩
      refine ⟨(P k₀).comp Pn, fun x hx => ?_, fun k hk x hx => ?_⟩
      · have hx_prev : x ∉ ⋃ (k : Fin K) (_ : k.1 < n), S k := fun hm => hx <| by
          rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨hlt, hxk⟩
          exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, hxk⟩⟩
        have hx_k0 : x ∉ S k₀ := fun hxk =>
          hx (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨Nat.lt_succ_self n, hxk⟩⟩)
        change P k₀ (Pn x) = x
        rw [hPn_out x hx_prev, hP_out k₀ x hx_k0]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hne : k ≠ k₀ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
          change P k₀ (Pn x) = P k x
          rw [hPn_in k hlt x hx, hP_out k₀ (P k x) (fun hm =>
            Set.disjoint_left.mp (hS_pw hne) (hP_in k x hx) hm)]
        · have hkk : k = k₀ := Fin.ext heq; subst hkk
          have hx_prev : x ∉ ⋃ (j : Fin K) (_ : j.1 < n), S j := fun hm => by
            rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩; rcases Set.mem_iUnion.mp hj with ⟨hlt, hxj⟩
            exact Set.disjoint_left.mp (hS_pw (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))) hxj hx
          change P k₀ (Pn x) = P k₀ x
          rw [hPn_out x hx_prev]
  obtain ⟨P_all, hOut, hIn⟩ := hInd K le_rfl
  have hOut' : ∀ x ∉ ⋃ k : Fin K, S k, P_all x = x := fun x hx =>
    hOut x fun hm => hx <| by
      rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨_, hxk⟩
      exact Set.mem_iUnion.mpr ⟨k, hxk⟩
  have hIn' : ∀ k : Fin K, ∀ x ∈ S k, P_all x = P k x := fun k => hIn k k.2
  refine ⟨P_all, hOut', hIn', fun U hSU x hx => ?_, fun Z hSZ x => ?_⟩
  · by_cases hmem : x ∈ ⋃ k : Fin K, S k
    · rcases Set.mem_iUnion.mp hmem with ⟨k, hxk⟩
      rw [hIn' k x hxk]; exact hSU k (hP_in k x hxk)
    · rw [hOut' x hmem]; exact hx
  · by_cases hmem : x ∈ ⋃ k : Fin K, S k
    · rcases Set.mem_iUnion.mp hmem with ⟨k, hxk⟩
      rw [hIn' k x hxk]
      exact ⟨fun h1 => (Set.disjoint_left.mp (hSZ k) (hP_in k x hxk) h1).elim,
        fun h2 => (Set.disjoint_left.mp (hSZ k) hxk h2).elim⟩
    · rw [hOut' x hmem]

end FoldrPushout

#print axioms sub32Asm_collar_B_isolation
#print axioms sub32Asm_finite_int_MB_hits_of_resmooth
#print axioms sub32Asm_transverse_local_pullback_4d
#print axioms sub32Asm_torusLocal_bij_fderiv_zero
#print axioms sub32Asm_foldr_pushout_props

end Poincare4DModern.Core.Sub32Asm
