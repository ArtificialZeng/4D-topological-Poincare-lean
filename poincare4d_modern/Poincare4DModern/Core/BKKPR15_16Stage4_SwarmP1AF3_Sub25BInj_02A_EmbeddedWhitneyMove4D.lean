import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C3A_SingleCapPatchMove4D

/-!
# Sub25BInj Module 02A: Embedded Inner-Half Framed Whitney Move Engine (`SmoothCap4D`)

Provides the clean geometric Whitney-move engine for **embedded** framed Whitney discs
`W : FramedWhitneyDiscOnCollar4D` (`Set.InjOn W.wCore parabLens2D`) acting on the inner half
`{‖u‖ < 1/2}` of a smooth cap `A₀ : SmoothCap4D b_A`:

1. **`sub25BInj_embedded_whitney_injOn_thickening`**:
   Upgrades `Set.InjOn W.wCore parabLens2D` to full 4D injectivity of `W.Ψ_W` on a positive
   thickening `Metric.thickening r_inj parabLens4D` via `exists_open_nhds_injOn_of_bij_fderiv_4d`
   and `CaseASep_02.caseASep_exists_open_nhd_injOn`.
2. **`sub25BInj_single_embedded_whitney_move_cap`**:
   Executes a single outer-half-collar-preserving embedded framed Whitney move directly via
   `whitneyMove_framed_sheared_patch` + `close3_replaceCapByMovedPatch4D` inside any prescribed
   open neighborhood `U_W ⊇ W.wCore '' parabLens2D` avoiding a closed obstacle `L_glob`, proving:
   - outer half-collar `{1/2 ≤ ‖p.1‖}` fixed verbatim,
   - core unchanged outside `φ_A '' P_G`,
   - moved core injective on `φ_A '' P_G` (zero new self-intersections!),
   - moved core disjoint from `L_glob` and from the entire `F`-patch `Φ_col ∘ parabSheetF` on `A_F`,
   - moved core meets the unmoved `G`-collar `Φ_col ∘ parabSheetG` on `A_G` only at its own point.
3. **`sub25BInj_seq_embedded_whitney_moves_cap`**:
   Sequential `Fin n` induction executing `n` pairwise-disjoint embedded Whitney moves on a single
   cap `A₀` inside prescribed pairwise-disjoint open neighborhoods `U_W i`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section EmbeddedWhitneyEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any embedded framed Whitney disc (`Set.InjOn W.wCore parabLens2D`) is globally injective as a
4D map `W.Ψ_W` on a positive thickening `Metric.thickening r_inj parabLens4D`. -/
theorem sub25BInj_embedded_whitney_injOn_thickening
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hEmb : Set.InjOn W.wCore parabLens2D) :
    ∃ r_inj : ℝ, 0 < r_inj ∧ r_inj ≤ W.r_W / 2 ∧
      Set.InjOn W.Ψ_W (Metric.thickening r_inj parabLens4D) := by
  let K_th : Set Euc4 := Metric.cthickening (W.r_W / 2) parabLens4D
  have hKth_cpt : IsCompact K_th := isCompact_parabLens4D.cthickening
  have hKth_sub : K_th ⊆ Metric.thickening W.r_W parabLens4D :=
    Metric.cthickening_subset_thickening' W.hrW_pos (half_lt_self W.hrW_pos) parabLens4D
  have : CompactSpace K_th := isCompact_iff_compactSpace.mp hKth_cpt
  let f : C(K_th, M) :=
    ⟨fun z => W.Ψ_W z.1,
      (W.contMDiffOn_Ψ.continuousOn.mono hKth_sub).comp_continuous continuous_subtype_val
        fun z => z.2⟩
  have hLoc : ∀ z : K_th, ∃ U ∈ 𝓝 z, Set.InjOn f U := fun z => by
    obtain ⟨V, hV_open, hzV, _, hV_inj⟩ :=
      exists_open_nhds_injOn_of_bij_fderiv_4d Metric.isOpen_thickening W.contMDiffOn_Ψ
        (hKth_sub z.2) (W.bij_fderiv_Ψ z.1 (hKth_sub z.2))
    refine ⟨Subtype.val ⁻¹' V, (hV_open.preimage continuous_subtype_val).mem_nhds hzV, ?_⟩
    intro a ha b hb hEq
    exact Subtype.ext (hV_inj ha hb hEq)
  let S : Set K_th := Subtype.val ⁻¹' parabLens4D
  have hS_cl : IsClosed S := isCompact_parabLens4D.isClosed.preimage continuous_subtype_val
  have hInjS : Set.InjOn f S := by
    intro a ha b hb hEq
    let pa : Euc 2 := WithLp.toLp 2 ![a.1 1, a.1 2]
    let pb : Euc 2 := WithLp.toLp 2 ![b.1 1, b.1 2]
    have hpa : pa ∈ parabLens2D := ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
    have hpb : pb ∈ parabLens2D := ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    have ha_eq : (WithLp.toLp 2 ![(0 : ℝ), pa 0, pa 1, 0] : Euc4) = a.1 := by
      ext i; fin_cases i <;> simp [pa, ha.1, ha.2.1]
    have hb_eq : (WithLp.toLp 2 ![(0 : ℝ), pb 0, pb 1, 0] : Euc4) = b.1 := by
      ext i; fin_cases i <;> simp [pb, hb.1, hb.2.1]
    have hcore_eq : W.wCore pa = W.wCore pb := by
      change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pa 0, pa 1, 0]) =
        W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pb 0, pb 1, 0])
      rw [ha_eq, hb_eq]
      exact hEq
    have hp_eq : pa = pb := hEmb hpa hpb hcore_eq
    apply Subtype.ext
    rw [← ha_eq, ← hb_eq, hp_eq]
  obtain ⟨U_sub, hUsub_open, hS_sub, hUsub_inj⟩ :=
    caseASep_exists_open_nhd_injOn f hLoc hS_cl hInjS
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hUsub_open
  have hLens_sub_V : parabLens4D ⊆ V := fun z hz => by
    have hzK : z ∈ K_th := Metric.self_subset_cthickening parabLens4D hz
    have hzU : (⟨z, hzK⟩ : K_th) ∈ U_sub := hS_sub hz
    rw [← hVU] at hzU
    exact hzU
  obtain ⟨d, hd_pos, hd_sub⟩ := isCompact_parabLens4D.exists_thickening_subset_open hV_open hLens_sub_V
  let r_inj : ℝ := min d (W.r_W / 2)
  have hrinj_pos : 0 < r_inj := lt_min hd_pos (half_pos W.hrW_pos)
  refine ⟨r_inj, hrinj_pos, min_le_right _ _, ?_⟩
  intro x hx y hy hEq
  have hxK : x ∈ K_th :=
    Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (min_le_right _ _) _ hx)
  have hyK : y ∈ K_th :=
    Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (min_le_right _ _) _ hy)
  have hxU : (⟨x, hxK⟩ : K_th) ∈ U_sub := by
    rw [← hVU]; exact hd_sub (Metric.thickening_mono (min_le_left _ _) _ hx)
  have hyU : (⟨y, hyK⟩ : K_th) ∈ U_sub := by
    rw [← hVU]; exact hd_sub (Metric.thickening_mono (min_le_left _ _) _ hy)
  exact congrArg Subtype.val (hUsub_inj hxU hyU hEq)

private lemma sub25BInj_exists_thin_into_open
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {U : Set M} (hU_open : IsOpen U) (hSub : W.wCore '' parabLens2D ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ d ≤ W.r_W / 2 ∧ W.Ψ_W '' Metric.thickening d parabLens4D ⊆ U := by
  let V : Set Euc4 := Metric.thickening W.r_W parabLens4D ∩ W.Ψ_W ⁻¹' U
  have hV_open : IsOpen V :=
    W.contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hU_open
  have hLens_V : parabLens4D ⊆ V := fun z hz => by
    refine ⟨Metric.self_subset_thickening W.hrW_pos _ hz, ?_⟩
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLens2D := ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
    have hze : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = z := by
      ext i; fin_cases i <;> simp [p, hz.1, hz.2.1]
    have hm : W.wCore p ∈ U := hSub ⟨p, hp, rfl⟩
    change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ U at hm
    rwa [hze] at hm
  obtain ⟨d, hd_pos, hd_sub⟩ := isCompact_parabLens4D.exists_thickening_subset_open hV_open hLens_V
  refine ⟨min d (W.r_W / 2), lt_min hd_pos (half_pos W.hrW_pos), min_le_right _ _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hd_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2

private lemma sub25BInj_rect_isCompact {a b : ℝ} :
    IsCompact {p : Euc 2 | |p 0| ≤ a ∧ |p 1| ≤ b} := by
  have hcl : IsClosed {p : Euc 2 | |p 0| ≤ a ∧ |p 1| ≤ b} :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have hsub : {p : Euc 2 | |p 0| ≤ a ∧ |p 1| ≤ b} ⊆ Metric.closedBall (0 : Euc 2) (|a| + |b|) := by
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (p 0) ^ 2 ≤ |a| ^ 2 := by
      rw [← sq_abs (p 0)]
      exact sq_le_sq' (by linarith [abs_nonneg (p 0), abs_nonneg a]) (hp.1.trans (le_abs_self a))
    have h1 : (p 1) ^ 2 ≤ |b| ^ 2 := by
      rw [← sq_abs (p 1)]
      exact sq_le_sq' (by linarith [abs_nonneg (p 1), abs_nonneg b]) (hp.2.trans (le_abs_self b))
    nlinarith [norm_nonneg p, abs_nonneg a, abs_nonneg b]
  exact (isCompact_closedBall (0 : Euc 2) (|a| + |b|)).of_isClosed_subset hcl hsub

set_option maxHeartbeats 1200000 in
/-- **Single Embedded Inner-Half Framed Whitney Move on a Smooth Cap**:
Moves `A₀ : SmoothCap4D b_A` across an embedded framed Whitney disc `W` inside any prescribed open
neighborhood `U_W ⊇ W.wCore '' parabLens2D` avoiding a closed obstacle `L_glob`, fixing
`{1/2 ≤ ‖p.1‖}` verbatim and creating ZERO self-intersections on the moved patch `φ_A '' P_G`. -/
theorem sub25BInj_single_embedded_whitney_move_cap
    {r : M → HalfLine} {δ_W : ControlRadius} {K_obs K_fill : Set M}
    {b_A : FramedDiskBoundary M K_obs} (A₀ : SmoothCap4D b_A)
    (φ_A : Euc 2 ≃ₜ Euc 2) (hφA_cd : ContDiff ℝ ∞ φ_A) (hφA_inv : ContDiff ℝ ∞ φ_A.symm)
    {δ_s ρ_c r_F : ℝ} (hδs0 : 0 < δ_s) (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hδs_le : δ_s ≤ ρ_c / 8) (_hrF0 : 0 < r_F) (hrF_le : r_F ≤ ρ_c / 8)
    (hφA_ball : φ_A '' {p : Euc 2 | |p 0| ≤ δ_s ∧ |p 1| ≤ 1 + δ_s} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hEmb : Set.InjOn W.wCore parabLens2D)
    (hA₀_match_G : ∀ t s : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])))
    (hAF_clear : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F → |q 1| ≤ r_F →
      W.wCore p ≠ Φ_col (parabSheetF q))
    (hAG_clear : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ δ_s → |q 1| ≤ 1 + δ_s →
      W.wCore p ≠ Φ_col (parabSheetG q))
    {U_W L_glob : Set M} (hUW_open : IsOpen U_W) (hW_sub_U : W.wCore '' parabLens2D ⊆ U_W)
    (hLglob_cl : IsClosed L_glob) (hW_disj_L : Disjoint (W.wCore '' parabLens2D) L_glob)
    (hKobs_sub_L : K_obs ⊆ L_glob) (hBdy_sub_L : Set.range b_A.map ⊆ L_glob) :
    let A_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_F ∧ |q 1| ≤ r_F}
    let A_G : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ δ_s ∧ |q 1| ≤ 1 + δ_s}
    ∃ (t_0 s_0 : ℝ) (A' : SmoothCap4D b_A) (S_thin : Set M),
      0 < t_0 ∧ t_0 ≤ δ_s ∧ 1 < s_0 ∧ s_0 ≤ 1 + δ_s ∧
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      S_thin ⊆ U_W ∧
      Disjoint S_thin L_glob ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → A'.disc.framing p = A₀.disc.framing p) ∧
      (∀ x : ClosedD2, x.1 ∉ φ_A '' P_G → A'.disc.core x = A₀.disc.core x) ∧
      (∀ x : ClosedD2, x.1 ∈ φ_A '' P_G → A'.disc.core x ∈ S_thin) ∧
      Set.range A'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S_thin ∧
      Set.InjOn A'.disc.core {x : ClosedD2 | x.1 ∈ φ_A '' P_G} ∧
      (∀ x : ClosedD2, x.1 ∈ φ_A '' P_G → ∀ q ∈ A_F, A'.disc.core x ≠ Φ_col (parabSheetF q)) ∧
      (∀ x : ClosedD2, x.1 ∈ φ_A '' P_G → ∀ q ∈ A_G, A'.disc.core x = Φ_col (parabSheetG q) →
        x.1 = φ_A q) := by
  classical
  dsimp only
  let A_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_F ∧ |q 1| ≤ r_F}
  let A_G : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ δ_s ∧ |q 1| ≤ 1 + δ_s}
  have hAF_cpt : IsCompact A_F := sub25BInj_rect_isCompact
  have hAG_cpt : IsCompact A_G := sub25BInj_rect_isCompact
  have hAFdom : Set.MapsTo parabSheetF A_F (Metric.thickening ρ_c parabLensBdry4D) := fun q hq => by
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_vec]
    exact stage3_parabSheetF_mem_bdryThickening hρc0 (by linarith) (q 0) (q 1)
      (hq.1.trans (by linarith)) (hq.2.trans hrF_le)
  have hAGdom : Set.MapsTo parabSheetG A_G (Metric.thickening ρ_c parabLensBdry4D) := fun q hq => by
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_vec]
    exact stage3_parabSheetG_mem_bdryThickening hρc0 (by linarith) (q 0) (q 1)
      (hq.2.trans (by linarith)) (hq.1.trans hδs_le)
  -- Step 1: Collect all five thinning radii around `parabLens4D`.
  obtain ⟨r_inj, hrinj_pos, _, hrinj⟩ := sub25BInj_embedded_whitney_injOn_thickening W hEmb
  obtain ⟨r_U, hrU_pos, _, hrU_sub⟩ := sub25BInj_exists_thin_into_open W hUW_open hW_sub_U
  obtain ⟨r_L, hrL_pos, _, hrL_sub⟩ :=
    sub25BInj_exists_thin_into_open W hLglob_cl.isOpen_compl
      (fun _ hm hL => Set.disjoint_left.mp hW_disj_L hm hL)
  obtain ⟨r_Fenv, hrFenv_pos, _, hFenv⟩ :=
    stage3_exists_full_guide_envelope hρc0 hρc1 W.hrW_pos W.hrtop_pos hΦ_sm hΦ_inj
      W.contMDiffOn_Ψ W.eq_topTwist_near_bdry hAF_cpt parabSheetF_contDiff.continuous hAFdom
      (fun q _ => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
        rw [hqv]; exact topTwistDiffeo_fixes_parabSheetF _ _ _)
      (fun p hp q hq => hAF_clear p hp q hq.1 hq.2)
  obtain ⟨r_Genv, hrGenv_pos, _, hGenv⟩ :=
    stage3_exists_full_guide_envelope hρc0 hρc1 W.hrW_pos W.hrtop_pos hΦ_sm hΦ_inj
      W.contMDiffOn_Ψ W.eq_topTwist_near_bdry hAG_cpt parabSheetG_contDiff.continuous hAGdom
      (fun q _ => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
        rw [hqv]; exact topTwistDiffeo_fixes_parabSheetG _ _ _)
      (fun p hp q hq => hAG_clear p hp q hq.1 hq.2)
  let r_use : ℝ := min r_inj (min r_U (min r_L (min r_Fenv (min r_Genv W.r_top))))
  have hruse_pos : 0 < r_use :=
    lt_min hrinj_pos (lt_min hrU_pos (lt_min hrL_pos (lt_min hrFenv_pos (lt_min hrGenv_pos W.hrtop_pos))))
  have hruse_le_inj : r_use ≤ r_inj := min_le_left _ _
  have hruse_le_U : r_use ≤ r_U := (min_le_right _ _).trans (min_le_left _ _)
  have hruse_le_L : r_use ≤ r_L := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hruse_le_Fenv : r_use ≤ r_Fenv :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hruse_le_Genv : r_use ≤ r_Genv :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hruse_le_rtop : r_use ≤ W.r_top :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hruse_le_rW : r_use ≤ W.r_W := hruse_le_rtop.trans W.hrtop_le
  have hruse_lt_ρc4 : r_use < ρ_c / 4 := (hruse_le_rW.trans_lt W.hrW_lt).trans (by linarith)
  -- Step 2: Explicit move scales inside `r_use` and inner half-disk radius `a < 1/2`.
  let c : ℝ := min δ_s (r_use / 64)
  have hc_pos : 0 < c := lt_min hδs0 (by positivity)
  have hc_le_δs : c ≤ δ_s := min_le_left _ _
  have hc_le_r : c ≤ r_use / 64 := min_le_right _ _
  have hc_lt_one : c < 1 := by linarith [hc_le_r, hruse_lt_ρc4, hρc1]
  let t_0 : ℝ := c
  let s_0 : ℝ := 1 + c
  let δ_mv : ℝ := c
  let ε_max : ℝ := c / 4
  let ε_fun : ℝ → ℝ := fun _ => c / 4
  have ht0_pos : 0 < t_0 := hc_pos
  have hs0_gt : 1 < s_0 := by dsimp [s_0]; linarith
  have hδmv_pos : 0 < δ_mv := hc_pos
  have hεmax_pos : 0 < ε_max := by dsimp [ε_max]; linarith
  have hεmax_lt : ε_max < t_0 / 2 := by dsimp [ε_max, t_0]; linarith
  have hδmv_lt : 1 + δ_mv < s_0 ^ 2 := by dsimp [δ_mv, s_0]; nlinarith
  have hsize_rtop : t_0 + (s_0 - 1) + (s_0 ^ 2 - 1) < r_use / 4 := by
    dsimp [t_0, s_0]; nlinarith
  have hsize_rW : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < r_use / 2 := by
    dsimp [t_0, δ_mv, s_0]; nlinarith
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    (hAG_cpt.image φ_A.continuous).exists_isMaxOn
      ⟨φ_A 0, 0, ⟨by simp [hδs0.le], by simp; linarith⟩, rfl⟩ continuous_norm.continuousOn
  have hMlt : ‖u_max‖ < 1 / 2 := mem_ball_zero_iff.mp (hφA_ball hu_max_mem)
  let a : ℝ := (‖u_max‖ + 1 / 2) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [norm_nonneg u_max]
  have ha1 : a < 1 / 2 := by dsimp [a]; linarith
  have hAG_sub_a : φ_A '' A_G ⊆ Metric.ball (0 : Euc 2) a := fun x hx =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu_max hx) (by dsimp [a]; linarith))
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hPG_sub_AG : P_G ⊆ A_G := fun _ hp => ⟨hp.1.trans hc_le_δs, hp.2.trans (by dsimp [s_0]; linarith)⟩
  have hPG_ball : φ_A '' P_G ⊆ Metric.ball (0 : Euc 2) a := (Set.image_mono hPG_sub_AG).trans hAG_sub_a
  -- Step 3: Build framed patch `f_B` and execute `whitneyMove_framed_sheared_patch`.
  let ψ_4d : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let ψ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hψ_cd : ContDiff ℝ ∞ ψ_4d :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψinv_cd : ContDiff ℝ ∞ ψ_inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_inv.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ_4d z) := fun z => by
    have hli : ψ_inv ∘ ψ_4d = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, ψ_inv, ψ_4d]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ_A.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hcomp := fderiv_comp (g := ψ_inv) (f := ψ_4d) z
      (hψinv_cd.differentiable (by simp) _) (hψ_cd.differentiable (by simp) _)
    rw [hli, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ ψ_4d z) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_B : Set Euc4 := {z : Euc4 | ‖φ_A (euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUB_open : IsOpen U_B :=
    (isOpen_lt (φ_A.continuous.comp euc4FstCLM.continuous).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (ψ_4d z)
  have hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B :=
    (A₀.disc.contMDiff_extMap.comp hψ_cd.contMDiff).contMDiffOn
  have hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := fun z hz => by
    let p : StandardHandle :=
      (⟨φ_A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hA_at : DifferentiableAt ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (ψ_4d z) A₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z =
        (fderiv ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z)).comp (fderiv ℝ ψ_4d z) :=
      fderiv_comp z hA_at (hψ_cd.differentiable (by simp) z)
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact (A₀.bij_fderiv p).comp (hψ_bij z)
  have hPG_sub_UB : {z : Euc4 | |z 0| ≤ t_0 ∧ |z 1| ≤ s_0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B := by
    intro z ⟨h0, h1, h2, h3⟩
    have hsnd : (euc4ToEuc2Prod z).2 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, h2, h3]
    refine ⟨(mem_ball_zero_iff.mp (hPG_ball ⟨(euc4ToEuc2Prod z).1, ⟨h0, h1⟩, rfl⟩)).trans (by linarith), ?_⟩
    rw [hsnd, norm_zero]; exact zero_lt_one
  have hfB_core : ∀ t s : ℝ, |t| ≤ t_0 → |s| ≤ s_0 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) := fun t s ht hs => by
    have h1 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).1 = WithLp.toLp 2 ![t, s] := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).2 = 0 := by
      ext i; fin_cases i <;> rfl
    have h_eq : f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])) := by
      dsimp only [f_B, ψ_4d, discCoreMap4D]; rw [h1, h2]
    exact h_eq.trans (hA₀_match_G t s (hs.trans (by dsimp [s_0]; linarith)) (ht.trans hc_le_δs)).symm
  obtain ⟨η, U_P, U_col, f_moved, hη0, hη1, hUP_open, hPG_UP, hUcol_open, hbdy_Ucol,
      hfmv_sm, hfmv_bij, hfmv_core, hfmv_col, hfmv_img, -⟩ :=
    whitneyMove_framed_sheared_patch (m := W.m) hρc0 hρc1 hruse_pos hruse_pos le_rfl hruse_lt_ρc4
      hΦ_sm hΦ_inj hΦ_bij
      (W.contMDiffOn_Ψ.mono (Metric.thickening_mono hruse_le_rW _))
      (fun z hz => W.bij_fderiv_Ψ z (Metric.thickening_mono hruse_le_rW _ hz))
      (fun z hz => W.eq_topTwist_near_bdry z (Metric.thickening_mono hruse_le_rtop _ hz))
      ht0_pos hs0_gt hδmv_pos hεmax_pos hεmax_lt hδmv_lt hsize_rtop hsize_rW
      contDiff_const (fun _ => hεmax_pos) (fun _ => le_rfl)
      hUB_open hfB_sm hfB_bij hPG_sub_UB hfB_core
  -- Step 4: Splice `f_moved` back into `A₀` via `close3_replaceCapByMovedPatch4D`.
  let S_thin : Set M := W.Ψ_W '' Metric.thickening r_use parabLens4D
  have hSthin_sub_U : S_thin ⊆ U_W :=
    (Set.image_mono (Metric.thickening_mono hruse_le_U _)).trans hrU_sub
  have hSthin_disj_L : Disjoint S_thin L_glob :=
    Set.disjoint_left.mpr fun _ hm hL =>
      hrL_sub (Set.image_mono (Metric.thickening_mono hruse_le_L _) hm) hL
  have hfmv_col' : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = A₀.disc.extMap (euc2ProdToEuc4
        (φ_A (euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)) := fun z hz => by
    rw [hfmv_col z hz]; dsimp only [f_B, ψ_4d]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨A', hA'_half, hA'_in, hA'_out, hA'_rng, -, -⟩ :=
    close3_replaceCapByMovedPatch4D A₀ φ_A hφA_cd hφA_inv ha0 ha1 hη0 hη1 hUP_open hPG_UP
      hUcol_open hbdy_Ucol hPG_ball (hSthin_disj_L.mono_right hKobs_sub_L)
      (hSthin_disj_L.mono_right hBdy_sub_L) hfmv_sm hfmv_col' hfmv_bij hfmv_img
  have hA'_core_in : ∀ (p : Euc 2) (hp : p ∈ P_G) (x : ClosedD2), x.1 = φ_A p →
      A'.disc.core x = W.Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) := by
    intro p hp x hx
    let xp : ClosedD2 := ⟨φ_A p, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : a ≤ 1) (hPG_ball ⟨p, hp, rfl⟩))⟩
    have hxeq : x = xp := Subtype.ext hx
    rw [hxeq]
    have h1 := hA'_in p hp ⟨0, mem_closedBall_self zero_le_one⟩
    have h3 : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    have hvec : (WithLp.toLp 2 ![p 0, p 1] : Euc 2) = p := by ext i; fin_cases i <;> rfl
    change A'.disc.framing (xp, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [h1, h3, hfmv_core (p 0) (p 1) hp.1 hp.2, hvec]
  have hmv_mem_use : ∀ p ∈ P_G, whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.thickening r_use parabLens4D :=
    fun p hp => Metric.thickening_mono (by linarith) _
      (whitneyMovedCoreVar_mem_thickening hδmv_pos ht0_pos hs0_gt (fun _ => hεmax_pos) hsize_rW hp.1 hp.2)
  refine ⟨t_0, s_0, A', S_thin, ht0_pos, hc_le_δs, hs0_gt, by dsimp [s_0]; linarith,
    hSthin_sub_U, hSthin_disj_L, hA'_half, hA'_out, ?_, hA'_rng, ?_, ?_, ?_⟩
  · rintro x ⟨p, hp, hxp⟩
    rw [hA'_core_in p hp x hxp.symm]
    exact ⟨whitneyMovedCoreVar δ_mv ε_fun p, hmv_mem_use p hp, rfl⟩
  · rintro x₁ ⟨p₁, hp₁, hxp₁⟩ x₂ ⟨p₂, hp₂, hxp₂⟩ hEq
    rw [hA'_core_in p₁ hp₁ x₁ hxp₁.symm, hA'_core_in p₂ hp₂ x₂ hxp₂.symm] at hEq
    have h4 : whitneyMovedCoreVar δ_mv ε_fun p₁ = whitneyMovedCoreVar δ_mv ε_fun p₂ :=
      hrinj (Metric.thickening_mono hruse_le_inj _ (hmv_mem_use p₁ hp₁))
        (Metric.thickening_mono hruse_le_inj _ (hmv_mem_use p₂ hp₂)) hEq
    have hp_eq : p₁ = p₂ := by
      ext i; fin_cases i
      · exact congrArg (fun z : Euc4 => z 0) h4
      · exact congrArg (fun z : Euc4 => z 1) h4
    exact Subtype.ext (hxp₁.symm.trans ((congrArg φ_A hp_eq).trans hxp₂))
  · rintro x ⟨p, hp, hxp⟩ q hq hEq
    rw [hA'_core_in p hp x hxp.symm] at hEq
    have h4 := hFenv (whitneyMovedCoreVar δ_mv ε_fun p)
      (Metric.thickening_mono hruse_le_Fenv _ (hmv_mem_use p hp)) q hq hEq
    exact whitneyMovedCoreVar_disjoint_parabSheetF hδmv_pos (fun _ => hεmax_pos) p q h4
  · rintro x ⟨p, hp, hxp⟩ q hq hEq
    rw [hA'_core_in p hp x hxp.symm] at hEq
    have h4 := hGenv (whitneyMovedCoreVar δ_mv ε_fun p)
      (Metric.thickening_mono hruse_le_Genv _ (hmv_mem_use p hp)) q hq hEq
    have hpq : p = q := stage3_movedCore_eq_original_G_parameter h4
    exact hxp.symm.trans (congrArg φ_A hpq)

/-- **Sequential Embedded Inner-Half Whitney Moves on a Single Smooth Cap**:
Executes `n` embedded framed Whitney moves on `A₀ : SmoothCap4D b_A` along pairwise-disjoint
inner `G`-strips `φ_A i '' A_G i ⊆ ball 0 (1/2)` inside pairwise-disjoint open neighborhoods
`U_W i`, preserving `{1/2 ≤ ‖p.1‖}` verbatim and creating ZERO self-intersections inside or
between the moved patches. -/
theorem sub25BInj_seq_embedded_whitney_moves_cap
    {r : M → HalfLine} {K_obs K_fill : Set M}
    {b_A : FramedDiskBoundary M K_obs}
    (n : ℕ) (A₀ : SmoothCap4D b_A)
    {δ_W : Fin n → ControlRadius}
    {ρ_c δ_s r_F : Fin n → ℝ}
    (hδs0 : ∀ i, 0 < δ_s i) (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hδs_le : ∀ i, δ_s i ≤ ρ_c i / 8) (hrF0 : ∀ i, 0 < r_F i) (hrF_le : ∀ i, r_F i ≤ ρ_c i / 8)
    (φ_A : Fin n → (Euc 2 ≃ₜ Euc 2))
    (hφA_cd : ∀ i, ContDiff ℝ ∞ (φ_A i)) (hφA_inv : ∀ i, ContDiff ℝ ∞ (φ_A i).symm)
    (hφA_ball : ∀ i, φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hStrip_pw : Pairwise fun i j : Fin n =>
      Disjoint (φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i})
        (φ_A j '' {p : Euc 2 | |p 0| ≤ δ_s j ∧ |p 1| ≤ 1 + δ_s j}))
    {Φ_col : Fin n → Euc4 → M}
    (hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z))
    (W : ∀ i : Fin n, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hEmb : ∀ i, Set.InjOn (W i).wCore parabLens2D)
    (hA₀_match_G : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_s i → |t| ≤ δ_s i →
      Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D A₀.disc (φ_A i (WithLp.toLp 2 ![t, s])))
    (hAF_clear : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i →
      (W i).wCore p ≠ Φ_col i (parabSheetF q))
    (hAG_clear : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ δ_s i → |q 1| ≤ 1 + δ_s i →
      (W i).wCore p ≠ Φ_col i (parabSheetG q))
    {U_W L_glob : Fin n → Set M}
    (hUW_open : ∀ i, IsOpen (U_W i))
    (hW_sub_U : ∀ i, (W i).wCore '' parabLens2D ⊆ U_W i)
    (hLglob_cl : ∀ i, IsClosed (L_glob i))
    (hW_disj_L : ∀ i, Disjoint ((W i).wCore '' parabLens2D) (L_glob i))
    (hKobs_sub_L : ∀ i, K_obs ⊆ L_glob i)
    (hBdy_sub_L : ∀ i, Set.range b_A.map ⊆ L_glob i) :
    ∃ (t_0 s_0 : Fin n → ℝ) (A' : SmoothCap4D b_A) (S_thin : Fin n → Set M),
      (∀ i, 0 < t_0 i ∧ t_0 i ≤ δ_s i ∧ 1 < s_0 i ∧ s_0 i ≤ 1 + δ_s i) ∧
      let P_G (i : Fin n) : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 i ∧ |p 1| ≤ s_0 i}
      (∀ i, S_thin i ⊆ U_W i) ∧
      (∀ i, Disjoint (S_thin i) (L_glob i)) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → A'.disc.framing p = A₀.disc.framing p) ∧
      (∀ x : ClosedD2, (∀ i : Fin n, x.1 ∉ φ_A i '' P_G i) → A'.disc.core x = A₀.disc.core x) ∧
      (∀ i : Fin n, ∀ x : ClosedD2, x.1 ∈ φ_A i '' P_G i → A'.disc.core x ∈ S_thin i) ∧
      Set.range A'.disc.framing ⊆ Set.range A₀.disc.framing ∪ ⋃ i : Fin n, S_thin i ∧
      (∀ i : Fin n, Set.InjOn A'.disc.core {x : ClosedD2 | x.1 ∈ φ_A i '' P_G i}) ∧
      (∀ i : Fin n, ∀ x : ClosedD2, x.1 ∈ φ_A i '' P_G i →
        ∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i → A'.disc.core x ≠ Φ_col i (parabSheetF q)) ∧
      (∀ i : Fin n, ∀ x : ClosedD2, x.1 ∈ φ_A i '' P_G i →
        ∀ q : Euc 2, |q 0| ≤ δ_s i → |q 1| ≤ 1 + δ_s i →
          A'.disc.core x = Φ_col i (parabSheetG q) → x.1 = φ_A i q) := by
  classical
  induction n generalizing A₀ with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, A₀, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ _ => rfl, fun _ _ => rfl, fun i => Fin.elim0 i,
      subset_union_left, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨t0, s0, A₁, S0, ht0, ht0_le, hs0, hs0_le, hS0_U, hS0_L, hA1_half, hA1_out, hA1_inS,
        hA1_rng, hA1_inj, hA1_AF, hA1_AG⟩ :=
      sub25BInj_single_embedded_whitney_move_cap A₀ (φ_A 0) (hφA_cd 0) (hφA_inv 0)
        (hδs0 0) (hρc0 0) (hρc1 0) (hδs_le 0) (hrF0 0) (hrF_le 0) (hφA_ball 0)
        (hΦ_sm 0) (hΦ_inj 0) (hΦ_bij 0) (W 0) (hEmb 0) (hA₀_match_G 0) (hAF_clear 0) (hAG_clear 0)
        (hUW_open 0) (hW_sub_U 0) (hLglob_cl 0) (hW_disj_L 0) (hKobs_sub_L 0) (hBdy_sub_L 0)
    let PG0 : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t0 ∧ |p 1| ≤ s0}
    have hPG0_sub : PG0 ⊆ {p : Euc 2 | |p 0| ≤ δ_s 0 ∧ |p 1| ≤ 1 + δ_s 0} :=
      fun _ hp => ⟨hp.1.trans ht0_le, hp.2.trans hs0_le⟩
    have hPG0_disj (j : Fin m) : Disjoint (φ_A 0 '' PG0)
        (φ_A j.succ '' {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ}) :=
      (hStrip_pw (Fin.succ_ne_zero j).symm).mono_left (Set.image_mono hPG0_sub)
    have hA1_match_succ (j : Fin m) (t s : ℝ) (hs : |s| ≤ 1 + δ_s j.succ) (ht : |t| ≤ δ_s j.succ) :
        Φ_col j.succ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₁.disc (φ_A j.succ (WithLp.toLp 2 ![t, s])) := by
      let u : ClosedD2 := ⟨φ_A j.succ (WithLp.toLp 2 ![t, s]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφA_ball j.succ ⟨_, ⟨ht, hs⟩, rfl⟩))⟩
      have hnot0 : u.1 ∉ φ_A 0 '' PG0 :=
        Set.disjoint_right.mp (hPG0_disj j) ⟨WithLp.toLp 2 ![t, s], ⟨ht, hs⟩, rfl⟩
      rw [v6attack_discCoreMap4D_eq_core A₁ u, hA1_out u hnot0, ← v6attack_discCoreMap4D_eq_core A₀ u]
      exact hA₀_match_G j.succ t s hs ht
    obtain ⟨t_tail, s_tail, A', S_tail, hts_t, hSt_U, hSt_L, hA'_half, hA'_out, hA'_inS, hA'_rng,
        hA'_inj, hA'_AF, hA'_AG⟩ :=
      ih A₁ (fun j => hδs0 j.succ) (fun j => hρc0 j.succ) (fun j => hρc1 j.succ)
        (fun j => hδs_le j.succ) (fun j => hrF0 j.succ) (fun j => hrF_le j.succ)
        (fun j => φ_A j.succ) (fun j => hφA_cd j.succ) (fun j => hφA_inv j.succ)
        (fun j => hφA_ball j.succ)
        (fun a b hab => hStrip_pw (fun h => hab (Fin.succ_injective _ h)))
        (fun j => hΦ_sm j.succ) (fun j => hΦ_inj j.succ) (fun j => hΦ_bij j.succ)
        (fun j => W j.succ) (fun j => hEmb j.succ) hA1_match_succ
        (fun j => hAF_clear j.succ) (fun j => hAG_clear j.succ)
        (fun j => hUW_open j.succ) (fun j => hW_sub_U j.succ)
        (fun j => hLglob_cl j.succ) (fun j => hW_disj_L j.succ)
        (fun j => hKobs_sub_L j.succ) (fun j => hBdy_sub_L j.succ)
    have hnot_tail_of_PG0 (x : ClosedD2) (hx : x.1 ∈ φ_A 0 '' PG0) (j : Fin m) :
        x.1 ∉ φ_A j.succ '' {p : Euc 2 | |p 0| ≤ t_tail j ∧ |p 1| ≤ s_tail j} := fun hmem => by
      have hsub : {p : Euc 2 | |p 0| ≤ t_tail j ∧ |p 1| ≤ s_tail j} ⊆
          {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ} :=
        fun _ hp => ⟨hp.1.trans (hts_t j).2.1, hp.2.trans (hts_t j).2.2.2⟩
      exact Set.disjoint_left.mp (hPG0_disj j) hx (Set.image_mono hsub hmem)
    refine ⟨Fin.cons t0 t_tail, Fin.cons s0 s_tail, A', Fin.cons S0 S_tail,
      Fin.cases ⟨ht0, ht0_le, hs0, hs0_le⟩ hts_t,
      Fin.cases hS0_U hSt_U, Fin.cases hS0_L hSt_L,
      fun p hp => (hA'_half p hp).trans (hA1_half p hp),
      fun x hx => (hA'_out x (fun j => hx j.succ)).trans (hA1_out x (hx 0)),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro x hx
        rw [hA'_out x (hnot_tail_of_PG0 x hx)]
        exact hA1_inS x hx
      | succ j => exact hA'_inS j
    · refine hA'_rng.trans (union_subset ?_ ?_)
      · refine hA1_rng.trans (union_subset subset_union_left ?_)
        exact (Set.subset_iUnion (Fin.cons S0 S_tail) 0).trans subset_union_right
      · refine (Set.iUnion_subset fun j => ?_).trans subset_union_right
        exact Set.subset_iUnion (Fin.cons S0 S_tail) j.succ
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro x₁ hx₁ x₂ hx₂ hEq
        rw [hA'_out x₁ (hnot_tail_of_PG0 x₁ hx₁), hA'_out x₂ (hnot_tail_of_PG0 x₂ hx₂)] at hEq
        exact hA1_inj hx₁ hx₂ hEq
      | succ j => exact hA'_inj j
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro x hx q hq0 hq1
        rw [hA'_out x (hnot_tail_of_PG0 x hx)]
        exact hA1_AF x hx q ⟨hq0, hq1⟩
      | succ j => exact hA'_AF j
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro x hx q hq0 hq1 hEq
        rw [hA'_out x (hnot_tail_of_PG0 x hx)] at hEq
        exact hA1_AG x hx q ⟨hq0, hq1⟩ hEq
      | succ j => exact hA'_AG j

end EmbeddedWhitneyEngine

#print axioms sub25BInj_embedded_whitney_injOn_thickening
#print axioms sub25BInj_single_embedded_whitney_move_cap
#print axioms sub25BInj_seq_embedded_whitney_moves_cap

end Poincare4DModern.Core
