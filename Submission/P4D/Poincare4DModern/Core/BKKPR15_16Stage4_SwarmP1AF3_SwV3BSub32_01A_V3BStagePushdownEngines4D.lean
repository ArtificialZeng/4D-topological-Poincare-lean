import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` `Sub3.2` Adapter — Module 01A: `V3B` Stage Push-Down Engines (`GA` & One-Pass `GB`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_01A_V3BStagePushdownEngines4D`)

Upgrades BOTH generic `SmoothModelSurfaceStage4D` push-down engines of `Sub3.2` from frozen `V3`
(`openBody ∩ K_bB = ∅`) to the unobstructed Path Alpha **`V3B`** fiber-constant base-guard invariant
(`hTor_clear`, `hOuter_clear` on `1 - δ_out ≤ ‖u‖ < 1`, `hFiber_iff`):

1. **`swV3BSub32_base_bB_guard_trim`**:
   From `Disjoint (f '' parabLens2D) K_bB`, `hOuter_clear`, and `hFiber_iff`, extracts a positive
   guard radius `r_bB ∈ (0, 1/4]` around the compact bad base set
   `S_bad := {u ∈ A_full | ‖u‖ ≤ 1 - δ_out ∧ st.baseMap (u, 0) ∈ K_bB}`, yielding compact
   `B_guard_ext := B_guard ∪ (A_full ∩ cthickening r_bB S_bad)` and trimmed
   `A_clean := A_base \ thickening (r_bB / 2) S_bad` such that:
   - `A_full \ A_clean ⊆ B_guard_ext`,
   - `Disjoint (f '' parabLens2D) (st.baseMap '' (B_guard_ext ×ˢ ClosedD2))`, and
   - `st.baseMap '' (A_clean ×ˢ ClosedD2)` is **100% disjoint from `K_bB`**!
2. **`swV3BSub32_surfaceStage_pushdown_one_v3b`** (Pass 2A `GA`):
   Clears 100% of `st.toThickened.thickening` while preserving `K_keep_nobB ∪ K_bB`, boundary `Φ_col`,
   and the strict `(c, L)`-shell — reusing compiled `BdyV2_06B1.bdyV2_single_chart_pushdown_rim_guard`
   on `(A_clean, B_guard_ext)` and `S32C_06B1.s32c_trimmed_torus_pushdown_keep_closed` on each torus!
3. **`swV3BSub32_base_hit_local_data_clean` & `swV3BSub32_base_collar_params_v3b`**:
   Clean-trimmed per-stage base hit localization (`closedBall x_hit δ_x ⊆ A_clean`) and radial
   collar pushout avoiding `K_avoid ∪ K_bB ∪ K_bad_box` (including the vacuous `A_clean = ∅` case).
4. **`swV3BSub32_onePass_GB_family_engine_v3b`** (Pass 2B `GB`):
   Clears ALL `N_st` pairwise-disjoint Stage-2 `GB` stages in ONE simultaneous vertical-corridor pass
   reusing compiled `Sub32Asm_04B1.sub32Asm_gb_resmooth_and_shear` and
   `Sub32Asm_04B2A.sub32Asm_torus_collar_params` (placing `K_bB` in `K_bad_box`!) verbatim!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom Sub32Asm
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

/-! ## Section 1: Shared `V3B` Fiber-Constant Base-Guard Trim Helper -/

section V3BGuardTrim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Shared `V3B` base-guard trim (`swV3BSub32_base_bB_guard_trim`):
Given `hOuter_clear` on `1 - δ_out ≤ ‖u‖ < 1`, `hFiber_iff`, closed `K_bB`, and continuous `f`
on `parabLens2D` avoiding `K_bB` and the outer rim guard `B_guard × ClosedD2`, constructs
`r_bB ∈ (0, 1/4]` and trimmed `(B_guard_ext, A_clean)` such that `A_full \ A_clean ⊆ B_guard_ext`,
`f '' parabLens2D` avoids `st.baseMap '' (B_guard_ext ×ˢ ClosedD2)`, and
`st.baseMap '' (A_clean ×ˢ ClosedD2)` is 100% disjoint from `K_bB`! -/
theorem swV3BSub32_base_bB_guard_trim
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_bB : Set M} (hKbB_cl : IsClosed K_bB)
    {δ_out : ℝ} (hδo0 : 0 < δ_out) (hδo_le : δ_out ≤ 1 / 2)
    (hOuter_clear : ∀ (u : Euc 2) (v : ClosedD2), 1 - δ_out ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    {η_rim : ℝ} (hηr0 : 0 < η_rim) (hηr_le : η_rim ≤ 1 / 4)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_disj_bB : Disjoint (f '' parabLens2D) K_bB)
    (hf_guard : Disjoint (f '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2)))) :
    let g := st.toThickened.genus
    let A_full : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    let A_base : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    let B_guard : Set (Euc 2) := {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    let S_bad : Set (Euc 2) :=
      {u : Euc 2 | u ∈ A_full ∧ ‖u‖ ≤ 1 - δ_out ∧ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
    ∃ r_bB : ℝ, 0 < r_bB ∧ r_bB ≤ 1 / 4 ∧
      let B_guard_ext : Set (Euc 2) := B_guard ∪ (A_full ∩ Metric.cthickening r_bB S_bad)
      let A_clean : Set (Euc 2) := A_base \ Metric.thickening (r_bB / 2) S_bad
      IsCompact B_guard_ext ∧
      IsCompact A_clean ∧
      B_guard_ext ⊆ A_full ∧
      A_clean ⊆ A_base ∧
      A_full \ A_clean ⊆ B_guard_ext ∧
      Disjoint (f '' parabLens2D) (st.baseMap '' (euc2ProdToEuc4 '' (B_guard_ext ×ˢ ClosedD2))) ∧
      (∀ u ∈ A_clean, ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB) ∧
      (∀ u ∈ A_clean, u ∉ B_guard_ext → ‖u‖ < 1 - η_rim / 2 →
        (∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) → u ∈ interior A_clean) ∧
      (∀ u ∈ interior A_clean, ‖u‖ < 1 - η_rim / 2 ∧
        (∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) ∧
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB) := by
  classical
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let A_base : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let B_guard : Set (Euc 2) := {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  let S_bad : Set (Euc 2) :=
    {u : Euc 2 | u ∈ A_full ∧ ‖u‖ ≤ 1 - δ_out ∧ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hAfull_cl : IsClosed A_full := by
    have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAfull_cpt : IsCompact A_full :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAfull_cl fun _ h => mem_closedBall_zero_iff.mpr h.1
  have hAbase_sub_full : A_base ⊆ A_full := fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hAbase_cl : IsClosed A_base := by
    have : A_base = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_base]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAbase_cpt : IsCompact A_base := hAfull_cpt.of_isClosed_subset hAbase_cl hAbase_sub_full
  have hBg_cpt : IsCompact B_guard :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  have hBg_sub_full : B_guard ⊆ A_full := fun u hu => by
    refine ⟨hu.2, fun j₂ => ?_⟩
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter hgp j₂ hlt.le, hu.1, hηr_le]
  have hRim_guard : A_full \ A_base ⊆ B_guard := fun u ⟨h1, h2⟩ => by
    refine ⟨?_, h1.1⟩; by_contra hlt; push Not at hlt; exact h2 ⟨by linarith, h1.2⟩
  -- `S_bad` is compact, and `st.baseMap '' (S_bad ×ˢ ClosedD2) ⊆ K_bB` via `hFiber_iff`:
  have hSbad_cpt : IsCompact S_bad := by
    let A_in : Set (Euc 2) := A_full ∩ {u : Euc 2 | ‖u‖ ≤ 1 - δ_out}
    have hAin_cl : IsClosed A_in := hAfull_cl.inter (isClosed_le continuous_norm continuous_const)
    have hAin_cpt : IsCompact A_in := hAfull_cpt.of_isClosed_subset hAin_cl Set.inter_subset_left
    have hbase0_c : ContinuousOn (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) A_in :=
      st.contMDiffOn_baseMap.continuousOn.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun u hu => st.base_subset_dom (hAfull_eq ▸ ⟨(u, 0), ⟨hu.1, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
    have hEq : S_bad = A_in ∩ (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) ⁻¹' K_bB := by
      ext u; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]
    exact hAin_cpt.of_isClosed_subset (hbase0_c.preimage_isClosed_of_isClosed hAin_cl hKbB_cl) Set.inter_subset_left
  have hf_img_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  let SbadD : Set Euc4 := euc2ProdToEuc4 '' (S_bad ×ˢ ClosedD2)
  have hSbadD_cpt : IsCompact SbadD :=
    (hSbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hSbadD_sub : SbadD ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (f '' parabLens2D)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, v), ⟨hu.1, hv⟩, rfl⟩), fun hm => ?_⟩
    have hv_bB : st.baseMap (euc2ProdToEuc4 (u, v)) ∈ K_bB :=
      (hFiber_iff u (by linarith [hu.2.1]) hu.1.2 ⟨v, hv⟩).mpr hu.2.2
    exact Set.disjoint_left.mp hf_disj_bB hm hv_bB
  obtain ⟨r_0, hr0, hr0_sub⟩ := hSbadD_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      hf_img_cpt.isClosed.isOpen_compl) hSbadD_sub
  let r_bB : ℝ := min (1 / 4 : ℝ) (r_0 / 2)
  have hrbB0 : 0 < r_bB := lt_min (by norm_num) (half_pos hr0)
  have hrbB_le : r_bB ≤ 1 / 4 := min_le_left _ _
  have hrbB_lt : r_bB < r_0 := (min_le_right _ _).trans_lt (half_lt_self hr0)
  let B_guard_bB : Set (Euc 2) := A_full ∩ Metric.cthickening r_bB S_bad
  let B_guard_ext : Set (Euc 2) := B_guard ∪ B_guard_bB
  let A_clean : Set (Euc 2) := A_base \ Metric.thickening (r_bB / 2) S_bad
  have hBgbB_cpt : IsCompact B_guard_bB :=
    hAfull_cpt.of_isClosed_subset (hAfull_cl.inter Metric.isClosed_cthickening) Set.inter_subset_left
  have hBgext_cpt : IsCompact B_guard_ext := hBg_cpt.union hBgbB_cpt
  have hAclean_cpt : IsCompact A_clean := hAbase_cpt.diff Metric.isOpen_thickening
  have hBgext_sub : B_guard_ext ⊆ A_full := Set.union_subset hBg_sub_full Set.inter_subset_left
  have hGuard_cov : A_full \ A_clean ⊆ B_guard_ext := fun u ⟨huF, huNC⟩ => by
    by_cases huB : u ∈ A_base
    · right
      have hth : u ∈ Metric.thickening (r_bB / 2) S_bad := by
        by_contra hnot; exact huNC ⟨huB, hnot⟩
      exact ⟨huF, Metric.thickening_subset_cthickening r_bB S_bad
        (Metric.thickening_mono (half_le_self hrbB0.le) S_bad hth)⟩
    · exact Or.inl (hRim_guard ⟨huF, huB⟩)
  have hf_guard_ext : Disjoint (f '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' (B_guard_ext ×ˢ ClosedD2))) := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨huG | ⟨_, huC⟩, hv⟩, rfl⟩, rfl⟩
    · exact Set.disjoint_left.mp hf_guard hy ⟨_, ⟨(u, v), ⟨huG, hv⟩, rfl⟩, rfl⟩
    · by_cases hSne : S_bad.Nonempty
      · obtain ⟨w, hw, hwe⟩ := hSbad_cpt.exists_infDist_eq_dist hSne u
        have hduw : dist u w ≤ r_bB :=
          hwe ▸ ENNReal.toReal_le_of_le_ofReal hrbB0.le (Metric.mem_cthickening_iff.mp huC)
        have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (w, v)) < r_0 := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (w, v) = euc2ProdToEuc4 (u - w, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - w, (0 : Euc 2))‖ ^ 2 = ‖u - w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          have hne : ‖euc2ProdToEuc4 (u - w, (0 : Euc 2))‖ = ‖u - w‖ := by
            nlinarith [norm_nonneg (euc2ProdToEuc4 (u - w, (0 : Euc 2))), norm_nonneg (u - w)]
          rw [hne, ← dist_eq_norm]; exact hduw.trans_lt hrbB_lt
        exact (hr0_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(w, v), ⟨hw, hv⟩, rfl⟩, hdist⟩)).2 hy
      · have hSe : S_bad = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
        rw [hSe, Metric.cthickening_empty] at huC; exact huC
  have hAclean_nobB : ∀ u ∈ A_clean, ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB := by
    intro u ⟨huB, huNT⟩ v hmem
    have hu_lt1 : ‖u‖ < 1 := by linarith [huB.1]
    have h0 : st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB := (hFiber_iff u hu_lt1 huB.2 v).mp hmem
    have hle_out : ‖u‖ ≤ 1 - δ_out := by
      by_contra hgt; push Not at hgt
      exact hOuter_clear u ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ hgt.le hu_lt1 h0
    have huS : u ∈ S_bad := ⟨hAbase_sub_full huB, hle_out, h0⟩
    exact huNT (Metric.self_subset_thickening (half_pos hrbB0) S_bad huS)
  have hInt_of : ∀ u ∈ A_clean, u ∉ B_guard_ext → ‖u‖ < 1 - η_rim / 2 →
      (∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) → u ∈ interior A_clean := by
    intro u huC huNG h1 h2
    have huNC : u ∉ Metric.cthickening r_bB S_bad := fun hm =>
      huNG (Or.inr ⟨hAbase_sub_full huC.1, hm⟩)
    let O : Set (Euc 2) := ({w : Euc 2 | ‖w‖ < 1 - η_rim / 2} ∩
        ⋂ j₂ : Fin g, {w : Euc 2 | punctureRadius g < ‖w - punctureCenter g j₂‖}) ∩
      (Metric.cthickening r_bB S_bad)ᶜ
    have hO_open : IsOpen O :=
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).inter
        Metric.isClosed_cthickening.isOpen_compl
    have hO_sub : O ⊆ A_clean := fun w ⟨⟨hw1, hw2⟩, hwNC⟩ =>
      ⟨⟨hw1.le, fun j₂ => (Set.mem_iInter.mp hw2 j₂).le⟩, fun hth =>
        hwNC (Metric.thickening_subset_cthickening r_bB S_bad
          (Metric.thickening_mono (half_le_self hrbB0.le) S_bad hth))⟩
    exact mem_interior.mpr ⟨O, hO_sub, hO_open, ⟨⟨h1, Set.mem_iInter.mpr h2⟩, huNC⟩⟩
  have hInt_props : ∀ u ∈ interior A_clean, ‖u‖ < 1 - η_rim / 2 ∧
      (∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) ∧
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB := by
    intro u hu
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    have huC : u ∈ A_clean := interior_subset hu
    refine ⟨?_, ?_, hAclean_nobB u huC ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩⟩
    · by_cases hu0 : u = 0
      · subst hu0; simp; linarith
      · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let u' := (1 + (δ / 2) / ‖u‖) • u
        have hu'A : u' ∈ A_base := (interior_subset (hδ (by
          rw [Metric.mem_ball, dist_eq_norm, show u' - u = ((δ / 2) / ‖u‖) • u by dsimp only [u']; module,
            norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hup.ne']; linarith))).1
        have hnu' : ‖u'‖ = ‖u‖ + δ / 2 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
            div_mul_cancel₀ _ hup.ne']
        linarith [hu'A.1]
    · intro j₂
      have huA := huC.1
      have hne : u - punctureCenter g j₂ ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (punctureRadius_pos hgp) (huA.2 j₂))
      have hdp : 0 < ‖u - punctureCenter g j₂‖ := norm_pos_iff.mpr hne
      let t := min (δ / 2) (‖u - punctureCenter g j₂‖ / 2)
      have ht0 : 0 < t := lt_min (half_pos hδ0) (half_pos hdp)
      let u' := u - (t / ‖u - punctureCenter g j₂‖) • (u - punctureCenter g j₂)
      have hu'A : u' ∈ A_base := (interior_subset (hδ (by
        rw [Metric.mem_ball, dist_eq_norm, show u' - u = -((t / ‖u - punctureCenter g j₂‖) •
            (u - punctureCenter g j₂)) by dsimp only [u']; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdp.ne']
        linarith [min_le_left (δ / 2) (‖u - punctureCenter g j₂‖ / 2)]))).1
      have hd' : ‖u' - punctureCenter g j₂‖ = ‖u - punctureCenter g j₂‖ - t := by
        have : u' - punctureCenter g j₂ =
            (1 - t / ‖u - punctureCenter g j₂‖) • (u - punctureCenter g j₂) := by
          dsimp only [u']; module
        have hnn : 0 ≤ 1 - t / ‖u - punctureCenter g j₂‖ := by
          rw [sub_nonneg, div_le_one hdp]; linarith [min_le_right (δ / 2) (‖u - punctureCenter g j₂‖ / 2)]
        rw [this, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hdp.ne']
      linarith [hu'A.2 j₂]
  exact ⟨r_bB, hrbB0, hrbB_le, hBgext_cpt, hAclean_cpt, hBgext_sub, Set.sdiff_subset,
    hGuard_cov, hf_guard_ext, hAclean_nobB, hInt_of, hInt_props⟩

end V3BGuardTrim

/-! ## Section 2: Pass-2A (`GA`) Single-Stage `V3B` Push-Down Engine -/

section Pass2AV3BPushdown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1600000 in
/-- **Pass-2A `V3B` Single-Stage Push-Down (`swV3BSub32_surfaceStage_pushdown_one_v3b`)**:
Upgrades `BdyV2_06B1.bdyV2_surfaceStage_pushdown_one` to `V3B`: clears **100%** of
`st.toThickened.thickening` while preserving closed `K_keep_nobB ∪ K_bB`, boundary `Φ_col`, and the
strict `(c, L)`-shell, requiring `K_bB` avoidance ONLY on tori (`hTor_clear`), outer collar
(`1 - δ_out ≤ ‖u‖ < 1`), and fiber-constancy (`hFiber_iff`)! -/
theorem swV3BSub32_surfaceStage_pushdown_one_v3b
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_keep_nobB K_bB : Set M}
    (hKkeep_cl : IsClosed K_keep_nobB) (hKbB_cl : IsClosed K_bB)
    (hBdry_sub_keep : Set.range b.map ⊆ K_keep_nobB)
    (hOpen_disj_nobB : Disjoint (st.toThickened.thickening \ Set.range b.map) K_keep_nobB)
    (hTor_clear_bB : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    {δ_out : ℝ} (hδo0 : 0 < δ_out) (hδo_le : δ_out ≤ 1 / 2)
    (hOuter_clear_bB : ∀ (u : Euc 2) (v : ClosedD2), 1 - δ_out ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber_iff_bB : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hSt_shell : ∀ y ∈ st.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_keep_nobB ∪ K_bB))
    (hΦ_disj_st : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) st.toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_keep_nobB ∪ K_bB))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCap : ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep_nobB ∪ K_bB ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hTorCap : ∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep_nobB ∪ K_bB ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_keep_nobB ∪ K_bB ∪ st.toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  classical
  let K_keep : Set M := K_keep_nobB ∪ K_bB
  have hKkeep_all_cl : IsClosed K_keep := hKkeep_cl.union hKbB_cl
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) =
      handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hAfull_cl : IsClosed A_full := by
    have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAfull_cpt : IsCompact A_full :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAfull_cl fun _ h => mem_closedBall_zero_iff.mpr h.1
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    rw [← hAfull_eq]; exact (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let K_base : Set M := st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)
  have hKbase_cpt : IsCompact K_base :=
    hPB_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)
  have hKbase_sub_st : K_base ⊆ st.toThickened.thickening := by
    rw [st.thickening_eq]; exact Set.subset_union_left
  -- **Step 1: Clear 100% of `K_base` via `V3B` trimmed `(A_clean, B_guard_ext)`!**
  have hBaseCleared : ∃ f_b : Euc 2 → M,
      ContinuousOn f_b parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_b p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_b '' parabLens2D) (K_keep ∪ K_base) ∧
      (∀ p ∈ parabLens2D, f_b p ∈ U_sh) := by
    have hf_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
    let S_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
    have hSbdy_cpt : IsCompact S_bdy :=
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSbdy_sub : S_bdy ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (f '' parabLens2D)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let q : attachingRegion := ⟨(⟨u, Metric.sphere_subset_closedBall hu⟩, ⟨v, hv⟩), hu⟩
      have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase hgp (p := q.1)
        (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
      refine ⟨st.base_subset_dom ⟨q.1, hq_pb, rfl⟩, fun hm => ?_⟩
      exact Set.disjoint_left.mp hf_disj hm (Or.inl (hBdry_sub_keep ⟨q, (st.agrees_b q).symm⟩))
    obtain ⟨r_rim, hrrim0, hrrim_sub⟩ := hSbdy_cpt.exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        hf_cpt.isClosed.isOpen_compl) hSbdy_sub
    let η_rim : ℝ := min (1 / 4 : ℝ) (r_rim / 2)
    have hηr0 : 0 < η_rim := lt_min (by norm_num) (half_pos hrrim0)
    have hηr_le : η_rim ≤ 1 / 4 := min_le_left _ _
    have hBg_disj_f : Disjoint (f '' parabLens2D)
        (st.baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hu_pos : 0 < ‖u‖ := by linarith [hu.1, hηr_le]
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_s : u1 ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) < r_rim := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have heq : u - u1 = (‖u‖ - 1) • u1 := by
          dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        have hnu : ‖u - u1‖ = 1 - ‖u‖ := by
          rw [heq, norm_smul, mem_sphere_zero_iff_norm.mp hu1_s, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hu.2])]; ring
        have hne : ‖euc2ProdToEuc4 (u - u1, 0)‖ = 1 - ‖u‖ := by
          rw [← hnu]; nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
        rw [hne]; linarith [hu.1, min_le_right (1 / 4 : ℝ) (r_rim / 2)]
      exact (hrrim_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u1, v), ⟨hu1_s, hv⟩, rfl⟩, hdist⟩)).2 hy
    -- Apply `swV3BSub32_base_bB_guard_trim`!
    obtain ⟨r_bB, _, _, hBgext_cpt, hA_cpt, hBg_sub_Afull, hA_sub_base, hRim_guard,
        hBg_disj_f_ext, hA_nobB, hA_int_eq, hInt_props⟩ :=
      swV3BSub32_base_bB_guard_trim st hKbB_cl hδo0 hδo_le hOuter_clear_bB hFiber_iff_bB
        hηr0 hηr_le hf_cont (hf_disj.mono_right Set.subset_union_right) hBg_disj_f
    let S_bad : Set (Euc 2) :=
      {u : Euc 2 | u ∈ A_full ∧ ‖u‖ ≤ 1 - δ_out ∧ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
    let B_guard : Set (Euc 2) :=
      {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∪ (A_full ∩ Metric.cthickening r_bB S_bad)
    let A : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖} \
        Metric.thickening (r_bB / 2) S_bad
    have hA_sub_full : A ⊆ A_full := fun u hu => ⟨by linarith [(hA_sub_base hu).1], (hA_sub_base hu).2⟩
    by_cases hA_ne : A.Nonempty
    · let K_guard : Set M := st.baseMap '' (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2))
      have hKg_cpt : IsCompact K_guard :=
        ((hBgext_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
          (st.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
            st.base_subset_dom (hAfull_eq ▸ ⟨p, ⟨hBg_sub_Afull hp.1, hp.2⟩, hpe⟩))
      obtain ⟨δ_g, hδg0, hδg⟩ := bdyV2_exists_pos_dist_compact_closed hf_cpt hKg_cpt.isClosed hBg_disj_f_ext
      let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' st.baseOpenDom
      have hUg_open : IsOpen U_g :=
        st.isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have hAUg : A ⊆ U_g := fun u hu => st.base_subset_dom (hAfull_eq ▸
        ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
      obtain ⟨B_n, surf, hsurf_cd, hsurf_tr⟩ := r2b_chart_local_transv_cover hUg_open hA_cpt hAUg
        (st.contMDiffOn_baseMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
          fun _ hu => hu)
      let seamCur : Fin g → Euc 1 → M := fun j₂ s =>
        st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, 0))
      obtain ⟨W, _, U_f, _, _, hUf_open, hLens_Uf, hW_cd, hW_bdry, hW_keep, hW_sh, hW_tr, hW_seam, hW_c0⟩ :=
        bdyV2_resmooth_transv_miss_curves hr hc hL hcL hη_lip hKkeep_all_cl hρc0 hρc1
          hΦ_sm hΦ_inj hΦ_bij hΦ_disj_keep hΦ_shell hf_cont hf_bdry hf_disj hf_shell
          (half_pos hδg0) hKbase_cpt.isClosed
          (fun p _ hm hkb => Set.disjoint_left.mp hΦ_disj_st ⟨_, hm, rfl⟩ (hKbase_sub_st hkb))
          (fun z hz hkb => Set.disjoint_left.mp hΦ_disj_st ⟨z, hz, rfl⟩ (hKbase_sub_st hkb))
          hsurf_cd (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi) (curve := seamCur)
          (fun _ => isCompact_closedBall _ _)
          (fun j₂ => (bdyV2_stage_seam_curve_smooth st j₂).1)
          (fun j₂ s _ => by
            have hd : ‖(punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1) -
                punctureCenter g j₂‖ = punctureRadius g := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
                norm_eq_one_of_boundaryS1, mul_one]
            exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
                ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩,
                ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, rfl⟩)
      have hW_cpt : IsCompact (W.wCore '' parabLens2D) :=
        isCompact_parabLens2D.image_of_continuousOn (hW_cd.continuousOn.mono hLens_Uf)
      have hW_disj_Kg : Disjoint (W.wCore '' parabLens2D) K_guard := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
        linarith [dist_comm (W.wCore p) (f p), hW_c0 p hp, hδg (f p) ⟨p, hp, rfl⟩ (W.wCore p) hy]
      obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
        st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
        st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
      let K_bdryW : Set M := W.wCore '' parabLensBdry2D
      have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
        have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
      have hKbdryW_cpt : IsCompact K_bdryW :=
        (isCompact_parabLens2D.of_isClosed_subset
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
            (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
              (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
                (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
          hBdry2D_sub).image_of_continuousOn ((hW_cd.continuousOn.mono hLens_Uf).mono hBdry2D_sub)
      have hAD_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) :=
        (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
      let U_col : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sh ∩ K_keepᶜ ∩ K_bdryWᶜ)
      have hUcol_open : IsOpen U_col := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
        st.isOpen_baseOpenDom ((hUsh_open.inter hKkeep_all_cl.isOpen_compl).inter hKbdryW_cpt.isClosed.isOpen_compl)
      obtain ⟨r_col, hrcol0, hrcol_sub⟩ := hAD_cpt.exists_thickening_subset_open hUcol_open (by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, hv⟩)
        have hp_pb : p ∈ puncturedDiscBase g hgp := (hA_sub_base hu).2
        have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening :=
          hKbase_sub_st ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
        refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨hSt_shell _ hth, ?_⟩, ?_⟩⟩
        · rintro (hkn | hkb)
          · exact Set.disjoint_left.mp hOpen_disj_nobB
              ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [(hA_sub_base hu).1])⟩ hkn
          · exact hA_nobB u hu ⟨v, hv⟩ hkb
        · rintro ⟨q, hq, hqe⟩
          rw [hW_bdry q hq] at hqe
          exact Set.disjoint_left.mp hΦ_disj_st
            ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hq.1, hq.2⟩, rfl⟩ (hqe ▸ hth))
      let BgD_cpt : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2)) :=
        (hBgext_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
      obtain ⟨r_bg, hrbg0, hrbg_sub⟩ := BgD_cpt.exists_thickening_subset_open
        (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
          hW_cpt.isClosed.isOpen_compl)
        (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
            exact ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, v), ⟨hBg_sub_Afull hu, hv⟩, rfl⟩),
              fun hm => Set.disjoint_left.mp hW_disj_Kg hm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩)
      let δ_u : ℝ := min (r_inj / 4) (r_col / 4)
      let ε : ℝ := min (r_inj / 8) (min (r_col / 8) (r_bg / 4))
      have hδu0 : 0 < δ_u := lt_min (by positivity) (by positivity)
      have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hcth_dist : ∀ u ∈ Metric.cthickening δ_u A, ∃ a ∈ A, dist u a ≤ δ_u := fun u hu => by
        obtain ⟨a, ha, hae⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
        exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
      have hNf_in_col : ∀ z ∈ euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)),
          z ∈ U_col ∧ z ∈ Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        obtain ⟨a, ha, hua⟩ := hcth_dist u hu
        obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist a v hε0 (mem_closedBall_zero_iff.mp hv)
        have hdu : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) ≤ δ_u := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (u - a, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - a, 0)‖ ^ 2 = ‖u - a‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          have : ‖u - a‖ ≤ δ_u := by simpa [dist_eq_norm] using hua
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u - a, 0)), norm_nonneg (u - a)]
        have hdt := (dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (add_le_add hdu hvv)
        have hδ_rc : δ_u ≤ r_col / 4 := min_le_right _ _
        have hδ_ri : δ_u ≤ r_inj / 4 := min_le_left _ _
        have hε_rc : ε ≤ r_col / 8 := (min_le_right _ _).trans (min_le_left _ _)
        have hε_ri : ε ≤ r_inj / 8 := min_le_left _ _
        refine ⟨hrcol_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v0), ⟨ha, hv0⟩, rfl⟩,
            hdt.trans_lt (by linarith)⟩),
          Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(a, v0), ⟨hA_sub_full ha, hv0⟩, rfl⟩,
            hdt.trans_lt (by linarith)⟩⟩
      have hBig_in_rinj : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
          Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
        rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
        · obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist u v hε0 (mem_closedBall_zero_iff.mp hv)
          have hε_ri : ε ≤ r_inj / 8 := min_le_left _ _
          exact Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
            hvv.trans_lt (by linarith)⟩
        · exact (hNf_in_col _ ⟨(u, v), ⟨hu, hv⟩, rfl⟩).2
      obtain ⟨f_b, hfb_c, hfb_b, hfb_av, hfb_sh⟩ := bdyV2_single_chart_pushdown_rim_guard
        st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap
        hA_cpt hA_ne hA_sub_full hRim_guard hδu0 hε0
        (hBig_in_rinj.trans hrinj_dom) (hrinj.mono hBig_in_rinj)
        hUf_open hLens_Uf hW_cd hW_keep (U_shell := U_sh)
        (fun y hy => by rcases hy with ⟨p, hp, rfl⟩; exact hW_sh p hp)
        (Set.disjoint_left.mpr fun y hy hm => by
          rcases hm with ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist u v hε0 (mem_closedBall_zero_iff.mp hv)
          exact (hrbg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
            hvv.trans_lt (by
              have hε_bg : ε ≤ r_bg / 4 := (min_le_right _ _).trans (min_le_right _ _)
              linarith)⟩)).2 hy)
        (Set.disjoint_left.mpr fun y hy hK => by
          rcases hy with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.1.2 hK)
        (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.1.1)
        (Set.disjoint_left.mpr fun y hy hm => by
          rcases hm with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.2 hy)
        (fun p hp x hx hfx => by
          have hxNG : x ∉ B_guard := fun hxg =>
            Set.disjoint_left.mp hW_disj_Kg ⟨p, hp, rfl⟩
              ⟨_, ⟨(x, 0), ⟨hxg, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfx.symm⟩
          refine hA_int_eq x hx hxNG (lt_of_le_of_ne (hA_sub_base hx).1 fun heq =>
            hxNG (Or.inl ⟨by linarith, by linarith⟩)) fun j₂ =>
            lt_of_le_of_ne ((hA_sub_base hx).2 j₂) fun heq => by
              obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth st j₂).2.2 x heq.symm
              exact hW_seam j₂ p hp s hs (hfx.trans hse))
        (fun p hp x hx hfx => hsurf_tr W.wCore p (hW_tr p hp
          ⟨_, hAfull_eq ▸ ⟨(x, 0), ⟨hA_sub_full hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfx.symm⟩) x hx)
        (fun x hx => by
          obtain ⟨hx1, hx2, hx_nobB⟩ := hInt_props x hx
          obtain ⟨D, hDb, hDav, hDsh⟩ := bdyV2_lift_stage_base_cap_radius st hε0
            (K_bad := K_keep ∪ K_base) (U_shell := U_sh)
            (fun s hs1 hs2 w => (hNf_in_col _ ⟨(x, s • w.1), ⟨Metric.self_subset_cthickening A (interior_subset hx),
              mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩).1.1)
            (fun s hs1 hs2 w => by
              have hmem : euc2ProdToEuc4 (x, s • w.1) ∈ euc2ProdToEuc4 ''
                  (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
                ⟨(x, s • w.1), ⟨Metric.self_subset_cthickening A (interior_subset hx),
                  mem_closedBall_zero_iff.mpr (by
                    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
              refine ⟨fun hm => hm.elim (hNf_in_col _ hmem).1.2.1.2 fun hkb => ?_, (hNf_in_col _ hmem).1.2.1.1⟩
              change st.baseMap (euc2ProdToEuc4 (x, s • w.1)) ∈
                st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) at hkb
              rw [← hAfull_eq] at hkb
              rcases hkb with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hpe⟩
              have hze := hrinj (hNf_in_col _ hmem).2
                (Metric.self_subset_thickening hrinj0 _ (hAfull_eq ▸ ⟨(u', v'), ⟨hu', hv'⟩, rfl⟩)) hpe.symm
              have hve := congrArg (fun q => ‖(euc4ToEuc2Prod q).2‖) hze
              simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hve
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at hve
              linarith [mem_closedBall_zero_iff.mp hv'])
            (by
              obtain ⟨rm, hrm0, hD⟩ := hBaseCap x (by linarith) hx2 hx_nobB
              exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
                obtain ⟨D, h1, h2, h3⟩ := hD r₀ hr0 hrle
                exact ⟨D, h1, h2.mono_right (Set.union_subset_union_right _ hKbase_sub_st), fun _ hy => h3 _ hy⟩⟩)
          exact ⟨D, hDb, by rwa [hAfull_eq], hDsh⟩)
      exact ⟨f_b, hfb_c, fun p hp => (hfb_b p hp).trans (hW_bdry p hp), by rwa [hAfull_eq] at hfb_av,
        fun p hp => hfb_sh ⟨p, hp, rfl⟩⟩
    · -- Vacuous case `A = ∅`: `A_full ⊆ B_guard`, so `f` ALREADY avoids `K_base`!
      have hA_emp : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
      have hKbase_sub_Kg : K_base ⊆ st.baseMap '' (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2)) := by
        rintro _ ⟨_, hmem, rfl⟩
        rw [← hAfull_eq] at hmem
        rcases hmem with ⟨⟨u, v⟩, ⟨huF, hv⟩, rfl⟩
        have huG : u ∈ B_guard := hRim_guard ⟨huF, fun hm => by
          have hA_m : u ∈ A := hm
          rw [hA_emp] at hA_m; exact hA_m⟩
        exact ⟨_, ⟨(u, v), ⟨huG, hv⟩, rfl⟩, rfl⟩
      exact ⟨f, hf_cont, hf_bdry, hf_disj.union_right (hBg_disj_f_ext.mono_right hKbase_sub_Kg), hf_shell⟩
  obtain ⟨f_b, hfb_c, hfb_b, hfb_av, hfb_sh⟩ := hBaseCleared
  -- **Step 2: Sequentially clear all `g` punctured tori `st.torusMap j₂ '' modelPuncturedTorus4D`!**
  -- (Every torus avoids `K_bB` by `hTor_clear_bB` and `K_keep_nobB` by `hOpen_disj_nobB`!)
  have hTorLoop : ∀ k : ℕ, k ≤ g →
      ∃ fk : Euc 2 → M,
        ContinuousOn fk parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, fk p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (fk '' parabLens2D) (K_keep ∪ K_base ∪
          ⋃ (j₂ : Fin g) (_ : j₂.1 < k), st.torusMap j₂ '' modelPuncturedTorus4D) ∧
        (∀ p ∈ parabLens2D, fk p ∈ U_sh) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨f_b, hfb_c, hfb_b, ?_, hfb_sh⟩
      simpa using hfb_av
    | succ k ih =>
      intro hk_le
      obtain ⟨fk, hfk_c, hfk_b, hfk_av, hfk_sh⟩ := ih (Nat.le_of_succ_le hk_le)
      let j₂ : Fin g := ⟨k, hk_le⟩
      let K_prev : Set M := K_keep ∪ K_base ∪
        ⋃ (j₃ : Fin g) (_ : j₃.1 < k), st.torusMap j₃ '' modelPuncturedTorus4D
      have hKprev_cl : IsClosed K_prev :=
        (hKkeep_all_cl.union hKbase_cpt.isClosed).union <|
          isClosed_iUnion_of_finite fun j₃ => isClosed_iUnion_of_finite fun _ =>
            (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
              ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
      have hT_cpt : IsCompact (st.torusMap j₂ '' modelPuncturedTorus4D) :=
        s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))
      have hT_sub_st : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)
      have hfk_cpt : IsCompact (fk '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hfk_c
      have hSeam_in_base : ∀ (q : BoundaryS1 × BoundaryS1) (v : ClosedD2), q ∈ torusPuncturedBdry →
          st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) ∈ K_base := fun q v hq => by
        let α := (st.seamParam j₂).symm ⟨q, hq⟩
        have hsp : (st.seamParam j₂ α).1 = q := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
        have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, v), α.2⟩
        have hd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ =
            punctureRadius g := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
            norm_eq_one_of_boundaryS1, mul_one]
        have hgl' : st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • α.1, v.1)) =
            st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) :=
          hgl.trans (congrArg (fun p : BoundaryS1 × BoundaryS1 => st.torusMap j₂ (torusThickMap p.1.1 p.2.1 v.1)) hsp)
        rw [← hgl']
        exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
            ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩, v),
          punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, rfl⟩
      have hEx_ηQ : ∃ η_Q > 0, Disjoint (fk '' parabLens2D)
          (st.torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
              torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
            ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
              ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} ×ˢ Set.univ))) := by
        let Q_fn : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ := fun p =>
          ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2
        have hQ_cont : Continuous Q_fn :=
          ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))
        let h_map : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1
        have hm_c : Continuous h_map := s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd))
        let S_hitT : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
          {p | p.1 ∈ torusPunctured2D ∧ st.torusMap j₂ (h_map p) ∈ fk '' parabLens2D}
        have hdom_sub : torusPunctured2D ×ˢ (Set.univ : Set ClosedD2) ⊆ h_map ⁻¹' st.torusOpenDom j₂ :=
          fun p hp => st.torus_subset_dom j₂ ⟨p, ⟨hp.1, trivial⟩, rfl⟩
        have hSt_cpt : IsCompact S_hitT := by
          have hc_on : ContinuousOn (fun p => st.torusMap j₂ (h_map p))
              (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
            (st.contMDiffOn_torusMap j₂).continuousOn.comp hm_c.continuousOn hdom_sub
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
          have hP_cpt : IsCompact (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
            v0_isCompact_torusPunctured2D.prod isCompact_univ
          have hSeq : S_hitT = (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) ∩
              (fun p => st.torusMap j₂ (h_map p)) ⁻¹' (fk '' parabLens2D) := by
            ext p; simp [S_hitT]
          rw [hSeq]
          exact hP_cpt.of_isClosed_subset
            (hc_on.preimage_isClosed_of_isClosed hP_cpt.isClosed hfk_cpt.isClosed)
            Set.inter_subset_left
        by_cases hne : S_hitT.Nonempty
        · obtain ⟨p_m, hpm, hmin⟩ := hSt_cpt.exists_isMinOn hne hQ_cont.continuousOn
          have hgt : 1 / 16 < Q_fn p_m := lt_of_le_of_ne hpm.1 fun heq =>
            Set.disjoint_left.mp hfk_av hpm.2 (Or.inl (Or.inr (hSeam_in_base p_m.1 p_m.2 heq.symm)))
          refine ⟨(Q_fn p_m - 1 / 16) / 2, by linarith, Set.disjoint_left.mpr ?_⟩
          rintro _ hy ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, _⟩, rfl⟩, rfl⟩
          linarith [show Q_fn p_m ≤ Q_fn p from hmin ⟨hp1, hy⟩]
        · refine ⟨1 / 16, by norm_num, Set.disjoint_left.mpr ?_⟩
          rintro _ hy ⟨_, ⟨p, ⟨⟨hp1, _⟩, _⟩, rfl⟩, rfl⟩
          exact hne ⟨p, hp1, hy⟩
      obtain ⟨η_Q, hηQ0, hηQ_disj⟩ := hEx_ηQ
      let S_trim : Set (BoundaryS1 × BoundaryS1) :=
        {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
      have hStrim_cpt : IsCompact S_trim := v0_isCompact_torusPunctured2D.of_isClosed_subset
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
        (fun q h => show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
          linarith [show 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from h])
      let K_band : Set M := st.torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
          ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} ×ˢ Set.univ))
      have hKband_cpt : IsCompact K_band := by
        have hQb_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
            ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} :=
          v0_isCompact_torusPunctured2D.of_isClosed_subset
            (v0_isCompact_torusPunctured2D.isClosed.inter <| isClosed_le
              ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
              continuous_const)
            fun _ h => h.1
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        exact ((hQb_cpt.prod isCompact_univ).image (s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
          ((st.contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
            st.torus_subset_dom j₂ ⟨p, ⟨hp.1.1, trivial⟩, hpe⟩)
      obtain ⟨δ_q, hδq0, hδq⟩ := bdyV2_exists_pos_dist_compact_closed hfk_cpt hKband_cpt.isClosed hηQ_disj
      obtain ⟨B_t, surf_t, hst_cd, hst_tr⟩ := r2b_torus_local_transv_cover
        (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) hStrim_cpt
        (fun q hq => st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
          ⟨show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
            linarith [show 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from hq], trivial⟩, rfl⟩)
      have hΦ_disj_prev : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_prev :=
        (hΦ_disj_keep.union_right (hΦ_disj_st.mono_right hKbase_sub_st)).union_right
          (Set.disjoint_iUnion_right.mpr fun j₃ => Set.disjoint_iUnion_right.mpr fun _ =>
            hΦ_disj_st.mono_right (by rw [st.thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₃, hy⟩)))
      obtain ⟨W, _, U_f, _, _, hUf_open, hLens_Uf, hW_cd, hW_bdry, hW_prev, hW_sh, hW_tr, _, hW_c0⟩ :=
        bdyV2_resmooth_transv_miss_curves hr hc hL hcL hη_lip hKprev_cl hρc0 hρc1
          hΦ_sm hΦ_inj hΦ_bij hΦ_disj_prev hΦ_shell hfk_c hfk_b hfk_av hfk_sh
          (half_pos hδq0) hT_cpt.isClosed
          (fun p _ hm ht => Set.disjoint_left.mp hΦ_disj_st ⟨_, hm, rfl⟩ (hT_sub_st ht))
          (fun z hz ht => Set.disjoint_left.mp hΦ_disj_st ⟨z, hz, rfl⟩ (hT_sub_st ht))
          hst_cd (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
          (fun c => c.elim0) (fun c => c.elim0) (fun c => c.elim0)
      have hW_disj_band : Disjoint (W.wCore '' parabLens2D) K_band := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
        linarith [dist_comm (W.wCore p) (fk p), hW_c0 p hp, hδq (fk p) ⟨p, hp, rfl⟩ (W.wCore p) hy]
      obtain ⟨r_G, hrG0, hrG_dom, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
        (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
        (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
      let K_bdryW : Set M := W.wCore '' parabLensBdry2D
      have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
        have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
      have hKbdryW_cpt : IsCompact K_bdryW :=
        (isCompact_parabLens2D.of_isClosed_subset
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
            (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
              (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
                (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
          hBdry2D_sub).image_of_continuousOn
          ((hW_cd.continuousOn.mono hLens_Uf).mono hBdry2D_sub)
      let S_half : Set (BoundaryS1 × BoundaryS1) :=
        {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
      have hShalf_cpt : IsCompact S_half := v0_isCompact_torusPunctured2D.of_isClosed_subset
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
        (fun q h => show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
          linarith [show 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from h])
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      let M_half : Set Euc4 :=
        (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
          (S_half ×ˢ Set.univ)
      have hMhalf_cpt : IsCompact M_half :=
        (hShalf_cpt.prod isCompact_univ).image (s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))
      let U_tc : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_sh ∩ K_prevᶜ ∩ K_bdryWᶜ)
      obtain ⟨r_tc, hrtc0, hrtc_sub⟩ := hMhalf_cpt.exists_thickening_subset_open
        ((st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂)
          ((hUsh_open.inter hKprev_cl.isOpen_compl).inter hKbdryW_cpt.isClosed.isOpen_compl))
        (by
          rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
          have hQgt : 1 / 16 < ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := by
            linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]
          have hmod : torusThickMap q.1.1 q.2.1 v.1 ∈ modelPuncturedTorus4D := ⟨(q, v), ⟨hQgt.le, trivial⟩, rfl⟩
          have hth := hT_sub_st ⟨_, hmod, rfl⟩
          refine ⟨st.torus_subset_dom j₂ hmod, ⟨⟨hSt_shell _ hth, fun hm => ?_⟩, ?_⟩⟩
          · rcases hm with ((hkn | hkb) | hkb_base) | ho
            · exact Set.disjoint_left.mp hOpen_disj_nobB ⟨hth, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ hkn
            · exact Set.disjoint_left.mp (hTor_clear_bB j₂) ⟨_, hmod, rfl⟩ hkb
            · exact bdyV2_stage_torusPt_not_base st j₂ hQgt v hkb_base
            · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hlt, hmt⟩
              exact Set.disjoint_left.mp (st.torus_pw_disjoint (show j₂ ≠ j₃ from fun h => by
                subst h; exact Nat.lt_irrefl _ hlt)) ⟨_, hmod, rfl⟩ hmt
          · rintro ⟨p, hp, hpe⟩; rw [hW_bdry p hp] at hpe
            exact Set.disjoint_left.mp hΦ_disj_st
              ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩ (hpe ▸ hth))
      let ε : ℝ := min (1 / 4 : ℝ) (min (r_G / 4) (r_tc / 4))
      have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      have htor_v : ∀ (q : BoundaryS1 × BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
          ∃ v0 : ClosedD2, dist (torusThickMap q.1.1 q.2.1 v) (torusThickMap q.1.1 q.2.1 v0.1) ≤ ε := by
        intro q v hv
        by_cases h1 : ‖v‖ ≤ 1
        · exact ⟨⟨v, mem_closedBall_zero_iff.mpr h1⟩, by simp; linarith⟩
        · push Not at h1
          let v0 : ClosedD2 := ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])⟩
          have hvn : ‖v - v0.1‖ = ‖v‖ - 1 := by
            have : v - v0.1 = (‖v‖ - 1) • v0.1 := by
              dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
              show ‖v0.1‖ = 1 by dsimp only [v0]; rw [norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)], mul_one]
          refine ⟨v0, ?_⟩
          unfold torusThickMap
          refine (s24c_euc2Prod_dist_le _ _ _ _).trans ?_
          have h0 : dist ((1 + (1 / 4 : ℝ) * v 0) • q.1.1) ((1 + (1 / 4 : ℝ) * v0.1 0) • q.1.1) ≤
              (1 / 4 : ℝ) * ‖v - v0.1‖ := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
              show (1 + (1 / 4 : ℝ) * v 0) - (1 + (1 / 4 : ℝ) * v0.1 0) = (1 / 4) * (v - v0.1) 0 by simp; ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 0; nlinarith
          have h1' : dist ((1 + (1 / 4 : ℝ) * v 1) • q.2.1) ((1 + (1 / 4 : ℝ) * v0.1 1) • q.2.1) ≤
              (1 / 4 : ℝ) * ‖v - v0.1‖ := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
              show (1 + (1 / 4 : ℝ) * v 1) - (1 + (1 / 4 : ℝ) * v0.1 1) = (1 / 4) * (v - v0.1) 1 by simp; ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 1; nlinarith
          linarith [hvn]
      have hFull_in_rG : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
          Metric.thickening r_G modelPuncturedTorus4D := by
        rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        obtain ⟨v0, hdv⟩ := htor_v q v (mem_closedBall_zero_iff.mp hv)
        exact Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v0), ⟨hq, trivial⟩, rfl⟩,
          hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_left (r_G / 4) (r_tc / 4))])⟩
      have hNt_in_tc : ∀ z ∈ (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)), z ∈ U_tc := by
        rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        obtain ⟨v0, hdv⟩ := htor_v q v (mem_closedBall_zero_iff.mp hv)
        exact hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v0), ⟨hq, trivial⟩, rfl⟩,
          hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_right (r_G / 4) (r_tc / 4))])⟩)
      obtain ⟨fk1, _, _, _, _, hfk1_c, hfk1_b, hfk1_av, hfk1_sh, _⟩ :=
        s32c_trimmed_torus_pushdown_keep_closed
          (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂)
          hηQ0 hε0 hε1 (hFull_in_rG.trans hrG_dom) (hrG_inj.mono hFull_in_rG)
          hUf_open hLens_Uf hW_cd hW_prev (U_shell := U_sh)
          (fun y hy => by rcases hy with ⟨p, hp, rfl⟩; exact hW_sh p hp)
          (Set.disjoint_left.mpr fun y hy hm => by
            rcases hy with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.1.2 hm)
          (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.1.1)
          (Set.disjoint_left.mpr fun y hy hm => by
            rcases hm with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.2 hy)
          (fun p hp θ φ v hmem hlt heq => Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
            ⟨_, ⟨((θ, φ), v), ⟨⟨hmem, hlt.le⟩, trivial⟩, rfl⟩, heq.symm⟩)
          (fun p hp θ φ hmem heq => by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
              ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨⟨hmem, hle⟩, trivial⟩, rfl⟩, heq.symm⟩)
          (fun p hp θ φ hmem heq => by
            have hge : 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
              by_contra hlt; push Not at hlt
              exact Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
                ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨⟨hmem, hlt.le⟩, trivial⟩, rfl⟩, heq.symm⟩
            exact hst_tr W.wCore p (hW_tr p hp ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hmem, trivial⟩, rfl⟩, heq.symm⟩) θ φ hge)
          isClosed_empty (fun _ _ _ _ _ _ h => h)
          (fun θ φ hQgt => bdyV2_lift_stage_torus_cap_radius st j₂ hε0
            (K_bad := K_prev ∪ st.torusMap j₂ '' modelPuncturedTorus4D) (U_shell := U_sh)
            (fun s hs1 hs2 w => (hNt_in_tc _ ⟨((θ, φ), s • w.1),
              ⟨show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
              mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩).1)
            (fun s hs1 hs2 w => by
              have hmem : torusThickMap θ.1 φ.1 (s • w.1) ∈
                  (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
                    (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
                ⟨((θ, φ), s • w.1),
                  ⟨show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
                  mem_closedBall_zero_iff.mpr (by
                    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
              refine ⟨fun hm => hm.elim (hNt_in_tc _ hmem).2.1.2 fun hmt => ?_, (hNt_in_tc _ hmem).2.1.1⟩
              rcases hmt with ⟨_, ⟨⟨q', v'⟩, ⟨hq', _⟩, rfl⟩, hpe⟩
              have hze := hrG_inj (hFull_in_rG ⟨((θ, φ), s • w.1),
                ⟨show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
                mem_closedBall_zero_iff.mpr (by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩)
                (Metric.self_subset_thickening hrG0 _ ⟨(q', v'), ⟨hq', trivial⟩, rfl⟩) hpe.symm
              have hsw_gt : ∀ i : Fin 2, -4 < (s • w.1) i := fun i => by
                have h1 : |(s • w.1) i| ≤ s := by
                  have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) i
                  rwa [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at this
                linarith [(abs_le.mp h1).1]
              have hv'_gt : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := s • w.1) (hsw_gt 0) (hsw_gt 1)
              have hu2 := r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (v := v'.1) (hv'_gt 0) (hv'_gt 1)
              have hve : s • w.1 = v'.1 := hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1)
              have hns := congrArg norm hve
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at hns
              linarith [mem_closedBall_zero_iff.mp v'.2])
            (by
              obtain ⟨rm, hrm0, hD⟩ := hTorCap j₂ θ φ
                (show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith)
              exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
                obtain ⟨D, h1, h2, h3⟩ := hD r₀ hr0 hrle
                refine ⟨D, h1, h2.mono_right ?_, fun _ hy => h3 _ hy⟩
                rintro y (((hkk | hkb) | ho) | ht)
                · exact Or.inl hkk
                · exact Or.inr (hKbase_sub_st hkb)
                · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨_, hmt⟩
                  right; rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, hmt⟩)
                · exact Or.inr (hT_sub_st ht)⟩))
      refine ⟨fk1, hfk1_c, fun p hp => (hfk1_b p hp).trans (hW_bdry p hp),
        hfk1_av.mono_right ?_, fun p hp => hfk1_sh ⟨p, hp, rfl⟩⟩
      rintro y ((hkk | hkb) | ho)
      · exact Or.inl (Or.inl (Or.inl hkk))
      · exact Or.inl (Or.inl (Or.inr hkb))
      · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hlt, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨hlt', hmt⟩⟩))
        · have : j₃ = j₂ := Fin.ext heq; subst this; exact Or.inr hmt
  obtain ⟨f', hf'_c, hf'_b, hf'_av, hf'_sh⟩ := hTorLoop g le_rfl
  refine ⟨f', hf'_c, hf'_b, hf'_av.mono_right ?_, hf'_sh⟩
  rintro y (hkk | hst)
  · exact Or.inl (Or.inl hkk)
  · rw [st.thickening_eq] at hst
    rcases hst with hkb | htu
    · exact Or.inl (Or.inr hkb)
    · rcases Set.mem_iUnion.mp htu with ⟨j₂, hmt⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨j₂.2, hmt⟩⟩)

end Pass2AV3BPushdown

/-! ## Section 3: Clean-Trimmed Base Hit Data & Base Collar Pushout Helper (`V3B`) -/

section V3BBaseHitAndCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swV3BSub32_rad_smul_eq_projS1 (c : ℝ) {v : Euc 2} (hv : v ≠ 0) :
    (c / ‖v‖) • v = c • (r2bProjS1 v).1 := by
  have hproj : (r2bProjS1 v : Euc 2) = ‖v‖⁻¹ • v := by unfold r2bProjS1; rw [dite_eq_right hv]
  rw [hproj, smul_smul, div_eq_mul_inv]

private lemma swV3BSub32_isCompact_r2bUnitSqBdry : IsCompact r2bUnitSqBdry :=
  (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset
    (isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const) fun u hu => by
      have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
      have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), norm_nonneg u]

private lemma swV3BSub32_r2bUnitSqBdry_nonempty : r2bUnitSqBdry.Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by change max |(1 : ℝ)| |(0 : ℝ)| = 1; norm_num⟩

private lemma swV3BSub32_r2bUnitSq_norm_le_two {u : Euc 2} (hu : u ∈ r2bUnitSq) : ‖u‖ ≤ 2 := by
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1), hu.1, hu.2, norm_nonneg u]

/-- **`ε`-Independent Clean Base Hit Local Data (`swV3BSub32_base_hit_local_data_clean`)**:
Like `Sub32Asm_04B2B.sub32Asm_base_hit_local_data`, additionally shrinking `δ_x` so that
`Metric.closedBall x_hit δ_x ⊆ A_clean` for any closed subset `A_clean ⊆ A_base` containing `x_hit`
in its interior! -/
lemma swV3BSub32_base_hit_local_data_clean
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_rim : ℝ} (hηr0 : 0 < η_rim)
    {A_clean : Set (Euc 2)}
    {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    {f_sh : Euc 2 → M} (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    {p_hit x_hit : Euc 2} (hp_mem : p_hit ∈ parabLens2D)
    (hx_in_intClean : x_hit ∈ interior A_clean)
    (hx_lt1 : ‖x_hit‖ < 1 - η_rim / 2)
    (hx_lt2 : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖x_hit - punctureCenter st.toThickened.genus j₂‖)
    (hhit : f_sh p_hit = st.baseMap (euc2ProdToEuc4 (x_hit, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u => st.baseMap (euc2ProdToEuc4 (u, 0))) f_sh x_hit p_hit) :
    let g := st.toThickened.genus
    ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧ Metric.closedBall x_hit δ_x ⊆ A_clean ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2)))
        (⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        euc2ProdToEuc4 (a_loc h, b_loc h) ∈ st.baseOpenDom ∧
        st.baseMap (euc2ProdToEuc4 (a_loc h, b_loc h)) = f_sh (p_hit + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball x_hit δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball x_hit δ_x))) := by
  classical
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  obtain ⟨r_cl, hrcl0, hrcl_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x_hit hx_in_intClean
  let K_tor : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let Fib0 : Set Euc4 := euc2ProdToEuc4 '' (({x_hit} : Set (Euc 2)) ×ˢ ClosedD2)
  have hFib0_cpt : IsCompact Fib0 :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hFib0_sub : Fib0 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' K_torᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu_eq : u = x_hit := Set.mem_singleton_iff.mp hu
    rw [hu_eq]
    let p : StandardHandle := (⟨x_hit, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := fun j₂ => (hx_lt2 j₂).le
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, fun hm => ?_⟩
    rcases Set.mem_iUnion.mp hm with ⟨j₂, htor⟩
    have hsm : st.baseMap (handleToEuc4 p) ∈ st.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
      rw [← st.base_inter_torus j₂]; exact ⟨⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩, htor⟩
    rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
    have hEq := st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hgp j₂ hqs, rfl⟩ ⟨p, hp_pb, rfl⟩ hqe
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hq_eq : ‖q.1.1 - punctureCenter g j₂‖ = punctureRadius g := hqs
    rw [h1] at hq_eq; linarith [hx_lt2 j₂]
  obtain ⟨r_sep, hrsep0, hrsep_sub⟩ := hFib0_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtor_cl.isOpen_compl)
    hFib0_sub
  let δ_x : ℝ := min (r_cl / 2) (r_sep / 2)
  have hδx0 : 0 < δ_x := lt_min (half_pos hrcl0) (half_pos hrsep0)
  have hCB_sub : Metric.closedBall x_hit δ_x ⊆ A_clean := fun u hu =>
    interior_subset (hrcl_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      ((min_le_left _ _).trans_lt (half_lt_self hrcl0)))))
  have hCB_disj_tor : Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x_hit δ_x ×ˢ ClosedD2))) K_tor := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hm
    have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (x_hit, v)) < r_sep := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (x_hit, v) = euc2ProdToEuc4 (u - x_hit, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))‖ ^ 2 = ‖u - x_hit‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hle : ‖u - x_hit‖ ≤ δ_x := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hne : ‖euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))‖ = ‖u - x_hit‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - x_hit, (0 : Euc 2))), norm_nonneg (u - x_hit)]
      rw [hne]; exact lt_of_le_of_lt hle ((min_le_right _ _).trans_lt (half_lt_self hrsep0))
    exact (hrsep_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(x_hit, v), ⟨rfl, hv⟩, rfl⟩, hdist⟩)).2 hm
  have hz₀_mem : euc2ProdToEuc4 (x_hit, 0) ∈ st.baseOpenDom :=
    st.base_subset_dom ⟨(⟨x_hit, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
      fun j₂ => (hx_lt2 j₂).le, rfl⟩
  obtain ⟨a_loc, b_loc, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hloc⟩ :=
    sub32Asm_transverse_local_pullback_4d st.isOpen_baseOpenDom hz₀_mem st.contMDiffOn_baseMap
      (st.bij_fderiv_baseMap _ hz₀_mem) hUf_open (hLens_Uf hp_mem) hf_cd hhit htr
  obtain ⟨r_tay0, sgn, hrt0, hrt_dom, hPull⟩ :=
    bdyV2_transverse_pullback_hit_homotopy (M := Euc 2 × BoundaryS1) (fun u z => (u, z)) hδx0
      continuous_id.continuousOn hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
  obtain ⟨r_half, hrh0, hrh_sub⟩ := Metric.mem_nhds_iff.mp
    ((hb_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [hb0]; exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))
  let r_tay : ℝ := min r_tay0 (r_half / 4)
  have hrt_pos : 0 < r_tay := lt_min hrt0 (by positivity)
  have hrt_dom' : 2 * r_tay < r_dom := by linarith [min_le_left r_tay0 (r_half / 4)]
  refine ⟨δ_x, a_loc, b_loc, r_dom, r_tay, sgn, hδx0, hCB_sub, hCB_disj_tor, hrt_pos, hrt_dom', hloc,
    fun r_sq hr0 hrle => ?_⟩
  obtain ⟨ha_in, hb_ne, PH_abs, hPH0, hPH1, hPH_sub⟩ := hPull r_sq hr0 (hrle.trans (min_le_left _ _))
  have hnorm_half : ∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2 := fun u hu => by
    have hru : r_sq • u ∈ Metric.ball (0 : Euc 2) r_half := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have h2 := swV3BSub32_r2bUnitSq_norm_le_two hu
      nlinarith [hrle.trans (min_le_right r_tay0 (r_half / 4))]
    exact (mem_ball_zero_iff.mp (hrh_sub hru)).le
  have hsmul_c : ContinuousOn (fun u : Euc 2 => r_sq • u) r2bUnitSqBdry :=
    (continuous_id.const_smul r_sq).continuousOn
  have hbn_cont : ContinuousOn (fun u : Euc 2 => ‖b_loc (r_sq • u)‖) r2bUnitSqBdry :=
    (ContinuousOn.comp (g := b_loc) (f := fun u : Euc 2 => r_sq • u) hb_c hsmul_c fun u hu => by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have h2 := swV3BSub32_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu)
      nlinarith [hrle.trans (min_le_left r_tay0 (r_half / 4))]).norm
  obtain ⟨u_m, hum, hmin⟩ := swV3BSub32_isCompact_r2bUnitSqBdry.exists_isMinOn
    swV3BSub32_r2bUnitSqBdry_nonempty hbn_cont
  have hum_ne : u_m ≠ 0 := fun h0 => by
    have : max |(u_m : Euc 2) 0| |(u_m : Euc 2) 1| = 1 := hum
    rw [h0] at this; norm_num at this
  have hcm0 : 0 < ‖b_loc (r_sq • u_m)‖ := norm_pos_iff.mpr (hb_ne u_m (r2bUnitSqBdry_subset hum) hum_ne)
  exact ⟨ha_in, hnorm_half, ⟨‖b_loc (r_sq • u_m)‖, hcm0, fun u hu => hmin hu⟩,
    ⟨PH_abs, hPH0, hPH1, fun p => by
      rcases hPH_sub ⟨p, rfl⟩ with ⟨q, hq, hqe⟩
      rw [← hqe]; exact hq.1⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Per-Stage `V3B` Base Collar Pushout Helper (`swV3BSub32_base_collar_params_v3b`)**:
Upgrades `Sub32Asm_04B2A.sub32Asm_base_collar_params` to any compact trimmed base
`(A_clean, B_guard_ext)` with `A_clean ⊆ A_base`, `A_full \ A_clean ⊆ B_guard_ext`,
`f_sh '' parabLens2D` disjoint from `st.baseMap '' (B_guard_ext ×ˢ ClosedD2)`, and
`st.baseMap '' (A_clean ×ˢ ClosedD2)` disjoint from `K_bB` (handling both `A_clean.Nonempty`
and vacuous `A_clean = ∅`)! -/
theorem swV3BSub32_base_collar_params_v3b
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_rim : ℝ} (hηr0 : 0 < η_rim)
    {A_clean B_guard_ext : Set (Euc 2)}
    (hA_cpt : IsCompact A_clean) (hBg_cpt : IsCompact B_guard_ext)
    (hA_sub_base : A_clean ⊆
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖})
    (hBg_sub_full : B_guard_ext ⊆
      {u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖})
    (hRim_guard :
      {u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} \
        A_clean ⊆ B_guard_ext)
    {U_sep U_sh K_avoid K_bB K_bad_box : Set M}
    (hUsep_open : IsOpen U_sep) (hSt_sep : st.toThickened.thickening ⊆ U_sep)
    (hUsh_open : IsOpen U_sh) (hSt_sh : st.toThickened.thickening ⊆ U_sh)
    (hKav_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hKbad_cl : IsClosed K_bad_box)
    (hOpen_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hA_nobB : ∀ u ∈ A_clean, ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    {f_sh : Euc 2 → M} (hf_cont : ContinuousOn f_sh parabLens2D)
    (hf_guard : Disjoint (f_sh '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' (B_guard_ext ×ˢ ClosedD2))))
    {F_out : Set (Euc 2)} (hFout_cpt : IsCompact F_out) (hFout_sub : F_out ⊆ parabLens2D)
    (hFout_noBaseCore : ∀ q ∈ F_out, ∀ u ∈ A_clean, f_sh q ≠ st.baseMap (euc2ProdToEuc4 (u, 0)))
    (hBad_disj_ann : ∀ r₀ : ℝ, 0 < r₀ →
      Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
        (A_clean ×ˢ {v : Euc 2 | r₀ ≤ ‖v‖ ∧ ‖v‖ ≤ 1}))) K_bad_box)
    {M_b : ℕ} (x_hit : Fin M_b → Euc 2) (δ_x c_min : Fin M_b → ℝ)
    (hδx0 : ∀ i, 0 < δ_x i) (hcmin0 : ∀ i, 0 < c_min i)
    (hHit_in_A : ∀ i, Metric.closedBall (x_hit i) (δ_x i) ⊆ A_clean)
    (hHit_disj_tor : ∀ i, Disjoint
      (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (x_hit i) (δ_x i) ×ˢ ClosedD2)))
      (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D)) :
    let g := st.toThickened.genus
    ∃ (r_lo δ_u ε : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ c_min i) ∧
      0 < δ_u ∧ 0 < ε ∧ ε < 1 / 4 ∧
      let B_box : Set Euc4 :=
        euc2ProdToEuc4 '' (Metric.cthickening δ_u A_clean ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := st.baseMap '' B_box
      S_box ⊆ U_sep ∧ S_box ⊆ U_sh ∧
      Disjoint S_box (K_avoid ∪ K_bB) ∧ Disjoint S_box K_bad_box ∧
      (∀ x ∉ S_box, P x = x) ∧
      (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ u ∈ A_clean, ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (st.baseMap (euc2ProdToEuc4 (u, v))) = st.baseMap (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_sh q) ∉ st.baseMap '' (handleToEuc4 '' puncturedDiscBase g st.genus_pos)) ∧
      (∀ i : Fin M_b, ∀ u ∈ Metric.closedBall (x_hit i) (δ_x i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sep ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sh ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (K_avoid ∪ K_bB) ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ st.toThickened.thickening) := by
  classical
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hA_sub_full : A_clean ⊆ A_full := fun u hu => ⟨by linarith [(hA_sub_base hu).1], (hA_sub_base hu).2⟩
  let c_cap : ℝ := (insert (1 / 4 : ℝ) (Finset.univ.image c_min)).min' (Finset.insert_nonempty _ _)
  have hccap0 : 0 < c_cap := by
    dsimp only [c_cap]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩; exact hcmin0 i
  by_cases hA_ne : A_clean.Nonempty
  · have hAfull_cpt : IsCompact A_full := by
      have hcl : IsClosed A_full := by
        have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
            ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
        rw [this]
        exact (isClosed_le continuous_norm continuous_const).inter <|
          isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1
    have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rw [← hAfull_eq]; exact (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hFout_img_cpt : IsCompact (f_sh '' F_out) := hFout_cpt.image_of_continuousOn (hf_cont.mono hFout_sub)
    have hf_img_cpt : IsCompact (f_sh '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
    let Core0 : Set Euc4 := euc2ProdToEuc4 '' (A_clean ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))
    have hCore0_cpt : IsCompact Core0 :=
      (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hCore0_sub : Core0 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (f_sh '' F_out)ᶜ := by
      rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
      refine ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩), ?_⟩
      rintro ⟨q, hq, hEq⟩; exact hFout_noBaseCore q hq u hu hEq
    obtain ⟨r_core, hrcore0, hrcore_sub⟩ := hCore0_cpt.exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        hFout_img_cpt.isClosed.isOpen_compl) hCore0_sub
    let r_lo : ℝ := min (r_core / 2) (min (1 / 4) c_cap)
    have hrlo0 : 0 < r_lo := lt_min (half_pos hrcore0) (lt_min (by norm_num) hccap0)
    have hrlo_half : r_lo < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    have hrlo_le_cmin : ∀ i : Fin M_b, r_lo ≤ c_min i := fun i =>
      (min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
    have hFout_noLo : ∀ q ∈ F_out, f_sh q ∉ st.baseMap '' (euc2ProdToEuc4 '' (A_clean ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
      intro q hq ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, 0)) < r_core := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have hnv : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := by
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v)), norm_nonneg v]
        rw [hnv]; exact lt_of_lt_of_le hv ((min_le_left _ _).trans (half_lt_self hrcore0).le)
      exact (hrcore_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, hdist⟩)).2 ⟨q, hq, hEq.symm⟩
    obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
      st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
      st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
    let Ann0 : Set Euc4 := euc2ProdToEuc4 '' (A_clean ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1})
    have hAnn0_cpt : IsCompact Ann0 :=
      (hA_cpt.prod ((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ h => mem_closedBall_zero_iff.mpr h.2)).image euc2ProdToEuc4CLM.continuous
    let U_ann : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sep ∩ U_sh ∩ (K_avoid ∪ K_bB)ᶜ ∩ K_bad_boxᶜ)
    have hUann_open : IsOpen U_ann :=
      st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        (((hUsep_open.inter hUsh_open).inter (hKav_cl.union hKbB_cl).isOpen_compl).inter hKbad_cl.isOpen_compl)
    obtain ⟨r_ann, hrann0, hrann_sub⟩ := hAnn0_cpt.exists_thickening_subset_open hUann_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv2⟩)
      have hp_pb : p ∈ puncturedDiscBase g hgp := (hA_sub_base hu).2
      have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
      refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨⟨hSt_sep hth, hSt_sh hth⟩, ?_⟩,
        Set.disjoint_left.mp (hBad_disj_ann (r_lo / 2) (half_pos hrlo0)) ⟨_, ⟨(u, v), ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩⟩⟩
      rintro (hav | hkb)
      · exact Set.disjoint_left.mp hOpen_disj_av
          ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [(hA_sub_base hu).1])⟩ hav
      · exact hA_nobB u hu ⟨v, mem_closedBall_zero_iff.mpr hv2⟩ hkb)
    let BgD : Set Euc4 := euc2ProdToEuc4 '' (B_guard_ext ×ˢ ClosedD2)
    have hBgD_cpt : IsCompact BgD :=
      (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r_bg, hrbg0, hrbg_sub⟩ := hBgD_cpt.exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        hf_img_cpt.isClosed.isOpen_compl)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, v), ⟨hBg_sub_full hu, hv⟩, rfl⟩),
            fun hm => Set.disjoint_left.mp hf_guard hm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩)
    let K_tor_all : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D
    have hKtor_cl : IsClosed K_tor_all := isClosed_iUnion_of_finite fun j₂ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
    let HitD : Set Euc4 := euc2ProdToEuc4 '' ((⋃ i : Fin M_b, Metric.closedBall (x_hit i) (δ_x i)) ×ˢ ClosedD2)
    have hHitD_cpt : IsCompact HitD :=
      ((isCompact_iUnion fun i => isCompact_closedBall (x_hit i) (δ_x i)).prod
        (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    let U_hit : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sep ∩ U_sh ∩ (K_avoid ∪ K_bB)ᶜ ∩ K_tor_allᶜ)
    have hUhit_open : IsOpen U_hit :=
      st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        (((hUsep_open.inter hUsh_open).inter (hKav_cl.union hKbB_cl).isOpen_compl).inter hKtor_cl.isOpen_compl)
    obtain ⟨r_hit, hrhit0, hrhit_sub⟩ := hHitD_cpt.exists_thickening_subset_open hUhit_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
      have huA : u ∈ A_clean := hHit_in_A i hui
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full huA).1⟩, ⟨v, hv⟩)
      have hp_pb : p ∈ puncturedDiscBase g hgp := (hA_sub_base huA).2
      have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
      refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨⟨hSt_sep hth, hSt_sh hth⟩, ?_⟩,
        Set.disjoint_left.mp (hHit_disj_tor i) ⟨_, ⟨(u, v), ⟨hui, hv⟩, rfl⟩, rfl⟩⟩⟩
      rintro (hav | hkb)
      · exact Set.disjoint_left.mp hOpen_disj_av
          ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [(hA_sub_base huA).1])⟩ hav
      · exact hA_nobB u huA ⟨v, hv⟩ hkb)
    let δ_u : ℝ := min (r_inj / 4) (r_ann / 4)
    let ε : ℝ := min (1 / 8) (min (r_inj / 8) (min (r_ann / 8) (min (r_bg / 4) (r_hit / 4))))
    have hδu0 : 0 < δ_u := lt_min (by positivity) (by positivity)
    have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
    have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hδu_ri : δ_u ≤ r_inj / 4 := min_le_left _ _
    have hδu_ra : δ_u ≤ r_ann / 4 := min_le_right _ _
    have hε_ri : ε ≤ r_inj / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_ra : ε ≤ r_ann / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_rbg : ε ≤ r_bg / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_rh : ε ≤ r_hit / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hcth_dist : ∀ u ∈ Metric.cthickening δ_u A_clean, ∃ a ∈ A_clean, dist u a ≤ δ_u := fun u hu => by
      obtain ⟨a, ha, hae⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
      exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
    have hBig_in_rinj : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_clean) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
      · obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist u v hε0 (mem_closedBall_zero_iff.mp hv)
        exact Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
          hvv.trans_lt (by linarith)⟩
      · obtain ⟨a, ha, hua⟩ := hcth_dist u hu
        obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist a v hε0 (mem_closedBall_zero_iff.mp hv)
        have hdu : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) ≤ δ_u := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (u - a, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - a, (0 : Euc 2))‖ ^ 2 = ‖u - a‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          have : ‖u - a‖ ≤ δ_u := by simpa [dist_eq_norm] using hua
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u - a, (0 : Euc 2))), norm_nonneg (u - a)]
        exact Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(a, v0), ⟨hA_sub_full ha, hv0⟩, rfl⟩,
          ((dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (add_le_add hdu hvv)).trans_lt (by linarith)⟩
    have hNf_sub_big : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_clean ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_clean) ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩
    let B_box : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A_clean ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
    have hB_in_Uann : B_box ⊆ U_ann := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
      obtain ⟨a, ha, hua⟩ := hcth_dist u hu
      have hdu : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) ≤ δ_u := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (u - a, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u - a, (0 : Euc 2))‖ ^ 2 = ‖u - a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have : ‖u - a‖ ≤ δ_u := by simpa [dist_eq_norm] using hua
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - a, (0 : Euc 2))), norm_nonneg (u - a)]
      have hex_v1 : ∃ v1 : Euc 2, (r_lo / 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 1) ∧
          dist (euc2ProdToEuc4 (a, v)) (euc2ProdToEuc4 (a, v1)) ≤ 2 * ε := by
        by_cases h1 : ‖v‖ ≤ 1
        · exact ⟨v, ⟨hv1, h1⟩, by simp; linarith⟩
        · push Not at h1
          let v1 : Euc 2 := ‖v‖⁻¹ • v
          have hnv1 : ‖v1‖ = 1 := by
            dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
          refine ⟨v1, ⟨by linarith, hnv1.le⟩, ?_⟩
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (a, v) - euc2ProdToEuc4 (a, v1) = euc2ProdToEuc4 (0, v - v1) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v - v1)‖ ^ 2 = ‖v - v1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          have hvn : ‖v - v1‖ = ‖v‖ - 1 := by
            have : v - v1 = (‖v‖ - 1) • v1 := by
              dsimp only [v1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg (by linarith), hnv1, mul_one]
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v - v1)), norm_nonneg (v - v1)]
      obtain ⟨v1, hv1_ann, hvv1⟩ := hex_v1
      exact hrann_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v1), ⟨ha, hv1_ann⟩, rfl⟩,
        ((dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (add_le_add hdu hvv1)).trans_lt (by linarith)⟩)
    obtain ⟨P, hP_out, hP_rad, hP_box, hP_clr⟩ := r2b_chart_radial_pushout_box
      st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap
      hA_cpt hA_ne hδu0 hrlo0 (by linarith) hε0
      (hNf_sub_big.trans (hBig_in_rinj.trans hrinj_dom))
      (hrinj.mono (hNf_sub_big.trans hBig_in_rinj))
    have hf_guard_ext : Disjoint (f_sh '' parabLens2D)
        (st.baseMap '' (euc2ProdToEuc4 '' (B_guard_ext ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v0, hv0, hvv⟩ := sub32Asm_euc4_proj_v_dist u v hε0 (mem_closedBall_zero_iff.mp hv)
      exact (hrbg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
        hvv.trans_lt (by linarith)⟩)).2 hy
    refine ⟨r_lo, δ_u, ε, P, hrlo0, hrlo_half, hrlo_le_cmin, hδu0, hε0, hε_lt,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hB_in_Uann hz).2.1.1.1,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hB_in_Uann hz).2.1.1.2,
      Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hB_in_Uann hz).2.1.2,
      Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hB_in_Uann hz).2.2,
      hP_out,
      fun _ ⟨z, hz, hEq⟩ => by
        subst hEq; obtain ⟨t, _, htz, hPz⟩ := hP_box z hz; rw [hPz]; exact ⟨_, htz, rfl⟩,
      hP_rad, fun q hq hmem => ?_, fun i u hu s hs1 hs2 w => ?_⟩
    · rw [← hAfull_eq] at hmem
      rcases hmem with ⟨_, ⟨⟨u', v'⟩, ⟨hu'F, hv'⟩, rfl⟩, hpe⟩
      by_cases hu'A : u' ∈ A_clean
      · exact hP_clr (f_sh q) (hFout_noLo q hq) ⟨_, ⟨(u', v'), ⟨hu'A, hv'⟩, rfl⟩, hpe⟩
      · have hu'G : u' ∈ B_guard_ext := hRim_guard ⟨hu'F, hu'A⟩
        by_cases hB : f_sh q ∈ st.baseMap '' B_box
        · rcases hB with ⟨z, hz, hfqz⟩
          obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
          have hB_sub_big : B_box ⊆ euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_clean) ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) := by
            rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
          have hze := hrinj (hBig_in_rinj (hB_sub_big htz))
            (hBig_in_rinj ⟨(u', v'), ⟨Or.inl hu'F, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩)
            (hPz.symm.trans ((congrArg P hfqz).trans hpe.symm))
          have hu_eq : (euc4ToEuc2Prod z).1 = u' := by
            simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hze
          rcases hz with ⟨⟨u, v⟩, ⟨_, _, hv2⟩, rfl⟩
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hu_eq; subst hu_eq
          exact Set.disjoint_left.mp hf_guard_ext ⟨q, hFout_sub hq, rfl⟩
            ⟨_, ⟨(u, v), ⟨hu'G, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, hfqz⟩
        · rw [hP_out _ hB] at hpe
          exact Set.disjoint_left.mp hf_guard_ext ⟨q, hFout_sub hq, rfl⟩
            ⟨_, ⟨(u', v'), ⟨hu'G, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩, hpe⟩
    · have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hdist_v : dist (euc2ProdToEuc4 (u, s • w.1)) (euc2ProdToEuc4 (u, w.1)) < r_hit := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, s • w.1) - euc2ProdToEuc4 (u, w.1) = euc2ProdToEuc4 (0, (s - 1) • w.1) := by
          ext k; fin_cases k <;> simp [euc2ProdToEuc4, sub_smul]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), (s - 1) • w.1)‖ ^ 2 = ‖(s - 1) • w.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs]
        have hnw : ‖(s - 1) • w.1‖ = s - 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        have hne : ‖euc2ProdToEuc4 ((0 : Euc 2), (s - 1) • w.1)‖ = ‖(s - 1) • w.1‖ := by
          nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), (s - 1) • w.1)), norm_nonneg ((s - 1) • w.1)]
        rw [hne, hnw]; linarith
      have hmem_Uhit := hrhit_sub (Metric.mem_thickening_iff.mpr
        ⟨_, ⟨(u, w.1), ⟨Set.mem_iUnion.mpr ⟨i, hu⟩, mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 w).le⟩, rfl⟩,
          hdist_v⟩)
      refine ⟨hmem_Uhit.1, hmem_Uhit.2.1.1.1, hmem_Uhit.2.1.1.2, hmem_Uhit.2.1.2, fun hst => ?_⟩
      rw [st.thickening_eq] at hst
      rcases hst with hkb | htor
      · rw [← hAfull_eq] at hkb
        rcases hkb with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hpe⟩
        have hze := hrinj
          (hBig_in_rinj ⟨(u, s • w.1), ⟨Or.inl (hA_sub_full (hHit_in_A i hu)),
            mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩)
          (hBig_in_rinj ⟨(u', v'), ⟨Or.inl hu',
            mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩)
          hpe.symm
        have hve := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hze
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hns] at hve
        linarith [mem_closedBall_zero_iff.mp hv']
      · exact hmem_Uhit.2.2 htor
  · -- Vacuous case `A_clean = ∅`: `S_box = ∅`, `P = id`, `A_full ⊆ B_guard_ext`!
    have hA_emp : A_clean = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
    have hrlo_le : ∀ i : Fin M_b, min (1 / 4) c_cap ≤ c_min i := fun i =>
      (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    have hS_emp : st.baseMap '' (euc2ProdToEuc4 '' (Metric.cthickening (1 / 8 : ℝ) A_clean ×ˢ
        {v : Euc 2 | min (1 / 4) c_cap / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * (1 / 8 : ℝ)})) = ∅ := by
      rw [hA_emp, Metric.cthickening_empty]; simp
    refine ⟨min (1 / 4) c_cap, 1 / 8, 1 / 8, ContinuousMap.id M,
      lt_min (by norm_num) hccap0, (min_le_left _ _).trans_lt (by norm_num), hrlo_le,
      by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
      fun _ _ => rfl, fun _ h => h,
      fun u hu => by rw [hA_emp] at hu; exact hu.elim,
      fun q hq hmem => ?_,
      fun i u hu => by have := hHit_in_A i hu; rw [hA_emp] at this; exact this.elim⟩
    · rw [hS_emp]; exact Set.empty_subset _
    · rw [hS_emp]; exact Set.empty_subset _
    · rw [hS_emp]; exact Set.empty_disjoint _
    · rw [hS_emp]; exact Set.empty_disjoint _
    · rw [← hAfull_eq] at hmem
      rcases hmem with ⟨_, ⟨⟨u', v'⟩, ⟨hu'F, hv'⟩, rfl⟩, hpe⟩
      have hu'G : u' ∈ B_guard_ext := hRim_guard ⟨hu'F, by rw [hA_emp]; exact id⟩
      exact Set.disjoint_left.mp hf_guard ⟨q, hFout_sub hq, rfl⟩ ⟨_, ⟨(u', v'), ⟨hu'G, hv'⟩, rfl⟩, hpe⟩

end V3BBaseHitAndCollar

/-! ## Section 4: Pass-2B (`GB`) One-Pass Simultaneous `V3B` Corridor Engine -/

section Pass2BV3BOnePassEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swV3BSub32_build_base_corridor_cap
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {x_hit : Euc 2} {ε_b δ_x : ℝ} (hεb0 : 0 < ε_b) (hδx0 : 0 < δ_x)
    {K_bad_cap K_bB K_MB U_sh : Set M}
    (hCol_open : ∀ u ∈ Metric.closedBall x_hit δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
      euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom)
    (hCol_clr : ∀ u ∈ Metric.closedBall x_hit δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
      let y := st.baseMap (euc2ProdToEuc4 (u, s • w.1))
      y ∉ K_bad_cap ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_sh)
    (hCor : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (x_hit, (1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
        (∀ y ∈ Set.range H_all ∪ Set.range D_outer, y ∈ U_sh) ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (g_bdry : Euc 2 → M) (sgn : Bool)
    (PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1))
    (hPH_in : ∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball x_hit δ_x)
    (hPH0 : ∀ z : BoundaryS1,
      st.baseMap (euc2ProdToEuc4 ((PH_abs (0, z)).1, (1 + ε_b) • (PH_abs (0, z)).2.1)) =
        g_bdry (bdyV2SqLift z))
    (hPH1 : ∀ z : BoundaryS1, PH_abs (1, z) = (x_hit, if sgn then z else r2bReflS1 z)) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = g_bdry u) ∧
      Disjoint (G '' r2bUnitSq) K_bad_cap ∧
      G '' r2bUnitSq ⊆ U_sh ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  obtain ⟨H_all, D_outer, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
    bdyV2_lift_stage_base_corridor_radius st hεb0
      (K_bad := K_bad_cap) (K_bB := K_bB) (K_MB := K_MB) (U_shell := U_sh)
      (fun s hs1 hs2 w => hCol_open x_hit (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w)
      (fun s hs1 hs2 w => hCol_clr x_hit (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w)
      hCor
  let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z => st.baseMap (euc2ProdToEuc4 (u, (1 + ε_b) • z.1))
  have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball x_hit δ_x ×ˢ Set.univ) :=
    st.contMDiffOn_baseMap.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_b)))).continuousOn
      fun p hp => hCol_open p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_b) (by linarith) le_rfl p.2
  have hΨ_clr : ∀ u ∈ Metric.ball x_hit δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad_cap ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_sh :=
    fun u hu z => hCol_clr u (Metric.ball_subset_closedBall hu) (1 + ε_b) (by linarith) le_rfl z
  let g_col : C(BoundaryS1, M) := ⟨fun z => Ψ_norm x_hit z,
    hΨ_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨Metric.mem_ball_self hδx0, trivial⟩⟩
  let PH : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (PH_abs p).1 (PH_abs p).2,
     hΨ_cont.comp_continuous PH_abs.continuous fun p => ⟨hPH_in p, trivial⟩⟩
  exact bdyV2_hit_homotopy_to_corridor_cap_sq g_bdry g_col sgn PH H_all D_outer hδa0 hPH0
    (fun z => by change Ψ_norm (PH_abs (1, z)).1 (PH_abs (1, z)).2 = _; rw [hPH1 z]; rfl)
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.2.1 hm))
    (by rintro _ ⟨p, rfl⟩; exact (hΨ_clr _ (hPH_in p) _).2.2.2)
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.1 hm))
    (by rintro _ ⟨z, rfl⟩; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.2)
    hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc

private lemma swV3BSub32_build_torus_corridor_cap
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (q_hit : BoundaryS1 × BoundaryS1)
    {ε_t δ_x : ℝ} (hεt0 : 0 < ε_t) (hδx0 : 0 < δ_x)
    {K_bad_cap K_bB K_MB U_sh : Set M}
    (hCol_open : ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
      r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, s • w.1)) ∈ st.torusOpenDom j₂)
    (hCol_clr : ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
      let y := st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, s • w.1)))
      y ∉ K_bad_cap ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_sh)
    (hCor : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = st.torusMap j₂ (torusThickMap q_hit.1.1 q_hit.2.1 ((1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
        (∀ y ∈ Set.range H_all ∪ Set.range D_outer, y ∈ U_sh) ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (g_bdry : Euc 2 → M) (sgn : Bool)
    (PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1))
    (hPH_in : ∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) δ_x)
    (hPH0 : ∀ z : BoundaryS1,
      st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2
        (euc2ProdToEuc4 ((PH_abs (0, z)).1, (1 + ε_t) • (PH_abs (0, z)).2.1))) =
        g_bdry (bdyV2SqLift z))
    (hPH1 : ∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn then z else r2bReflS1 z)) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = g_bdry u) ∧
      Disjoint (G '' r2bUnitSq) K_bad_cap ∧
      G '' r2bUnitSq ⊆ U_sh ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  obtain ⟨H_all, D_outer, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
    bdyV2_lift_stage_torus_corridor_radius st j₂ hεt0
      (K_bad := K_bad_cap) (K_bB := K_bB) (K_MB := K_MB) (U_shell := U_sh)
      (fun s hs1 hs2 w => by
        have := hCol_open 0 (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w
        rwa [r2bTorusLocalMap_zero_left] at this)
      (fun s hs1 hs2 w => by
        have := hCol_clr 0 (Metric.mem_closedBall_self hδx0.le) s hs1 hs2 w
        rwa [r2bTorusLocalMap_zero_left] at this)
      hCor
  let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z =>
    st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 (u, (1 + ε_t) • z.1)))
  have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball (0 : Euc 2) δ_x ×ˢ Set.univ) :=
    (st.contMDiffOn_torusMap j₂).continuousOn.comp
      ((contDiff_r2bTorusLocalMap q_hit.1 q_hit.2).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_t))))).continuousOn
      fun p hp => hCol_open p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_t) (by linarith) le_rfl p.2
  have hΨ_clr : ∀ u ∈ Metric.ball (0 : Euc 2) δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad_cap ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_sh :=
    fun u hu z => hCol_clr u (Metric.ball_subset_closedBall hu) (1 + ε_t) (by linarith) le_rfl z
  let g_col : C(BoundaryS1, M) := ⟨fun z => Ψ_norm (0 : Euc 2) z,
    (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
      ((contDiff_r2bTorusLocalMap q_hit.1 q_hit.2).continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp
          (continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε_t)))))
      fun z => hCol_open 0 (Metric.mem_closedBall_self hδx0.le) (1 + ε_t) (by linarith) le_rfl z⟩
  let PH : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (PH_abs p).1 (PH_abs p).2,
     hΨ_cont.comp_continuous PH_abs.continuous fun p => ⟨hPH_in p, trivial⟩⟩
  exact bdyV2_hit_homotopy_to_corridor_cap_sq g_bdry g_col sgn PH H_all D_outer hδa0 hPH0
    (fun z => by change Ψ_norm (PH_abs (1, z)).1 (PH_abs (1, z)).2 = _; rw [hPH1 z]; rfl)
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hm; exact (hΨ_clr _ (hPH_in p) _).2.2.1 hm))
    (by rintro _ ⟨p, rfl⟩; exact (hΨ_clr _ (hPH_in p) _).2.2.2)
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.1 hm))
    (Set.disjoint_left.mpr (by rintro _ ⟨z, rfl⟩ hm; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.1 hm))
    (by rintro _ ⟨z, rfl⟩; exact (hΨ_clr _ (Metric.mem_ball_self hδx0) z).2.2.2)
    (fun z => (hH0 z).trans (by
      change st.torusMap j₂ (torusThickMap q_hit.1.1 q_hit.2.1 ((1 + ε_t) • z.1)) =
        st.torusMap j₂ (r2bTorusLocalMap q_hit.1 q_hit.2 (euc2ProdToEuc4 ((0 : Euc 2), (1 + ε_t) • z.1)))
      rw [r2bTorusLocalMap_zero_left]))
    hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc

set_option maxHeartbeats 2400000 in
/-- **Pass-2B `V3B` One-Pass Simultaneous Stage-2 `GB` Engine (`swV3BSub32_onePass_GB_family_engine_v3b`)**:
Upgrades `Sub32Asm_04B2B.sub32Asm_onePass_GB_family_engine` to `V3B`: clears ALL `N_st`
pairwise-disjoint stages `(st a).toThickened.thickening` in ONE simultaneous vertical-corridor pass
from a `K_pre_nobB ∪ K_bB`-clear continuous disc `f₂`, reusing `Sub32Asm_04B1` and
`Sub32Asm_04B2A.sub32Asm_torus_collar_params` verbatim and replacing `hOpen_disj_pre` with `V3B`'s
`(hTor_clear_bB, hOuter_clear_bB, hFiber_iff_bB)`! -/
theorem swV3BSub32_onePass_GB_family_engine_v3b
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_pre_nobB K_bB K_MB : Set M}
    (hKpre_cl : IsClosed K_pre_nobB) (hKbB_cl : IsClosed K_bB)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_pre : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_pre_nobB ∪ K_bB))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2} {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hKMB_cov : ∀ y ∈ K_MB, dist (r p₀) (r y) < c * η_r2W (r p₀) →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k u = y)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
        B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
          k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ∀ s : ℝ, |s| < 1 →
      B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N_st : ℕ} {K_st : Fin N_st → Set M} {b_st : ∀ a : Fin N_st, FramedDiskBoundary M (K_st a)}
    (st : ∀ a : Fin N_st, SmoothModelSurfaceStage4D (b_st a))
    (hst_pw : Pairwise fun a b : Fin N_st => Disjoint (st a).toThickened.thickening (st b).toThickened.thickening)
    (hBdry_sub_pre : ∀ a : Fin N_st, Set.range (b_st a).map ⊆ K_pre_nobB)
    (hOpen_disj_nobB : ∀ a : Fin N_st,
      Disjoint ((st a).toThickened.thickening \ Set.range (b_st a).map) K_pre_nobB)
    (hTor_clear_bB : ∀ (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus),
      Disjoint ((st a).torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (δ_out : Fin N_st → ℝ) (hδo0 : ∀ a, 0 < δ_out a) (hδo_le : ∀ a, δ_out a ≤ 1 / 2)
    (hOuter_clear_bB : ∀ (a : Fin N_st) (u : Euc 2) (v : ClosedD2), 1 - δ_out a ≤ ‖u‖ → ‖u‖ < 1 →
      (st a).baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber_iff_bB : ∀ (a : Fin N_st) (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖) →
      ∀ v : ClosedD2, (st a).baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        (st a).baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hOpen_disj_MB : ∀ a : Fin N_st,
      Disjoint ((st a).toThickened.thickening \ Set.range (b_st a).map) K_MB)
    (hSt_shell : ∀ a : Fin N_st, ∀ y ∈ (st a).toThickened.thickening,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_st : ∀ a : Fin N_st,
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (st a).toThickened.thickening)
    {f₂ : Euc 2 → M}
    (hf₂_cont : ContinuousOn f₂ parabLens2D)
    (hf₂_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj_pre : Disjoint (f₂ '' parabLens2D) (K_pre_nobB ∪ K_bB))
    (hf₂_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < c * η_r2W (r p₀))
    (hKMB_cl : IsClosed K_MB)
    (hBaseCor : ∀ a : Fin N_st, ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
      (st a).baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_pre_nobB ∪ ⋃ b : Fin N_st, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hTorCor : ∀ (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_pre_nobB ∪ ⋃ b : Fin N_st, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_core '' parabLens2D) (K_pre_nobB ∪ ⋃ a : Fin N_st, (st a).toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let K_pre : Set M := K_pre_nobB ∪ K_bB
  have hKpre_all_cl : IsClosed K_pre := hKpre_cl.union hKbB_cl
  let K_avoid_nobB : Set M := K_pre_nobB ∪ K_MB
  have hKav_nobB_cl : IsClosed K_avoid_nobB := hKpre_cl.union hKMB_cl
  let K_st_all : Set M := ⋃ a : Fin N_st, (st a).toThickened.thickening
  let K_bad_cap : Set M := K_pre_nobB ∪ K_st_all
  -- Steps 1–2: Re-smooth + distinct-`x` shear via compiled `Sub32Asm_04B1` VERBATIM!
  obtain ⟨η_rim, U_f, f_sh, hηr, hUf_open, hLens_Uf, hf_cd, hf_bdry, hf_pre, hf_sh, hf_guard,
      hPb_props, hPb_tr, hPt_props, hPt_tr, hPMB_fin, hf_top_noMB, hInjX⟩ :=
    sub32Asm_gb_resmooth_and_shear hr hc hL hcL hη_lip hKpre_all_cl hρc0 hρc1
      hΦ_sm hΦ_inj hΦ_bij hΦ_disj_pre hΦ_shell hδ0 hδ_lt k_self hB_cd hKMB_cov
      hΦ_sheetF hF_strip_clean hG_arc_off_B st
      (fun a => (hBdry_sub_pre a).trans Set.subset_union_left) hΦ_disj_st
      hf₂_cont hf₂_bdry hf₂_disj_pre hf₂_shell
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let A_full (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  let A_base (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧
      ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  -- Apply `swV3BSub32_base_bB_guard_trim` to `f_sh` on EVERY stage `a : Fin N_st`!
  have hTrim_each : ∀ a : Fin N_st, ∃ r_bB : ℝ, 0 < r_bB ∧ r_bB ≤ 1 / 4 ∧
      let S_bad := {u : Euc 2 | u ∈ A_full a ∧ ‖u‖ ≤ 1 - δ_out a ∧
        (st a).baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
      let B_guard_ext := {u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∪ (A_full a ∩ Metric.cthickening r_bB S_bad)
      let A_clean := A_base a \ Metric.thickening (r_bB / 2) S_bad
      IsCompact B_guard_ext ∧ IsCompact A_clean ∧
      B_guard_ext ⊆ A_full a ∧ A_clean ⊆ A_base a ∧ A_full a \ A_clean ⊆ B_guard_ext ∧
      Disjoint (f_sh '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 '' (B_guard_ext ×ˢ ClosedD2))) ∧
      (∀ u ∈ A_clean, ∀ v : ClosedD2, (st a).baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB) ∧
      (∀ u ∈ A_clean, u ∉ B_guard_ext → ‖u‖ < 1 - η_rim a / 2 →
        (∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus < ‖u - punctureCenter (st a).toThickened.genus j₂‖) →
        u ∈ interior A_clean) := fun a => by
    obtain ⟨r_bB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
      swV3BSub32_base_bB_guard_trim (st a) hKbB_cl (hδo0 a) (hδo_le a) (hOuter_clear_bB a)
        (hFiber_iff_bB a) (hηr a).1 (hηr a).2 hf_cont (hf_pre.mono_right Set.subset_union_right) (hf_guard a)
    exact ⟨r_bB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  choose r_bB hrbB0 _ hBgext_cpt hAclean_cpt hBgext_sub hAclean_sub_base hRim_guard_ext
    hf_guard_ext hAclean_nobB hAclean_int_of using hTrim_each
  let S_bad (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | u ∈ A_full a ∧ ‖u‖ ≤ 1 - δ_out a ∧ (st a).baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
  let B_guard_ext (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∪ (A_full a ∩ Metric.cthickening (r_bB a) (S_bad a))
  let A_clean (a : Fin N_st) : Set (Euc 2) :=
    A_base a \ Metric.thickening (r_bB a / 2) (S_bad a)
  let P_base (a : Fin N_st) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}
  let P_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D, f_sh p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}
  let P_MB_int : Set (Euc 2) := {p ∈ parabLensInt2D | f_sh p ∈ K_MB}
  let P_all : Set (Euc 2) := (⋃ a, P_base a) ∪ (⋃ a, ⋃ j₂, P_tor a j₂) ∪ P_MB_int
  have hPall_fin : P_all.Finite :=
    ((Set.finite_iUnion fun a => (hPb_props a).1).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun j₂ => (hPt_props a j₂).1)).union hPMB_fin
  let S_base (a : Fin N_st) : Finset (Euc 2) := (hPb_props a).1.toFinset
  let eB (a : Fin N_st) : Fin (S_base a).card ≃ S_base a := (S_base a).equivFin.symm
  let p_base (a : Fin N_st) (i : Fin (S_base a).card) : Euc 2 := (eB a i).1
  have hp_base_mem : ∀ a i, p_base a i ∈ P_base a := fun a i => (hPb_props a).1.mem_toFinset.mp (eB a i).2
  let S_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Finset (Euc 2) := (hPt_props a j₂).1.toFinset
  let eT (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Fin (S_tor a j₂).card ≃ S_tor a j₂ :=
    (S_tor a j₂).equivFin.symm
  let p_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) (i : Fin (S_tor a j₂).card) : Euc 2 :=
    (eT a j₂ i).1
  have hp_tor_mem : ∀ a j₂ i, p_tor a j₂ i ∈ P_tor a j₂ :=
    fun a j₂ i => (hPt_props a j₂).1.mem_toFinset.mp (eT a j₂ i).2
  have hx_each : ∀ a i, ∃ x ∈ A_base a, f_sh (p_base a i) = (st a).baseMap (euc2ProdToEuc4 (x, 0)) :=
    fun a i => (hp_base_mem a i).2
  choose x_hit hx_inA hx_eq using hx_each
  -- Every base hit `x_hit a i` automatically lies in `interior (A_clean a)` and avoids `K_bB`!
  have hx_in_intClean : ∀ a i, x_hit a i ∈ interior (A_clean a) := fun a i => by
    have htr := hPb_tr a (p_base a i) (hp_base_mem a i).1 (x_hit a i) (hx_inA a i) (hx_eq a i)
    have hxNG : x_hit a i ∉ B_guard_ext a := fun hxg =>
      Set.disjoint_left.mp (hf_guard_ext a) ⟨p_base a i, (hp_base_mem a i).1, rfl⟩
        ⟨_, ⟨(x_hit a i, 0), ⟨hxg, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, (hx_eq a i).symm⟩
    have hxC : x_hit a i ∈ A_clean a := ⟨hx_inA a i, fun hth =>
      hxNG (Or.inr ⟨⟨by linarith [(hx_inA a i).1, (hηr a).1], (hx_inA a i).2⟩,
        Metric.thickening_subset_cthickening (r_bB a) (S_bad a)
          (Metric.thickening_mono (half_le_self (hrbB0 a).le) (S_bad a) hth)⟩)⟩
    exact hAclean_int_of a (x_hit a i) hxC hxNG htr.2.1 htr.2.2.1
  have hθφ_each : ∀ a j₂ i, ∃ q ∈ torusPunctured2D,
      f_sh (p_tor a j₂ i) = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0) :=
    fun a j₂ i => (hp_tor_mem a j₂ i).2
  choose q_hit hq_inT hq_eq using hθφ_each
  let T_idx := Σ a : Fin N_st, Fin (st a).toThickened.genus
  let Hit_tor_idx := Σ t : T_idx, Fin (S_tor t.1 t.2).card
  let S_Q : Finset ℝ := insert (1 / 16 : ℝ) (Finset.univ.image fun h : Hit_tor_idx =>
      (‖(q_hit h.1.1 h.1.2 h.2).1.1 - torusBaseE0‖ ^ 2 +
       ‖(q_hit h.1.1 h.1.2 h.2).2.1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2)
  let η_Q_hit : ℝ := S_Q.min' (Finset.insert_nonempty _ _)
  have hηQhit0 : 0 < η_Q_hit := by
    dsimp only [η_Q_hit]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨⟨⟨a, j₂⟩, i⟩, _, rfl⟩
      have hgt := (hPt_tr a j₂ (p_tor a j₂ i) (hp_tor_mem a j₂ i).1
        (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i) (hq_eq a j₂ i)).1
      linarith
  have hηQhit_le : ∀ a j₂ i, 1 / 16 + 2 * η_Q_hit ≤
      ‖(q_hit a j₂ i).1.1 - torusBaseE0‖ ^ 2 + ‖(q_hit a j₂ i).2.1 - torusBaseE0‖ ^ 2 := fun a j₂ i => by
    have hle : η_Q_hit ≤ (‖(q_hit a j₂ i).1.1 - torusBaseE0‖ ^ 2 +
        ‖(q_hit a j₂ i).2.1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2 :=
      Finset.min'_le S_Q _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨⟨a, j₂⟩, i⟩, Finset.mem_univ _, rfl⟩))
    linarith
  -- Step 3A: Extract `ε`-independent local hit data (`closedBall ⊆ A_clean` for base hits!)
  have hBData : ∀ a i, ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧ Metric.closedBall (x_hit a i) δ_x ⊆ A_clean a ∧
      Disjoint ((st a).baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (x_hit a i) δ_x ×ˢ ClosedD2)))
        (⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ '' modelPuncturedTorus4D) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        euc2ProdToEuc4 (a_loc h, b_loc h) ∈ (st a).baseOpenDom ∧
        (st a).baseMap (euc2ProdToEuc4 (a_loc h, b_loc h)) = f_sh (p_base a i + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball (x_hit a i) δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit a i, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (x_hit a i) δ_x))) := fun a i => by
    have htr := hPb_tr a (p_base a i) (hp_base_mem a i).1 (x_hit a i) (hx_inA a i) (hx_eq a i)
    exact swV3BSub32_base_hit_local_data_clean (st a) (hηr a).1 hUf_open hLens_Uf hf_cd
      (hp_base_mem a i).1 (hx_in_intClean a i) htr.2.1 htr.2.2.1 (hx_eq a i) htr.2.2.2
  choose δx_b a_b b_b rdom_b rtay_b sgn_b hδxb0 hCBb_A hCBb_disj hrtb0 hrtb_dom hloc_b hpull_b using hBData
  have hTData : ∀ a j₂ i, ∃ (δ_x : ℝ) (a_loc b_loc : Euc 2 → Euc 2) (r_dom r_tay : ℝ) (sgn : Bool),
      0 < δ_x ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x,
        1 / 16 + η_Q_hit ≤
          ‖(s32cRotS1 (u 0) (q_hit a j₂ i).1).1 - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (u 1) (q_hit a j₂ i).2).1 - torusBaseE0‖ ^ 2) ∧
      0 < r_tay ∧ 2 * r_tay < r_dom ∧
      (∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (a_loc h, b_loc h)) ∈ (st a).torusOpenDom j₂ ∧
        (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (a_loc h, b_loc h))) =
          f_sh (p_tor a j₂ i + h)) ∧
      (∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a_loc (r_sq • u) ∈ Metric.ball (0 : Euc 2) δ_x) ∧
        (∀ u ∈ r2bUnitSq, ‖b_loc (r_sq • u)‖ ≤ 1 / 2) ∧
        (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_loc (r_sq • u)‖) ∧
        (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_abs (0, z) =
            (a_loc (r_sq • bdyV2SqLift z), r2bProjS1 (b_loc (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) δ_x))) := fun a j₂ i => by
    have htr := hPt_tr a j₂ (p_tor a j₂ i) (hp_tor_mem a j₂ i).1
      (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i) (hq_eq a j₂ i)
    exact sub32Asm_torus_hit_local_data (st a) j₂ hηQhit0 hUf_open hLens_Uf hf_cd
      (hp_tor_mem a j₂ i).1 (hηQhit_le a j₂ i) (hq_eq a j₂ i) htr.2
  choose δx_t a_t b_t rdom_t rtay_t sgn_t hδxt0 hCBt_Q hrtt0 hrtt_dom hloc_t hpull_t using hTData
  -- Step 3B: Pack all hits & pick disjoint vertical-strip radii `r_sq_hit`!
  let Hit_base_idx := Σ a : Fin N_st, Fin (S_base a).card
  let I_hit := Hit_base_idx ⊕ Hit_tor_idx
  let eH : Fin (Fintype.card I_hit) ≃ I_hit := (Fintype.equivFin I_hit).symm
  let p_hit_of : I_hit → Euc 2 := fun h =>
    match h with
    | Sum.inl ⟨a, i⟩ => p_base a i
    | Sum.inr ⟨⟨a, j₂⟩, i⟩ => p_tor a j₂ i
  let rtay_of : I_hit → ℝ := fun h =>
    match h with
    | Sum.inl ⟨a, i⟩ => rtay_b a i
    | Sum.inr ⟨⟨a, j₂⟩, i⟩ => rtay_t a j₂ i
  have hp_hit_all : ∀ h : I_hit, p_hit_of h ∈ P_all := fun h => by
    cases h with
    | inl x => exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1, hp_base_mem x.1 x.2⟩))
    | inr y => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y.1.1, Set.mem_iUnion.mpr ⟨y.1.2, hp_tor_mem y.1.1 y.1.2 y.2⟩⟩))
  have hp_hit_int : ∀ h : I_hit, p_hit_of h ∈ parabLensInt2D := fun h => by
    cases h with
    | inl x => exact (hPb_props x.1).2 (hp_base_mem x.1 x.2)
    | inr y => exact (hPt_props y.1.1 y.1.2).2 (hp_tor_mem y.1.1 y.1.2 y.2)
  have hp_hit_inj : Function.Injective p_hit_of := by
    intro h₁ h₂ hEq
    cases h₁ with
    | inl x₁ =>
      cases h₂ with
      | inl x₂ =>
        have hst_eq : x₁.1 = x₂.1 := by
          by_contra hne
          have h1 : f_sh (p_base x₁.1 x₁.2) ∈ (st x₁.1).toThickened.thickening := by
            rw [hx_eq x₁.1 x₁.2, (st x₁.1).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨x_hit x₁.1 x₁.2, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA x₁.1 x₁.2).1, (hηr x₁.1).1])⟩,
              ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA x₁.1 x₁.2).2, rfl⟩, rfl⟩
          have h2 : f_sh (p_base x₁.1 x₁.2) ∈ (st x₂.1).toThickened.thickening := by
            rw [show p_base x₁.1 x₁.2 = p_base x₂.1 x₂.2 from hEq, hx_eq x₂.1 x₂.2, (st x₂.1).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨x_hit x₂.1 x₂.2, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA x₂.1 x₂.2).1, (hηr x₂.1).1])⟩,
              ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA x₂.1 x₂.2).2, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp (hst_pw hne) h1 h2
        rcases x₁ with ⟨a₁, i₁⟩; rcases x₂ with ⟨a₂, i₂⟩; dsimp only at hst_eq; subst hst_eq
        exact congrArg Sum.inl (congrArg (Sigma.mk a₁) ((eB a₁).injective (Subtype.ext hEq)))
      | inr y₂ =>
        rcases x₁ with ⟨a₁, i₁⟩; rcases y₂ with ⟨⟨a₂, j₂⟩, i₂⟩; exfalso
        have h1 : f_sh (p_base a₁ i₁) ∈ (st a₁).baseMap ''
            (handleToEuc4 '' puncturedDiscBase (st a₁).toThickened.genus (st a₁).genus_pos) := by
          rw [hx_eq a₁ i₁]
          exact ⟨_, ⟨(⟨x_hit a₁ i₁, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA a₁ i₁).1, (hηr a₁).1])⟩,
            ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA a₁ i₁).2, rfl⟩, rfl⟩
        have h2 : f_sh (p_base a₁ i₁) = (st a₂).torusMap j₂
            (torusThickMap (q_hit a₂ j₂ i₂).1.1 (q_hit a₂ j₂ i₂).2.1 0) :=
          (congrArg f_sh hEq).trans (hq_eq a₂ j₂ i₂)
        by_cases ha : a₁ = a₂
        · subst ha
          exact bdyV2_stage_torusPt_not_base (st a₁) j₂
            (by linarith [hηQhit_le a₁ j₂ i₂]) ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ (h2 ▸ h1)
        · exact Set.disjoint_left.mp (hst_pw ha)
            (by rw [(st a₁).thickening_eq]; exact Or.inl h1)
            (by rw [h2, (st a₂).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨(q_hit a₂ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                ⟨hq_inT a₂ j₂ i₂, trivial⟩, rfl⟩, rfl⟩))
    | inr y₁ =>
      cases h₂ with
      | inl x₂ =>
        rcases x₂ with ⟨a₂, i₂⟩; rcases y₁ with ⟨⟨a₁, j₁⟩, i₁⟩; exfalso
        have h1 : f_sh (p_base a₂ i₂) ∈ (st a₂).baseMap ''
            (handleToEuc4 '' puncturedDiscBase (st a₂).toThickened.genus (st a₂).genus_pos) := by
          rw [hx_eq a₂ i₂]
          exact ⟨_, ⟨(⟨x_hit a₂ i₂, mem_closedBall_zero_iff.mpr (by linarith [(hx_inA a₂ i₂).1, (hηr a₂).1])⟩,
            ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), (hx_inA a₂ i₂).2, rfl⟩, rfl⟩
        have h2 : f_sh (p_base a₂ i₂) = (st a₁).torusMap j₁
            (torusThickMap (q_hit a₁ j₁ i₁).1.1 (q_hit a₁ j₁ i₁).2.1 0) :=
          (congrArg f_sh hEq.symm).trans (hq_eq a₁ j₁ i₁)
        by_cases ha : a₂ = a₁
        · subst ha
          exact bdyV2_stage_torusPt_not_base (st a₂) j₁
            (by linarith [hηQhit_le a₂ j₁ i₁]) ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ (h2 ▸ h1)
        · exact Set.disjoint_left.mp (hst_pw ha)
            (by rw [(st a₂).thickening_eq]; exact Or.inl h1)
            (by rw [h2, (st a₁).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, _,
              ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩))
      | inr y₂ =>
        rcases y₁ with ⟨⟨a₁, j₁⟩, i₁⟩; rcases y₂ with ⟨⟨a₂, j₂⟩, i₂⟩
        have ha : a₁ = a₂ := by
          by_contra hne
          have h1 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).toThickened.thickening := by
            rw [hq_eq a₁ j₁ i₁, (st a₁).thickening_eq]
            exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, _, ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩)
          have h2 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₂).toThickened.thickening := by
            rw [show p_tor a₁ j₁ i₁ = p_tor a₂ j₂ i₂ from hEq, hq_eq a₂ j₂ i₂, (st a₂).thickening_eq]
            exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨(q_hit a₂ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hq_inT a₂ j₂ i₂, trivial⟩, rfl⟩, rfl⟩)
          exact Set.disjoint_left.mp (hst_pw hne) h1 h2
        subst ha
        have hj : j₁ = j₂ := by
          by_contra hne
          have h1 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).torusMap j₁ '' modelPuncturedTorus4D := by
            rw [hq_eq a₁ j₁ i₁]
            exact ⟨_, ⟨(q_hit a₁ j₁ i₁, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq_inT a₁ j₁ i₁, trivial⟩, rfl⟩, rfl⟩
          have h2 : f_sh (p_tor a₁ j₁ i₁) ∈ (st a₁).torusMap j₂ '' modelPuncturedTorus4D := by
            rw [show p_tor a₁ j₁ i₁ = p_tor a₁ j₂ i₂ from hEq, hq_eq a₁ j₂ i₂]
            exact ⟨_, ⟨(q_hit a₁ j₂ i₂, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq_inT a₁ j₂ i₂, trivial⟩, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp ((st a₁).torus_pw_disjoint hne) h1 h2
        subst hj
        exact congrArg Sum.inr (congrArg (Sigma.mk (⟨a₁, j₁⟩ : T_idx)) ((eT a₁ j₁).injective (Subtype.ext hEq)))
  have hRsq_each : ∀ h : I_hit, ∃ r_sq : ℝ, 0 < r_sq ∧ r_sq ≤ rtay_of h ∧
      r2bClosedSq (p_hit_of h) r_sq ⊆ parabLensInt2D ∧
      ∀ z ∈ P_all, z ≠ p_hit_of h → 2 * r_sq < |z 0 - (p_hit_of h) 0| := by
    intro h
    have hopen_int : IsOpen parabLensInt2D :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hopen_int (p_hit_of h) (hp_hit_int h)
    let S_other : Finset (Euc 2) := hPall_fin.toFinset.erase (p_hit_of h)
    have hgap : ∃ d_x > 0, ∀ z ∈ S_other, d_x < |z 0 - (p_hit_of h) 0| := by
      by_cases hne : S_other.Nonempty
      · obtain ⟨z_m, hzm, hmin⟩ := S_other.exists_min_image (fun z : Euc 2 => |z 0 - (p_hit_of h) 0|) hne
        have hpos : 0 < |z_m 0 - (p_hit_of h) 0| := by
          rw [abs_pos, sub_ne_zero]; intro heq
          exact (Finset.mem_erase.mp hzm).1
            (hInjX (hPall_fin.mem_toFinset.mp (Finset.mem_erase.mp hzm).2) (hp_hit_all h) heq)
        exact ⟨|z_m 0 - (p_hit_of h) 0| / 2, half_pos hpos, fun z hz => lt_of_lt_of_le (half_lt_self hpos) (hmin z hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨d_x, hdx0, hdx⟩ := hgap
    have hrt0_h : 0 < rtay_of h := by cases h with | inl x => exact hrtb0 x.1 x.2 | inr y => exact hrtt0 y.1.1 y.1.2 y.2
    refine ⟨min (rtay_of h) (min (r_b / 4) (d_x / 4)),
      lt_min hrt0_h (lt_min (by positivity) (by positivity)), min_le_left _ _, fun q hq => ?_, fun z hz hne => ?_⟩
    · refine hrb_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - p_hit_of h‖ ^ 2 = (q 0 - (p_hit_of h) 0) ^ 2 + (q 1 - (p_hit_of h) 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : |q 0 - (p_hit_of h) 0| ≤ r_b / 4 := hq.1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : |q 1 - (p_hit_of h) 1| ≤ r_b / 4 := hq.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [sq_abs (q 0 - (p_hit_of h) 0), sq_abs (q 1 - (p_hit_of h) 1),
        abs_nonneg (q 0 - (p_hit_of h) 0), abs_nonneg (q 1 - (p_hit_of h) 1), norm_nonneg (q - p_hit_of h)]
    · have h1 := hdx z (Finset.mem_erase.mpr ⟨hne, hPall_fin.mem_toFinset.mpr hz⟩)
      linarith [(min_le_right (rtay_of h) (min (r_b / 4) (d_x / 4))).trans (min_le_right _ _)]
  choose r_sq_hit hrsq0 hrsq_le hrsq_int hrsq_gap using hRsq_each
  have hBPull : ∀ a i,
      (∀ u ∈ r2bUnitSq, a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u) ∈ Metric.ball (x_hit a i) (δx_b a i)) ∧
      (∀ u ∈ r2bUnitSq, ‖b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u)‖ ≤ 1 / 2) ∧
      (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u)‖) ∧
      (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
        (∀ z : BoundaryS1, PH_abs (0, z) =
          (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z),
           r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z)))) ∧
        (∀ z : BoundaryS1, PH_abs (1, z) = (x_hit a i, if sgn_b a i then z else r2bReflS1 z)) ∧
        (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (x_hit a i) (δx_b a i))) :=
    fun a i => hpull_b a i (r_sq_hit (Sum.inl ⟨a, i⟩)) (hrsq0 (Sum.inl ⟨a, i⟩)) (hrsq_le (Sum.inl ⟨a, i⟩))
  choose cmin_b hcmin_b0 hcmin_b_le using fun a i => (hBPull a i).2.2.1
  choose PH_b hPHb0 hPHb1 hPHb_in using fun a i => (hBPull a i).2.2.2
  have hTPull : ∀ a j₂ i,
      (∀ u ∈ r2bUnitSq, a_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u) ∈ Metric.ball (0 : Euc 2) (δx_t a j₂ i)) ∧
      (∀ u ∈ r2bUnitSq, ‖b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u)‖ ≤ 1 / 2) ∧
      (∃ c_min > 0, ∀ u ∈ r2bUnitSqBdry, c_min ≤ ‖b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u)‖) ∧
      (∃ PH_abs : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
        (∀ z : BoundaryS1, PH_abs (0, z) =
          (a_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • bdyV2SqLift z),
           r2bProjS1 (b_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • bdyV2SqLift z)))) ∧
        (∀ z : BoundaryS1, PH_abs (1, z) = (0, if sgn_t a j₂ i then z else r2bReflS1 z)) ∧
        (∀ p : unitInterval × BoundaryS1, (PH_abs p).1 ∈ Metric.ball (0 : Euc 2) (δx_t a j₂ i))) :=
    fun a j₂ i => hpull_t a j₂ i (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)) (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))
      (hrsq_le (Sum.inr ⟨⟨a, j₂⟩, i⟩))
  choose cmin_t hcmin_t0 hcmin_t_le using fun a j₂ i => (hTPull a j₂ i).2.2.1
  choose PH_t hPHt0 hPHt1 hPHt_in using fun a j₂ i => (hTPull a j₂ i).2.2.2
  let F_out : Set (Euc 2) := parabLens2D \ ⋃ h : I_hit, r2bOpenSq (p_hit_of h) (r_sq_hit h)
  have hFout_cpt : IsCompact F_out :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun h =>
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)).isClosed_compl)
      Set.sdiff_subset
  have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
    rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
  have hBdry2D_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
      hBdry2D_sub
  -- Step 3C: Simultaneous `V3B` Base Pushouts (`P_base_all`) on `(A_clean a, B_guard_ext a)`!
  obtain ⟨U_sep_st, hUsep_st_open, hSt_in_sep, hUsep_st_pw⟩ :=
    sub32Asm_separating_opens_fin (fun a => bdyV2_surfaceStage_thickening_isCompact (st a)) hst_pw
  let K_torSq_all : Set M := ⋃ h : Hit_tor_idx, f_sh '' r2bClosedSq (p_tor h.1.1 h.1.2 h.2) (r_sq_hit (Sum.inr h))
  have hClosedSq_cpt : ∀ (q : Euc 2) (r0 : ℝ), IsCompact (r2bClosedSq q r0) := fun q r0 =>
    (isCompact_closedBall q (2 * |r0| + 1)).of_isClosed_subset
      ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
       (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
      fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖x - q‖ ^ 2 = (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : |x 0 - q 0| ≤ |r0| := hx.1.trans (le_abs_self r0)
        have h1 : |x 1 - q 1| ≤ |r0| := hx.2.trans (le_abs_self r0)
        nlinarith [sq_abs (x 0 - q 0), sq_abs (x 1 - q 1), abs_nonneg (x 0 - q 0), abs_nonneg (x 1 - q 1),
          abs_nonneg r0, norm_nonneg (x - q)]
  have hKtorSq_cl : IsClosed K_torSq_all := isClosed_iUnion_of_finite fun h =>
    ((hClosedSq_cpt _ _).image_of_continuousOn
      (hf_cont.mono ((hrsq_int (Sum.inr h)).trans parabLensInt2D_subset_parabLens2D))).isClosed
  have hKtorSq_disj_base : ∀ a : Fin N_st, Disjoint
      ((st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos))
      K_torSq_all := by
    intro a; rw [Set.disjoint_left]; rintro y hyB hm
    rcases Set.mem_iUnion.mp hm with ⟨⟨⟨b, j₂⟩, i⟩, q, hq, rfl⟩
    let r0 := r_sq_hit (Sum.inr ⟨⟨b, j₂⟩, i⟩)
    let u : Euc 2 := r0⁻¹ • (q - p_tor b j₂ i)
    have hu_sq : u ∈ r2bUnitSq := by
      have hr0p := hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)
      constructor
      · change |r0⁻¹ * (q 0 - p_tor b j₂ i 0)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0p), inv_mul_le_iff₀ hr0p, mul_one]; exact hq.1
      · change |r0⁻¹ * (q 1 - p_tor b j₂ i 1)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0p), inv_mul_le_iff₀ hr0p, mul_one]; exact hq.2
    have hq_eq' : p_tor b j₂ i + r0 • u = q := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)).ne', one_smul, add_sub_cancel]
    have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_t b j₂ i) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)).le]
      have h1 := swV3BSub32_r2bUnitSq_norm_le_two hu_sq
      have h2 : r0 ≤ rtay_t b j₂ i := hrsq_le (Sum.inr ⟨⟨b, j₂⟩, i⟩)
      have h3 := hrtt_dom b j₂ i
      nlinarith [hrsq0 (Sum.inr ⟨⟨b, j₂⟩, i⟩)]
    have hfq := (hloc_t b j₂ i (r0 • u) hru_ball).2
    rw [hq_eq'] at hfq
    have ha_in := (hTPull b j₂ i).1 u hu_sq
    have hb_in := (hTPull b j₂ i).2.1 u hu_sq
    have hQ := hCBt_Q b j₂ i _ (Metric.ball_subset_closedBall ha_in)
    have hloc_eq : r2bTorusLocalMap (q_hit b j₂ i).1 (q_hit b j₂ i).2
        (euc2ProdToEuc4 (a_t b j₂ i (r0 • u), b_t b j₂ i (r0 • u))) =
        torusThickMap (s32cRotS1 ((a_t b j₂ i (r0 • u)) 0) (q_hit b j₂ i).1).1
          (s32cRotS1 ((a_t b j₂ i (r0 • u)) 1) (q_hit b j₂ i).2).1 (b_t b j₂ i (r0 • u)) := by
      unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [← hfq, hloc_eq] at hyB
    by_cases hab : a = b
    · subst hab
      exact bdyV2_stage_torusPt_not_base (st a) j₂ (by linarith)
        ⟨b_t a j₂ i (r0 • u), mem_closedBall_zero_iff.mpr (by linarith)⟩ hyB
    · exact Set.disjoint_left.mp (hst_pw hab) (by rw [(st a).thickening_eq]; exact Or.inl hyB)
        (by rw [(st b).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
          ⟨((s32cRotS1 _ _, s32cRotS1 _ _), ⟨b_t b j₂ i (r0 • u), mem_closedBall_zero_iff.mpr (by linarith)⟩),
            ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩))
  let K_torCore_st (a : Fin N_st) : Set M :=
    ⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ ''
      ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)
  have hKtorCore_cl : ∀ a, IsClosed (K_torCore_st a) := fun a => isClosed_iUnion_of_finite fun j₂ =>
    ((v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))).image_of_continuousOn
      ((st a).contMDiffOn_torusMap j₂ |>.continuousOn.mono fun _ ⟨q, hq, hqe⟩ =>
        (st a).torus_subset_dom j₂ (hqe ▸ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩))).isClosed
  have hBaseParams : ∀ a : Fin N_st, ∃ (r_lo δ_u ε : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ cmin_b a i) ∧
      0 < δ_u ∧ 0 < ε ∧ ε < 1 / 4 ∧
      let B_box : Set Euc4 :=
        euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_clean a) ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := (st a).baseMap '' B_box
      S_box ⊆ U_sep_st a ∧ S_box ⊆ U_sh ∧
      Disjoint S_box (K_avoid_nobB ∪ K_bB) ∧ Disjoint S_box (f_sh '' parabLensBdry2D ∪ K_torSq_all ∪ K_torCore_st a) ∧
      (∀ x ∉ S_box, P x = x) ∧ (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ u ∈ A_clean a, ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P ((st a).baseMap (euc2ProdToEuc4 (u, v))) = (st a).baseMap (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_sh q) ∉ (st a).baseMap ''
        (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)) ∧
      (∀ i : Fin (S_base a).card, ∀ u ∈ Metric.closedBall (x_hit a i) (δx_b a i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ (st a).baseOpenDom ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sep_st a ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sh ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (K_avoid_nobB ∪ K_bB) ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (st a).toThickened.thickening) := fun a =>
    swV3BSub32_base_collar_params_v3b (st a) (hηr a).1
      (hAclean_cpt a) (hBgext_cpt a) (hAclean_sub_base a) (hBgext_sub a) (hRim_guard_ext a)
      (hUsep_st_open a) (hSt_in_sep a) hUsh_open (fun y hy => hSt_shell a y hy)
      hKav_nobB_cl hKbB_cl
      (((hBdry2D_cpt.image_of_continuousOn (hf_cont.mono hBdry2D_sub)).isClosed.union hKtorSq_cl).union
        (hKtorCore_cl a))
      ((hOpen_disj_nobB a).union_right (hOpen_disj_MB a)) (hAclean_nobB a)
      hf_cont (hf_guard_ext a) hFout_cpt Set.sdiff_subset
      (fun q hq u hu hEq =>
        have huB := hAclean_sub_base a hu
        have hmem : q ∈ P_base a := ⟨hq.1, u, huB, hEq⟩
        let i : Fin (S_base a).card := (eB a).symm ⟨q, (hPb_props a).1.mem_toFinset.mpr hmem⟩
        have hpi : p_base a i = q := by simp [p_base, i]
        hq.2 (Set.mem_iUnion.mpr ⟨Sum.inl ⟨a, i⟩, by
          change |q 0 - p_base a i 0| < _ ∧ |q 1 - p_base a i 1| < _
          rw [hpi]; simp [hrsq0 (Sum.inl ⟨a, i⟩)]⟩))
      (fun r₀ hr₀ => by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huC, hv1, hv2⟩, rfl⟩, rfl⟩ ((hbd | hts) | htc)
        · have hu := hAclean_sub_base a huC
          rcases hbd with ⟨q, hq, hqe⟩
          rw [hf_bdry q hq] at hqe
          have hq4 : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] ∈ parabLensBdry4D := ⟨by simp, by simp, hq.1, hq.2⟩
          have hmem_st : (st a).baseMap (euc2ProdToEuc4 (u, v)) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]
            exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
              ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩
          rw [← hqe] at hmem_st
          exact Set.disjoint_left.mp (hΦ_disj_st a)
            ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D hq4, rfl⟩ hmem_st
        · have hu := hAclean_sub_base a huC
          exact Set.disjoint_left.mp (hKtorSq_disj_base a)
            ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
              ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩ hts
        · have hu := hAclean_sub_base a huC
          rcases Set.mem_iUnion.mp htc with ⟨j₂, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hpe⟩
          by_cases hgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
          · have hmem_base : (st a).baseMap (euc2ProdToEuc4 (u, v)) ∈
                (st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos) :=
              ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩,
                ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩, rfl⟩
            rw [← hpe] at hmem_base
            exact bdyV2_stage_torusPt_not_base (st a) j₂ hgt ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ hmem_base
          · have heq16 : (θ, φ) ∈ torusPuncturedBdry := le_antisymm (not_lt.mp hgt) hq
            let α := ((st a).seamParam j₂).symm ⟨(θ, φ), heq16⟩
            have hsp : ((st a).seamParam j₂ α).1 = (θ, φ) :=
              congrArg Subtype.val (((st a).seamParam j₂).apply_symm_apply _)
            have hgl := (st a).seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), α.2⟩
            have hgl' : (st a).baseMap (euc2ProdToEuc4
                  (punctureCenter (st a).toThickened.genus j₂ +
                    punctureRadius (st a).toThickened.genus • α.1, 0)) =
                (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) :=
              hgl.trans (congrArg (fun z => (st a).torusMap j₂ (torusThickMap z.1.1 z.2.1 0)) hsp)
            have hd : ‖(punctureCenter (st a).toThickened.genus j₂ +
                  punctureRadius (st a).toThickened.genus • α.1) -
                punctureCenter (st a).toThickened.genus j₂‖ = punctureRadius (st a).toThickened.genus := by
              rw [add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (punctureRadius_pos (st a).genus_pos).le,
                norm_eq_one_of_boundaryS1, mul_one]
            have hze := (st a).injOn_base
              ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, (hηr a).1])⟩, ⟨v, mem_closedBall_zero_iff.mpr hv2⟩), hu.2, rfl⟩
              ⟨(⟨_, mem_closedBall_zero_iff.mpr ((punctureBall_norm_lt_quarter (st a).genus_pos j₂ hd.le).le.trans (by norm_num))⟩,
                ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
                punctureSeam_subset_puncturedDiscBase (st a).genus_pos j₂ hd, rfl⟩
              (hpe.symm.trans hgl'.symm)
            have hv0 : v = 0 := by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
            rw [hv0, norm_zero] at hv1; linarith)
      (x_hit a) (δx_b a) (cmin_b a) (hδxb0 a) (hcmin_b0 a) (hCBb_A a) (hCBb_disj a)
  choose rlo_b δu_b ε_b P_base hrlo_b0 hrlo_b_half hrlo_b_cmin hδub0 hεb0 hεb_lt
    hSb_sep hSb_sh hSb_av hSb_bad hPb_out hPb_in hPb_rad hPb_clr hPb_hitCol using hBaseParams
  let S_base_box (a : Fin N_st) : Set M := (st a).baseMap ''
    (euc2ProdToEuc4 '' (Metric.cthickening (δu_b a) (A_clean a) ×ˢ
      {v : Euc 2 | rlo_b a / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b a}))
  obtain ⟨P_base_all, hPba_out, hPba_in, hPba_U, hPba_Z⟩ := sub32Asm_foldr_pushout_props P_base S_base_box
    (fun a b hab => (hUsep_st_pw hab).mono (hSb_sep a) (hSb_sep b)) hPb_out hPb_in
  let f_mid : Euc 2 → M := fun q => P_base_all (f_sh q)
  have hfm_cont : ContinuousOn f_mid parabLens2D := P_base_all.continuous.comp_continuousOn hf_cont
  have hfm_bdry : ∀ q ∈ parabLensBdry2D, f_mid q = f_sh q := fun q hq =>
    hPba_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hSb_bad a) ha (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hfm_pre : Disjoint (f_mid '' parabLens2D) K_pre := Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hK => by
    have hdisj : ∀ a, Disjoint (S_base_box a) K_pre := fun a =>
      (hSb_av a).mono_right fun y hy => by
        rcases hy with hk | hb
        · exact Or.inl (Or.inl hk)
        · exact Or.inr hb
    rw [← hEq, hPba_Z K_pre hdisj] at hK
    exact Set.disjoint_left.mp hf_pre ⟨q, hq, rfl⟩ hK
  have hfm_MB_iff : ∀ q : Euc 2, f_mid q ∈ K_MB ↔ f_sh q ∈ K_MB := fun q =>
    hPba_Z K_MB (fun a => (hSb_av a).mono_right (Set.subset_union_right.trans Set.subset_union_left)) (f_sh q)
  have hfm_sh : ∀ q ∈ parabLens2D, f_mid q ∈ U_sh := fun q hq => hPba_U U_sh hSb_sh (f_sh q) (hf_sh q hq)
  have hfm_noBase : ∀ a : Fin N_st, Disjoint (f_mid '' F_out)
      ((st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)) := by
    intro a; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hmem
    have hmem_st : f_mid q ∈ (st a).toThickened.thickening := by rw [(st a).thickening_eq]; exact Or.inl hmem
    by_cases hS : f_sh q ∈ S_base_box a
    · exact hPb_clr a q hq (by simpa [f_mid, hPba_in a (f_sh q) hS] using hmem)
    · by_cases hAny : f_sh q ∈ ⋃ b : Fin N_st, S_base_box b
      · rcases Set.mem_iUnion.mp hAny with ⟨b, hb⟩
        have hba : b ≠ a := fun h => hS (h ▸ hb)
        have h1 : f_mid q ∈ S_base_box b := by dsimp only [f_mid]; rw [hPba_in b _ hb]; exact hPb_in b _ hb
        exact Set.disjoint_left.mp (hUsep_st_pw hba) (hSb_sep b h1) (hSt_in_sep a hmem_st)
      · have heq : f_mid q = P_base a (f_sh q) := by
          dsimp only [f_mid]; rw [hPba_out _ hAny, hPb_out a _ hS]
        exact hPb_clr a q hq (heq ▸ hmem)
  have hfm_noTorCore : ∀ a j₂, ∀ q ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_mid q ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) := by
    intro a j₂ q hq θ φ hθφ hEq
    have hdisj_tc : ∀ b : Fin N_st, Disjoint (S_base_box b) (K_torCore_st a) := fun b => by
      by_cases hba : b = a
      · subst hba; exact (hSb_bad b).mono_right Set.subset_union_right
      · refine (hUsep_st_pw hba).mono (hSb_sep b) fun y hy => hSt_in_sep a ?_
        rcases Set.mem_iUnion.mp hy with ⟨j₃, _, ⟨t, ht, rfl⟩, rfl⟩
        rw [(st a).thickening_eq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, _, ⟨(t, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨ht, trivial⟩, rfl⟩, rfl⟩)
    have hmem_tc : f_mid q ∈ K_torCore_st a := by
      rw [hEq]; exact Set.mem_iUnion.mpr ⟨j₂, _, ⟨(θ, φ), hθφ, rfl⟩, rfl⟩
    have hsh_tc : f_sh q ∈ K_torCore_st a := (hPba_Z (K_torCore_st a) hdisj_tc (f_sh q)).mp hmem_tc
    rcases Set.mem_iUnion.mp hsh_tc with ⟨j₃, _, ⟨t, ht, rfl⟩, hpe⟩
    have hmem : q ∈ P_tor a j₃ := ⟨hq.1, t, ht, hpe.symm⟩
    let i : Fin (S_tor a j₃).card := (eT a j₃).symm ⟨q, (hPt_props a j₃).1.mem_toFinset.mpr hmem⟩
    have hpi : p_tor a j₃ i = q := by simp [p_tor, i]
    exact hq.2 (Set.mem_iUnion.mpr ⟨Sum.inr ⟨⟨a, j₃⟩, i⟩, by
      change |q 0 - p_tor a j₃ i 0| < _ ∧ |q 1 - p_tor a j₃ i 1| < _
      rw [hpi]; simp [hrsq0 (Sum.inr ⟨⟨a, j₃⟩, i⟩)]⟩)
  have hfm_on_baseBdry : ∀ a i, ∀ u ∈ r2bUnitSqBdry,
      f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • u) =
        (st a).baseMap (euc2ProdToEuc4
          (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u),
           (1 + ε_b a) • (r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • u))).1)) := by
    intro a i u hu
    let r0 := r_sq_hit (Sum.inl ⟨a, i⟩)
    have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_b a i) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inl ⟨a, i⟩)).le]
      have h1 := swV3BSub32_r2bUnitSq_norm_le_two (r2bUnitSqBdry_subset hu)
      have h2 : r0 ≤ rtay_b a i := hrsq_le (Sum.inl ⟨a, i⟩)
      have h3 := hrtb_dom a i
      nlinarith [hrsq0 (Sum.inl ⟨a, i⟩)]
    have hfq := (hloc_b a i (r0 • u) hru_ball).2
    have ha_in := hCBb_A a i (Metric.ball_subset_closedBall ((hBPull a i).1 u (r2bUnitSqBdry_subset hu)))
    have hb_hi := (hBPull a i).2.1 u (r2bUnitSqBdry_subset hu)
    have hb_lo : rlo_b a ≤ ‖b_b a i (r0 • u)‖ := (hrlo_b_cmin a i).trans (hcmin_b_le a i u hu)
    have hmem_S : f_sh (p_base a i + r0 • u) ∈ S_base_box a := by
      rw [← hfq]
      exact ⟨_, ⟨(a_b a i (r0 • u), b_b a i (r0 • u)),
        ⟨Metric.self_subset_cthickening (A_clean a) ha_in, by linarith [hrlo_b0 a], by linarith [hεb0 a]⟩, rfl⟩, rfl⟩
    dsimp only [f_mid]; rw [hPba_in a _ hmem_S, ← hfq, hPb_rad a _ ha_in _ hb_lo (by linarith [hεb0 a])]
    rw [swV3BSub32_rad_smul_eq_projS1 (1 + ε_b a) (norm_pos_iff.mp (lt_of_lt_of_le (hrlo_b0 a) hb_lo))]
  have hfm_on_torSq : ∀ a j₂ i, ∀ q ∈ r2bClosedSq (p_tor a j₂ i) (r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)),
      f_mid q = f_sh q := fun a j₂ i q hq =>
    hPba_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨b, hb⟩
      exact Set.disjoint_left.mp (hSb_bad b) hb
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨a, j₂⟩, i⟩, q, hq, rfl⟩)))
  -- Step 3D: Simultaneous Torus Pushouts (`P_tor_all`) via compiled `Sub32Asm_04B2A.sub32Asm_torus_collar_params` VERBATIM
  -- (putting `K_bB` inside `K_bad_box`, since every torus avoids `K_bB` by `hTor_clear_bB`!)
  let eT_all : Fin (Fintype.card T_idx) ≃ T_idx := (Fintype.equivFin T_idx).symm
  have hTor_pw : Pairwise fun k₁ k₂ : Fin (Fintype.card T_idx) =>
      Disjoint ((st (eT_all k₁).1).torusMap (eT_all k₁).2 '' modelPuncturedTorus4D)
        ((st (eT_all k₂).1).torusMap (eT_all k₂).2 '' modelPuncturedTorus4D) := by
    intro k₁ k₂ hne
    have hne' : eT_all k₁ ≠ eT_all k₂ := fun h => hne (eT_all.injective h)
    suffices ∀ t₁ t₂ : T_idx, t₁ ≠ t₂ →
        Disjoint ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D)
          ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) from this _ _ hne'
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hne''
    by_cases ha : a₁ = a₂
    · subst ha; exact (st a₁).torus_pw_disjoint fun hj => hne'' (by subst hj; rfl)
    · refine (hst_pw ha).mono ?_ ?_
      · rw [(st a₁).thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₁, hy⟩)
      · rw [(st a₂).thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)
  obtain ⟨U_sep_tor, hUsep_tor_open, hTor_in_sep, hUsep_tor_pw⟩ :=
    sub32Asm_separating_opens_fin (fun k =>
      s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((st (eT_all k).1).contMDiffOn_torusMap (eT_all k).2).continuousOn.mono ((st (eT_all k).1).torus_subset_dom (eT_all k).2)))
      hTor_pw
  let K_baseFull_all : Set M := ⋃ a : Fin N_st, (st a).baseMap ''
    (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)
  have hKbf_cl : IsClosed K_baseFull_all := isClosed_iUnion_of_finite fun a => by
    let g := (st a).toThickened.genus; have hgp := (st a).genus_pos
    have hEq : euc2ProdToEuc4 '' (A_full a ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
      ext x; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩; exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    have hAfc : IsCompact (A_full a) := by
      have hcl : IsClosed (A_full a) := by
        have : A_full a = {u : Euc 2 | ‖u‖ ≤ 1} ∩
            ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full, g]
        rw [this]
        exact (isClosed_le continuous_norm continuous_const).inter <|
          isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1
    rw [← hEq]
    exact (((hAfc.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      ((st a).contMDiffOn_baseMap.continuousOn.mono (hEq ▸ (st a).base_subset_dom))).isClosed
  let K_baseCollar_all : Set M := ⋃ h : Hit_base_idx,
    (st h.1).baseMap '' (euc2ProdToEuc4 ''
      (Metric.closedBall (x_hit h.1 h.2) (δx_b h.1 h.2) ×ˢ Metric.sphere (0 : Euc 2) (1 + ε_b h.1)))
  have hKbc_cl : IsClosed K_baseCollar_all := isClosed_iUnion_of_finite fun ⟨a, i⟩ => by
    refine (((isCompact_closedBall (x_hit a i) (δx_b a i)).prod
      (isCompact_sphere (0 : Euc 2) (1 + ε_b a))).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono ?_) |>.isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hnv : ‖v‖ = 1 + ε_b a := mem_sphere_zero_iff_norm.mp hv
    have hv_eq : v = (1 + ε_b a) • ((1 + ε_b a)⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (by linarith [hεb0 a]), one_smul]
    let w : BoundaryS1 := ⟨(1 + ε_b a)⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hεb0 a])),
        hnv, inv_mul_cancel₀ (by linarith [hεb0 a])]⟩
    rw [hv_eq]
    exact (hPb_hitCol a i u hu (1 + ε_b a) (by linarith [hεb0 a]) le_rfl w).1
  have hTorParams : ∀ k : Fin (Fintype.card T_idx),
      let a := (eT_all k).1; let j₂ := (eT_all k).2
      ∃ (η_Q r_lo ε : ℝ) (P : C(M, M)),
        0 < η_Q ∧ η_Q ≤ η_Q_hit ∧ 0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ cmin_t a j₂ i) ∧
        0 < ε ∧ ε < 1 / 4 ∧
        let B_tor : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
        let S_box : Set M := (st a).torusMap j₂ '' B_tor
        S_box ⊆ U_sep_tor k ∧ S_box ⊆ U_sh ∧
        Disjoint S_box K_avoid_nobB ∧
        Disjoint S_box ((f_sh '' parabLensBdry2D ∪ K_baseFull_all ∪ K_baseCollar_all) ∪ K_bB) ∧
        (∀ x ∉ S_box, P x = x) ∧ (∀ x ∈ S_box, P x ∈ S_box) ∧
        (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
          ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
          P ((st a).torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
            (st a).torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
        (∀ q ∈ F_out, P (f_mid q) ∉ (st a).torusMap j₂ '' modelPuncturedTorus4D) ∧
        (∀ i : Fin (S_tor a j₂).card, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t a j₂ i),
          ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
            r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1)) ∈ (st a).torusOpenDom j₂ ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep_tor k ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid_nobB ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉
              ((f_sh '' parabLensBdry2D ∪ K_baseFull_all ∪ K_baseCollar_all) ∪ K_bB) ∧
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉
              (st a).toThickened.thickening) := fun k => by
    let a := (eT_all k).1; let j₂ := (eT_all k).2
    refine sub32Asm_torus_collar_params (st a) j₂ hηQhit0
      (hUsep_tor_open k) (hTor_in_sep k) hUsh_open
      (fun y hy => hSt_shell a y (by rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)))
      hKav_nobB_cl
      ((((hBdry2D_cpt.image_of_continuousOn (hf_cont.mono hBdry2D_sub)).isClosed.union hKbf_cl).union hKbc_cl).union hKbB_cl)
      ((hOpen_disj_nobB a).union_right (hOpen_disj_MB a))
      (fun η₀ hη₀ => by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩, rfl⟩ (((hbd | hbf) | hbc) | hkb)
        · rcases hbd with ⟨q, hqb, hqe⟩; rw [hf_bdry q hqb] at hqe
          have hq4 : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] ∈ parabLensBdry4D := ⟨by simp, by simp, hqb.1, hqb.2⟩
          have hq_ge : (1 / 16 : ℝ) + η₀ ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          have htor_in : (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩)
          rw [← hqe] at htor_in
          exact Set.disjoint_left.mp (hΦ_disj_st a)
            ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D hq4, rfl⟩ htor_in
        · rcases Set.mem_iUnion.mp hbf with ⟨b, hb⟩
          have hq_ge : (1 / 16 : ℝ) + η₀ ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          by_cases hab : b = a
          · exact bdyV2_stage_torusPt_not_base (st a) j₂ (by linarith) v (hab ▸ hb)
          · exact Set.disjoint_left.mp (hst_pw hab) (by rw [(st b).thickening_eq]; exact Or.inl hb)
              (by rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
                ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩))
        · rcases Set.mem_iUnion.mp hbc with ⟨⟨b, i⟩, _, ⟨⟨u, wv⟩, ⟨hu, hwv⟩, rfl⟩, hpe⟩
          have hnv : ‖wv‖ = 1 + ε_b b := mem_sphere_zero_iff_norm.mp hwv
          let w : BoundaryS1 := ⟨(1 + ε_b b)⁻¹ • wv, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hεb0 b])),
              hnv, inv_mul_cancel₀ (by linarith [hεb0 b])]⟩
          have hwv_eq : wv = (1 + ε_b b) • w.1 := by
            dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (by linarith [hεb0 b]), one_smul]
          rw [hwv_eq] at hpe
          have hhc := hPb_hitCol b i u hu (1 + ε_b b) (by linarith [hεb0 b]) le_rfl w
          have htor_in : (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith [show 1 / 16 + η₀ ≤ _ from hq], trivial⟩, rfl⟩, rfl⟩)
          by_cases hab : b = a
          · subst hab; exact hhc.2.2.2.2 (hpe ▸ htor_in)
          · exact Set.disjoint_left.mp (hUsep_st_pw hab) hhc.2.1 (hSt_in_sep a (hpe ▸ htor_in))
        · have hq_ge : (1 / 16 : ℝ) + η₀ ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          exact Set.disjoint_left.mp (hTor_clear_bB a j₂)
            ⟨_, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩, rfl⟩ hkb)
      hfm_cont hFout_cpt Set.sdiff_subset (hfm_noBase a) (hfm_noTorCore a j₂)
      (fun i => (q_hit a j₂ i).1) (fun i => (q_hit a j₂ i).2) (δx_t a j₂) (cmin_t a j₂)
      (hδxt0 a j₂) (hcmin_t0 a j₂) (hCBt_Q a j₂)
  choose ηQ_t rlo_t ε_t P_tor hηQt0 hηQt_le hrlo_t0 hrlo_t_half hrlo_t_cmin hεt0 hεt_lt
    hSt_sep hSt_sh hSt_av hSt_bad hPt_out hPt_in hPt_rad hPt_clr hPt_hitCol using hTorParams
  let S_tor_box (k : Fin (Fintype.card T_idx)) : Set M := (st (eT_all k).1).torusMap (eT_all k).2 ''
    ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQ_t k / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
        {v : Euc 2 | rlo_t k / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t k}))
  obtain ⟨P_tor_all, hPta_out, hPta_in, hPta_U, hPta_Z⟩ := sub32Asm_foldr_pushout_props P_tor S_tor_box
    (fun k₁ k₂ hne => (hUsep_tor_pw hne).mono (hSt_sep k₁) (hSt_sep k₂)) hPt_out hPt_in
  let f_pushed : Euc 2 → M := fun q => P_tor_all (f_mid q)
  have hfp_cont : ContinuousOn f_pushed parabLens2D := P_tor_all.continuous.comp_continuousOn hfm_cont
  have hfp_bdry : ∀ q ∈ parabLensBdry2D, f_pushed q = f_sh q := fun q hq => by
    dsimp only [f_pushed]; rw [hfm_bdry q hq]
    exact hPta_out (f_sh q) fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hSt_bad k) hk (Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  have hfp_pre : Disjoint (f_pushed '' parabLens2D) K_pre := Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hK => by
    have hdisj : ∀ k, Disjoint (S_tor_box k) K_pre := fun k =>
      Disjoint.union_right ((hSt_av k).mono_right Set.subset_union_left)
        ((hSt_bad k).mono_right Set.subset_union_right)
    rw [← hEq, hPta_Z K_pre hdisj] at hK
    exact Set.disjoint_left.mp hfm_pre ⟨q, hq, rfl⟩ hK
  have hfp_MB_iff : ∀ q : Euc 2, f_pushed q ∈ K_MB ↔ f_sh q ∈ K_MB := fun q =>
    (hPta_Z K_MB (fun k => (hSt_av k).mono_right Set.subset_union_right) (f_mid q)).trans (hfm_MB_iff q)
  have hfp_sh : ∀ q ∈ parabLens2D, f_pushed q ∈ U_sh := fun q hq => hPta_U U_sh hSt_sh (f_mid q) (hfm_sh q hq)
  have hfp_Fout_clear : Disjoint (f_pushed '' F_out) K_st_all := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hm
    rcases Set.mem_iUnion.mp hm with ⟨a, ha⟩
    rw [(st a).thickening_eq] at ha
    rcases ha with hkb | htu
    · have hbase_mem : f_pushed q ∈ K_baseFull_all := Set.mem_iUnion.mpr ⟨a, hkb⟩
      rw [hPta_Z K_baseFull_all (fun k => (hSt_bad k).mono_right
        ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left))] at hbase_mem
      rcases Set.mem_iUnion.mp hbase_mem with ⟨b, hbb⟩
      exact Set.disjoint_left.mp (hfm_noBase b) ⟨q, hq, rfl⟩ hbb
    · rcases Set.mem_iUnion.mp htu with ⟨j₂, hmt⟩
      obtain ⟨k, hEq_t⟩ : ∃ k : Fin (Fintype.card T_idx), eT_all k = ⟨a, j₂⟩ :=
        ⟨eT_all.symm ⟨a, j₂⟩, eT_all.apply_symm_apply ⟨a, j₂⟩⟩
      have hTorImg_eq : ∀ {t₁ t₂ : T_idx}, t₁ = t₂ →
          ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D) =
            ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) := fun h => by subst h; rfl
      have hmt_k : f_pushed q ∈ (st (eT_all k).1).torusMap (eT_all k).2 '' modelPuncturedTorus4D := by
        rw [hTorImg_eq hEq_t]; exact hmt
      by_cases hS : f_mid q ∈ S_tor_box k
      · have hEq_k : f_pushed q = P_tor k (f_mid q) := hPta_in k _ hS
        exact hPt_clr k q hq (hEq_k ▸ hmt_k)
      · by_cases hAny : f_mid q ∈ ⋃ k' : Fin (Fintype.card T_idx), S_tor_box k'
        · rcases Set.mem_iUnion.mp hAny with ⟨k', hk'⟩
          have hne : k' ≠ k := fun h => hS (h ▸ hk')
          have h1 : f_pushed q ∈ S_tor_box k' := by dsimp only [f_pushed]; rw [hPta_in k' _ hk']; exact hPt_in k' _ hk'
          exact Set.disjoint_left.mp (hUsep_tor_pw hne) (hSt_sep k' h1) (hTor_in_sep k hmt_k)
        · have hEq_k : f_pushed q = P_tor k (f_mid q) := by
            dsimp only [f_pushed]; rw [hPta_out _ hAny, hPt_out k _ hS]
          exact hPt_clr k q hq (hEq_k ▸ hmt_k)
  -- Step 4: Construct per-hit vertical-corridor square caps!
  have hCap_each : ∀ idx : Fin (Fintype.card I_hit),
      ∃ G : Euc 2 → M,
        ContinuousOn G r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G u = f_pushed (p_hit_of (eH idx) + r_sq_hit (eH idx) • u)) ∧
        Disjoint (G '' r2bUnitSq) K_bad_cap ∧
        G '' r2bUnitSq ⊆ U_sh ∧
        (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
    intro idx
    cases h_cur : eH idx with
    | inl bi =>
      rcases bi with ⟨a, i⟩
      have htr_i := hPb_tr a (p_base a i) (hp_base_mem a i).1 (x_hit a i) (hx_inA a i) (hx_eq a i)
      have hx_nobB : (st a).baseMap (euc2ProdToEuc4 (x_hit a i, 0)) ∉ K_bB := fun hkb =>
        Set.disjoint_left.mp hf_pre ⟨p_base a i, (hp_base_mem a i).1, hx_eq a i⟩ (Or.inr hkb)
      refine swV3BSub32_build_base_corridor_cap (st a) (hεb0 a) (hδxb0 a i)
        (fun u hu s hs1 hs2 w => (hPb_hitCol a i u hu s hs1 hs2 w).1)
        (fun u hu s hs1 hs2 w => by
          have hc := hPb_hitCol a i u hu s hs1 hs2 w
          refine ⟨fun hm => hm.elim (fun hkp => hc.2.2.2.1 (Or.inl (Or.inl hkp))) (fun hst => ?_),
            fun hkb => hc.2.2.2.1 (Or.inr hkb),
            fun hkm => hc.2.2.2.1 (Or.inl (Or.inr hkm)), hc.2.2.1⟩
          rcases Set.mem_iUnion.mp hst with ⟨b, hb⟩
          by_cases hab : b = a
          · subst hab; exact hc.2.2.2.2 hb
          · exact Set.disjoint_left.mp (hUsep_st_pw (Ne.symm hab)) hc.2.1 (hSt_in_sep b hb))
        (hBaseCor a (x_hit a i) (by linarith [htr_i.2.1, (hηr a).1]) htr_i.2.2.1 hx_nobB)
        (fun u => f_pushed (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • u))
        (sgn_b a i) (PH_b a i) (hPHb_in a i) (fun z => by
          have h1 : f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) =
              (st a).baseMap (euc2ProdToEuc4
                (a_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z),
                 (1 + ε_b a) • (r2bProjS1 (b_b a i (r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z))).1)) :=
            hfm_on_baseBdry a i (bdyV2SqLift z) (bdyV2SqLift_mem_bdry z)
          have hcol : f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) ∈ K_baseCollar_all := by
            rw [h1]
            refine Set.mem_iUnion.mpr ⟨⟨a, i⟩, _, ⟨(a_b a i _, (1 + ε_b a) • (r2bProjS1 _).1),
              ⟨Metric.ball_subset_closedBall ((hBPull a i).1 _ (r2bUnitSqBdry_subset (bdyV2SqLift_mem_bdry z))),
               by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by linarith [hεb0 a]),
                 norm_eq_one_of_boundaryS1, mul_one]⟩, rfl⟩, rfl⟩
          have hfix : f_pushed (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) =
              f_mid (p_base a i + r_sq_hit (Sum.inl ⟨a, i⟩) • bdyV2SqLift z) :=
            hPta_out _ fun hm => by
              rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
              exact Set.disjoint_left.mp (hSt_bad k) hk (Or.inl (Or.inr hcol))
          rw [hfix, h1, hPHb0 a i z])
        (hPHb1 a i)
    | inr ti =>
      rcases ti with ⟨⟨a, j₂⟩, i⟩
      obtain ⟨k, hk_eq⟩ : ∃ k : Fin (Fintype.card T_idx), eT_all k = ⟨a, j₂⟩ :=
        ⟨eT_all.symm ⟨a, j₂⟩, eT_all.apply_symm_apply ⟨a, j₂⟩⟩
      have hTorAll_at : ∀ t : T_idx, eT_all k = t →
          (∀ i' : Fin (S_tor t.1 t.2).card, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t t.1 t.2 i'),
            ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t k → ∀ w : BoundaryS1,
              r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1)) ∈ (st t.1).torusOpenDom t.2 ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep_tor k ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid_nobB ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_bB ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_baseFull_all ∧
              (st t.1).torusMap t.2 (r2bTorusLocalMap (q_hit t.1 t.2 i').1 (q_hit t.1 t.2 i').2 (euc2ProdToEuc4 (u, s • w.1))) ∉
                (st t.1).toThickened.thickening) ∧
          (∀ i' : Fin (S_tor t.1 t.2).card, rlo_t k ≤ cmin_t t.1 t.2 i') ∧
          (∀ θ φ : BoundaryS1, 1 / 16 + ηQ_t k / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
            ∀ v : Euc 2, rlo_t k / 2 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε_t k →
              (st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 v) ∈ S_tor_box k) ∧
          (∀ θ φ : BoundaryS1, 1 / 16 + ηQ_t k ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
            ∀ v : Euc 2, rlo_t k ≤ ‖v‖ → ‖v‖ ≤ 1 + ε_t k →
              P_tor k ((st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 v)) =
                (st t.1).torusMap t.2 (torusThickMap θ.1 φ.1 (((1 + ε_t k) / ‖v‖) • v))) := by
        intro t ht; subst ht
        exact ⟨fun i' u hu s hs1 hs2 w => by
            have h1 := hPt_hitCol k i' u hu s hs1 hs2 w
            exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
              fun hkb => h1.2.2.2.2.1 (Or.inr hkb),
              fun hb => h1.2.2.2.2.1 (Or.inl (Or.inl (Or.inr hb))),
              h1.2.2.2.2.2⟩,
          hrlo_t_cmin k,
          fun θ φ hq v hv1 hv2 => ⟨_, ⟨((θ, φ), v), ⟨hq, hv1, hv2⟩, rfl⟩, rfl⟩,
          hPt_rad k⟩
      obtain ⟨hCol_k_all, hrlo_k_all, hSk_all, hRad_k_all⟩ := hTorAll_at ⟨a, j₂⟩ hk_eq
      have hCol_k := hCol_k_all i
      have hCol_not_st : ∀ u ∈ Metric.closedBall (0 : Euc 2) (δx_t a j₂ i),
          ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t k → ∀ w : BoundaryS1,
            (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∉ K_st_all := by
        intro u hu s hs1 hs2 w hm
        have hc := hCol_k u hu s hs1 hs2 w
        rcases Set.mem_iUnion.mp hm with ⟨b, hb⟩
        rw [(st b).thickening_eq] at hb
        rcases hb with hbf | htu
        · exact hc.2.2.2.2.2.1 (Set.mem_iUnion.mpr ⟨b, hbf⟩)
        · rcases Set.mem_iUnion.mp htu with ⟨j₃, hmt⟩
          obtain ⟨k', hk'_eq⟩ : ∃ k' : Fin (Fintype.card T_idx), eT_all k' = ⟨b, j₃⟩ :=
            ⟨eT_all.symm ⟨b, j₃⟩, eT_all.apply_symm_apply ⟨b, j₃⟩⟩
          by_cases hkk : k' = k
          · have hbj : (⟨b, j₃⟩ : T_idx) = ⟨a, j₂⟩ := by
              rw [← hk'_eq, ← hk_eq]; exact congrArg eT_all hkk
            injection hbj with hba hjj; subst hba
            exact hc.2.2.2.2.2.2 (by rw [(st b).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, hmt⟩))
          · have hTorImg_eq' : ∀ {t₁ t₂ : T_idx}, t₁ = t₂ →
                ((st t₁.1).torusMap t₁.2 '' modelPuncturedTorus4D) =
                  ((st t₂.1).torusMap t₂.2 '' modelPuncturedTorus4D) := fun h => by subst h; rfl
            have h2 : (st a).torusMap j₂ (r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2 (euc2ProdToEuc4 (u, s • w.1))) ∈
                (st (eT_all k').1).torusMap (eT_all k').2 '' modelPuncturedTorus4D := by
              rw [hTorImg_eq' hk'_eq]; exact hmt
            exact Set.disjoint_left.mp (hUsep_tor_pw (Ne.symm hkk)) hc.2.1 (hTor_in_sep k' h2)
      refine swV3BSub32_build_torus_corridor_cap (st a) j₂ (q_hit a j₂ i) (hεt0 k) (hδxt0 a j₂ i)
        (fun u hu s hs1 hs2 w => (hCol_k u hu s hs1 hs2 w).1)
        (fun u hu s hs1 hs2 w => by
          have hc := hCol_k u hu s hs1 hs2 w
          have hns := hCol_not_st u hu s hs1 hs2 w
          exact ⟨fun hm => hm.elim (fun hkp => hc.2.2.2.1 (Or.inl hkp)) hns,
            hc.2.2.2.2.1,
            fun hkm => hc.2.2.2.1 (Or.inr hkm), hc.2.2.1⟩)
        (hTorCor a j₂ (q_hit a j₂ i).1 (q_hit a j₂ i).2 (hq_inT a j₂ i))
        (fun u => f_pushed (p_tor a j₂ i + r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩) • u))
        (sgn_t a j₂ i) (PH_t a j₂ i) (hPHt_in a j₂ i) (fun z => by
          let r0 := r_sq_hit (Sum.inr ⟨⟨a, j₂⟩, i⟩)
          let u := bdyV2SqLift z
          have hu_bdry : u ∈ r2bUnitSqBdry := bdyV2SqLift_mem_bdry z
          have hu_sq : u ∈ r2bUnitSq := r2bUnitSqBdry_subset hu_bdry
          have hq_sq : p_tor a j₂ i + r0 • u ∈ r2bClosedSq (p_tor a j₂ i) r0 := by
            constructor
            · change |p_tor a j₂ i 0 + r0 * u 0 - p_tor a j₂ i 0| ≤ r0
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))]
              nlinarith [hu_sq.1, hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
            · change |p_tor a j₂ i 1 + r0 * u 1 - p_tor a j₂ i 1| ≤ r0
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩))]
              nlinarith [hu_sq.2, hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
          have hru_ball : r0 • u ∈ Metric.ball (0 : Euc 2) (rdom_t a j₂ i) := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)).le]
            have h1 := swV3BSub32_r2bUnitSq_norm_le_two hu_sq
            have h2 : r0 ≤ rtay_t a j₂ i := hrsq_le (Sum.inr ⟨⟨a, j₂⟩, i⟩)
            have h3 := hrtt_dom a j₂ i
            nlinarith [hrsq0 (Sum.inr ⟨⟨a, j₂⟩, i⟩)]
          have hfq := (hloc_t a j₂ i (r0 • u) hru_ball).2
          have hloc_eq : r2bTorusLocalMap (q_hit a j₂ i).1 (q_hit a j₂ i).2
              (euc2ProdToEuc4 (a_t a j₂ i (r0 • u), b_t a j₂ i (r0 • u))) =
              torusThickMap (s32cRotS1 ((a_t a j₂ i (r0 • u)) 0) (q_hit a j₂ i).1).1
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 1) (q_hit a j₂ i).2).1 (b_t a j₂ i (r0 • u)) := by
            unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          have hQ_ge := hCBt_Q a j₂ i _ (Metric.ball_subset_closedBall ((hTPull a j₂ i).1 u hu_sq))
          have hb_hi := (hTPull a j₂ i).2.1 u hu_sq
          have hb_lo_k : rlo_t k ≤ ‖b_t a j₂ i (r0 • u)‖ :=
            (hrlo_k_all i).trans (hcmin_t_le a j₂ i u hu_bdry)
          have hmem_Sk : f_mid (p_tor a j₂ i + r0 • u) ∈ S_tor_box k := by
            rw [hfm_on_torSq a j₂ i _ hq_sq, ← hfq, hloc_eq]
            exact hSk_all (s32cRotS1 _ _) (s32cRotS1 _ _) (by linarith [hηQt_le k, hηQt0 k])
              (b_t a j₂ i (r0 • u)) (by linarith [hrlo_t0 k]) (by linarith [hεt0 k])
          have hpush_eq : f_pushed (p_tor a j₂ i + r0 • u) =
              (st a).torusMap j₂ (torusThickMap
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 0) (q_hit a j₂ i).1).1
                (s32cRotS1 ((a_t a j₂ i (r0 • u)) 1) (q_hit a j₂ i).2).1
                (((1 + ε_t k) / ‖b_t a j₂ i (r0 • u)‖) • b_t a j₂ i (r0 • u))) := by
            dsimp only [f_pushed]; rw [hPta_in k _ hmem_Sk, hfm_on_torSq a j₂ i _ hq_sq, ← hfq, hloc_eq]
            exact hRad_k_all (s32cRotS1 _ _) (s32cRotS1 _ _) (by linarith [hηQt_le k])
              (b_t a j₂ i (r0 • u)) hb_lo_k (by linarith [hεt0 k])
          rw [hpush_eq, swV3BSub32_rad_smul_eq_projS1 (1 + ε_t k) (norm_pos_iff.mp (lt_of_lt_of_le (hrlo_t0 k) hb_lo_k)),
            hPHt0 a j₂ i z]
          unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl)
        (hPHt1 a j₂ i)
  choose G hG_cont hG_bdry hG_disj hG_sh hG_vert using hCap_each
  -- Final Step: ONE call to `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor`!
  have hStrip_pw : Pairwise fun idx₁ idx₂ : Fin (Fintype.card I_hit) =>
      Disjoint (Set.Icc ((p_hit_of (eH idx₁)) 0 - r_sq_hit (eH idx₁)) ((p_hit_of (eH idx₁)) 0 + r_sq_hit (eH idx₁)))
        (Set.Icc ((p_hit_of (eH idx₂)) 0 - r_sq_hit (eH idx₂)) ((p_hit_of (eH idx₂)) 0 + r_sq_hit (eH idx₂))) := by
    intro idx₁ idx₂ hne
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hne_p : p_hit_of (eH idx₁) ≠ p_hit_of (eH idx₂) := fun h => hne (eH.injective (hp_hit_inj h))
    have hg1 := hrsq_gap (eH idx₁) (p_hit_of (eH idx₂)) (hp_hit_all (eH idx₂)) hne_p.symm
    have hg2 := hrsq_gap (eH idx₂) (p_hit_of (eH idx₁)) (hp_hit_all (eH idx₁)) hne_p
    have hdiff : |(p_hit_of (eH idx₂)) 0 - (p_hit_of (eH idx₁)) 0| ≤ r_sq_hit (eH idx₁) + r_sq_hit (eH idx₂) := by
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
    rw [abs_sub_comm] at hg2; linarith
  have hfp_noMB_above : ∀ idx : Fin (Fintype.card I_hit), ∀ q ∈ parabLens2D,
      |q 0 - (p_hit_of (eH idx)) 0| ≤ r_sq_hit (eH idx) →
      (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx) ≤ q 1 → f_pushed q ∉ K_MB := by
    intro idx q hq hqx hqy hqMB
    rw [hfp_MB_iff q] at hqMB
    let z_top : Euc 2 := WithLp.toLp 2 ![q 0, (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx)]
    have hz_sq : z_top ∈ r2bClosedSq (p_hit_of (eH idx)) (r_sq_hit (eH idx)) :=
      ⟨by simpa [z_top] using hqx, by simp [z_top, abs_of_pos (hrsq0 (eH idx))]⟩
    have hz_int : z_top ∈ parabLensInt2D := hrsq_int (eH idx) hz_sq
    have hq0_lt : |q 0| < 1 := by simpa [z_top] using hz_int.1
    have hq_lo : q 0 ^ 2 - 1 < q 1 := by
      have h1 : q 0 ^ 2 - 1 < (p_hit_of (eH idx)) 1 + r_sq_hit (eH idx) := by simpa [z_top] using hz_int.2.1
      linarith
    by_cases htop : q 1 = 1 - q 0 ^ 2
    · exact hf_top_noMB q hq hq0_lt htop hqMB
    · have hq_int : q ∈ parabLensInt2D := ⟨hq0_lt, hq_lo, lt_of_le_of_ne hq.2.2 htop⟩
      have hq_ne : q ≠ p_hit_of (eH idx) := fun heq => by rw [heq] at hqy; linarith [hrsq0 (eH idx)]
      have hgap := hrsq_gap (eH idx) q (Or.inr ⟨hq_int, hqMB⟩) hq_ne
      linarith [hrsq0 (eH idx)]
  obtain ⟨f_core, hfc_cont, _, hfc_bdry, hfc_img, hfc_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hfp_cont
      (fun idx => hrsq0 (eH idx)) (fun idx => hrsq_int (eH idx)) hStrip_pw
      (fun q hq _ hkb => Set.disjoint_left.mp hfp_pre ⟨q, hq, rfl⟩ (Or.inr hkb))
      hfp_noMB_above G hG_cont hG_bdry hG_vert
  refine ⟨f_core, hfc_cont, fun q hq => (hfc_bdry q hq).trans ((hfp_bdry q hq).trans (hf_bdry q hq)), ?_, ?_, hfc_vert⟩
  · refine Set.disjoint_left.mpr fun y hy hBad => ?_
    rcases hfc_img hy with ⟨q, ⟨hqL, hqOut⟩, rfl⟩ | hU
    · have hqF : q ∈ F_out := ⟨hqL, fun hm => by
        rcases Set.mem_iUnion.mp hm with ⟨h, hh⟩
        exact hqOut (Set.mem_iUnion.mpr ⟨eH.symm h, by simpa using hh⟩)⟩
      rcases hBad with hkp | hst
      · exact Set.disjoint_left.mp hfp_pre ⟨q, hqL, rfl⟩ (Or.inl hkp)
      · exact Set.disjoint_left.mp hfp_Fout_clear ⟨q, hqF, rfl⟩ hst
    · rcases Set.mem_iUnion.mp hU with ⟨idx, hidx⟩
      exact Set.disjoint_left.mp (hG_disj idx) hidx hBad
  · intro q hq
    rcases hfc_img ⟨q, hq, rfl⟩ with ⟨q', ⟨hq'L, _⟩, hEq⟩ | hU
    · rw [← hEq]; exact hfp_sh q' hq'L
    · rcases Set.mem_iUnion.mp hU with ⟨idx, hidx⟩; exact hG_sh idx hidx

end Pass2BV3BOnePassEngine

#print axioms swV3BSub32_base_bB_guard_trim
#print axioms swV3BSub32_surfaceStage_pushdown_one_v3b
#print axioms swV3BSub32_base_hit_local_data_clean
#print axioms swV3BSub32_base_collar_params_v3b
#print axioms swV3BSub32_onePass_GB_family_engine_v3b

end Poincare4DModern.Core
