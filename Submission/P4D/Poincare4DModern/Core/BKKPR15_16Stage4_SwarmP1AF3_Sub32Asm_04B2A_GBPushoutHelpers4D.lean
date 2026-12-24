import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B1_GBResmoothAndShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Assembly — Module 04B2A: One-Pass `GB` Separating Opens & Simultaneous Collar Pushout Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2A_GBPushoutHelpers4D`)

Modular geometric helpers for Step 3 of the acyclic ONE-PASS simultaneous Stage-2 `GB` push-down engine:
1. `sub32Asm_separating_opens_fin`: pairwise-disjoint open neighborhoods of any finite family of
   pairwise-disjoint compact sets in a metric space.
2. `sub32Asm_base_collar_params`: per-stage base radial pushout (`r2b_chart_radial_pushout_box`)
   inside a separating open `U_sep`, preserving rim guard, avoiding `K_avoid ∪ K_bad_box`,
   clearing `f_sh '' F_out` off `K_base_full`, and certifying uniform `(1, 1 + ε]` collar clearance
   around all base hits of the stage.
3. `sub32Asm_torus_collar_params`: per-torus radial pushout (`r2b_torus_radial_pushout_box`)
   inside a separating open `U_sep`, avoiding `K_avoid ∪ K_bad_box`, clearing `f_mid '' F_out` off
   `st.torusMap j₂ '' modelPuncturedTorus4D`, and certifying uniform `(1, 1 + ε]` collar clearance
   around all torus hits of `(st, j₂)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Finite Metric Separation of Pairwise-Disjoint Compact Sets -/

section SeparatingOpens

variable {M : Type} [MetricSpace M]

/-- Pairwise-disjoint open neighborhoods of any finite family of pairwise-disjoint compact sets. -/
lemma sub32Asm_separating_opens_fin {N : ℕ} {C : Fin N → Set M}
    (hC_cpt : ∀ i, IsCompact (C i))
    (hC_pw : Pairwise fun i j : Fin N => Disjoint (C i) (C j)) :
    ∃ U : Fin N → Set M,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, C i ⊆ U i) ∧
      Pairwise fun i j : Fin N => Disjoint (U i) (U j) := by
  classical
  have hEach : ∀ i : Fin N, ∃ δ > 0, ∀ x ∈ C i, ∀ j : Fin N, j ≠ i → ∀ y ∈ C j, δ ≤ dist x y := by
    intro i
    let C_other : Set M := ⋃ (j : Fin N) (_ : j ≠ i), C j
    have hCo_cl : IsClosed C_other :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (hC_cpt j).isClosed
    have hdisj : Disjoint (C i) C_other :=
      Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hji => hC_pw hji.symm
    obtain ⟨δ, hδ0, hδ⟩ := bdyV2_exists_pos_dist_compact_closed (hC_cpt i) hCo_cl hdisj
    exact ⟨δ, hδ0, fun x hx j hji y hy => hδ x hx y (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, hy⟩⟩)⟩
  choose δ hδ0 hδ using hEach
  let δ_m : ℝ := (insert (1 : ℝ) (Finset.univ.image δ)).min' (Finset.insert_nonempty _ _)
  have hδm0 : 0 < δ_m := by
    dsimp only [δ_m]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩; exact hδ0 i
  have hδm_le : ∀ i : Fin N, δ_m ≤ δ i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨fun i => Metric.thickening (δ_m / 2) (C i),
    fun _ => Metric.isOpen_thickening,
    fun i => Metric.self_subset_thickening (half_pos hδm0) (C i), ?_⟩
  intro i j hij
  rw [Set.disjoint_left]; intro z hzi hzj
  rcases Metric.mem_thickening_iff.mp hzi with ⟨x, hx, hzx⟩
  rcases Metric.mem_thickening_iff.mp hzj with ⟨y, hy, hzy⟩
  have htri := dist_triangle x z y
  rw [dist_comm x z] at htri
  have hge := hδ i x hx j hij.symm y hy
  linarith [hδm_le i]

end SeparatingOpens

/-! ## Section 2: Per-Stage Base Collar Pushout Helper -/

section BaseCollarParams

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: distance bound from `euc2ProdToEuc4 (u, v)` (`‖v‖ ≤ 1 + 2 * ε`) to `u × ClosedD2`. -/
lemma sub32Asm_euc4_proj_v_dist (u v : Euc 2) {ε : ℝ} (hε0 : 0 < ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v0 : Euc 2, v0 ∈ ClosedD2 ∧ dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v0)) ≤ 2 * ε := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, mem_closedBall_zero_iff.mpr h1, by simp; linarith⟩
  · push Not at h1
    let v0 : Euc 2 := ‖v‖⁻¹ • v
    refine ⟨v0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]), ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v0) = euc2ProdToEuc4 (0, v - v0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (0, v - v0)‖ ^ 2 = ‖v - v0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hvn : ‖v - v0‖ = ‖v‖ - 1 := by
      have : v - v0 = (‖v‖ - 1) • v0 := by
        dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v0)), norm_nonneg (v - v0)]

set_option maxHeartbeats 800000 in
/-- **Per-Stage Base Collar Pushout Helper (`sub32Asm_base_collar_params`)**:
Constructs `(r_lo, δ_u, ε, P_base)` for a single stage `st` so that:
- support box `S_box := st.baseMap '' B_box` lies inside `U_sep ∩ U_sh`, avoids closed
  `K_avoid ∪ K_bad_box`, and is `P_base`-invariant (`P_base = id` outside `S_box`),
- `P_base` pushes `A_base × {r_lo ≤ ‖v‖ ≤ 1 + ε}` radially onto exact radius `1 + ε`,
- `P_base (f_sh q) ∉ K_base_full` for EVERY `q ∈ F_out`, and
- for every base hit `i : Fin M_b`, the `(1, 1 + ε]` collar over `closedBall (x_hit i) (δ_x i)`
  stays inside `st.baseOpenDom`, `U_sep ∩ U_sh`, and avoids `K_avoid ∪ st.toThickened.thickening`! -/
theorem sub32Asm_base_collar_params
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_rim : ℝ} (hηr0 : 0 < η_rim) (hηr_le : η_rim ≤ 1 / 4)
    {U_sep U_sh K_avoid K_bad_box : Set M}
    (hUsep_open : IsOpen U_sep) (hSt_sep : st.toThickened.thickening ⊆ U_sep)
    (hUsh_open : IsOpen U_sh) (hSt_sh : st.toThickened.thickening ⊆ U_sh)
    (hKav_cl : IsClosed K_avoid) (hKbad_cl : IsClosed K_bad_box)
    (hOpen_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    {f_sh : Euc 2 → M} (hf_cont : ContinuousOn f_sh parabLens2D)
    (hf_guard : Disjoint (f_sh '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))))
    {F_out : Set (Euc 2)} (hFout_cpt : IsCompact F_out) (hFout_sub : F_out ⊆ parabLens2D)
    (hFout_noBaseCore : ∀ q ∈ F_out, ∀ u : Euc 2,
      ‖u‖ ≤ 1 - η_rim / 2 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      f_sh q ≠ st.baseMap (euc2ProdToEuc4 (u, 0)))
    (hBad_disj_ann : ∀ r₀ : ℝ, 0 < r₀ →
      Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧
          ∀ j₂ : Fin st.toThickened.genus,
            punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} ×ˢ
          {v : Euc 2 | r₀ ≤ ‖v‖ ∧ ‖v‖ ≤ 1}))) K_bad_box)
    {M_b : ℕ} (x_hit : Fin M_b → Euc 2) (δ_x c_min : Fin M_b → ℝ)
    (hδx0 : ∀ i, 0 < δ_x i) (hcmin0 : ∀ i, 0 < c_min i)
    (hHit_in_A : ∀ i, Metric.closedBall (x_hit i) (δ_x i) ⊆
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖})
    (hHit_disj_tor : ∀ i, Disjoint
      (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (x_hit i) (δ_x i) ×ˢ ClosedD2)))
      (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D)) :
    let g := st.toThickened.genus
    let A_base : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧
        ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    ∃ (r_lo δ_u ε : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ c_min i) ∧
      0 < δ_u ∧ 0 < ε ∧ ε < 1 / 4 ∧
      let B_box : Set Euc4 :=
        euc2ProdToEuc4 '' (Metric.cthickening δ_u A_base ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := st.baseMap '' B_box
      S_box ⊆ U_sep ∧ S_box ⊆ U_sh ∧
      Disjoint S_box K_avoid ∧ Disjoint S_box K_bad_box ∧
      (∀ x ∉ S_box, P x = x) ∧
      (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ u ∈ A_base, ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (st.baseMap (euc2ProdToEuc4 (u, v))) = st.baseMap (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_sh q) ∉ st.baseMap '' (handleToEuc4 '' puncturedDiscBase g st.genus_pos)) ∧
      (∀ i : Fin M_b, ∀ u ∈ Metric.closedBall (x_hit i) (δ_x i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sep ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sh ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_avoid ∧
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ st.toThickened.thickening) := by
  classical
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let A_base : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let B_guard : Set (Euc 2) := {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hA_sub_full : A_base ⊆ A_full := fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hBg_sub_full : B_guard ⊆ A_full := fun u hu => by
    refine ⟨hu.2, fun j₂ => ?_⟩
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter hgp j₂ hlt.le, hu.1, hηr_le]
  have hRim_guard : A_full \ A_base ⊆ B_guard := fun u ⟨h1, h2⟩ => by
    refine ⟨?_, h1.1⟩; by_contra hlt; push Not at hlt; exact h2 ⟨by linarith, h1.2⟩
  have hAfull_cpt : IsCompact A_full := by
    have hcl : IsClosed A_full := by
      have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
          ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
      rw [this]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1
  have hA_cpt : IsCompact A_base := by
    have hcl : IsClosed A_base := by
      have : A_base = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2} ∩
          ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_base]
      rw [this]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact hAfull_cpt.of_isClosed_subset hcl hA_sub_full
  have hA_ne : A_base.Nonempty := by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, fun j₂ => ?_⟩
    · have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
    · by_contra hlt; push Not at hlt
      have hq := punctureBall_norm_lt_quarter hgp j₂ hlt.le
      have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    rw [← hAfull_eq]; exact (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hBg_cpt : IsCompact B_guard :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  have hFout_img_cpt : IsCompact (f_sh '' F_out) := hFout_cpt.image_of_continuousOn (hf_cont.mono hFout_sub)
  have hf_img_cpt : IsCompact (f_sh '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  -- Step 1: Choose `r_lo ∈ (0, 1/2)` below normal distance of `f_sh '' F_out` to `A_base × {0}` and `≤ c_min i`!
  let Core0 : Set Euc4 := euc2ProdToEuc4 '' (A_base ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))
  have hCore0_cpt : IsCompact Core0 :=
    (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hCore0_sub : Core0 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (f_sh '' F_out)ᶜ := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩), ?_⟩
    rintro ⟨q, hq, hEq⟩; exact hFout_noBaseCore q hq u hu.1 hu.2 hEq
  obtain ⟨r_core, hrcore0, hrcore_sub⟩ := hCore0_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      hFout_img_cpt.isClosed.isOpen_compl) hCore0_sub
  let c_cap : ℝ := (insert (1 / 4 : ℝ) (Finset.univ.image c_min)).min' (Finset.insert_nonempty _ _)
  have hccap0 : 0 < c_cap := by
    dsimp only [c_cap]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩; exact hcmin0 i
  let r_lo : ℝ := min (r_core / 2) (min (1 / 4) c_cap)
  have hrlo0 : 0 < r_lo := lt_min (half_pos hrcore0) (lt_min (by norm_num) hccap0)
  have hrlo_half : r_lo < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hrlo_le_cmin : ∀ i : Fin M_b, r_lo ≤ c_min i := fun i =>
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
  have hFout_noLo : ∀ q ∈ F_out, f_sh q ∉ st.baseMap '' (euc2ProdToEuc4 '' (A_base ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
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
  -- Step 2: Compactness radii (`r_inj`, `r_ann`, `r_bg`, `r_hit`) → choose `(δ_u, ε)`!
  obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let Ann0 : Set Euc4 := euc2ProdToEuc4 '' (A_base ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1})
  have hAnn0_cpt : IsCompact Ann0 :=
    (hA_cpt.prod ((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2)).image euc2ProdToEuc4CLM.continuous
  let U_ann : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sep ∩ U_sh ∩ K_avoidᶜ ∩ K_bad_boxᶜ)
  have hUann_open : IsOpen U_ann :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      (((hUsep_open.inter hUsh_open).inter hKav_cl.isOpen_compl).inter hKbad_cl.isOpen_compl)
  obtain ⟨r_ann, hrann0, hrann_sub⟩ := hAnn0_cpt.exists_thickening_subset_open hUann_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv2⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := hu.2
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨⟨hSt_sep hth, hSt_sh hth⟩,
      Set.disjoint_left.mp hOpen_disj_av ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [hu.1])⟩⟩, ?_⟩⟩
    exact Set.disjoint_left.mp (hBad_disj_ann (r_lo / 2) (half_pos hrlo0))
      ⟨_, ⟨(u, v), ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩)
  let BgD : Set Euc4 := euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2)
  have hBgD_cpt : IsCompact BgD :=
    (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_bg, hrbg0, hrbg_sub⟩ := hBgD_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      hf_img_cpt.isClosed.isOpen_compl)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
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
  let U_hit : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sep ∩ U_sh ∩ K_avoidᶜ ∩ K_tor_allᶜ)
  have hUhit_open : IsOpen U_hit :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      (((hUsep_open.inter hUsh_open).inter hKav_cl.isOpen_compl).inter hKtor_cl.isOpen_compl)
  obtain ⟨r_hit, hrhit0, hrhit_sub⟩ := hHitD_cpt.exists_thickening_subset_open hUhit_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
    have huA : u ∈ A_base := hHit_in_A i hui
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full huA).1⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := huA.2
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
    exact ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨⟨hSt_sep hth, hSt_sh hth⟩,
      Set.disjoint_left.mp hOpen_disj_av ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [huA.1])⟩⟩,
      Set.disjoint_left.mp (hHit_disj_tor i) ⟨_, ⟨(u, v), ⟨hui, hv⟩, rfl⟩, rfl⟩⟩⟩)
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
  have hcth_dist : ∀ u ∈ Metric.cthickening δ_u A_base, ∃ a ∈ A_base, dist u a ≤ δ_u := fun u hu => by
    obtain ⟨a, ha, hae⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
    exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
  have hBig_in_rinj : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_base) ×ˢ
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
  have hNf_sub_big : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_base ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_base) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A_base ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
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
  -- Step 3: Build `P` via `r2b_chart_radial_pushout_box`!
  obtain ⟨P, hP_out, hP_rad, hP_box, hP_clr⟩ := r2b_chart_radial_pushout_box
    st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap
    hA_cpt hA_ne hδu0 hrlo0 (by linarith) hε0
    (hNf_sub_big.trans (hBig_in_rinj.trans hrinj_dom))
    (hrinj.mono (hNf_sub_big.trans hBig_in_rinj))
  have hf_guard_ext : Disjoint (f_sh '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) := by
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
    by_cases hu'A : u' ∈ A_base
    · exact hP_clr (f_sh q) (hFout_noLo q hq) ⟨_, ⟨(u', v'), ⟨hu'A, hv'⟩, rfl⟩, hpe⟩
    · have hu'G : u' ∈ B_guard := hRim_guard ⟨hu'F, hu'A⟩
      by_cases hB : f_sh q ∈ st.baseMap '' B_box
      · rcases hB with ⟨z, hz, hfqz⟩
        obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
        have hB_sub_big : B_box ⊆ euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A_base) ×ˢ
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

end BaseCollarParams

/-! ## Section 3: Per-Torus Collar Pushout Helper -/

section TorusCollarParams

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **Per-Torus Collar Pushout Helper (`sub32Asm_torus_collar_params`)**:
Constructs `(η_Q, r_lo, ε, P_tor)` for a single torus `(st, j₂)` so that:
- support box `S_box := st.torusMap j₂ '' B_tor` lies inside `U_sep ∩ U_sh`, avoids closed
  `K_avoid ∪ K_bad_box`, and is `P_tor`-invariant (`P_tor = id` outside `S_box`),
- `P_tor` pushes `{Q ≥ 1/16 + η_Q} × {r_lo ≤ ‖v‖ ≤ 1 + ε}` radially onto exact radius `1 + ε`,
- `P_tor (f_mid q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D` for EVERY `q ∈ F_out`, and
- for every torus hit `i : Fin M_t`, the `(1, 1 + ε]` collar over `closedBall 0 (δ_x i)` stays
  inside `st.torusOpenDom j₂`, `U_sep ∩ U_sh`, and avoids `K_avoid ∪ K_bad_box ∪ st.toThickened.thickening`! -/
theorem sub32Asm_torus_collar_params
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus)
    {η_Q_hit : ℝ} (hηQhit0 : 0 < η_Q_hit)
    {U_sep U_sh K_avoid K_bad_box : Set M}
    (hUsep_open : IsOpen U_sep) (hTor_sep : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ U_sep)
    (hUsh_open : IsOpen U_sh) (hTor_sh : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ U_sh)
    (hKav_cl : IsClosed K_avoid) (hKbad_cl : IsClosed K_bad_box)
    (hOpen_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hBad_disj_strict : ∀ η₀ : ℝ, 0 < η₀ →
      Disjoint (st.torusMap j₂ ''
        ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η₀ ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            Set.univ))) K_bad_box)
    {f_mid : Euc 2 → M} (hfm_cont : ContinuousOn f_mid parabLens2D)
    {F_out : Set (Euc 2)} (hFout_cpt : IsCompact F_out) (hFout_sub : F_out ⊆ parabLens2D)
    (hFout_noBase : Disjoint (f_mid '' F_out)
      (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)))
    (hFout_noTorCore : ∀ q ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_mid q ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 0))
    {M_t : ℕ} (θ_hit φ_hit : Fin M_t → BoundaryS1) (δ_x c_min : Fin M_t → ℝ)
    (hδx0 : ∀ i, 0 < δ_x i) (hcmin0 : ∀ i, 0 < c_min i)
    (hHit_Q : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x i),
      1 / 16 + η_Q_hit ≤
        ‖(s32cRotS1 (u 0) (θ_hit i)).1 - torusBaseE0‖ ^ 2 +
        ‖(s32cRotS1 (u 1) (φ_hit i)).1 - torusBaseE0‖ ^ 2) :
    ∃ (η_Q r_lo ε : ℝ) (P : C(M, M)),
      0 < η_Q ∧ η_Q ≤ η_Q_hit ∧ 0 < r_lo ∧ r_lo < 1 / 2 ∧ (∀ i, r_lo ≤ c_min i) ∧
      0 < ε ∧ ε < 1 / 4 ∧
      let B_tor : Set Euc4 :=
        (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
      let S_box : Set M := st.torusMap j₂ '' B_tor
      S_box ⊆ U_sep ∧ S_box ⊆ U_sh ∧
      Disjoint S_box K_avoid ∧ Disjoint S_box K_bad_box ∧
      (∀ x ∉ S_box, P x = x) ∧
      (∀ x ∈ S_box, P x ∈ S_box) ∧
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (st.torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
      (∀ q ∈ F_out, P (f_mid q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D) ∧
      (∀ i : Fin M_t, ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x i),
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1)) ∈ st.torusOpenDom j₂ ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sep ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∈ U_sh ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉ K_avoid ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉ K_bad_box ∧
          st.torusMap j₂ (r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1))) ∉
            st.toThickened.thickening) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  have hFout_img_cpt : IsCompact (f_mid '' F_out) := hFout_cpt.image_of_continuousOn (hfm_cont.mono hFout_sub)
  let mkT : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd))
  -- Step 1: Seam avoidance (`hFout_noBase`) gives `η_Q ∈ (0, η_Q_hit]`!
  have hSeam_in_base : ∀ (q : BoundaryS1 × BoundaryS1) (v : ClosedD2), q ∈ torusPuncturedBdry →
      st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) ∈
        st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) := fun q v hq => by
    let α := (st.seamParam j₂).symm ⟨q, hq⟩
    have hsp : (st.seamParam j₂ α).1 = q := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
    have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, v), α.2⟩
    have hd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ = punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
        norm_eq_one_of_boundaryS1, mul_one]
    have hgl' : st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • α.1, v.1)) =
        st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) :=
      hgl.trans (congrArg (fun p : BoundaryS1 × BoundaryS1 => st.torusMap j₂ (torusThickMap p.1.1 p.2.1 v.1)) hsp)
    rw [← hgl']
    exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
        ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩, v),
      punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, rfl⟩
  have hEx_ηQ : ∃ η_Q > 0, η_Q ≤ η_Q_hit ∧
      ∀ p ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
        ∀ v : ClosedD2, f_mid p ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) := by
    let Q_fn : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ := fun p =>
      ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2
    have hQ_c : Continuous Q_fn :=
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))
    let S_hitT : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
      {p | p.1 ∈ torusPunctured2D ∧ st.torusMap j₂ (mkT p) ∈ f_mid '' F_out}
    have hP_cpt : IsCompact (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
      v0_isCompact_torusPunctured2D.prod isCompact_univ
    have hSt_cpt : IsCompact S_hitT := by
      have hc_on : ContinuousOn (fun p => st.torusMap j₂ (mkT p)) (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
        (st.contMDiffOn_torusMap j₂).continuousOn.comp hmkT_c.continuousOn
          fun p hp => st.torus_subset_dom j₂ ⟨p, ⟨hp.1, trivial⟩, rfl⟩
      have hSeq : S_hitT = (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) ∩
          (fun p => st.torusMap j₂ (mkT p)) ⁻¹' (f_mid '' F_out) := by ext; simp [S_hitT]
      rw [hSeq]
      exact hP_cpt.of_isClosed_subset
        (hc_on.preimage_isClosed_of_isClosed hP_cpt.isClosed hFout_img_cpt.isClosed)
        Set.inter_subset_left
    by_cases hne : S_hitT.Nonempty
    · obtain ⟨p_m, hpm, hmin⟩ := hSt_cpt.exists_isMinOn hne hQ_c.continuousOn
      have hgt : 1 / 16 < Q_fn p_m := lt_of_le_of_ne hpm.1 fun heq =>
        Set.disjoint_left.mp hFout_noBase hpm.2 (hSeam_in_base p_m.1 p_m.2 heq.symm)
      refine ⟨min η_Q_hit ((Q_fn p_m - 1 / 16) / 2), lt_min hηQhit0 (by linarith), min_le_left _ _,
        fun q hq θ φ hθφ hlt v hEq => ?_⟩
      have hle : Q_fn p_m ≤ Q_fn ((θ, φ), v) := hmin ⟨hθφ, ⟨q, hq, hEq⟩⟩
      linarith [min_le_right η_Q_hit ((Q_fn p_m - 1 / 16) / 2)]
    · exact ⟨η_Q_hit, hηQhit0, le_rfl, fun q hq θ φ hθφ _ v hEq => hne ⟨((θ, φ), v), hθφ, ⟨q, hq, hEq⟩⟩⟩
  obtain ⟨η_Q, hηQ0, hηQ_le, hFout_noSeam⟩ := hEx_ηQ
  -- Step 2: Core avoidance (`hFout_noTorCore`) gives `r_lo ∈ (0, 1/2)` below `c_min i`!
  let Core0 : Set Euc4 := (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D
  have hCore0_cpt : IsCompact Core0 :=
    v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))
  obtain ⟨r_core, hrcore0, hrcore_sub⟩ := hCore0_cpt.exists_thickening_subset_open
    ((st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂)
      hFout_img_cpt.isClosed.isOpen_compl)
    (by
      rintro _ ⟨⟨θ, φ⟩, hq, rfl⟩
      refine ⟨st.torus_subset_dom j₂ ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩, ?_⟩
      rintro ⟨p, hp, hEq⟩; exact hFout_noTorCore p hp θ φ hq hEq)
  let c_cap : ℝ := (insert (1 / 4 : ℝ) (Finset.univ.image c_min)).min' (Finset.insert_nonempty _ _)
  have hccap0 : 0 < c_cap := by
    dsimp only [c_cap]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩; exact hcmin0 i
  let r_lo : ℝ := min (r_core / 2) (min (1 / 4) c_cap)
  have hrlo0 : 0 < r_lo := lt_min (half_pos hrcore0) (lt_min (by norm_num) hccap0)
  have hrlo_half : r_lo < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hrlo_le_cmin : ∀ i : Fin M_t, r_lo ≤ c_min i := fun i =>
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
  have hFout_noLo : ∀ p ∈ F_out, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      ∀ v : ClosedD2, ‖v.1‖ < r_lo → f_mid p ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) := by
    intro p hp θ φ hθφ v hv hEq
    have hdist : dist (torusThickMap θ.1 φ.1 v.1) (torusThickMap θ.1 φ.1 0) < r_core := by
      rw [dist_eq_norm]
      have hsub : torusThickMap θ.1 φ.1 v.1 - torusThickMap θ.1 φ.1 0 =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * v.1 0) • θ.1, ((1 / 4 : ℝ) * v.1 1) • φ.1) := by
        ext k; fin_cases k <;> simp [torusThickMap, euc2ProdToEuc4, add_smul] <;> ring
      rw [hsub]
      have hθ1 : ‖(θ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 θ
      have hφ1 : ‖(φ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 φ
      have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * v.1 0) • θ.1, ((1 / 4 : ℝ) * v.1 1) • φ.1)‖ ^ 2 =
          (1 / 16 : ℝ) * ‖v.1‖ ^ 2 := by
        have hθ2 : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) hθ1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hφ2 : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) hφ1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        calc ((1 / 4 : ℝ) * v.1 0 * θ.1 0) ^ 2 + ((1 / 4) * v.1 0 * θ.1 1) ^ 2 +
              ((1 / 4) * v.1 1 * φ.1 0) ^ 2 + ((1 / 4) * v.1 1 * φ.1 1) ^ 2
            = (1 / 16) * v.1 0 ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) +
              (1 / 16) * v.1 1 ^ 2 * (φ.1 0 ^ 2 + φ.1 1 ^ 2) := by ring
          _ = (1 / 16) * (v.1 0 ^ 2 + v.1 1 ^ 2) := by rw [hθ2, hφ2]; ring
      have hle : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * v.1 0) • θ.1, ((1 / 4 : ℝ) * v.1 1) • φ.1)‖ ≤ ‖v.1‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * v.1 0) • θ.1, ((1 / 4 : ℝ) * v.1 1) • φ.1)),
          norm_nonneg v.1]
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hv ((min_le_left _ _).trans (half_lt_self hrcore0).le))
    exact (hrcore_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(θ, φ), hθφ, rfl⟩, hdist⟩)).2 ⟨p, hp, hEq⟩
  -- Step 3: Compactness radii (`r_G`, `r_ann`, `r_hit`) → choose `ε ∈ (0, 1/4)`!
  obtain ⟨r_G, hrG0, hrG_dom, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let Q_half : Set (BoundaryS1 × BoundaryS1) :=
    {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  have hQhalf_cpt : IsCompact Q_half :=
    (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  let Ann0 : Set Euc4 := mkT '' (Q_half ×ˢ (Set.univ : Set ClosedD2))
  have hAnn0_cpt : IsCompact Ann0 := (hQhalf_cpt.prod isCompact_univ).image hmkT_c
  let K_other_st : Set M :=
    st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) ∪
    ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other_st := by
    have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
      let A_full : Set (Euc 2) :=
        {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₃ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₃‖}
      have hEq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
        ext x; constructor
        · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
          exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
      rw [← hEq]
      have hcl : IsClosed A_full := by
        have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
            ⋂ j₃ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₃‖} := by ext; simp [A_full]
        rw [this]
        exact (isClosed_le continuous_norm continuous_const).inter <|
          isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h =>
        mem_closedBall_zero_iff.mpr h.1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    exact (hPB_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)).isClosed.union
      (isClosed_iUnion_of_finite fun j₃ => isClosed_iUnion_of_finite fun _ =>
        (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed)
  let U_ann : Set Euc4 :=
    st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_sep ∩ U_sh ∩ K_avoidᶜ ∩ K_bad_boxᶜ ∩ K_other_stᶜ)
  have hUann_open : IsOpen U_ann :=
    (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂)
      ((((hUsep_open.inter hUsh_open).inter hKav_cl.isOpen_compl).inter hKbad_cl.isOpen_compl).inter
        hKother_cl.isOpen_compl)
  obtain ⟨r_ann, hrann0, hrann_sub⟩ := hAnn0_cpt.exists_thickening_subset_open hUann_open (by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩
    have hq_mem : (θ, φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      linarith [show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 from hq]
    have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D := ⟨((θ, φ), v), ⟨hq_mem, trivial⟩, rfl⟩
    have hth : st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, hmod, rfl⟩)
    refine ⟨st.torus_subset_dom j₂ hmod, ⟨⟨⟨⟨hTor_sep ⟨_, hmod, rfl⟩, hTor_sh ⟨_, hmod, rfl⟩⟩,
      Set.disjoint_left.mp hOpen_disj_av ⟨hth, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩⟩,
      Set.disjoint_left.mp (hBad_disj_strict (η_Q / 2) (half_pos hηQ0))
        ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩⟩, ?_⟩⟩
    rintro (hb | ho)
    · exact bdyV2_stage_torusPt_not_base st j₂ (by
        linarith [show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 from hq]) v hb
    · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
      exact Set.disjoint_left.mp (st.torus_pw_disjoint hne.symm) ⟨_, hmod, rfl⟩ hmt)
  let ε : ℝ := min (1 / 8) (min (r_G / 2) (r_ann / 2))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hrG0) (half_pos hrann0))
  have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_rG : ε < r_G := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrG0)
  have hε_ra : ε < r_ann := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrann0)
  have hT_dist : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      ∃ v0 : ClosedD2, dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v0.1) ≤ ε := by
    intro θ φ v hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact ⟨⟨v, mem_closedBall_zero_iff.mpr hv1⟩, by simp; linarith⟩
    · push Not at hv1
      let v0 : ClosedD2 := ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])⟩
      refine ⟨v0, ?_⟩
      rw [dist_eq_norm]
      have hsub : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v0.1 =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v0.1) 0) • θ.1, ((1 / 4 : ℝ) * (v - v0.1) 1) • φ.1) := by
        ext k; fin_cases k <;> simp [torusThickMap, euc2ProdToEuc4, add_smul] <;> ring
      rw [hsub]
      have hθ1 : ‖(θ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 θ
      have hφ1 : ‖(φ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 φ
      have hθ2 : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hθ1; rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hφ2 : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hφ1; rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v0.1) 0) • θ.1, ((1 / 4 : ℝ) * (v - v0.1) 1) • φ.1)‖ ^ 2 =
          (1 / 16 : ℝ) * ‖v - v0.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        calc ((1 / 4 : ℝ) * (v - v0.1) 0 * θ.1 0) ^ 2 + ((1 / 4) * (v - v0.1) 0 * θ.1 1) ^ 2 +
              ((1 / 4) * (v - v0.1) 1 * φ.1 0) ^ 2 + ((1 / 4) * (v - v0.1) 1 * φ.1 1) ^ 2
            = (1 / 16) * (v - v0.1) 0 ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) +
              (1 / 16) * (v - v0.1) 1 ^ 2 * (φ.1 0 ^ 2 + φ.1 1 ^ 2) := by ring
          _ = (1 / 16) * ((v - v0.1) 0 ^ 2 + (v - v0.1) 1 ^ 2) := by rw [hθ2, hφ2]; ring
      have hvn : ‖v - v0.1‖ = ‖v‖ - 1 := by
        have : v - v0.1 = (‖v‖ - 1) • v0.1 := by
          dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hnv0 : ‖v0.1‖ = 1 := by
          dsimp only [v0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
        rw [hnv0, mul_one]
      have hle4 : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v0.1) 0) • θ.1, ((1 / 4 : ℝ) * (v - v0.1) 1) • φ.1)‖ ≤
          (1 / 4 : ℝ) * (‖v‖ - 1) := by
        rw [← hvn]; nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v0.1) 0) • θ.1,
          ((1 / 4 : ℝ) * (v - v0.1) 1) • φ.1)), norm_nonneg (v - v0.1)]
      linarith
  have hFull_sub_rG : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_G modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    exact v0_torusThickMap_mem_thickening_of_rad hq hε0 (mem_closedBall_zero_iff.mp hv) hε_rG
  let B_tor : Set Euc4 :=
    (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      (Q_half ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_in_Uann : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + 2 * ε → torusThickMap θ.1 φ.1 v ∈ U_ann := fun θ φ v hq hv => by
    obtain ⟨v0, hv0⟩ := hT_dist θ φ v hv
    exact hrann_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), v0), ⟨hq, trivial⟩, rfl⟩,
      lt_of_le_of_lt hv0 hε_ra⟩)
  -- Step 4: Build `P` via `r2b_torus_radial_pushout_box`!
  obtain ⟨P, hP_out, hP_rad, hP_box, hP_clr⟩ := r2b_torus_radial_pushout_box
    (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂)
    hηQ0 hrlo0 (by linarith) hε0 (by linarith)
    (hFull_sub_rG.trans hrG_dom) (hrG_inj.mono hFull_sub_rG)
  refine ⟨η_Q, r_lo, ε, P, hηQ0, hηQ_le, hrlo0, hrlo_half, hrlo_le_cmin, hε0, hε_lt,
    fun _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _, hv2⟩, rfl⟩, hEq⟩ => hEq ▸ (hB_in_Uann θ φ v hq hv2).2.1.1.1.1,
    fun _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _, hv2⟩, rfl⟩, hEq⟩ => hEq ▸ (hB_in_Uann θ φ v hq hv2).2.1.1.1.2,
    Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _, hv2⟩, rfl⟩, hEq⟩ =>
      hEq ▸ (hB_in_Uann θ φ v hq hv2).2.1.1.2,
    Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _, hv2⟩, rfl⟩, hEq⟩ =>
      hEq ▸ (hB_in_Uann θ φ v hq hv2).2.1.2,
    hP_out,
    fun _ ⟨z, hz, hEq⟩ => by
      subst hEq; obtain ⟨_, t, _, htz, hPz⟩ := hP_box z hz; rw [hPz]; exact ⟨_, htz, rfl⟩,
    hP_rad, fun q hq => hP_clr (f_mid q) fun θ φ v hcase hθφ =>
      hcase.elim (fun hlt => hFout_noSeam q hq θ φ hθφ hlt v) (fun hlt => hFout_noLo q hq θ φ hθφ v hlt),
    fun i u hu s hs1 hs2 w => ?_⟩
  have hloc_eq : r2bTorusLocalMap (θ_hit i) (φ_hit i) (euc2ProdToEuc4 (u, s • w.1)) =
      torusThickMap (s32cRotS1 (u 0) (θ_hit i)).1 (s32cRotS1 (u 1) (φ_hit i)).1 (s • w.1) := by
    unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  rw [hloc_eq]
  have hQ_ge : 1 / 16 + η_Q / 2 ≤
      ‖(s32cRotS1 (u 0) (θ_hit i)).1 - torusBaseE0‖ ^ 2 +
      ‖(s32cRotS1 (u 1) (φ_hit i)).1 - torusBaseE0‖ ^ 2 := by
    linarith [hHit_Q i u hu]
  have hns : ‖s • w.1‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  have hU := hB_in_Uann (s32cRotS1 (u 0) (θ_hit i)) (s32cRotS1 (u 1) (φ_hit i)) (s • w.1) hQ_ge (by linarith)
  refine ⟨hU.1, hU.2.1.1.1.1, hU.2.1.1.1.2, hU.2.1.1.2, hU.2.1.2, fun hst => ?_⟩
  rw [st.thickening_eq] at hst
  rcases hst with hkb | htu
  · exact hU.2.2 (Or.inl hkb)
  · rcases Set.mem_iUnion.mp htu with ⟨j₃, hmt⟩
    by_cases hj : j₃ = j₂
    · subst hj
      rcases hmt with ⟨_, ⟨⟨q', v'⟩, ⟨hq', _⟩, rfl⟩, hpe⟩
      have hq_mem : (s32cRotS1 (u 0) (θ_hit i), s32cRotS1 (u 1) (φ_hit i)) ∈ torusPunctured2D := by
        show (1 / 16 : ℝ) ≤ _; linarith
      have hze := hrG_inj
        (hFull_sub_rG ⟨((s32cRotS1 (u 0) (θ_hit i), s32cRotS1 (u 1) (φ_hit i)), s • w.1),
          ⟨hq_mem, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩)
        (Metric.self_subset_thickening hrG0 _ ⟨(q', v'), ⟨hq', trivial⟩, rfl⟩) hpe.symm
      have hsw_gt : ∀ k : Fin 2, -4 < (s • w.1) k := fun k => by
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) k).trans_eq hns
        linarith [(abs_le.mp h1).1]
      have hv'_gt : ∀ k : Fin 2, -4 < v'.1 k := fun k => by
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 k).trans (mem_closedBall_zero_iff.mp v'.2)
        linarith [(abs_le.mp h1).1]
      have hu1 := r2bTorusUnpack_torusThickMap
        (θ := s32cRotS1 (u 0) (θ_hit i)) (φ := s32cRotS1 (u 1) (φ_hit i)) (v := s • w.1) (hsw_gt 0) (hsw_gt 1)
      have hu2 := r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (v := v'.1) (hv'_gt 0) (hv'_gt 1)
      have hve : s • w.1 = v'.1 := hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1)
      have hns' := congrArg norm hve; rw [hns] at hns'
      linarith [mem_closedBall_zero_iff.mp v'.2]
    · exact hU.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨hj, hmt⟩⟩))

end TorusCollarParams

#print axioms sub32Asm_separating_opens_fin
#print axioms sub32Asm_base_collar_params
#print axioms sub32Asm_torus_collar_params

end Poincare4DModern.Core.Sub32Asm
