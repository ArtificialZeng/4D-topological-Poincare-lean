import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01D0_CompactFiberBuffer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A base chart may meet the B-attaching wall. The input disc is compact, and wall membership is constant on each retained
normal disk. These conditions yield a buffer for the full radial pushout box. Around each transverse hit we
use compactness of just its local normal disks to buffer the outer collar.
The construction follows the frozen per-base collar proof with those two
clearance conditions tracked separately. -/

noncomputable section
namespace Poincare4DModern.Core.Sub32Asm
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
theorem cdxAstraV3B_baseWallCollar
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {wall : Set M} (hwall : IsClosed wall)
    (hFiber : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ wall ↔
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ wall)
    {η_rim : ℝ} (hηr0 : 0 < η_rim) (hηr_le : η_rim ≤ 1 / 4)
    {U_sep U_sh K_avoid K_bad_box : Set M}
    (hUsep_open : IsOpen U_sep) (hSt_sep : st.toThickened.thickening ⊆ U_sep)
    (hUsh_open : IsOpen U_sh) (hSt_sh : st.toThickened.thickening ⊆ U_sh)
    (hKav_cl : IsClosed K_avoid) (hKbad_cl : IsClosed K_bad_box)
    (hOpen_disj_av : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    {f_sh : Euc 2 → M} (hf_cont : ContinuousOn f_sh parabLens2D)
    (hf_wall : Disjoint (f_sh '' parabLens2D) wall)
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
    (_hδx0 : ∀ i, 0 < δ_x i) (hcmin0 : ∀ i, 0 < c_min i)
    (hHit_in_A : ∀ i, Metric.closedBall (x_hit i) (δ_x i) ⊆
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖})
    (hHit_disj_wall : ∀ i, Disjoint
      (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (x_hit i) (δ_x i) ×ˢ ClosedD2))) wall)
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
      (∀ x ∈ f_sh '' parabLens2D, P x ∉ wall) ∧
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
          st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_avoid ∪ wall ∧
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
  have hcompactSep : ∀ u ∈ A_base, ∀ v ∈ (ClosedD2 : Set (Euc 2)), ∀ w ∈ (ClosedD2 : Set (Euc 2)),
      st.baseMap (euc2ProdToEuc4 (u,v)) ∈ f_sh '' parabLens2D →
      st.baseMap (euc2ProdToEuc4 (u,w)) ∉ wall := by
    intro u hu v hv w hw hsrc hwall'
    have hu1 : ‖u‖ < 1 := by linarith [hu.1]
    exact Set.disjoint_left.mp hf_wall hsrc ((hFiber u hu1 hu.2 ⟨v,hv⟩).mpr
      ((hFiber u hu1 hu.2 ⟨w,hw⟩).mp hwall'))
  have hADom : euc2ProdToEuc4 '' (A_base ×ˢ ClosedD2) ⊆ st.baseOpenDom := by
    apply Set.Subset.trans _ st.base_subset_dom
    rw [← hAfull_eq]
    exact Set.image_mono (Set.prod_mono hA_sub_full Subset.rfl)
  obtain ⟨guard, hguard, hbuffer⟩ := cdxAstraV3B_compactFiberBuffer st.isOpen_baseOpenDom
    st.contMDiffOn_baseMap.continuousOn hA_cpt
    hADom
    hf_img_cpt.isClosed hwall hcompactSep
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
  obtain ⟨r_ann0, hrann_pos, hrann_sub⟩ := hAnn0_cpt.exists_thickening_subset_open hUann_open (by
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
  let U_hit : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sep ∩ U_sh ∩ (K_avoid ∪ wall)ᶜ ∩ K_tor_allᶜ)
  have hUhit_open : IsOpen U_hit :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
      (((hUsep_open.inter hUsh_open).inter (hKav_cl.union hwall).isOpen_compl).inter hKtor_cl.isOpen_compl)
  obtain ⟨r_hit, hrhit0, hrhit_sub⟩ := hHitD_cpt.exists_thickening_subset_open hUhit_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
    have huA : u ∈ A_base := hHit_in_A i hui
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full huA).1⟩, ⟨v, hv⟩)
    have hp_pb : p ∈ puncturedDiscBase g hgp := huA.2
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
    exact ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨⟨hSt_sep hth, hSt_sh hth⟩,
      fun hm => hm.elim (Set.disjoint_left.mp hOpen_disj_av
        ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [huA.1])⟩)
        (Set.disjoint_left.mp (hHit_disj_wall i) ⟨_, ⟨(u,v), ⟨hui,hv⟩, rfl⟩, rfl⟩)⟩,
      Set.disjoint_left.mp (hHit_disj_tor i) ⟨_, ⟨(u, v), ⟨hui, hv⟩, rfl⟩, rfl⟩⟩⟩)
  let r_ann := min r_ann0 guard
  have hrann0 : 0 < r_ann := lt_min hrann_pos hguard
  have hrann_old : r_ann ≤ r_ann0 := min_le_left _ _
  have hrann_guard : r_ann ≤ guard := min_le_right _ _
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
    (fun x hx => by
      by_cases hb : x ∈ st.baseMap '' B_box
      · obtain ⟨z, hz, rfl⟩ := hb
        obtain ⟨t, ht, htz, heq⟩ := hP_box z hz
        rw [heq]
        obtain ⟨⟨u,v⟩, ⟨hu, hvlo, hvhi⟩, rfl⟩ := hz
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at htz ⊢
        obtain ⟨⟨u',w'⟩, ⟨_, _, hw'⟩, he⟩ := htz
        have hvw : w' = t • v := by
          simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) he
        rw [hvw] at hw'
        apply hbuffer u (Metric.cthickening_mono (by linarith : δ_u ≤ guard) _ hu) v (t • v)
          (by linarith) (by linarith) hx
      · rw [hP_out _ hb]
        exact Set.disjoint_left.mp hf_wall hx),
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

#print axioms cdxAstraV3B_baseWallCollar

end Poincare4DModern.Core.Sub32Asm
