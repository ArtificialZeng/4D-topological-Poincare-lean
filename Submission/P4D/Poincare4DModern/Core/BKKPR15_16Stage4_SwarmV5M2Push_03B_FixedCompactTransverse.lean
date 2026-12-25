import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03A1_SelfTransverseFixCompact

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 3B): Fixed-Compact Mutual Transversality & Triple-Point Elimination

Completes the base-independent fixed-compact collar-shear engine for Stage 2 of M2 (`W₁ → W'`):
1. **Step 2b (`swarmV5M2_disc_make_transverse_fixCompact`)**: makes a regular self-transverse framed
   disc `D` transverse to finitely many discs `E j` and disjoint from a finite set `Z_avoid`, fixing
   an open neighborhood `V_fix ⊇ K_fix` and `{R ≤ ‖p.1‖}` verbatim, preserving self-transversality,
   fixed-sphere transverse sign bijections, and `ClosedAvoid` on `{‖x‖ < R ∧ x ∉ K_fix}` (using
   `hE_bdy_in_Cl` rather than full-framing boundary disjointness).
2. **Step 2c (`swarmV5M2_disc_eliminate_bad_self_dp_fixCompact`)**: eliminates all self-triple points
   and all self-double points landing on `S l` or `E j`, fixing an open neighborhood `V_fix ⊇ K_fix`
   and `{R ≤ ‖p.1‖}` verbatim, preserving ALL transversality, `Z_avoid`, `ClosedAvoid`, and framing
   containment `Set.range D'.framing ⊆ Set.range D.framing`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FixedCompactTransverse

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2000000 in
/-- **Step 2b — Fixed-Compact Mutual Transversality & Finite Point-Avoidance Engine**:
Makes a regular self-transverse framed disc `D` transverse to finitely many discs `E j` and disjoint
from a finite point set `Z_avoid` via ONE `collarShearDisc` perturbation fixing an open neighborhood
`V_fix ⊇ K_fix` and `{R ≤ ‖p.1‖}` verbatim! -/
theorem swarmV5M2_disc_make_transverse_fixCompact
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hK_fix_cl : IsClosed K_fix)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix)
    (hZ_central : ∀ x : ClosedD2, D.core x ∈ Z_avoid → ‖x.1‖ < R ∧ x.1 ∉ K_fix)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    (hE_bdy_in_Cl : ∀ (j : Fin mE) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 → (E j).core y ∈ ClosedAvoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {ε_bound : ℝ} (hε_bound : 0 < ε_bound) :
    ∃ (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
      (V_fix : Set (Euc 2)) (_hV_open : IsOpen V_fix) (_hK_sub_V : K_fix ⊆ V_fix)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      (∀ u ∈ V_fix, φ u = 0) ∧
      (∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound) ∧
      let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.1.trans_le hR_le⟩
  obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
    swarmV5M2_collar_stability_self orient D hD_bij hD_open htransv_self
  choose _ ε_S hε_S_pos hstab_S using fun l : Fin mS =>
    swarmV5M2_collar_stability_sphere orient D hD_bij (S l) (hS_bdy l) (htransv_S l)
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  -- 1. Compact locus `B_col` of all `D ∩ E j`, `D ∩ Z_avoid`, and `DP(D)`, strictly inside `ball 0 R \ K_fix`!
  let B_col : Set ClosedD2 :=
    (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) ∪ (D.core ⁻¹' Z_avoid) ∪
      (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2})
  have hB_col_cpt : IsCompact B_col := by
    have hcl1 : IsClosed (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) :=
      isClosed_iUnion_of_finite fun j =>
        ((isCompact_range (E j).core.continuous).isClosed).preimage D.core.continuous
    have hcl2 : IsClosed (D.core ⁻¹' Z_avoid) := hZ_fin.isClosed.preimage D.core.continuous
    have hcl3 : IsClosed (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}) :=
      (hDP_fin.image Prod.fst).isClosed
    exact ((hcl1.union hcl2).union hcl3).isCompact
  let K_move : Set (Euc 2) := Subtype.val '' B_col
  have hK_move_cpt : IsCompact K_move := hB_col_cpt.image continuous_subtype_val
  have hK_move_sub : ∀ u ∈ K_move, ‖u‖ < R ∧ u ∉ K_fix := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with (hxE | hxZ) | ⟨p, hp, rfl⟩
    · obtain ⟨j, y, hyEq⟩ := Set.mem_iUnion.mp hxE
      have h := hD_E_central j x y hyEq.symm; exact ⟨h.1, h.2.2⟩
    · exact hZ_central x hxZ
    · have h := hD_self_central p.1 p.2 hp.1 hp.2; exact ⟨h.1, h.2.2.1⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt, V_fix, V_move, hVf_open, hKf_sub_Vf, hVm_open, hKm_sub_Vm,
      hVm_sub_r₀, hVm_disj_Vf, χ, B_χ, hχ_cd, hB_pos, hχ_Icc, hχ_one, hχ_zero_Vf, hχ_zero_out, hB_le⟩ :=
    swarmV5M2_smoothCutoff_avoid_compact hR_pos hK_fix_cl hK_move_cpt hK_move_sub
  -- 2. Outer compact `Col := {x | x.1 ∉ V_move}` avoids `E j`, `Z_avoid`, and self-hits!
  let Col : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ V_move}
  have hCol_cpt : IsCompact Col := (hVm_open.isClosed_compl.preimage continuous_subtype_val).isCompact
  have : CompactSpace Col := isCompact_iff_compactSpace.mp hCol_cpt
  have hCol_notB : ∀ x : Col, x.1 ∉ B_col := fun x hx => x.2 (hKm_sub_Vm ⟨x.1, hx, rfl⟩)
  choose ε_colE hε_colE_pos hε_colE_spec using fun j : Fin mE =>
    swarmV5M2_compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
      (F₂ := fun zv : ClosedD2 × Euc 2 => (E j).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
      ((E j).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (isCompact_univ : IsCompact (Set.univ : Set (Col × ClosedD2)))
      (fun z _ hEq => by
        rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq] at hEq
        exact hCol_notB z.1 (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, z.2, hEq.symm⟩))))
  obtain ⟨ε_colZ, hε_colZ_pos, hε_colZ_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
    (F := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hZ_fin.isClosed
    (fun x hxZ => by rw [swarmV5M2_disc_extMap_core_eq] at hxZ; exact hCol_notB x (Or.inl (Or.inr hxZ)))
  let K_outSelf : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (p.1.1 ∉ V_move ∨ p.2.1 ∉ V_move)}
  have hK_outSelf_cpt : IsCompact K_outSelf :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hVm_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)).union
        (hVm_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)))).isCompact
  obtain ⟨ε_colSelf, hε_colSelf_pos, hε_colSelf_spec⟩ := swarmV5M2_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_outSelf_cpt
    (fun z hz hEq => by
      rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq] at hEq
      have hne : z.1 ≠ z.2 := fun h => by
        have hge : δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖ := hz.1
        rw [h, sub_self, norm_zero] at hge; linarith
      rcases hz.2 with h1 | h2
      · exact hCol_notB ⟨z.1, h1⟩ (Or.inr ⟨z, ⟨hne, hEq⟩, rfl⟩)
      · exact hCol_notB ⟨z.2, h2⟩ (Or.inr ⟨(z.2, z.1), ⟨hne.symm, hEq.symm⟩, rfl⟩))
  -- 3. `ClosedAvoid` on compact `CB_out := {x | ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix}`!
  let CB_out : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix}
  have hCB_cpt : IsCompact CB_out :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).inter
      (hVf_open.isClosed_compl.preimage continuous_subtype_val)).isCompact
  have : CompactSpace CB_out := isCompact_iff_compactSpace.mp hCB_cpt
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
    (F := fun zv : CB_out × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed
    (fun x => by
      rw [swarmV5M2_disc_extMap_core_eq]
      exact hCl_avoid x.1 (lt_of_le_of_lt x.2.1 hr₀_lt) (fun hk => x.2.2 (hKf_sub_Vf hk)))
  -- 4. Combine thresholds and invoke Sard on compact `K_sard := closedBall 0 r₀ \ V_fix ⊇ V_move`!
  obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmV5M2_finset_fold_min_pos (1 : ℝ) ε_S zero_lt_one hε_S_pos
  let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
  obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := swarmV5M2_finset_fold_min_pos (1 : ℝ) ε_colE zero_lt_one hε_colE_pos
  let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_colE
  let ε_all : ℝ :=
    min (min (min ε_bound (1 / 4)) (min ε_self ε_S_all))
      (min (min ε_E_all ε_colZ) (min (min ε_inj ε_colSelf) ε_cl))
  have hε_all_pos : 0 < ε_all :=
    lt_min (lt_min (lt_min hε_bound (by norm_num)) (lt_min hε_self_pos hε_S_all_pos))
      (lt_min (lt_min hε_E_all_pos hε_colZ_pos) (lt_min (lt_min hε_inj_pos hε_colSelf_pos) hε_cl_pos))
  let η : ℝ := min ε_all (ε_all / (B_χ + 1))
  have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
  let K_sard : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r₀ \ V_fix
  have hKsard_cpt : IsCompact K_sard := (isCompact_closedBall (0 : Euc 2) r₀).diff hVf_open
  have hVm_sub_Ksard : V_move ⊆ K_sard := fun u hu =>
    ⟨hVm_sub_r₀ hu, Set.disjoint_left.mp hVm_disj_Vf hu⟩
  have hKsard_D2 : ∀ u ∈ K_sard, u ∈ ClosedD2 := fun u hu => by
    rw [ClosedD2, mem_closedBall_zero_iff]
    exact (mem_closedBall_zero_iff.mp hu.1).trans (hr₀_lt.le.trans hR_le)
  obtain ⟨c, hc_lt, hc_tr, hc_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap hKsard_cpt
    (fun u hu => hD_bij (⟨u, hKsard_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
    (m := mE) (V := fun _ => OpenD2) (surf := fun j => discCoreMap4D (E j))
    (fun _ => Metric.isOpen_ball)
    (fun j => ((E j).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
    hZ_fin hη_pos
  -- 5. Build `φ := χ • c` and `D' := collarShearDisc D ... φ`!
  let φ : Euc 2 → Euc 2 := fun u => χ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_Vf : ∀ u ∈ V_fix, φ u = 0 := fun u hu => by simp [φ, hχ_zero_Vf u hu]
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by simp [φ, hχ_zero_out u hu]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
    have hIcc := hχ_Icc u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    have hc1 : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
    nlinarith [hIcc.1, hIcc.2, norm_nonneg c]
  have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
    have h1 := swarmV5M2_fderiv_smul_const_norm_le hχ_cd c u
    have hc2 : ‖c‖ < ε_all / (B_χ + 1) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hB1 : 0 < B_χ + 1 := by linarith
    calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ χ u‖ * ‖c‖ := h1
      _ ≤ B_χ * ‖c‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg c)
      _ ≤ (B_χ + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      _ < (B_χ + 1) * (ε_all / (B_χ + 1)) := mul_lt_mul_of_pos_left hc2 hB1
      _ = ε_all := mul_div_cancel₀ _ hB1.ne'
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_norm u).le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_cl : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid := fun x hx1 hx2 => by
    by_cases hcb : ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix
    · rw [hD'_core x]
      exact hε_cl_spec ⟨x, hcb⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    · have hφ0 : φ x.1 = 0 := by
        by_cases hle : ‖x.1‖ ≤ r₀
        · have hv : x.1 ∈ V_fix := by by_contra hnot; exact hcb ⟨hle, hnot⟩
          exact hφ_Vf x.1 hv
        · exact hφ_supp x.1 (not_le.mp hle)
      rw [hD'_core x, hφ0, swarmV5M2_disc_extMap_core_eq]; exact hCl_avoid x hx1 hx2
  have hD'_E_in : ∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
      x.1 ∈ V_move ∧ ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix := by
    intro j x y hEq
    have hxVm : x.1 ∈ V_move := by
      by_contra hnot
      have hEq' : D.extMap (euc2ProdToEuc4 (x.1, φ x.1)) = (E j).extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [← hD'_core x, hEq, swarmV5M2_disc_extMap_core_eq]
      exact hε_colE_spec j (⟨x, hnot⟩, y) (Set.mem_univ _) (φ x.1) 0
        (lt_of_lt_of_le (hφ_norm x.1) (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (hε_E_all_le j)))
        (by simp [hε_colE_pos j]) hEq'
    have hx_ltR : ‖x.1‖ < R := lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hVm_sub_r₀ hxVm)) hr₀_lt
    have hx_notKf : x.1 ∉ K_fix := fun hk => Set.disjoint_left.mp hVm_disj_Vf hxVm (hKf_sub_Vf hk)
    have hy_lt1 : ‖y.1‖ < 1 := by
      by_contra hge
      have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      exact hD'_cl x hx_ltR hx_notKf (hEq ▸ hE_bdy_in_Cl j y h1)
    exact ⟨hxVm, hx_ltR, hy_lt1, hx_notKf⟩
  refine ⟨r₀, hr₀_pos, hr₀_lt, V_fix, hVf_open, hKf_sub_Vf, φ, hφ_cd, hφ_supp, hφ_bd, hφ_Vf,
    fun u => ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩,
    ?_, fun j x y hEq => let h := hD'_E_in j x y hEq; ⟨h.2.1, h.2.2.1, h.2.2.2⟩, hD'_cl, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
      by_contra hlt; push Not at hlt
      rw [hD'_core x, hD'_core y] at hEq
      exact hinj φ hφ_cd
        (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        x y hlt hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    have hxVm : x.1 ∈ V_move := by
      by_contra hnot
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inl hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))) hEq
    have hyVm : y.1 ∈ V_move := by
      by_contra hnot
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inr hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))) hEq
    exact ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hVm_sub_r₀ hxVm)) hr₀_lt,
      lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hVm_sub_r₀ hyVm)) hr₀_lt,
      fun hk => Set.disjoint_left.mp hVm_disj_Vf hxVm (hKf_sub_Vf hk),
      fun hk => Set.disjoint_left.mp hVm_disj_Vf hyVm (hKf_sub_Vf hk)⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
    rw [hD'_core x] at hxZ
    by_cases hVm : x.1 ∈ V_move
    · simp only [φ, hχ_one x.1 hVm, one_smul] at hxZ
      exact hc_avoid x.1 (hVm_sub_Ksard hVm) hxZ
    · exact hε_colZ_spec ⟨x, hVm⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hxZ
  · exact hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
       lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  · intro l
    exact hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l)),
       lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l))⟩
  · intro j x y hEq
    obtain ⟨hxVm, _, hy_lt1, _⟩ := hD'_E_in j x y hEq
    have hnhds : discCoreMap4D D' =ᶠ[𝓝 x.1] fun w => D.extMap (euc2ProdToEuc4 (w, c)) := by
      filter_upwards [hVm_open.mem_nhds hxVm] with w hw
      rw [hD'_map]; dsimp only [φ]; rw [hχ_one w hw, one_smul]
    have hEq_map : discCoreMap4D D' x.1 = discCoreMap4D (E j) y.1 := by
      rw [hD'_map]; dsimp only; rw [← hD'_core x, hEq, discCoreMap4D, swarmV5M2_disc_extMap_core_eq]
    have htr_c := hc_tr j x.1 (hVm_sub_Ksard hxVm) y.1 (mem_ball_zero_iff.mpr hy_lt1)
      ((hnhds.self_of_nhds).symm.trans hEq_map)
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map]
    intro _
    let e := chartAt Euc4 (discCoreMap4D D' x.1)
    have he_eq : e = chartAt Euc4 (D.extMap (euc2ProdToEuc4 (x.1, c))) := congrArg (chartAt Euc4) hnhds.self_of_nhds
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D') x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (E j)) y.1).toLinearMap = ⊤
    rw [(hnhds.fun_comp e).fderiv_eq, he_eq]; exact htr_c

set_option maxHeartbeats 2400000 in
/-- **Step 2c — Fixed-Compact Triple-Point Elimination Engine**:
Eliminates all self-triple points and all self-double points landing on `S l` or `E j`, fixing an
open neighborhood `V_fix ⊇ K_fix` (on `.core` / `discCoreMap4D`) AND `{R ≤ ‖p.1‖}` (on `.framing`)
verbatim, preserving ALL transversality, `Z_avoid`, `ClosedAvoid`, and `Set.range D'.framing ⊆ Set.range D.framing`! -/
theorem swarmV5M2_disc_eliminate_bad_self_dp_fixCompact
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (_hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hK_fix_cl : IsClosed K_fix)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    (hE_bdy_in_Cl : ∀ (j : Fin mE) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 → (E j).core y ∈ ClosedAvoid)
    (hdisj_Z : Disjoint (Set.range D.core) Z_avoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) :
    ∃ (D' : CInfFramedDisc b) (V_fix : Set (Euc 2)),
      IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
      (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = D.core x) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (l : Fin mS) (y : SphereS2), Dc.core p.1 = (S l).core y) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) →
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → Dc.core x ∉ ClosedAvoid) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), Dc.core x = (S l).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) y)
          x.1 (sphereLocalCoord4D y) ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      ∀ (hbad_fin : {p | isBad Dc p}.Finite), hbad_fin.toFinset.card ≤ k →
      ∃ (D' : CInfFramedDisc b) (V_fix : Set (Euc 2)),
        IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
        (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D Dc u) ∧
        (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = Dc.core x) ∧
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = Dc.framing p) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) p.1.1.1 p.1.2.1) ∧
        (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2} ≃
            {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
              (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
        (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k
    induction k with
    | zero =>
      intro Dc hDc_bij hDc_selfC hDc_EC hDc_cl hDc_Z _ _ _ hbad_fin hcard0
      have hbad_empty : ∀ p, ¬ isBad Dc p := fun p hp => by
        have hpos : 0 < hbad_fin.toFinset.card := Finset.card_pos.mpr ⟨p, hbad_fin.mem_toFinset.mpr hp⟩
        omega
      refine ⟨Dc, Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ => rfl, fun _ _ => rfl,
        Set.Subset.rfl, fun _ _ => rfl, hDc_bij, hDc_selfC, hDc_EC, hDc_cl, hDc_Z,
        ⟨Equiv.refl _, fun _ => rfl⟩, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩,
        fun l x₁ x₂ y h12 hEq12 hEqS =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inl ⟨l, y, hEqS⟩)⟩,
        fun j x₁ x₂ y h12 hEq12 hEqE =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inr ⟨j, y, hEqE⟩)⟩⟩
    | succ k ih =>
      intro Dc hDc_bij hDc_selfC hDc_EC hDc_cl hDc_Z hDc_self hDc_S hDc_E hbad_fin hcard_le
      by_cases hemp : hbad_fin.toFinset = ∅
      · exact ih Dc hDc_bij hDc_selfC hDc_EC hDc_cl hDc_Z hDc_self hDc_S hDc_E hbad_fin (by simp [hemp])
      obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_bad : isBad Dc p₀ := hbad_fin.mem_toFinset.mp hp₀_mem
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have ⟨hp01_ltR, _, hp01_notKf, _⟩ := hDc_selfC p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2
      have hDc_open : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
        ⟨(hDc_selfC x y hne hEq).1.trans_le hR_le, (hDc_selfC x y hne hEq).2.1.trans_le hR_le⟩
      obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
        swarmV5M2_collar_stability_self orient Dc hDc_bij hDc_open hDc_self
      choose hS_fin ε_S hε_S_pos hstab_S using fun l : Fin mS =>
        swarmV5M2_collar_stability_sphere orient Dc hDc_bij (S l) (hS_bdy l) (hDc_S l)
      choose hE_fin ε_E hε_E_pos hstab_E using fun j : Fin mE =>
        swarmV5M2_collar_stability_disc orient Dc hDc_bij (E j)
          (fun x y hEq => ⟨(hDc_EC j x y hEq).1.trans_le hR_le, (hDc_EC j x y hEq).2.1⟩) (hDc_E j)
      obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
      obtain ⟨ε_Z, hε_Z_pos, hε_Z_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
        (F := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hZ_fin.isClosed
        (fun x hxZ => Set.disjoint_left.mp hDc_Z ⟨x, (swarmV5M2_disc_extMap_core_eq Dc x).symm⟩ hxZ)
      -- Separate `p₀.1.1` from `K_fix`, `R`, and all other `P_self \ {p₀.1}`!
      obtain ⟨δ_Kf, hδ_Kf_pos, hδ_Kf_sub⟩ := Metric.isOpen_iff.mp hK_fix_cl.isOpen_compl p₀.1.1 hp01_notKf
      let DP : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2}
      let P_self : Set ClosedD2 := Prod.fst '' DP
      have hP_other_fin : (P_self \ {p₀.1}).Finite := (hDP_fin.image Prod.fst).sdiff
      have : Fintype (P_self \ {p₀.1} : Set ClosedD2) := hP_other_fin.fintype
      let r_base : ℝ := min (min (δ_inj / 2) ((R - ‖(p₀.1 : Euc 2)‖) / 2)) (δ_Kf / 2)
      have hr_base_pos : 0 < r_base := lt_min (lt_min (half_pos hδ_inj_pos) (by linarith)) (half_pos hδ_Kf_pos)
      obtain ⟨hr_pos, hr_le_base, hr_le_other⟩ :=
        swarmV5M2_finset_fold_min_pos r_base
          (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
          hr_base_pos (fun x => half_pos (dist_pos.mpr (Ne.symm x.2.2)))
      let r : ℝ := Finset.univ.fold min r_base (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
      have hr_le_inj : r ≤ δ_inj / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hr_le_R : r ≤ (R - ‖(p₀.1 : Euc 2)‖) / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hr_le_Kf : r ≤ δ_Kf / 2 := hr_le_base.trans (min_le_right _ _)
      let V_fix₁ : Set (Euc 2) := (Metric.closedBall p₀.1.1 r)ᶜ
      have hVf1_open : IsOpen V_fix₁ := Metric.isClosed_closedBall.isOpen_compl
      have hKf_sub_Vf1 : K_fix ⊆ V_fix₁ := fun u hu hcb => by
        have hlt : dist u p₀.1.1 < δ_Kf := lt_of_le_of_lt (Metric.mem_closedBall.mp hcb) (by linarith)
        exact hδ_Kf_sub (Metric.mem_ball.mpr hlt) hu
      let r₀_supp : ℝ := ‖(p₀.1 : Euc 2)‖ + 3 / 4 * r
      have hr₀_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg (p₀.1 : Euc 2)]
      have hr₀_lt : r₀_supp < R := by dsimp only [r₀_supp]; linarith
      -- Separate every `p ∈ DP` from `R` and `K_fix` for `r_box2`!
      have hDP_kf : ∀ p : DP, ∃ d : ℝ, 0 < d ∧
          Metric.ball p.1.1.1 d ⊆ K_fixᶜ ∧ Metric.ball p.1.2.1 d ⊆ K_fixᶜ := fun p => by
        have hc := hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2
        obtain ⟨d1, hd1_pos, hd1_sub⟩ := Metric.isOpen_iff.mp hK_fix_cl.isOpen_compl p.1.1.1 hc.2.2.1
        obtain ⟨d2, hd2_pos, hd2_sub⟩ := Metric.isOpen_iff.mp hK_fix_cl.isOpen_compl p.1.2.1 hc.2.2.2
        exact ⟨min d1 d2, lt_min hd1_pos hd2_pos,
          (Metric.ball_subset_ball (min_le_left _ _)).trans hd1_sub,
          (Metric.ball_subset_ball (min_le_right _ _)).trans hd2_sub⟩
      choose d_kf hd_kf_pos hd_kf1 hd_kf2 using hDP_kf
      have : Fintype DP := hDP_fin.fintype
      let r_box : ℝ := min (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)
      have hr_box_pos : 0 < r_box := lt_min (by linarith) (by linarith)
      obtain ⟨hr_box2_pos, hr_box2_le_box, hr_box2_le_p⟩ :=
        swarmV5M2_finset_fold_min_pos r_box
          (fun p : DP => min (min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖)) (d_kf p))
          hr_box_pos
          (fun p => lt_min (lt_min (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).1)
            (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).2.1)) (hd_kf_pos p))
      let r_box2 : ℝ := Finset.univ.fold min r_box
        (fun p : DP => min (min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖)) (d_kf p))
      let K_out2 : Set (ClosedD2 × ClosedD2) :=
        {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box2)
      have hK_out2_cpt : IsCompact K_out2 :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
          (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      obtain ⟨ε_box2, hε_box2_pos, hε_box2_spec⟩ := swarmV5M2_compact_compl_disjoint_of_c0_small
        (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hK_out2_cpt
        (fun z hz hEq => by
          have hne : z.1 ≠ z.2 := fun h => by
            have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1; rw [h, sub_self, norm_zero] at hge; linarith
          rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq] at hEq
          exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, ⟨hne, hEq⟩, Metric.mem_ball_self hr_box2_pos⟩))
      -- `ClosedAvoid` on compact `CB_ball := {x | x.1 ∈ closedBall p₀.1.1 r}` (outside `CB_ball`, `φ = 0`!)
      let CB_ball : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ Metric.closedBall p₀.1.1 r}
      have hCB_cpt : IsCompact CB_ball := (Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact
      have : CompactSpace CB_ball := isCompact_iff_compactSpace.mp hCB_cpt
      obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
        (F := fun zv : CB_ball × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hCl_closed
        (fun x => by
          rw [swarmV5M2_disc_extMap_core_eq]
          have hx2 : x.1.1 ∈ Metric.closedBall p₀.1.1 r := x.2
          have h1 : ‖x.1.1 - p₀.1.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx2
          have htr := norm_add_le (x.1.1 - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
          have hltR : ‖x.1.1‖ < R := by linarith [hr_le_R]
          have hnotKf : x.1.1 ∉ K_fix := fun hk => hKf_sub_Vf1 hk x.2
          exact hDc_cl x.1 hltR hnotKf)
      -- Keep transition annulus `A_tr` off `W_dp` and `closedBall p₀.1 (r / 2)` off `W_all`!
      let W_dp : Set M := (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' DP
      let W_S : Set M := ⋃ l : Fin mS, (fun p : ClosedD2 × SphereS2 => Dc.core p.1) ''
        {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2}
      let W_E : Set M := ⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2}
      let W_all : Set M := W_dp ∪ (W_S ∪ W_E)
      have hW_dp_fin : W_dp.Finite := hDP_fin.image _
      have hW_all_fin : W_all.Finite :=
        hW_dp_fin.union ((Set.finite_iUnion fun l => (hS_fin l).image _).union
          (Set.finite_iUnion fun j => (hE_fin j).image _))
      let A_tr : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ 3 / 4 * r}
      have hA_tr_cpt : IsCompact A_tr :=
        ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
      have : CompactSpace A_tr := isCompact_iff_compactSpace.mp hA_tr_cpt
      obtain ⟨ε_tr, hε_tr_pos, hε_tr_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
        (F := fun zv : A_tr × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hW_dp_fin.isClosed
        (fun x hmem => by
          rw [swarmV5M2_disc_extMap_core_eq] at hmem
          obtain ⟨q, hqDP, hqEq⟩ := hmem
          have hx_P : x.1 ∈ P_self := by
            by_cases hxq : x.1 = q.1
            · exact hxq ▸ ⟨q, hqDP, rfl⟩
            · exact ⟨(x.1, q.1), ⟨hxq, hqEq.symm⟩, rfl⟩
          by_cases h0 : x.1 = p₀.1
          · have hx1 : r / 2 ≤ ‖x.1.1 - p₀.1.1‖ := x.2.1; rw [h0, sub_self, norm_zero] at hx1; linarith
          · have hle := hr_le_other ⟨x.1, hx_P, h0⟩
            have hdist : dist p₀.1 x.1 = ‖x.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            linarith [x.2.2])
      -- Combine thresholds and pick a tiny shift `cv` avoiding `W_all` on `closedBall p₀.1 (r / 2)`!
      obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmV5M2_finset_fold_min_pos (1 : ℝ) ε_S zero_lt_one hε_S_pos
      let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
      obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := swarmV5M2_finset_fold_min_pos (1 : ℝ) ε_E zero_lt_one hε_E_pos
      let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_E
      let ε_all : ℝ :=
        min (min (min ε_self ε_inj) (min ε_S_all ε_E_all))
          (min (min (min ε_Z ε_box2) (min ε_tr (1 / 4))) ε_cl)
      have hε_all_pos : 0 < ε_all :=
        lt_min (lt_min (lt_min hε_self_pos hε_inj_pos) (lt_min hε_S_all_pos hε_E_all_pos))
          (lt_min (lt_min (lt_min hε_Z_pos hε_box2_pos) (lt_min hε_tr_pos (by norm_num))) hε_cl_pos)
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded p₀.1.1 hr_pos
      let η : ℝ := min ε_all (ε_all / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
      have hK0_D2 : ∀ u ∈ Metric.closedBall p₀.1.1 (r / 2), u ∈ ClosedD2 := fun u hu => by
        rw [ClosedD2, mem_closedBall_zero_iff]
        have h1 : ‖u - p₀.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
        linarith [hr_le_R, hR_le]
      obtain ⟨cv, hcv_lt, _, hcv_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
        Dc.contMDiff_extMap (isCompact_closedBall p₀.1.1 (r / 2))
        (fun u hu => hDc_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
        hW_all_fin hη_pos
      let φ : Euc 2 → Euc 2 := fun u => radialBump2D p₀.1.1 r u • cv
      have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff p₀.1.1 r).smul contDiff_const
      have hφ_Vf1 : ∀ u ∈ V_fix₁, φ u = 0 := fun u hu => by
        have hgt : r < ‖u - p₀.1.1‖ := by
          by_contra hle; push Not at hle
          exact hu (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
        dsimp only [φ]
        rw [radialBump2D_zero_of_ge hr_pos (by linarith : 3 / 4 * r ≤ ‖u - p₀.1.1‖), zero_smul]
      have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu => by
        have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
          have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
          dsimp only [r₀_supp] at hu; linarith
        dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hge, zero_smul]
      have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
        have hIcc := radialBump2D_mem_Icc p₀.1.1 r u
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
        have hc1 : ‖cv‖ < ε_all := lt_of_lt_of_le hcv_lt (min_le_left _ _)
        nlinarith [norm_nonneg cv]
      have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
        have h1 := swarmV5M2_fderiv_smul_const_norm_le (radialBump2D_contDiff p₀.1.1 r) cv u
        have hc2 : ‖cv‖ < ε_all / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
        have hB1 : 0 < B_bump + 1 := by linarith
        calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (radialBump2D p₀.1.1 r) u‖ * ‖cv‖ := h1
          _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
          _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
          _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
          _ = ε_all := mul_div_cancel₀ _ hB1.ne'
      have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
        (hφ_norm u).le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      let D₁ := collarShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_core := collarShearDisc_core_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_map := collarShearDisc_discCoreMap4D_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_sub := collarShearDisc_range_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_bij := collarShearDisc_bijective_fderiv Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = Dc.framing p :=
        fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij hp
      have hD₁_Vf1_map : ∀ u ∈ V_fix₁, discCoreMap4D D₁ u = discCoreMap4D Dc u := fun u hu => by
        rw [hD₁_map]; dsimp only; rw [hφ_Vf1 u hu]; rfl
      have hD₁_Vf1_core : ∀ x : ClosedD2, x.1 ∈ V_fix₁ → D₁.core x = Dc.core x := fun x hx => by
        rw [hD₁_core x, hφ_Vf1 x.1 hx, swarmV5M2_disc_extMap_core_eq]
      obtain ⟨e1_self, he1_self⟩ := hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
      choose e1_S he1_S using fun l : Fin mS => hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hε_S_all_le l)),
         lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hε_S_all_le l))⟩
      choose e1_E he1_E using fun j : Fin mE => hstab_E j hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_E_all_le j)),
         lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_E_all_le j))⟩
      have hD₁_in_box : ∀ z : ClosedD2 × ClosedD2, z.1 ≠ z.2 → D₁.core z.1 = D₁.core z.2 →
          ∃ p ∈ DP, z ∈ Metric.ball p r_box2 := fun z hne hEq => by
        have hsep : δ_inj ≤ ‖z.1.1 - z.2.1‖ := by
          by_contra hlt; push Not at hlt
          rw [hD₁_core z.1, hD₁_core z.2] at hEq
          exact hinj φ hφ_cd
            (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            z.1 z.2 hlt hne hEq
        by_contra hnot
        have hzK : z ∈ K_out2 := ⟨hsep, fun hm => by
          obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hm; exact hnot ⟨p, hp, hzp⟩⟩
        rw [hD₁_core z.1, hD₁_core z.2] at hEq
        exact hε_box2_spec z hzK (φ z.1.1) (φ z.2.1)
          (lt_of_lt_of_le (hφ_norm z.1.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          (lt_of_lt_of_le (hφ_norm z.2.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))) hEq
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix := fun x y hne hEq => by
        obtain ⟨p, hp, hzp⟩ := hD₁_in_box (x, y) hne hEq
        have hdist := Metric.mem_ball.mp hzp
        have hd1 : dist x.1 p.1.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist
        have hd2 : dist y.1 p.2.1 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist
        have hle := hr_box2_le_p ⟨p, hp⟩
        have htr1 : ‖x.1‖ ≤ ‖p.1.1‖ + dist x.1 p.1.1 := by
          rw [dist_eq_norm]; have := norm_add_le (x.1 - p.1.1) p.1.1; rw [sub_add_cancel] at this; linarith
        have htr2 : ‖y.1‖ ≤ ‖p.2.1‖ + dist y.1 p.2.1 := by
          rw [dist_eq_norm]; have := norm_add_le (y.1 - p.2.1) p.2.1; rw [sub_add_cancel] at this; linarith
        exact ⟨by linarith [hle.trans ((min_le_left _ _).trans (min_le_left _ _))],
          by linarith [hle.trans ((min_le_left _ _).trans (min_le_right _ _))],
          hd_kf1 ⟨p, hp⟩ (Metric.mem_ball.mpr (lt_of_lt_of_le hd1 (hle.trans (min_le_right _ _)))),
          hd_kf2 ⟨p, hp⟩ (Metric.mem_ball.mpr (lt_of_lt_of_le hd2 (hle.trans (min_le_right _ _))))⟩
      have hD₁_cl : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D₁.core x ∉ ClosedAvoid := fun x hx1 hx2 => by
        by_cases hcb : x.1 ∈ Metric.closedBall p₀.1.1 r
        · rw [hD₁_core x]
          exact hε_cl_spec ⟨x, hcb⟩ (φ x.1) (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans (min_le_right _ _)))
        · rw [hD₁_Vf1_core x hcb]; exact hDc_cl x hx1 hx2
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
          ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix := fun j x y hEq => by
        have hx_ltR : ‖x.1‖ < R := by
          by_contra hge; push Not at hge
          have hDc_x : D₁.core x = Dc.core x := hD₁_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          exact not_lt.mpr hge (hDc_EC j x y (hDc_x.symm.trans hEq)).1
        have hx_notKf : x.1 ∉ K_fix := fun hk =>
          (hDc_EC j x y ((hD₁_Vf1_core x (hKf_sub_Vf1 hk)).symm.trans hEq)).2.2 hk
        have hy_lt1 : ‖y.1‖ < 1 := by
          by_contra hge
          have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
          exact hD₁_cl x hx_ltR hx_notKf (hEq ▸ hE_bdy_in_Cl j y h1)
        exact ⟨hx_ltR, hy_lt1, hx_notKf⟩
      have hD₁_Z : Disjoint (Set.range D₁.core) Z_avoid := by
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
        rw [hD₁_core x] at hxZ
        exact hε_Z_spec x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) hxZ
      have hD₁_self : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he1_self (e1_self.symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
      have hD₁_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D₁.core x = (S l).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (S l) y)
            x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
        let q : {p : ClosedD2 × SphereS2 | D₁.core p.1 = (S l).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_S l ((e1_S l).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_S l _ _ ((e1_S l).symm q).2
      have hD₁_E : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        let q : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = (E j).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_E j ((e1_E j).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_E j _ _ ((e1_E j).symm q).2
      have hD₁_out_eq : ∀ u : ClosedD2, 3 / 4 * r ≤ ‖u.1 - p₀.1.1‖ → D₁.core u = Dc.core u := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hu, zero_smul]
        exact swarmV5M2_disc_extMap_core_eq Dc u
      have hD₁_moved_avoid_Wall : ∀ u : ClosedD2, ‖u.1 - p₀.1.1‖ ≤ r / 2 → D₁.core u ∉ W_all := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_one_of_le hr_pos hu, one_smul]
        exact hcv_avoid u.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      have hD₁_tr_avoid_Wdp : ∀ u : ClosedD2, r / 2 ≤ ‖u.1 - p₀.1.1‖ → ‖u.1 - p₀.1.1‖ ≤ 3 / 4 * r →
          D₁.core u ∉ W_dp := fun u h1 h2 => by
        rw [hD₁_core u]
        exact hε_tr_spec ⟨u, h1, h2⟩ (φ u.1)
          (lt_of_lt_of_le (hφ_norm u.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hbad1_sub : {z | isBad D₁ z} ⊆ {p | isBad Dc p} \ {p₀} := by
        intro z hz
        obtain ⟨p, hpDP, hzp⟩ := hD₁_in_box z hz.1.1 hz.1.2
        have hdist_p := Metric.mem_ball.mp hzp
        have hd1 : ‖z.1.1 - p.1.1‖ < r / 4 := by
          have : dist z.1 p.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hr_box2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        have hd2 : ‖z.2.1 - p.2.1‖ < r / 4 := by
          have : dist z.2 p.2 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hr_box2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        have hnot_near : ∀ (a b : ClosedD2), a ≠ b → D₁.core a = D₁.core b →
            ‖a.1 - p₀.1.1‖ < r / 4 →
            ¬ ((∃ x₃ : ClosedD2, x₃ ≠ a ∧ x₃ ≠ b ∧ D₁.core a = D₁.core x₃) ∨
               (∃ (l : Fin mS) (y : SphereS2), D₁.core a = (S l).core y) ∨
               (∃ (j : Fin mE) (y : ClosedD2), D₁.core a = (E j).core y)) := by
          intro a b hab hEqab ha_near h3
          have hb_far : 3 / 4 * r ≤ ‖b.1 - p₀.1.1‖ := by
            have hsep : δ_inj ≤ ‖a.1 - b.1‖ := by
              by_contra hlt; push Not at hlt
              rw [hD₁_core a, hD₁_core b] at hEqab
              exact hinj φ hφ_cd
                (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                a b hlt hab hEqab
            have htri := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - b.1)
            rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 b.1] at htri; linarith [hr_le_inj]
          have hDb : D₁.core b = Dc.core b := hD₁_out_eq b hb_far
          rcases h3 with ⟨x₃, hx3a, hx3b, hEq3⟩ | ⟨l, y, hEqS⟩ | ⟨j, y, hEqE⟩
          · have hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖ := by
              have hsep : δ_inj ≤ ‖a.1 - x₃.1‖ := by
                by_contra hlt; push Not at hlt
                rw [hD₁_core a, hD₁_core x₃] at hEq3
                exact hinj φ hφ_cd
                  (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  a x₃ hlt hx3a.symm hEq3
              have htri := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - x₃.1)
              rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 x₃.1] at htri; linarith [hr_le_inj]
            have hDx3 : D₁.core x₃ = Dc.core x₃ := hD₁_out_eq x₃ hx3_far
            exact hD₁_moved_avoid_Wall a (by linarith) (Or.inl (by
              rw [hEqab, hDb]; exact ⟨(b, x₃), ⟨hx3b.symm, hDb.symm.trans (hEqab.symm.trans (hEq3.trans hDx3))⟩, rfl⟩))
          · exact hD₁_moved_avoid_Wall a (by linarith) (Or.inr (Or.inl (by
              rw [hEqab, hDb]; exact Set.mem_iUnion.mpr ⟨l, (b, y), hDb.symm.trans (hEqab.symm.trans hEqS), rfl⟩)))
          · exact hD₁_moved_avoid_Wall a (by linarith) (Or.inr (Or.inr (by
              rw [hEqab, hDb]; exact Set.mem_iUnion.mpr ⟨j, (b, y), hDb.symm.trans (hEqab.symm.trans hEqE), rfl⟩)))
        have hp1_ne : p.1 ≠ p₀.1 := fun h => by rw [h] at hd1; exact hnot_near z.1 z.2 hz.1.1 hz.1.2 hd1 hz.2
        have hp2_ne : p.2 ≠ p₀.1 := fun h => by
          rw [h] at hd2
          have h2' : (∃ x₃ : ClosedD2, x₃ ≠ z.2 ∧ x₃ ≠ z.1 ∧ D₁.core z.2 = D₁.core x₃) ∨
              (∃ (l : Fin mS) (y : SphereS2), D₁.core z.2 = (S l).core y) ∨
              (∃ (j : Fin mE) (y : ClosedD2), D₁.core z.2 = (E j).core y) := by
            rw [← hz.1.2]
            rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | hS | hE
            · exact Or.inl ⟨x₃, h2, h1, h3⟩
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hE)
          exact hnot_near z.2 z.1 hz.1.1.symm hz.1.2.symm hd2 h2'
        have hz1_far : 3 / 4 * r ≤ ‖z.1.1 - p₀.1.1‖ := by
          have hsep := hr_le_other ⟨p.1, ⟨p, hpDP, rfl⟩, hp1_ne⟩
          have hdist : dist p₀.1 p.1 = ‖p.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          have htri := norm_add_le (p.1.1 - z.1.1) (z.1.1 - p₀.1.1)
          rw [sub_add_sub_cancel, norm_sub_rev p.1.1 z.1.1] at htri; linarith
        have hz2_far : 3 / 4 * r ≤ ‖z.2.1 - p₀.1.1‖ := by
          have hsep := hr_le_other ⟨p.2, ⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2_ne⟩
          have hdist : dist p₀.1 p.2 = ‖p.2.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          have htri := norm_add_le (p.2.1 - z.2.1) (z.2.1 - p₀.1.1)
          rw [sub_add_sub_cancel, norm_sub_rev p.2.1 z.2.1] at htri; linarith
        have hDz1 : D₁.core z.1 = Dc.core z.1 := hD₁_out_eq z.1 hz1_far
        have hDz2 : D₁.core z.2 = Dc.core z.2 := hD₁_out_eq z.2 hz2_far
        have hzDP : z ∈ DP := ⟨hz.1.1, hDz1.symm.trans (hz.1.2.trans hDz2)⟩
        refine ⟨⟨hzDP, ?_⟩, fun hzp0 => by rw [hzp0, sub_self, norm_zero] at hz1_far; linarith⟩
        rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | ⟨l, y, hS⟩ | ⟨j, y, hE⟩
        · have hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖ := by
            by_contra hlt; push Not at hlt
            have hmem : D₁.core x₃ ∈ W_dp := ⟨z, hzDP, hDz1.symm.trans h3⟩
            by_cases hmid : ‖x₃.1 - p₀.1.1‖ ≤ r / 2
            · exact hD₁_moved_avoid_Wall x₃ hmid (Or.inl hmem)
            · push Not at hmid; exact hD₁_tr_avoid_Wdp x₃ hmid.le hlt.le hmem
          exact Or.inl ⟨x₃, h1, h2, hDz1.symm.trans (h3.trans (hD₁_out_eq x₃ hx3_far))⟩
        · exact Or.inr (Or.inl ⟨l, y, hDz1.symm.trans hS⟩)
        · exact Or.inr (Or.inr ⟨j, y, hDz1.symm.trans hE⟩)
      have hbad1_fin : {z | isBad D₁ z}.Finite := (hbad_fin.subset Set.sdiff_subset).subset hbad1_sub
      have hcard1 : hbad1_fin.toFinset.card ≤ k := by
        have hss : hbad1_fin.toFinset ⊆ hbad_fin.toFinset.erase p₀ := fun z hz => by
          have hz1 : z ∈ {p | isBad Dc p} \ {p₀} := hbad1_sub (hbad1_fin.mem_toFinset.mp hz)
          exact Finset.mem_erase.mpr ⟨hz1.2, hbad_fin.mem_toFinset.mpr hz1.1⟩
        have hlt := (Finset.card_le_card hss).trans_lt (Finset.card_erase_lt_of_mem hp₀_mem)
        omega
      obtain ⟨D', V_fix₂, hVf2_open, hKf_sub_Vf2, hD'_Vf2_map, hD'_Vf2_core, hD'_sub, hD'_col, hD'_bij,
          hD'_selfC, hD'_EC, hD'_cl, hD'_Z, ⟨e2_self, he2_self⟩, hS2, hE2, hno3, hnoS, hnoE⟩ :=
        ih D₁ hD₁_bij hD₁_selfC hD₁_EC hD₁_cl hD₁_Z hD₁_self hD₁_S hD₁_E hbad1_fin hcard1
      refine ⟨D', V_fix₁ ∩ V_fix₂, hVf1_open.inter hVf2_open, Set.subset_inter hKf_sub_Vf1 hKf_sub_Vf2,
        fun u ⟨hu1, hu2⟩ => (hD'_Vf2_map u hu2).trans (hD₁_Vf1_map u hu1),
        fun x ⟨hx1, hx2⟩ => (hD'_Vf2_core x hx2).trans (hD₁_Vf1_core x hx1),
        hD'_sub.trans hD₁_sub, fun p hp => (hD'_col p hp).trans (hD₁_col p hp),
        hD'_bij, hD'_selfC, hD'_EC, hD'_cl, hD'_Z,
        ⟨e1_self.trans e2_self, fun p => (he2_self (e1_self p)).trans (he1_self p)⟩,
        fun l => let ⟨e2_S, he2_S⟩ := hS2 l; ⟨(e1_S l).trans e2_S, fun p => (he2_S (e1_S l p)).trans (he1_S l p)⟩,
        fun j => let ⟨e2_E, he2_E⟩ := hE2 j; ⟨(e1_E j).trans e2_E, fun p => (he2_E (e1_E j p)).trans (he1_E j p)⟩,
        hno3, hnoS, hnoE⟩
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.1.trans_le hR_le⟩
  have hDP0_fin := (swarmV5M2_collar_stability_self orient D hD_bij hD_open htransv_self).1
  have hbad0_fin : {p | isBad D p}.Finite := hDP0_fin.subset (by exact fun p hp => hp.1)
  exact hmain hbad0_fin.toFinset.card D hD_bij hD_self_central hD_E_central
    hCl_avoid hdisj_Z htransv_self htransv_S htransv_E hbad0_fin le_rfl

end FixedCompactTransverse

end Poincare4DModern.Core
