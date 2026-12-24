import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05B_Stage2GAGBAnchorCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03A_SeamRadialStrip4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03B_SeamNormalHomotopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_05C: Full Unconditional Stage-2 Base, Seam & Torus Caps (`GA` `b_B`-Free & `GB` Vertical-Corridor)
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D`)

Completes ALL Stage-2 meridian caps (`100%` of `(GA/GB l j').bodyCarrier \ (S1.T l).stage.toThickened.thickening`)
by combining:
- `BdyV2_05B` (`bdyV2_stage2_GA_anchor_cap_nobB` & `bdyV2_stage2_GB_anchor_corridor_data`),
- `S32C_03` (`s32c_puncturedDisk_path_avoiding_balls` & `s32c_puncturedTorus_path_to_seam`),
- `BdyV2_03A` (`bdyV2_seam_radial_strip_avoids_torus`),
- `BdyV2_03B` (`bdyV2_seam_normal_homotopy_clear`),
- `S32C_06A0` (`s32c_torus_normal_shell_avoids_base`).

Exports:
1. Generic `SmoothModelSurfaceStage4D` normal-collar slide engines (avoiding `K_avoid ∪ st.toThickened.thickening`):
   - `bdyV2_surfaceStage_base_slide`
   - `bdyV2_surfaceStage_seam_base_slide`
   - `bdyV2_surfaceStage_torus_slide`
2. Unconditional **100% `b_B`-FREE** `ClosedD2` meridian caps for EVERY hit on Stage-2 `GA l j'`:
   - `bdyV2_stage2_GA_base_cap_nobB`
   - `bdyV2_stage2_GA_seam_cap_nobB`
   - `bdyV2_stage2_GA_torus_cap_nobB`
3. Unconditional **vertical-corridor** `(H_all, D_outer, θ₀, δ_arc)` + `r2bUnitSq` caps for EVERY hit on Stage-2 `GB l j'`:
   - `bdyV2_stage2_GB_base_corridor_data`
   - `bdyV2_stage2_GB_seam_corridor_data`
   - `bdyV2_stage2_GB_torus_corridor_data`
   - `bdyV2_stage2_GB_corridor_cap_sq_of_data`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: `punctureCenter` Geometry & Generic `SmoothModelSurfaceStage4D` Slide Engines -/

section PunctureGeom

private lemma bdyV2_punctureCenter_norm_le {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j.1 : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.2
  have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hcx : |-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))| ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    rw [abs_le]
    have hlo : 1 / (8 * (g : ℝ)) ≤ (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hhi : (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) ≤ (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1 : (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) = 1 / 4 - 1 / (8 * (g : ℝ)) := by
      field_simp [hg'.ne']; ring
    constructor <;> linarith
  have hsq : ‖punctureCenter g j‖ ^ 2 = (-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [punctureCenter, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have : 1 / (8 * (g : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsq_le : ‖punctureCenter g j‖ ^ 2 ≤ (1 / 8 - 1 / (8 * (g : ℝ))) ^ 2 := by
    rw [hsq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcx 2
  nlinarith [norm_nonneg (punctureCenter g j)]

private lemma bdyV2_punctureCenter_dist_ge {g : ℕ} (hg : 1 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    4 * punctureRadius g ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : |(punctureCenter g i - punctureCenter g j) 0| ≤ ‖punctureCenter g i - punctureCenter g j‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
  have hdiff : (punctureCenter g i - punctureCenter g j) 0 =
      ((i.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
    simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
    field_simp [hg'.ne']; ring
  have hij_abs : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hlb : 1 / (4 * (g : ℝ)) ≤ |(punctureCenter g i - punctureCenter g j) 0| := by
    rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right hij_abs (by positivity)
  have hrad : 4 * punctureRadius g = 1 / (4 * (g : ℝ)) := by
    unfold punctureRadius; field_simp [hg'.ne']; ring
  linarith

private lemma bdyV2_puncture_in_unit {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ + punctureRadius g < 1 := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := bdyV2_punctureCenter_norm_le hg j
  have h2 : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
  have h3 : 1 / (16 * (g : ℝ)) ≤ 1 / (8 * (g : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

private lemma bdyV2_puncture_gap {g : ℕ} (hg : 1 ≤ g) :
    Pairwise fun i j : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g i - punctureCenter g j‖ :=
  fun _ _ hij => by linarith [bdyV2_punctureCenter_dist_ge hg hij, punctureRadius_pos hg]

private lemma bdyV2_euc2Prod_normal_dist (u : Euc 2) (z : BoundaryS1) {r : ℝ} (hr0 : 0 < r) :
    dist (euc2ProdToEuc4 (u, (1 + r) • z.1)) (euc2ProdToEuc4 (u, z.1)) = r := by
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, (1 + r) • z.1) - euc2ProdToEuc4 (u, z.1) =
      euc2ProdToEuc4 (0, r • z.1) := by
    refine (map_sub euc2ProdToEuc4CLM (u, (1 + r) • z.1) (u, z.1)).symm.trans ?_
    apply congrArg euc2ProdToEuc4; apply Prod.ext
    · exact sub_self u
    · change (1 + r) • z.1 - z.1 = r • z.1; rw [add_smul, one_smul, add_sub_cancel_left]
  rw [hsub]
  have hz2 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) (norm_eq_one_of_boundaryS1 z)
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq : ‖euc2ProdToEuc4 (0, r • z.1)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [euc2ProdToEuc4, mul_pow]; nlinarith [hz2]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, r • z.1)), hr0]

private lemma bdyV2_torusThickMap_normal_dist_le (θ φ z : BoundaryS1) {r : ℝ} (hr0 : 0 < r) :
    dist (torusThickMap θ.1 φ.1 ((1 + r) • z.1)) (torusThickMap θ.1 φ.1 z.1) ≤ (1 / 2 : ℝ) * r := by
  rw [dist_eq_norm]; unfold torusThickMap
  have hsub := (map_sub euc2ProdToEuc4CLM
    ((1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 0) • θ.1, (1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 1) • φ.1)
    ((1 + (1 / 4 : ℝ) * z.1 0) • θ.1, (1 + (1 / 4 : ℝ) * z.1 1) • φ.1)).symm
  change ‖euc2ProdToEuc4 _ - euc2ProdToEuc4 _‖ ≤ _
  rw [show euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 0) • θ.1,
        (1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 1) • φ.1) -
      euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * z.1 0) • θ.1,
        (1 + (1 / 4 : ℝ) * z.1 1) • φ.1) =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * r * z.1 0) • θ.1,
        ((1 / 4 : ℝ) * r * z.1 1) • φ.1) by
    refine hsub.trans (congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)) <;>
      (change _ - _ = _; rw [← sub_smul]; congr 1; simp [PiLp.smul_apply, smul_eq_mul]; ring)]
  have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have h1 := hsq (((1 / 4 : ℝ) * r * z.1 0) • θ.1) (((1 / 4 : ℝ) * r * z.1 1) • φ.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
    abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hr0] at h1
  have c0 : |z.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 0).trans_eq (norm_eq_one_of_boundaryS1 z)
  have c1 : |z.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 1).trans_eq (norm_eq_one_of_boundaryS1 z)
  nlinarith [hr0]

end PunctureGeom

section SurfaceStageSlides

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def bdyV2StageAret (g : ℕ) : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j‖}

private lemma bdyV2StageAret_props (g : ℕ) (hg : 1 ≤ g) :
    IsCompact (bdyV2StageAret g) ∧
    euc2ProdToEuc4 '' (bdyV2StageAret g ×ˢ ClosedD2) =
      handleToEuc4 '' puncturedDiscBase g hg := by
  constructor
  · have hEq : bdyV2StageAret g = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j‖} := by
      ext u; simp [bdyV2StageAret]
    have hcl : IsClosed (bdyV2StageAret g) := by
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun u hu =>
      mem_closedBall_zero_iff.mpr hu.1
  · ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩

private lemma bdyV2_stage_basePt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos) (hplt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hEq := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hq.symm.trans (st.agrees_b q).symm)
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith

private lemma bdyV2_stage_basePt_not_torus {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (j₂ : Fin st.toThickened.genus)
    (hout : punctureRadius st.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖) :
    st.baseMap (handleToEuc4 p) ∉ st.torusMap j₂ '' modelPuncturedTorus4D := by
  intro hm
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]; exact ⟨⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, hm⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
  have hq_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs
  have hEq := st.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, hp, rfl⟩ hqe
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [← h1] at hout; linarith [show ‖(q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ =
    punctureRadius st.toThickened.genus from hqs]

private lemma bdyV2_stage_torusPt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hsm : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rcases hsm with ⟨_, ⟨p, hps, rfl⟩, hpe⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
  have hEq := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hpe.trans (hq.symm.trans (st.agrees_b q).symm))
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hlt := punctureBall_norm_lt_quarter st.genus_pos j₂ (le_of_eq hps)
  rw [h1, mem_sphere_zero_iff_norm.mp q.2] at hlt; linarith

/-- **Generic Open-Base Slide** on any `SmoothModelSurfaceStage4D` between any two points `u₀, u₁`
in the open punctured disc, avoiding `K_avoid ∪ st.toThickened.thickening` inside `U_shell` for all
small normal radii `0 < r ≤ r₀`. -/
theorem bdyV2_surfaceStage_base_slide
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u₀ u₁ : Euc 2}
    (hu₀_lt : ‖u₀‖ < 1) (hu₁_lt : ‖u₁‖ < 1)
    (hu₀_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j‖)
    (hu₁_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₁ - punctureCenter st.toThickened.genus j‖)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u₁, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨α, hα0, hα1, hα_ok⟩ := s32c_puncturedDisk_path_avoiding_balls
    (fun _ => punctureRadius_pos st.genus_pos) (bdyV2_puncture_in_unit st.genus_pos)
    (bdyV2_puncture_gap st.genus_pos) hu₀_lt hu₁_lt hu₀_out hu₁_out
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_tor : Set M := ⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let U_M : Set M := U_shell ∩ K_avoidᶜ ∩ K_torᶜ
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' U_M
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter hK_cl.isOpen_compl).inter hKtor_cl.isOpen_compl)
  let φ : unitInterval × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (α q.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((α.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    let p : StandardHandle := (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
      fun j₂ => ((hα_ok s).2 j₂).le
    have hp_th : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨hSt_shell hp_th,
      Set.disjoint_left.mp hOpen_avoid ⟨hp_th, bdyV2_stage_basePt_not_bdry st hp_pb (hα_ok s).1⟩⟩, ?_⟩⟩
    intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
    exact bdyV2_stage_basePt_not_torus st hp_pb j₂ ((hα_ok s).2 j₂) hj₂
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  refine ⟨min (r_u / 2) (r_inj / 2), lt_min (half_pos hru0) (half_pos hrinj0), fun r hr0 hrle => ?_⟩
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α s, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr ⟨φ (s, boundaryS1ToD2 z), ⟨_, trivial, rfl⟩, by
      change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_u
      rw [bdyV2_euc2Prod_normal_dist (α s) z hr0]
      linarith [hrle.trans (min_le_left _ _)]⟩)
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (α q.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  refine ⟨H, fun z => by change st.baseMap (euc2ProdToEuc4 (α 0, (1 + r) • z.1)) = _; rw [hα0],
    fun z => by change st.baseMap (euc2ProdToEuc4 (α 1, (1 + r) • z.1)) = _; rw [hα1], ?_,
    by rintro _ ⟨⟨s, z⟩, rfl⟩; exact (hmem_UE s z).2.1.1⟩
  rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
  rcases hm with hK | hTh
  · exact (hmem_UE s z).2.1.2 hK
  · rw [st.thickening_eq] at hTh
    rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
    · let p₀ : StandardHandle :=
        (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.le⟩, boundaryS1ToD2 z)
      have hp₀_pb : p₀ ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
        fun j₂ => ((hα_ok s).2 j₂).le
      have hEq := hrinj
        (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
          change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_inj
          rw [bdyV2_euc2Prod_normal_dist (α s) z hr0]; linarith [hrle.trans (min_le_right _ _)]⟩)
        (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
      have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    · exact (hmem_UE s z).2.2 htor

/-- **Generic Base-Side Seam Slide** on any `SmoothModelSurfaceStage4D` from a seam point
`u_s = punctureCenter g j₂ + punctureRadius g • e_rad` to an open-base anchor `u_anc`,
avoiding `K_avoid ∪ st.toThickened.thickening` inside `U_shell`. -/
theorem bdyV2_surfaceStage_seam_base_slide
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1)
    {u_anc : Euc 2} (hu_lt : ‖u_anc‖ < 1)
    (hu_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u_anc - punctureCenter st.toThickened.genus j‖)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid) :
    let u_s : Euc 2 := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  intro u_s
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  have her : ‖e_rad.1‖ = 1 := norm_eq_one_of_boundaryS1 e_rad
  -- Geometry along the radial segment `u_t = c j₂ + (ρ + t) • e_rad` for `0 ≤ t ≤ ρ`:
  have hSeg_geom : ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      let u_t := c j₂ + (ρ + t) • e_rad.1
      ‖u_t‖ < 1 ∧ ‖u_t - c j₂‖ = ρ + t ∧ ∀ j₃ : Fin g, j₃ ≠ j₂ → ρ < ‖u_t - c j₃‖ := fun t ht0 htle => by
    have hnorm : ‖c j₂ + (ρ + t) • e_rad.1‖ < 1 := by
      calc ‖c j₂ + (ρ + t) • e_rad.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • e_rad.1‖ := norm_add_le _ _
        _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
        _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [bdyV2_punctureCenter_norm_le st.genus_pos j₂]
        _ = 1 / 8 := by
            have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
            change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
            field_simp [hg'.ne']; ring
        _ < 1 := by norm_num
    have hd_self : ‖(c j₂ + (ρ + t) • e_rad.1) - c j₂‖ = ρ + t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
    refine ⟨hnorm, hd_self, fun j₃ hne => ?_⟩
    have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos hne.symm
    have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • e_rad.1))
    rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • e_rad.1 = (c j₂ + (ρ + t) • e_rad.1) - c j₃ by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one] at htri
    linarith
  -- 1. Seam radial strip avoiding `st.torusMap j₂ '' modelPuncturedTorus4D`:
  obtain ⟨t₀, ε_str, ht0_pos, ht0_le, hεstr0, hStrip⟩ :=
    bdyV2_seam_radial_strip_avoids_torus st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
      st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
      st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
      (st.torus_subset_dom j₂) (st.injOn_torus j₂) hρ0 her (seamParam := st.seamParam j₂)
      (fun α v => by
        let pat : attachingRegion := ⟨(boundaryS1ToD2 α, v), α.2⟩
        have hpb : punctureSeamMap g st.genus_pos j₂ pat ∈ puncturedDiscBase g st.genus_pos :=
          punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ (by
            change ‖(c j₂ + ρ • α.1) - c j₂‖ = ρ
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le,
              norm_eq_one_of_boundaryS1, mul_one])
        exact ⟨st.base_subset_dom ⟨_, hpb, rfl⟩, st.seam_glue j₂ pat⟩)
      hρ0
      (fun t ht0 htle v => by
        obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0.le htle
        let p : StandardHandle := (⟨c j₂ + (ρ + t) • e_rad.1, mem_closedBall_zero_iff.mpr hn.le⟩, v)
        have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
          by_cases h : j₃ = j₂
          · subst h; change ρ ≤ ‖(c j₃ + (ρ + t) • e_rad.1) - c j₃‖; linarith [hds]
          · exact (hfo j₃ h).le
        exact ⟨st.base_subset_dom ⟨p, hpb, rfl⟩,
          bdyV2_stage_basePt_not_torus st hpb j₂ (by change ρ < _; linarith [hds])⟩)
  -- 2. Compact strip avoids `K_avoid ∪ ⋃ j₃ ≠ j₂, torusMap j₃`, stays in `U_shell`, injective on `baseMap`:
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_shell ∩ K_avoidᶜ ∩ K_othTorᶜ)
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter hK_cl.isOpen_compl).inter hKoth_cl.isOpen_compl)
  let φ : Set.Icc (0 : ℝ) t₀ × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (u_s + q.1.1 • e_rad.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hpt_eq : ∀ t : ℝ, u_s + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1 := fun t => by
    show (c j₂ + ρ • e_rad.1) + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1
    rw [add_smul, add_assoc]
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨⟨t, ht0, htle⟩, v⟩, _, rfl⟩
    obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0 (htle.trans ht0_le)
    let p : StandardHandle := (⟨u_s + t • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn.le)⟩, v)
    have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
      change ρ ≤ ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds]
      · exact (hfo j₃ h).le
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hpb, rfl⟩, ⟨⟨hSt_shell hth,
      Set.disjoint_left.mp hOpen_avoid ⟨hth, bdyV2_stage_basePt_not_bdry st hpb
        (by change ‖u_s + t • e_rad.1‖ < 1; rw [hpt_eq]; exact hn)⟩⟩, ?_⟩⟩
    intro hm; rcases Set.mem_iUnion.mp hm with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
    exact bdyV2_stage_basePt_not_torus st hpb j₃
      (by change ρ < ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]; exact hfo j₃ hne) hmt
  have : CompactSpace (Set.Icc (0 : ℝ) t₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  -- 3. Open-base slide from `u_out = u_s + t₀ • e_rad` to `u_anc`:
  obtain ⟨hn_out, hds_out, hfo_out⟩ := hSeg_geom t₀ ht0_pos.le ht0_le
  obtain ⟨r_b, hrb0, hBase⟩ := bdyV2_surfaceStage_base_slide st
    (u₀ := u_s + t₀ • e_rad.1) (u₁ := u_anc)
    (by rw [hpt_eq]; exact hn_out) hu_lt
    (fun j₃ => by
      change ρ < ‖(u_s + t₀ • e_rad.1) - c j₃‖; rw [hpt_eq]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds_out]
      · exact hfo_out j₃ h)
    hu_out hK_cl hU_open hSt_shell hOpen_avoid
  refine ⟨min (min ε_str (r_u / 2)) (min (r_inj / 2) r_b),
    lt_min (lt_min hεstr0 (half_pos hru0)) (lt_min (half_pos hrinj0) hrb0), fun r hr0 hrle => ?_⟩
  have hr_str : r ≤ ε_str := hrle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_u : r ≤ r_u / 2 := hrle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_inj : r ≤ r_inj / 2 := hrle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_b : r ≤ r_b := hrle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨φ (⟨(s : ℝ) * t₀, mul_nonneg s.2.1 ht0_pos.le, mul_le_of_le_one_left ht0_pos.le s.2.2⟩,
        boundaryS1ToD2 z), ⟨_, trivial, rfl⟩, by
        change dist (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
          (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, z.1)) < r_u
        rw [bdyV2_euc2Prod_normal_dist _ z hr0]; linarith⟩)
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (u_s + ((q.1 : ℝ) * t₀) • e_rad.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
           continuous_const)).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  obtain ⟨H_b, hHb0, hHb1, hHb_av, hHb_sh⟩ := hBase r hr0 hr_b
  have hgl : ∀ z : BoundaryS1, H_rad (1, z) = H_b (0, z) := fun z => by
    rw [hHb0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((1 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _
    simp
  let H := bdyV2ConcatHomotopy H_rad H_b hgl
  obtain ⟨hH0, hH1, hH_mem⟩ := bdyV2ConcatHomotopy_props H_rad H_b hgl
  refine ⟨H, fun z => by rw [hH0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((0 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _; simp, fun z => (hH1 z).trans (hHb1 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases hm with hK | hTh
      · exact (hmem_UE τ z).2.1.2 hK
      · rw [st.thickening_eq] at hTh
        rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
        · have ht0' : 0 ≤ (τ : ℝ) * t₀ := mul_nonneg τ.2.1 ht0_pos.le
          have htle' : (τ : ℝ) * t₀ ≤ t₀ := mul_le_of_le_one_left ht0_pos.le τ.2.2
          obtain ⟨hn', hds', hfo'⟩ := hSeg_geom ((τ : ℝ) * t₀) ht0' (htle'.trans ht0_le)
          let p₀ : StandardHandle :=
            (⟨u_s + ((τ : ℝ) * t₀) • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn'.le)⟩,
             boundaryS1ToD2 z)
          have hp₀_pb : p₀ ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
            change ρ ≤ ‖(u_s + ((τ : ℝ) * t₀) • e_rad.1) - c j₃‖; rw [hpt_eq]
            by_cases h : j₃ = j₂
            · subst h; linarith [hds']
            · exact (hfo' j₃ h).le
          have hEq := hrinj
            (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
              change dist (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
                (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, z.1)) < r_inj
              rw [bdyV2_euc2Prod_normal_dist _ z hr0]; linarith⟩)
            (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
          have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
          linarith [mem_closedBall_zero_iff.mp q.2.2]
        · rcases Set.mem_iUnion.mp htor with ⟨j₃, hj₃⟩
          by_cases h : j₃ = j₂
          · rw [h] at hj₃
            change st.baseMap (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1)) ∈ _ at hj₃
            exact (hStrip ((τ : ℝ) * t₀) (mul_nonneg τ.2.1 ht0_pos.le)
              (mul_le_of_le_one_left ht0_pos.le τ.2.2) r hr0 hr_str z).2 hj₃
          · exact (hmem_UE τ z).2.2 (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hHb_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]; exact (hmem_UE τ z).2.1.1
    · dsimp only at hτ; rw [← hτ]; exact hHb_sh ⟨(τ, z), rfl⟩

/-- **Generic Torus-to-Base Slide** on any `SmoothModelSurfaceStage4D` from ANY point
`(θ₀, φ₀) ∈ torusPunctured2D` on `st.torusMap j₂` to an open-base anchor `u_anc`,
avoiding `K_avoid ∪ st.toThickened.thickening` inside `U_shell` for all small `0 < r ≤ r₀`. -/
theorem bdyV2_surfaceStage_torus_slide
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {u_anc : Euc 2} (hu_lt : ‖u_anc‖ < 1)
    (hu_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u_anc - punctureCenter st.toThickened.genus j‖)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  let e_rad : BoundaryS1 := (st.seamParam j₂).symm ⟨γ 1, hγ1⟩
  have hse_eq : (st.seamParam j₂ e_rad).1 = γ 1 := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
  let u_s : Euc 2 := c j₂ + ρ • e_rad.1
  obtain ⟨hAret_cpt, hAret_eq⟩ := bdyV2StageAret_props g st.genus_pos
  have hF_dom : euc2ProdToEuc4 '' (bdyV2StageAret g ×ˢ ClosedD2) ⊆ st.baseOpenDom :=
    hAret_eq ▸ st.base_subset_dom
  have hF_inj : Set.InjOn st.baseMap (euc2ProdToEuc4 '' (bdyV2StageAret g ×ˢ ClosedD2)) :=
    hAret_eq ▸ st.injOn_base
  have hseam_in_A : ∀ z : BoundaryS1, c j₂ + ρ • z.1 ∈ bdyV2StageAret g := fun z => by
    have hd : ‖(c j₂ + ρ • z.1) - c j₂‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one]
    refine ⟨(punctureBall_norm_lt_quarter st.genus_pos j₂ hd.le).le.trans (by norm_num), fun j₃ => ?_⟩
    by_cases h : j₃ = j₂
    · subst h; exact hd.ge
    · have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
      have htri := norm_sub_norm_le (c j₂ - c j₃) (-(ρ • z.1))
      rw [sub_neg_eq_add, show (c j₂ - c j₃) + ρ • z.1 = (c j₂ + ρ • z.1) - c j₃ by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one] at htri
      linarith
  have hseam_glue_v : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      st.baseMap (euc2ProdToEuc4 (c j₂ + ρ • z.1, v)) =
        st.torusMap j₂ (torusThickMap (st.seamParam j₂ z).1.1.1 (st.seamParam j₂ z).1.2.1 v) :=
    fun z v hv => st.seam_glue j₂ ⟨(boundaryS1ToD2 z, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
  -- 1. Torus normal shell avoids entire base thickening:
  obtain ⟨ε_nb, hεnb0, hNB⟩ := s32c_torus_normal_shell_avoids_base
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂) (st.seamParam j₂)
    hρ0 (fun _ hu => hu.2 j₂) hseam_in_A hseam_glue_v
    (by
      rw [hAret_eq, st.base_inter_torus j₂]
      rintro _ ⟨_, ⟨p, hps, rfl⟩, rfl⟩
      have hpb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
      exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1),
        ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, hpb⟩, hps⟩, p.2.2⟩, rfl⟩, rfl⟩)
    (fun z => ⟨ρ, hρ0, fun t ht0 htle => by
      have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
      refine ⟨?_, fun j₃ => ?_⟩
      · calc ‖c j₂ + (ρ + t) • z.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • z.1‖ := norm_add_le _ _
          _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]
          _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [bdyV2_punctureCenter_norm_le st.genus_pos j₂]
          _ = 1 / 8 := by
              have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
              change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
              field_simp [hg'.ne']; ring
          _ ≤ 1 := by norm_num
      · by_cases h : j₃ = j₂
        · subst h; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]; linarith
        · have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
          have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • z.1))
          rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • z.1 = (c j₂ + (ρ + t) • z.1) - c j₃ by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one] at htri
          linarith⟩)
  -- 2. Injective collar + open avoidance for `st.torusMap j₂` against `K_avoid ∪ K_othTor`:
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let U_G : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_shell ∩ (K_avoid ∪ K_othTor)ᶜ)
  have hUG_open : IsOpen U_G := (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
    (st.isOpen_torusOpenDom j₂) (hU_open.inter (hK_cl.union hKoth_cl).isOpen_compl)
  have hMod_sub_UG : modelPuncturedTorus4D ⊆ U_G := fun z hz => by
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    refine ⟨st.torus_subset_dom j₂ hz, hSt_shell hth, fun hm => hm.elim
      (Set.disjoint_left.mp hOpen_avoid ⟨hth, bdyV2_stage_torusPt_not_bdry st j₂ hz⟩) fun ho => ?_⟩
    rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
    exact Set.disjoint_left.mp (st.torus_pw_disjoint hne.symm) ⟨z, hz, rfl⟩ hmt
  obtain ⟨r_u, hru0, hru_sub⟩ := s32c_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    hUG_open hMod_sub_UG
  -- 3. Seam normal-fiber homotopy `H₂`:
  have hmatch : ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u_s, v.1)) =
      st.torusMap j₂ (torusThickMap (γ 1).1.1 (γ 1).2.1 v.1) := fun v => by
    rw [hseam_glue_v e_rad v.1 (mem_closedBall_zero_iff.mp v.2), hse_eq]
  obtain ⟨ε_nh, hεnh0, hNH⟩ := bdyV2_seam_normal_homotopy_clear
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂)
    hγ1 (hseam_in_A e_rad) hmatch (hK_cl.union hKoth_cl) hU_open
    (fun w => by
      change st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∉ _ ∧
        st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∈ _
      rw [hmatch (boundaryS1ToD2 w)]
      have hm := hMod_sub_UG ⟨(γ 1, boundaryS1ToD2 w), ⟨hγ_mem 1, trivial⟩, rfl⟩
      exact ⟨hm.2.2, hm.2.1⟩)
  -- 4. Base-side seam slide `H₃₄`:
  obtain ⟨ε_sb, hεsb0, hSB⟩ := bdyV2_surfaceStage_seam_base_slide st j₂ e_rad hu_lt hu_out
    hK_cl hU_open hSt_shell hOpen_avoid
  refine ⟨min (1 : ℝ) (min (min ε_nb (min r_G r_u)) (min ε_nh ε_sb)),
    lt_min zero_lt_one (lt_min (lt_min hεnb0 (lt_min hrG0 hru0)) (lt_min hεnh0 hεsb0)), fun r hr0 hrle => ?_⟩
  have hr_one : r ≤ 1 := hrle.trans (min_le_left _ _)
  have hrle' := hrle.trans (min_le_right _ _)
  have hr_nb : r ≤ ε_nb := hrle'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_G : r ≤ r_G := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_u : r ≤ r_u := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_nh : r ≤ ε_nh := hrle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_sb : r ≤ ε_sb := hrle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UG : ∀ (s : unitInterval) (z : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + r) • z.1) ∈ U_G := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ s).1.1 (γ s).2.1 z.1, ⟨(γ s, boundaryS1ToD2 z), ⟨hγ_mem s, trivial⟩, rfl⟩,
       lt_of_le_of_lt (bdyV2_torusThickMap_normal_dist_le (γ s).1 (γ s).2 z hr0) (by linarith)⟩)
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.torusMap j₂ (torusThickMap (γ q.1).1.1 (γ q.1).2.1 ((1 + r) • q.2.1)),
     (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst))))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UG q.1 q.2).1⟩
  obtain ⟨H₂, hH20, hH21, hH2_av, hH2_sh⟩ := hNH r hr0 hr_nh
  obtain ⟨H₃, hH30, hH31, hH3_av, hH3_sh⟩ := hSB r hr0 hr_sb
  let H₁₂ := bdyV2ConcatHomotopy H₁ H₂ (fun z => (hH20 z).symm)
  obtain ⟨h12_0, h12_1, h12_m⟩ := bdyV2ConcatHomotopy_props H₁ H₂ (fun z => (hH20 z).symm)
  let H := bdyV2ConcatHomotopy H₁₂ H₃ (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  obtain ⟨hH0, hH1, hH_m⟩ := bdyV2ConcatHomotopy_props H₁₂ H₃
    (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  refine ⟨H, fun z => (hH0 z).trans ((h12_0 z).trans
    (congrArg (fun q : BoundaryS1 × BoundaryS1 =>
      st.torusMap j₂ (torusThickMap q.1.1 q.2.1 ((1 + r) • z.1))) hγ0)),
    fun z => (hH1 z).trans (hH31 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ] at hm
        rcases hm with hK | hTh
        · exact (hmem_UG σ z).2.2 (Or.inl hK)
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact (hNB (γ σ) (hγ_mem σ) z r hr0 hr_nb).2 hB
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; rcases hj₃ with ⟨w, hw, hwe⟩
              have hEq := hrG_inj
                (Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ σ).1.1 (γ σ).2.1 z.1,
                  ⟨(γ σ, boundaryS1ToD2 z), ⟨hγ_mem σ, trivial⟩, rfl⟩,
                  lt_of_le_of_lt (bdyV2_torusThickMap_normal_dist_le (γ σ).1 (γ σ).2 z hr0) (by linarith)⟩)
                (Metric.self_subset_thickening hrG0 _ hw) hwe.symm
              rcases hw with ⟨⟨q', v'⟩, _, rfl⟩
              have hgt : ∀ i : Fin 2, -4 < ((1 + r) • z.1) i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • z.1) i)
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h1
                linarith [(abs_le.mp h1).1, hr_one]
              have hgt' : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans
                  (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hU1 := (r2bTorusUnpack_torusThickMap (θ := (γ σ).1) (φ := (γ σ).2) (hgt 0) (hgt 1)).2.1
              have hU2 := (r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (hgt' 0) (hgt' 1)).2.1
              have hv := congrArg (fun a => ‖r2bTorusUnpackV a‖) hEq
              rw [hU1, hU2, norm_smul, Real.norm_of_nonneg (by linarith),
                norm_eq_one_of_boundaryS1, mul_one] at hv
              linarith [mem_closedBall_zero_iff.mp v'.2]
            · exact (hmem_UG σ z).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩))
      · dsimp only at hσ; rw [← hσ] at hm
        refine Set.disjoint_left.mp hH2_av ⟨(σ, z), rfl⟩ ?_
        rcases hm with hK | hTh
        · exact Or.inl (Or.inl (Or.inl hK))
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact Or.inl (Or.inr hB)
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; exact Or.inr hj₃
            · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)))
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hH3_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ]; exact (hmem_UG σ z).2.1
      · dsimp only at hσ; rw [← hσ]; exact hH2_sh ⟨(σ, z), rfl⟩
    · dsimp only at hτ; rw [← hτ]; exact hH3_sh ⟨(τ, z), rfl⟩

end SurfaceStageSlides

/-! ## Section 2: Full Unconditional Stage-2 `GA` (`b_B`-Free) & `GB` (Vertical-Corridor) Caps -/

section Stage2FullCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `v6StepDKMB Qv M_B` is closed in `M` (standalone, avoids `v0Stage4Obs_noCapBdy`). -/
lemma bdyV2_v6StepDKMB_isClosed
    {η η_r1 : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hSmall : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B k).disc.framing)) :
    IsClosed (v6StepDKMB Qv M_B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf fun R => ?_
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (M_B k).disc.framing := ⟨p₀.1, (M_B k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hSmall k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  exact (hMB_lf.subset fun k => (M_B k).disc.range_core_subset).isClosed_iUnion fun k =>
    (isCompact_range (M_B k).disc.core.continuous).isClosed

/-- Local helper: open-anchor point `(1 - t_anc) • w` (`0 < t_anc < 1/4`, `w : BoundaryS1`)
lies strictly inside `ball 0 1` and strictly outside all `closedBall (punctureCenter g j) (punctureRadius g)`. -/
private lemma bdyV2_anchor_open_in_disc {g : ℕ} (hg : 1 ≤ g) {t_anc : ℝ}
    (ht0 : 0 < t_anc) (ht1 : t_anc < 1 / 4) (w : BoundaryS1) :
    ‖(1 - t_anc) • w.1‖ < 1 ∧
    ∀ j : Fin g, punctureRadius g < ‖(1 - t_anc) • w.1 - punctureCenter g j‖ := by
  have hn : ‖(1 - t_anc) • w.1‖ = 1 - t_anc := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  refine ⟨by linarith, fun j => ?_⟩
  by_contra hle; push Not at hle
  have := punctureBall_norm_lt_quarter hg j hle; linarith

/-- Turn any Stage-2 `GA` slide to `(1 - t_anc) • r2bNegOrthoS1` into a **100% `b_B`-FREE `ClosedD2` cap**. -/
private lemma bdyV2_stage2_GA_glue_of_slide
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hGA_avoid : Disjoint (S2_r1.GA l j').bodyCarrier K_ext) :
    let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, Sum.inl j'⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
    let K_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
    IsClosed K_av ∧
    Disjoint ((S2_r1.GA l j').stage.toThickened.thickening \
      Set.range ((S1.T l).stage.toThickened.basisA j').map) K_av ∧
    (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_av ∪ (S2_r1.GA l j').stage.toThickened.thickening := by
  intro K_other K_av
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inl j'⟩
  refine ⟨((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union
    (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl, ?_, ?_⟩
  · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j'), Set.disjoint_left]
    rintro y ⟨hyG, hynB⟩ hm
    rcases hm with ((hKe | hKb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB l j').1 ⟨hyG, hynB⟩ hKb
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  · rintro y (((hKe | hKb) | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hKe)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hKb)))
    · exact Or.inl (Or.inl (Or.inr hS1))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩))

/-- Local helper for Stage-2 `GB` slide obstacle `K_av` (includes BOTH `v6StepDKbB` and `v6StepDKMB`!). -/
private lemma bdyV2_stage2_GB_slide_obs
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hGB_avoid : Disjoint (S2_r1.GB l j').bodyCarrier K_ext) :
    let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, Sum.inr j'⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
    let K_av : Set M :=
      K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
    IsClosed K_av ∧
    Disjoint ((S2_r1.GB l j').stage.toThickened.thickening \
      Set.range ((S1.T l).stage.toThickened.basisB j').map) K_av ∧
    (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening ∧
    v6StepDKbB Qv ⊆ K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening ∧
    v6StepDKMB Qv W3.toV2.M_B ⊆ K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening := by
  intro K_other K_av
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inr j'⟩
  have hKMB_cl := bdyV2_v6StepDKMB_isClosed Qv W3.toV2.M_B W3.toV2.validMB.hSmall
  refine ⟨(((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union hKMB_cl).union
    (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl, ?_, ?_,
    fun y hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))),
    fun y hy => Or.inl (Or.inl (Or.inl (Or.inr hy)))⟩
  · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j'), Set.disjoint_left]
    rintro y ⟨hyG, hynB⟩ hm
    rcases hm with (((hKe | hKb) | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB l j').2 ⟨hyG, hynB⟩ hKb
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W3.toV2.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  · rintro y ((hKe | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
    · exact Or.inl (Or.inl (Or.inr hS1))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩))
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩))

/-- **Obstruction-14-Free `GA` Full Meridian Cap (Open Base / Seam / Torus) from Any Stage-1 Ortho Cap**:
Requires `hTor_avoid` ONLY on `(S1.t l).torusMap j '' modelPuncturedTorus4D` (so `K_ext` can include
ALL of `v0Stage4Obs_noCapBdy Qv`, including own-label `exactNeckAndSlab Qv l` and `outerCollarClosedHalf`)! -/
theorem bdyV2_stage2_GA_all_caps_nobB_of_orthoCap
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  intro j' st K_bad
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := bdyV2_stage2_GA_anchor_cap_nobB_of_orthoCap
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3 hS2_lf l j
    hK_cl hU_open hTor_avoid hTor_shell hGA_avoid hGA_shell hOrthoCap
  obtain ⟨hKav_cl, hOpen_av, hBad_sub⟩ :=
    bdyV2_stage2_GA_glue_of_slide Qv hLift S1 S2_r1 W3 hS2_lf l j' hK_cl hGA_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 ht1 r2bNegOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      ∃ r_max > 0, ∀ r₀, 0 < r₀ → r₀ ≤ r_max → ∃ D : C(ClosedD2, M),
        (∀ z, D (boundaryS1ToD2 z) = bd r₀ z) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H, hH0, hH1, hH_av, hH_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨D_a, hDa0, hDa_av, hDa_sh⟩ := hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let D := bdyV2GlueHomotopyToDisk H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    obtain ⟨hD0, hD_sub⟩ := bdyV2GlueHomotopyToDisk_props H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    exact ⟨D, fun z => (hD0 z).trans (hH0 z),
      ((hH_av.mono_right hBad_sub).union_left hDa_av).mono_left hD_sub,
      hD_sub.trans (Set.union_subset hH_sh hDa_sh)⟩
  refine ⟨fun u₀ h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_base_slide st h1 hanc_lt h2 hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_seam_base_slide st j₂ e_rad hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_torus_slide st j₂ θ₀ φ₀ hm hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl

/-- **100% `b_B`-Free Stage-2 `GA` Full Meridian Cap (Open Base / Seam / Torus — Unified Bundle!)**:
For any Stage-2 branch `GA l j'`, gives `b_B`-free `ClosedD2` meridian caps at EVERY:
1. open-base point `u₀` (`‖u₀‖ < 1`, strictly outside all puncture balls),
2. seam point `u_s = punctureCenter g j₂ + punctureRadius g • e_rad`,
3. torus point `(θ₀, φ₀) ∈ torusPunctured2D` on `(GA l j').stage.torusMap j₂`! -/
theorem bdyV2_stage2_GA_all_caps_nobB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    -- (1) Open-base hits:
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    -- (2) Seam hits:
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    -- (3) Torus hits:
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  intro j' st K_bad
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := bdyV2_stage2_GA_anchor_cap_nobB
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3 S' hS'_cap hS2_lf l j
    hK_cl hU_open hSph_avoid hSph_shell hS1_avoid hS1_shell hGA_avoid hGA_shell
  obtain ⟨hKav_cl, hOpen_av, hBad_sub⟩ :=
    bdyV2_stage2_GA_glue_of_slide Qv hLift S1 S2_r1 W3 hS2_lf l j' hK_cl hGA_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 ht1 r2bNegOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      ∃ r_max > 0, ∀ r₀, 0 < r₀ → r₀ ≤ r_max → ∃ D : C(ClosedD2, M),
        (∀ z, D (boundaryS1ToD2 z) = bd r₀ z) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H, hH0, hH1, hH_av, hH_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨D_a, hDa0, hDa_av, hDa_sh⟩ := hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let D := bdyV2GlueHomotopyToDisk H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    obtain ⟨hD0, hD_sub⟩ := bdyV2GlueHomotopyToDisk_props H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    exact ⟨D, fun z => (hD0 z).trans (hH0 z),
      ((hH_av.mono_right hBad_sub).union_left hDa_av).mono_left hD_sub,
      hD_sub.trans (Set.union_subset hH_sh hDa_sh)⟩
  refine ⟨fun u₀ h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_base_slide st h1 hanc_lt h2 hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_seam_base_slide st j₂ e_rad hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_torus_slide st j₂ θ₀ φ₀ hm hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl

/-- **Obstruction-14-Free `GB` Full Vertical-Corridor Data (Open Base / Seam / Torus) from Any Stage-1 Ortho Cap**:
Requires `hTor_avoid` ONLY on `(S1.t l).torusMap j '' modelPuncturedTorus4D` (so `K_ext` can include
ALL of `v0Stage4Obs_noCapBdy Qv`, including own-label `exactNeckAndSlab Qv l` and `outerCollarClosedHalf`)! -/
theorem bdyV2_stage2_GB_all_corridor_data_of_orthoCap
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  intro j' st K_bad HasCorData
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := bdyV2_stage2_GB_anchor_corridor_data_of_orthoCap
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3 hS2_lf l j
    hK_cl hU_open hTor_avoid hTor_shell hGB_avoid hGB_shell hOrthoCap
  obtain ⟨hKav_cl, hOpen_av, hBad_sub, hbB_sub, hMB_sub⟩ :=
    bdyV2_stage2_GB_slide_obs Qv hLift S1 S2_r1 W3 hS2_lf l j' hK_cl hGB_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 ht1 s32cOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M :=
    K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      HasCorData bd := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H_sl, hS0, hS1, hS_av, hS_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨H_sr, D_out, θ₀, δ_arc, hδa0, hSR0, hSR1, hAD_av, hAD_sh, hSR_noMB, hD_nobB, hArc⟩ :=
      hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let H_all := bdyV2ConcatHomotopy H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    obtain ⟨hA0, hA1, hA_m⟩ := bdyV2ConcatHomotopy_props H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    have hHall_sub : Set.range H_all ⊆ Set.range H_sl ∪ Set.range H_sr := by
      rintro _ ⟨⟨s, z⟩, rfl⟩
      rcases hA_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
      · dsimp only at hτ; exact Or.inr ⟨(τ, z), hτ⟩
    refine ⟨H_all, D_out, θ₀, δ_arc, hδa0,
      fun z => (hA0 z).trans (hS0 z),
      fun z => (hA1 z).trans (hSR1 z),
      ((hS_av.mono_right hBad_sub).union_left hAD_av).mono_left
        (Set.union_subset (hHall_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
          (Set.subset_union_right.trans Set.subset_union_right)),
      Set.union_subset (hHall_sub.trans (Set.union_subset hS_sh (Set.subset_union_left.trans hAD_sh)))
        (Set.subset_union_right.trans hAD_sh),
      ((hS_av.mono_right hMB_sub).union_left hSR_noMB).mono_left hHall_sub,
      hD_nobB, fun θ hθ s hb => ?_⟩
    rcases hA_m s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb
      exact Set.disjoint_left.mp (hS_av.mono_right hbB_sub) ⟨(τ, r2bUnitCircle θ), rfl⟩ hb
    · dsimp only at hτ; rw [← hτ] at hb
      exact hArc θ hθ τ hb
  refine ⟨fun u₀ h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_base_slide st h1 hanc_lt h2 hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_seam_base_slide st j₂ e_rad hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_torus_slide st j₂ θ₀ φ₀ hm hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl

/-- **Full Vertical-Corridor Stage-2 `GB` Meridian Cap Data (Open Base / Seam / Torus — Unified Bundle!)**:
For any Stage-2 branch `GB l j'`, gives vertical-corridor cap data `(H_all, D_outer, θ₀, δ_arc)` at EVERY:
1. open-base point `u₀`,
2. seam point `u_s = punctureCenter g j₂ + punctureRadius g • e_rad`,
3. torus point `(θ₀, φ₀) ∈ torusPunctured2D` on `(GB l j').stage.torusMap j₂`!
Applying `bdyV2_arc_corridor_cap_sq` (`BdyV2_05A`) immediately turns any of these into a square cap
`G : r2bUnitSq → M` with the literal `V0_03A` vertical-corridor property! -/
theorem bdyV2_stage2_GB_all_corridor_data
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    -- (1) Open-base hits:
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    -- (2) Seam hits:
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    -- (3) Torus hits:
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  intro j' st K_bad HasCorData
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := bdyV2_stage2_GB_anchor_corridor_data
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3 S' hS'_cap hS2_lf l j
    hK_cl hU_open hSph_avoid hSph_shell hS1_avoid hS1_shell hGB_avoid hGB_shell
  obtain ⟨hKav_cl, hOpen_av, hBad_sub, hbB_sub, hMB_sub⟩ :=
    bdyV2_stage2_GB_slide_obs Qv hLift S1 S2_r1 W3 hS2_lf l j' hK_cl hGB_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 ht1 s32cOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M :=
    K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      HasCorData bd := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H_sl, hS0, hS1, hS_av, hS_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨H_sr, D_out, θ₀, δ_arc, hδa0, hSR0, hSR1, hAD_av, hAD_sh, hSR_noMB, hD_nobB, hArc⟩ :=
      hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let H_all := bdyV2ConcatHomotopy H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    obtain ⟨hA0, hA1, hA_m⟩ := bdyV2ConcatHomotopy_props H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    have hHall_sub : Set.range H_all ⊆ Set.range H_sl ∪ Set.range H_sr := by
      rintro _ ⟨⟨s, z⟩, rfl⟩
      rcases hA_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
      · dsimp only at hτ; exact Or.inr ⟨(τ, z), hτ⟩
    refine ⟨H_all, D_out, θ₀, δ_arc, hδa0,
      fun z => (hA0 z).trans (hS0 z),
      fun z => (hA1 z).trans (hSR1 z),
      ((hS_av.mono_right hBad_sub).union_left hAD_av).mono_left
        (Set.union_subset (hHall_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
          (Set.subset_union_right.trans Set.subset_union_right)),
      Set.union_subset (hHall_sub.trans (Set.union_subset hS_sh (Set.subset_union_left.trans hAD_sh)))
        (Set.subset_union_right.trans hAD_sh),
      ((hS_av.mono_right hMB_sub).union_left hSR_noMB).mono_left hHall_sub,
      hD_nobB, fun θ hθ s hb => ?_⟩
    rcases hA_m s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb
      exact Set.disjoint_left.mp (hS_av.mono_right hbB_sub) ⟨(τ, r2bUnitCircle θ), rfl⟩ hb
    · dsimp only at hτ; rw [← hτ] at hb
      exact hArc θ hθ τ hb
  refine ⟨fun u₀ h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_base_slide st h1 hanc_lt h2 hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_seam_base_slide st j₂ e_rad hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := bdyV2_surfaceStage_torus_slide st j₂ θ₀ φ₀ hm hanc_lt hanc_out
      hKav_cl hU_open hSt_sh hOpen_av
    exact finish hrsl0 hSl

end Stage2FullCaps

#print axioms bdyV2_surfaceStage_base_slide
#print axioms bdyV2_surfaceStage_seam_base_slide
#print axioms bdyV2_surfaceStage_torus_slide
#print axioms bdyV2_v6StepDKMB_isClosed
#print axioms bdyV2_stage2_GA_all_caps_nobB_of_orthoCap
#print axioms bdyV2_stage2_GA_all_caps_nobB
#print axioms bdyV2_stage2_GB_all_corridor_data_of_orthoCap
#print axioms bdyV2_stage2_GB_all_corridor_data

end Poincare4DModern.Core
