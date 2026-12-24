import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_GropeCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 1b): Grope Outer-Collar Standardization & Shrink
(`OAI_SwarmP1BDirect_Step1_GropeStdCollar4D`)

Provides:
1. **`exists_grope_standardized_extCollar`**: standardizes the outer base collar of any
   `G : SmoothModelGrope4D b_G (a + 1)` attached to `S.basisA j` or `S.basisB j` to
   `S.torusMap j ∘ extBasisModel4D side ∘ collarLinMap Λ`, fixing `‖u‖ ≤ 1 - δ` and all higher stages.
2. **`SmoothModelGrope4D.shrinkOuterCollar`**: radially shrinks `‖u‖ = 1` of a height-`(a + 1)`
   grope to `‖u‖ = 1 - c` (`0 < c ≤ 1/32`), fixing `‖u‖ ≤ 1/2` and all higher stages identically.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section GropeStdCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma stdCollar_norm_gt_half_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g) {p : StandardHandle}
    (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖) : p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

private lemma stdCollar_norm_gt_quarter_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g) {p : StandardHandle}
    (hp : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖) : p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

/-- Standardizes the outer collar of a height-`(a + 1)` grope `G` attached to `S.basisA j` or `S.basisB j`
to `S.torusMap j ∘ extBasisModel4D side ∘ collarLinMap Λ`, fixing `‖u‖ ≤ 1 - δ`, all punctures,
and all higher stages `G.childA/B` **identically**! -/
theorem exists_grope_standardized_extCollar
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_G : FramedDiskBoundary M K} (G : SmoothModelGrope4D b_G (a + 1))
    (hboundary : ∀ p : attachingRegion, b_G.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hG_inter_S : SmoothModelGrope4D.bodyCarrier G ∩ S.toThickened.thickening = Set.range b_G.map)
    (V_col : Set M) (hVcol_open : IsOpen V_col) (hVcol_bdy : Set.range b_G.map ⊆ V_col)
    (hVcol_K : Disjoint V_col K)
    (hVcol_openCaps : Disjoint V_col (SmoothModelGrope4D.openCapsCarrier G))
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid) (hA_disj : Disjoint A_avoid (Set.range b_G.map)) :
    ∃ (G_std : SmoothModelGrope4D b_G (a + 1)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
        ‖(p.1 : Euc2)‖ ≤ 1 - δ →
        G_std.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 p)) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        G_std.stage.baseMap (handleToEuc4 p) =
          S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier G_std ⊆ SmoothModelGrope4D.bodyCarrier G ∪ (V_col \ S.toThickened.thickening) ∧
      SmoothModelGrope4D.bodyCarrier G_std ∩ S.toThickened.thickening = Set.range b_G.map ∧
      SmoothModelGrope4D.capsCarrier G_std = SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G_std = SmoothModelGrope4D.openCapsCarrier G ∧
      Disjoint (G_std.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})) A_avoid := by
  classical
  let g := G.stage.toThickened.genus
  have hg : 1 ≤ g := G.stage.genus_pos
  let K_in : Set Euc4 := handleToEuc4 '' puncturedDiscBase g hg
  have hKin_cpt : IsCompact K_in :=
    (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  let RestBody : Set M :=
    (⋃ l : Fin g, G.stage.torusMap l '' modelPuncturedTorus4D) ∪
    (⋃ l : Fin g, SmoothModelGrope4D.bodyCarrier (G.childA l)) ∪
    (⋃ l : Fin g, SmoothModelGrope4D.bodyCarrier (G.childB l))
  have hRest_cl : IsClosed RestBody :=
    ((isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((G.stage.contMDiffOn_torusMap l).continuousOn.mono (G.stage.torus_subset_dom l))).union
      (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G.childA l))).union
      (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G.childB l)) |>.isClosed
  have hRest_disj_bdy : Disjoint RestBody (Set.range b_G.map) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact disjoint_iUnion_left.mpr fun l => torusMap_disjoint_bdy G.stage l
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hxA hxb => ?_
      have hmem : x ∈ SmoothModelGrope4D.bodyCarrier (G.childA l) ∩ G.stage.toThickened.thickening :=
        ⟨hxA, G.stage.toThickened.bdry_subset hxb⟩
      rw [G.childA_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage l) ((G.stage.basisA_subset_bdry l hmem).1) hxb
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hxB hxb => ?_
      have hmem : x ∈ SmoothModelGrope4D.bodyCarrier (G.childB l) ∩ G.stage.toThickened.thickening :=
        ⟨hxB, G.stage.toThickened.bdry_subset hxb⟩
      rw [G.childB_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage l) ((G.stage.basisB_subset_bdry l hmem).1) hxb
  let S_rest : Set M :=
    S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
    ⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D
  have hSrest_cl : IsClosed S_rest := by
    have hb_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
    have ht_cpt : IsClosed (⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((S.contMDiffOn_torusMap j'.1).continuousOn.mono (S.torus_subset_dom j'.1))).isClosed
    exact hb_cpt.isClosed.union ht_cpt
  have hbG_eq_basis : Set.range b_G.map =
      Set.range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map := by
    ext y; constructor <;> rintro ⟨p, rfl⟩ <;> refine ⟨p, ?_⟩
    · rw [hboundary p]; cases side <;> simp [S.basisA_eq, S.basisB_eq]
    · rw [hboundary p]; cases side <;> simp [S.basisA_eq, S.basisB_eq]
  have hSrest_disj_bdy : Disjoint S_rest (Set.range b_G.map) := by
    rw [hbG_eq_basis]
    have hsub_tor : Set.range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆
        S.torusMap j '' modelPuncturedTorus4D := by
      cases side
      · exact (S.basisA_subset_bdry j).trans sdiff_subset
      · exact (S.basisB_subset_bdry j).trans sdiff_subset
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun j' => (S.torus_pw_disjoint j'.2).mono_right hsub_tor)
    rw [Set.disjoint_left]
    rintro y hyB ⟨p, rfl⟩
    have hmem : (if side then S.toThickened.basisB j else S.toThickened.basisA j).map p ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, hsub_tor ⟨p, rfl⟩⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    let θ : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos), hq,
          inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
    let r_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, q.2), θ.2⟩
    have hps : punctureSeamMap S.toThickened.genus S.genus_pos j r_att = q := by
      apply Prod.ext
      · apply Subtype.ext; change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • θ.1 = q.1.1
        dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have hq_tor : S.baseMap (handleToEuc4 q) = S.torusMap j (torusThickMap
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.1
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 q.2.1) := by
      have hsg := S.seam_glue j r_att
      rw [hps] at hsg
      exact hsg
    rw [hq_tor] at hEq
    have hbasis_m : (if side then S.toThickened.basisB j else S.toThickened.basisA j).map p =
        S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p) := by
      cases side <;> simp [S.basisA_eq, S.basisB_eq]
    rw [hbasis_m] at hEq
    have hse_mem : torusThickMap
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.1
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1
        q.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1, q.2), ⟨(S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2.ge, trivial⟩, rfl⟩
    have htb_mem : (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
      have h1 : (if side then torusBasisBMap p else torusBasisAMap p) =
          extBasisModel4D side (handleToEuc4 p.1) := (extBasisModel4D_seam side p).symm
      rw [h1]
      exact extBasisModel4D_mem_torus side
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2])
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
    have hEq_tor := S.injOn_torus j hse_mem htb_mem hEq
    have h1 := extBasisModel4D_seam side p
    have hinv_s := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.2) (mem_closedBall_zero_iff.mp q.2.2)
    have hth_eq : torusThickInvTheta (if side then torusBasisBMap p else torusBasisAMap p) =
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.1 := by
      rw [← hEq_tor]; exact hinv_s.1
    have hph_eq : torusThickInvPhi (if side then torusBasisBMap p else torusBasisAMap p) =
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 := by
      rw [← hEq_tor]; exact hinv_s.2.1
    have hbd_eq : ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
        ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2
    rw [← hth_eq, ← hph_eq, ← h1] at hbd_eq
    have hz_dom : handleToEuc4 p.1 ∈ extBasisDom :=
      extBasisDom_of_band
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
    have hinv_e := extBasisModel4D_torusInv side hz_dom
    have hcross_le : (rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hw0 : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 0| ≤ 1 := by
        rw [euc4ToEuc2Prod_handleToEuc4]
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have hcos := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8)
      nlinarith [sq_abs ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8), (abs_le.mp hw0).1, (abs_le.mp hw0).2]
    have hdist_ge : (1 : ℝ) ≤ ‖rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [hinv_e.2.1, hinv_e.2.2.1] at hbd_eq
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd_eq <;>
      nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖⁻¹ • (euc4ToEuc2Prod (handleToEuc4 p.1)).1 - torusBaseE0‖]
  obtain ⟨W_tor, _, hWtor_open, htor_Wtor, hWtor_dom, hWtor_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) step1_isCompact_modelPuncturedTorus4D
      (S.torus_subset_dom j) (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let V_use : Set M := V_col \ (RestBody ∪ A_avoid ∪ S_rest)
  have hVuse_open : IsOpen V_use := hVcol_open.sdiff ((hRest_cl.union hA_closed).union hSrest_cl)
  have hVuse_bdy : Set.range b_G.map ⊆ V_use := fun x hx =>
    ⟨hVcol_bdy hx, fun h => h.elim (fun h1 => h1.elim
      (fun hr => Set.disjoint_left.mp hRest_disj_bdy hr hx)
      (fun ha => Set.disjoint_left.mp hA_disj ha hx))
      (fun hs => Set.disjoint_left.mp hSrest_disj_bdy hs hx)⟩
  let F_out : Euc4 → M := S.torusMap j ∘ extBasisModel4D side
  let U_out : Set Euc4 := extBasisDom ∩ (extBasisModel4D side) ⁻¹' W_tor
  have hUout_open : IsOpen U_out :=
    (contDiffOn_extBasisModel4D side).continuousOn.isOpen_inter_preimage isOpen_extBasisDom hWtor_open
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (S.contMDiffOn_torusMap j).comp ((contDiffOn_extBasisModel4D side).contMDiffOn.mono inter_subset_left)
      (fun _ hz => hWtor_dom hz.2)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hT := ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_out z)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (extBasisModel4D side z)
      ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2)))
    have hE := ((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z =
        (fderiv ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (extBasisModel4D side z)).comp
          (fderiv ℝ (extBasisModel4D side) z) := by
      change fderiv ℝ ((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ extBasisModel4D side) z = _
      exact fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp hT).differentiableAt (by simp)) hE
    rw [hcomp]
    exact (S.bij_fderiv_torusMap j _ (hWtor_dom hz.2)).comp (extBasisModel4D_bijective_fderiv side hz.1)
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z hz =>
    ⟨extBasisDom_of_band (by linarith [hz.1]) hz.2.1 hz.2.2,
     htor_Wtor (extBasisModel4D_mem_torus side hz.1 hz.2.1 hz.2.2)⟩
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq =>
    extBasisModel4D_injOn side (hOut_sub hz₁).1 (hOut_sub hz₂).1
      (S.injOn_torus j (extBasisModel4D_mem_torus side hz₁.1 hz₁.2.1 hz₁.2.2)
        (extBasisModel4D_mem_torus side hz₂.1 hz₂.2.1 hz₂.2.2) hEq)
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      G.stage.baseMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hz, G.stage.agrees_b p, hboundary p]
    change _ = S.torusMap j (extBasisModel4D side (handleToEuc4 p.1))
    rw [extBasisModel4D_seam side p]
  have hDisj_in_out : Disjoint
      (G.stage.baseMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, hlt⟩, rfl⟩ ⟨q, hq, hEq⟩
    have hmemS : G.stage.baseMap (handleToEuc4 p) ∈ S.toThickened.thickening := by
      rw [← hEq, S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, extBasisModel4D side q, extBasisModel4D_mem_torus side hq.1 hq.2.1 hq.2.2, rfl⟩)
    have hmemG : G.stage.baseMap (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier G :=
      Or.inl (Or.inl (by rw [G.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
    have hmemB : G.stage.baseMap (handleToEuc4 p) ∈ Set.range b_G.map := by
      rw [← hG_inter_S]; exact ⟨hmemG, hmemS⟩
    rcases hmemB with ⟨r, hr⟩
    rw [← G.stage.agrees_b r] at hr
    have hr_pb : r.1 ∈ puncturedDiscBase g hg :=
      stdCollar_norm_gt_half_in_puncturedDiscBase hg (by rw [mem_sphere_zero_iff_norm.mp r.2]; norm_num)
    have hpq := isEmbedding_handleToEuc4.injective (G.stage.injOn_base ⟨r.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
    have hn1 : ‖(r.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r.2
    rw [hpq] at hn1
    have hlt' : ‖(p.1 : Euc2)‖ < 1 := by simpa [handleToEuc4] using hlt
    linarith
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_use := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    rw [← hAgree z h1 h2, show z = handleToEuc4 p.1 from (euc2ProdToEuc4_euc4ToEuc2Prod z).symm, G.stage.agrees_b p]
    exact hVuse_bdy ⟨p, rfl⟩
  obtain ⟨δ, Λ, W_std, F_std, hδ0, hδ8, -, hΛ0, hΛ1, hW_open, -, hKin_W, hF_cd, hF_bij,
      hF_in, hF_col, hF_V, hF_ext, hF_inj⟩ :=
    exists_extCollar_blend_4d (r_in := 1 / 2) (ε₀ := 1 / 4) (ρ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      hUout_open G.stage.isOpen_baseOpenDom hVuse_open hKin_cpt G.stage.base_subset_dom
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
      (fun z ⟨hlo, hhi, hv⟩ => ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hhi⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩),
        stdCollar_norm_gt_half_in_puncturedDiscBase hg hlo, euc2ProdToEuc4_euc4ToEuc2Prod z⟩)
      (by rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]; exact hOut_sub)
      hFout_cd hFout_bij
      (by rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]; exact hFout_inj)
      G.stage.contMDiffOn_baseMap G.stage.bij_fderiv_baseMap
      G.stage.injOn_base hAgree
      (by rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]; exact hDisj_in_out)
      hSeam_V
  have hF_not_S : ∀ z : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_std z ∉ S.toThickened.thickening := by
    intro z hlo hlt hv hS
    have hVmem := hF_V z hlo hlt.le hv
    rw [S.thickening_eq] at hS
    rcases hS with hSb | hSt
    · exact hVmem.2 (Or.inr (Or.inl hSb))
    · rcases mem_iUnion.mp hSt with ⟨j', hSj'⟩
      by_cases hjj : j' = j
      · subst hjj
        obtain ⟨q, hqU, -, hqlt, -, hqEq⟩ := hF_ext z hlo hlt hv
        rw [hqEq] at hSj'
        rcases hSj' with ⟨w, hw, hEq⟩
        have hEq_e := hWtor_inj hqU.2 (htor_Wtor hw) hEq.symm
        exact extBasisModel4D_not_mem_torus side hqU.1 hqlt (hEq_e ▸ hw)
      · exact hVmem.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hSj'⟩)))
  have hF_b' : ∀ p : attachingRegion, F_std (handleToEuc4 p.1) = b_G.map p := fun p => by
    have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    rw [hF_col (handleToEuc4 p.1) (by linarith) h1.le h2]
    change S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p.1))) = b_G.map p
    have hcl : collarLinMap Λ (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      unfold collarLinMap; dsimp only; rw [h1]; simp [handleToEuc4]
    rw [hcl, extBasisModel4D_seam side p, hboundary p]
  have hF_K : Disjoint (F_std '' K_in) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hxK
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · rw [hF_in (handleToEuc4 p) (hKin_W ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle)] at hxK
      exact Set.disjoint_left.mp G.stage.toThickened.disjoint_K
        (by rw [G.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) hxK
    · have hV := hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      exact Set.disjoint_left.mp hVcol_K hV.1 hxK
  have hF_disj_tor : ∀ l : Fin g,
      Disjoint (F_std '' (handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖}))
        (G.stage.torusMap l '' modelPuncturedTorus4D) := fun l => by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hxT
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · have hp_pb := stdCollar_norm_gt_half_in_puncturedDiscBase hg hp.le
      rw [hF_in (handleToEuc4 p) (hKin_W ⟨p, hp_pb, rfl⟩) (by simpa [handleToEuc4] using hle)] at hxT
      have hmem : G.stage.baseMap (handleToEuc4 p) ∈
          (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
          (G.stage.torusMap l '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩, hxT⟩
      rw [G.stage.base_inter_torus l] at hmem
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      have hqp := isEmbedding_handleToEuc4.injective
        (G.stage.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hg l hq, rfl⟩ ⟨p, hp_pb, rfl⟩ hEq)
      have hlt := punctureBall_norm_lt_quarter hg l (le_of_eq hq)
      have hp' : (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖ := hp
      rw [hqp] at hlt; linarith
    · have hV := hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      exact hV.2 (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hxT⟩)))))
  let S_std := G.stage.replaceOuterBase (b' := b_G) F_std W_std hW_open hF_cd hF_bij hKin_W hF_inj
    (fun z hz hle => hF_in z hz (by linarith)) hF_b' hF_K hF_disj_tor
  have hSstd_sub : S_std.toThickened.thickening ⊆ G.stage.toThickened.thickening ∪ V_use := by
    rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hxT)
    · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
      · left; rw [hF_in (handleToEuc4 p) (hKin_W ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle), G.stage.thickening_eq]
        exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      · right; exact hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
          (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    · left; rw [G.stage.thickening_eq]; exact Or.inr hxT
  have hVuse_disj_rest : Disjoint V_use RestBody :=
    Set.disjoint_left.mpr fun _ hx hr => hx.2 (Or.inl (Or.inl hr))
  let G_std : SmoothModelGrope4D b_G (a + 1) :=
    { stage := S_std
      childA := G.childA
      childB := G.childB
      childA_inter_stage := fun l => by
        apply Subset.antisymm
        · rintro x ⟨hxA, hxS⟩
          rcases hSstd_sub hxS with hxOld | hxV
          · exact G.childA_inter_stage l ▸ ⟨hxA, hxOld⟩
          · exact (Set.disjoint_left.mp hVuse_disj_rest hxV
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hxA⟩)))).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.childA l))
            (S_std.toThickened.basisA_subset l)
      childB_inter_stage := fun l => by
        apply Subset.antisymm
        · rintro x ⟨hxB, hxS⟩
          rcases hSstd_sub hxS with hxOld | hxV
          · exact G.childB_inter_stage l ▸ ⟨hxB, hxOld⟩
          · exact (Set.disjoint_left.mp hVuse_disj_rest hxV
              (Or.inr (mem_iUnion.mpr ⟨l, hxB⟩))).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.childB l))
            (S_std.toThickened.basisB_subset l)
      child_body_pw := G.child_body_pw
      child_openCaps_disj_body := fun x => by
        have hdisj_old := G.child_openCaps_disj_body x
        have hdisj_V : Disjoint
            (Sum.elim (fun l => SmoothModelGrope4D.openCapsCarrier (G.childA l))
                      (fun l => SmoothModelGrope4D.openCapsCarrier (G.childB l)) x) V_use := by
          refine (hVcol_openCaps.symm).mono ?_ (fun _ h => h.1)
          cases x with
          | inl l => exact (subset_iUnion (fun q => SmoothModelGrope4D.openCapsCarrier (G.childA q)) l).trans subset_union_left
          | inr l => exact (subset_iUnion (fun q => SmoothModelGrope4D.openCapsCarrier (G.childB q)) l).trans subset_union_right
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · exact (Disjoint.union_right (hdisj_old.mono_right (subset_union_left.trans subset_union_left)) hdisj_V).mono_right hSstd_sub
        · exact hdisj_old.mono_right (subset_union_right.trans subset_union_left)
        · exact hdisj_old.mono_right subset_union_right }
  refine ⟨G_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1,
    fun p hp hle => hF_in (handleToEuc4 p) (hKin_W ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle),
    fun p hge => hF_col (handleToEuc4 p) (by simpa [handleToEuc4] using hge)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2),
    ?_, ?_, rfl, rfl, ?_⟩
  · rintro y ((hyS | hyA) | hyB)
    · rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
      · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
        · left; apply Or.inl; apply Or.inl; rw [G.stage.thickening_eq]; left
          exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩,
            (hF_in (handleToEuc4 p) (hKin_W ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle)).symm⟩
        · by_cases h1 : ‖(p.1 : Euc2)‖ = 1
          · left
            let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
            rw [hF_b' q]; exact SmoothModelGrope4D.bdry_subset_bodyCarrier G ⟨q, rfl⟩
          · right
            have hlt : ‖(p.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1
            exact ⟨(hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
                (by simpa [handleToEuc4] using hlt.le) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1,
              hF_not_S (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
                (by simpa [handleToEuc4] using hlt) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)⟩
      · left; exact Or.inl (Or.inl (by rw [G.stage.thickening_eq]; exact Or.inr hyT))
    · left; exact Or.inl (Or.inr hyA)
    · left; exact Or.inr hyB
  · apply Subset.antisymm
    · rintro y ⟨hyB, hyS⟩
      rcases (show y ∈ SmoothModelGrope4D.bodyCarrier G ∪ (V_col \ S.toThickened.thickening) from by
        rcases hyB with (hySt | hyA) | hyB'
        · rcases hySt with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
          · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
            · left; apply Or.inl; apply Or.inl; rw [G.stage.thickening_eq]; left
              exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩,
                (hF_in (handleToEuc4 p) (hKin_W ⟨p, hp, rfl⟩) (by simpa [handleToEuc4] using hle)).symm⟩
            · by_cases h1 : ‖(p.1 : Euc2)‖ = 1
              · left; let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
                rw [hF_b' q]; exact SmoothModelGrope4D.bdry_subset_bodyCarrier G ⟨q, rfl⟩
              · right; have hlt : ‖(p.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1
                exact ⟨(hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
                    (by simpa [handleToEuc4] using hlt.le) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1,
                  hF_not_S (handleToEuc4 p) (by simpa [handleToEuc4] using (not_le.mp hle).le)
                    (by simpa [handleToEuc4] using hlt) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)⟩
          · left; exact Or.inl (Or.inl (by rw [G.stage.thickening_eq]; exact Or.inr hyT))
        · left; exact Or.inl (Or.inr hyA)
        · left; exact Or.inr hyB') with hyOld | hyV
      · exact hG_inter_S ▸ ⟨hyOld, hyS⟩
      · exact (hyV.2 hyS).elim
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_std) ?_
      rw [hbG_eq_basis]
      cases side
      · exact S.toThickened.basisA_subset j
      · exact S.toThickened.basisB_subset j
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyA
    have hV := hF_V (handleToEuc4 p) (by simpa [handleToEuc4] using hp)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    exact hV.2 (Or.inl (Or.inr hyA))

/-- Radially shrinks the outer base collar of `G : SmoothModelGrope4D b (a + 1)` from `‖u‖ = 1`
to `‖u‖ = 1 - c` (`0 < c ≤ 1/32`), fixing `‖u‖ ≤ 1/2`, all punctures, and all higher stages identically!
The shrunken body is strictly contained in `G.bodyCarrier \ Set.range b.map`. -/
def SmoothModelGrope4D.shrinkOuterCollar
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let b_cut : FramedDiskBoundary M K :=
      { map := fun p => G.stage.baseMap (euc2ProdToEuc4 ((1 - c) • p.1.1.1, p.1.2.1))
        isEmbedding := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
            ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
          let gMap : attachingRegion → Euc4 := fun p => euc2ProdToEuc4 ((1 - c) • p.1.1.1, p.1.2.1)
          have hg_sub : ∀ p : attachingRegion, gMap p ∈ handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := fun p => by
            have hn : ‖(1 - c) • (p.1.1 : Euc2)‖ = 1 - c := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one]
            let q : StandardHandle := (⟨(1 - c) • p.1.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.1.2)
            exact ⟨q, stdCollar_norm_gt_half_in_puncturedDiscBase G.stage.genus_pos (by change (1 / 2 : ℝ) ≤ ‖(1 - c) • (p.1.1 : Euc2)‖; linarith), rfl⟩
          have hcont : Continuous (fun p : attachingRegion => G.stage.baseMap (gMap p)) :=
            G.stage.contMDiffOn_baseMap.continuousOn.comp_continuous
              (contDiff_euc2ProdToEuc4.continuous.comp
                (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 - c)).prodMk
                  (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
              (fun p => G.stage.base_subset_dom (hg_sub p))
          have hinj : Function.Injective (fun p : attachingRegion => G.stage.baseMap (gMap p)) := fun p₁ p₂ hEq => by
            have h1 := G.stage.injOn_base (hg_sub p₁) (hg_sub p₂) hEq
            have hf := congrArg (fun w => (euc4ToEuc2Prod w).1) h1
            have hs := congrArg (fun w => (euc4ToEuc2Prod w).2) h1
            simp only [gMap, euc4ToEuc2Prod_euc2ProdToEuc4] at hf hs
            exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective Euc2 (by linarith) hf)) (Subtype.ext hs))
          exact (hcont.isClosedEmbedding hinj).isEmbedding
        disjoint_obstacle := by
          refine G.stage.toThickened.disjoint_K.mono_left ?_
          rintro _ ⟨p, rfl⟩
          rw [G.stage.thickening_eq]; left
          have hn : ‖(1 - c) • (p.1.1 : Euc2)‖ = 1 - c := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          let q : StandardHandle := (⟨(1 - c) • p.1.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.1.2)
          exact ⟨handleToEuc4 q, ⟨q, stdCollar_norm_gt_half_in_puncturedDiscBase G.stage.genus_pos
            (by change (1 / 2 : ℝ) ≤ ‖(1 - c) • (p.1.1 : Euc2)‖; linarith), rfl⟩, rfl⟩ }
    { G_cut : SmoothModelGrope4D b_cut (a + 1) //
      SmoothModelGrope4D.bodyCarrier G_cut ⊆ SmoothModelGrope4D.bodyCarrier G \ Set.range b.map ∧
      SmoothModelGrope4D.capsCarrier G_cut = SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G_cut = SmoothModelGrope4D.openCapsCarrier G ∧
      (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
        G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (collarShrink4D c (handleToEuc4 p))) } := by
  intro b_cut
  let g := G.stage.toThickened.genus
  have hg : 1 ≤ g := G.stage.genus_pos
  let F_new : Euc4 → M := G.stage.baseMap ∘ collarShrink4D c
  let W_new : Set Euc4 := collarShrink4D c ⁻¹' G.stage.baseOpenDom
  have hW_open : IsOpen W_new := G.stage.isOpen_baseOpenDom.preimage (contDiff_collarShrink4D c).continuous
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_new W_new :=
    G.stage.contMDiffOn_baseMap.comp (contDiff_collarShrink4D c).contMDiff.contMDiffOn (fun _ hz => hz)
  have hF_bij : ∀ z ∈ W_new, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_new z) ∘ F_new) z) := fun z hz => by
    have hB := ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_new z)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (collarShrink4D c z)
      (G.stage.contMDiffOn_baseMap.contMDiffAt (G.stage.isOpen_baseOpenDom.mem_nhds hz))
    have hS := ((contDiff_collarShrink4D c).differentiable (by simp)) z
    have hcomp : fderiv ℝ (chartAt Euc4 (F_new z) ∘ F_new) z =
        (fderiv ℝ (chartAt Euc4 (F_new z) ∘ G.stage.baseMap) (collarShrink4D c z)).comp
          (fderiv ℝ (collarShrink4D c) z) := by
      change fderiv ℝ ((chartAt Euc4 (F_new z) ∘ G.stage.baseMap) ∘ collarShrink4D c) z = _
      exact fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp hB).differentiableAt (by simp)) hS
    rw [hcomp]
    exact (G.stage.bij_fderiv_baseMap _ hz).comp (collarShrink4D_bijective_fderiv hc0.le hc z)
  have hCS_maps : ∀ p : StandardHandle, p ∈ puncturedDiscBase g hg →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase g hg ∧
        handleToEuc4 q = collarShrink4D c (handleToEuc4 p) ∧ ‖(q.1 : Euc2)‖ ≤ 1 - c := fun p hp => by
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    have hq_d2 : (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, hnf]; linarith
    let q : StandardHandle := (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, hq_d2⟩, p.2)
    have hq_eq : handleToEuc4 q = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) =
        collarShrink4D c (handleToEuc4 p)
      rw [hsnd]
      exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q ∈ puncturedDiscBase g hg := by
      by_cases hle2 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : handleToEuc4 q = handleToEuc4 p :=
          hq_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
        rwa [isEmbedding_handleToEuc4.injective hEq]
      · refine stdCollar_norm_gt_quarter_in_puncturedDiscBase hg ?_
        change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖
        rw [hnf]
        have hgt := strictMono_collarShrink1D hc0.le hc (not_le.mp hle2)
        rw [collarShrink1D_eq_self le_rfl] at hgt; linarith
    exact ⟨q, hq_pb, hq_eq, by change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ ≤ 1 - c; rw [hnf]; exact hle⟩
  have hBase_sub : handleToEuc4 '' puncturedDiscBase g hg ⊆ W_new := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hEq, -⟩ := hCS_maps p hp
    change collarShrink4D c (handleToEuc4 p) ∈ G.stage.baseOpenDom
    rw [← hEq]; exact G.stage.base_subset_dom ⟨q, hq, rfl⟩
  have hF_inj : Set.InjOn F_new (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨q₁, hq₁, hEq₁, -⟩ := hCS_maps p₁ hp₁
    obtain ⟨q₂, hq₂, hEq₂, -⟩ := hCS_maps p₂ hp₂
    have h1 := G.stage.injOn_base ⟨q₁, hq₁, hEq₁⟩ ⟨q₂, hq₂, hEq₂⟩ hEq
    exact collarShrink4D_injective hc0.le hc h1
  have hF_K : Disjoint (F_new '' (handleToEuc4 '' puncturedDiscBase g hg)) K := by
    refine G.stage.toThickened.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq, hEq, -⟩ := hCS_maps p hp
    rw [G.stage.thickening_eq]; left
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, congrArg G.stage.baseMap hEq⟩
  have hF_disj_tor : ∀ j : Fin g,
      Disjoint (F_new '' (handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖}))
        (G.stage.torusMap j '' modelPuncturedTorus4D) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hxT
    obtain ⟨q, hq, hEq, -⟩ := hCS_maps p (stdCollar_norm_gt_half_in_puncturedDiscBase hg hp.le)
    have hmem : G.stage.baseMap (handleToEuc4 q) ∈
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
        (G.stage.torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩, by rwa [hEq]⟩
    rw [G.stage.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
    have hqr := isEmbedding_handleToEuc4.injective
      (G.stage.injOn_base ⟨r, punctureSeam_subset_puncturedDiscBase hg j hr, rfl⟩ ⟨q, hq, rfl⟩ hEqr)
    have hlt := punctureBall_norm_lt_quarter hg j (le_of_eq hr)
    have hq_norm : (1 / 2 : ℝ) < ‖(q.1 : Euc2)‖ := by
      have h1 : ‖(q.1 : Euc2)‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
        have := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
        simpa [handleToEuc4, collarShrink4D_norm_fst hc0.le hc] using this
      rw [h1]
      have h2 := strictMono_collarShrink1D hc0.le hc hp
      rwa [collarShrink1D_eq_self le_rfl] at h2
    rw [hqr] at hlt; linarith
  let S_cut := G.stage.replaceOuterBase (b' := b_cut) F_new W_new hW_open hF_cd hF_bij hBase_sub hF_inj
    (fun z _ hle => congrArg G.stage.baseMap (collarShrink4D_eq_self hle))
    (fun p => by
      change G.stage.baseMap (collarShrink4D c (handleToEuc4 p.1)) = _
      rw [collarShrink4D_unit (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2),
        euc4ToEuc2Prod_handleToEuc4])
    hF_K hF_disj_tor
  have hScut_sub : S_cut.toThickened.thickening ⊆ G.stage.toThickened.thickening \ Set.range b.map := by
    rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
    · obtain ⟨q, hq, hEq, hq_le⟩ := hCS_maps p hp
      refine ⟨by rw [G.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, congrArg G.stage.baseMap hEq⟩, ?_⟩
      rintro ⟨r, hr⟩
      rw [← G.stage.agrees_b r] at hr
      change _ = G.stage.baseMap (collarShrink4D c (handleToEuc4 p)) at hr
      rw [← hEq] at hr
      have hr_pb : r.1 ∈ puncturedDiscBase g hg :=
        stdCollar_norm_gt_half_in_puncturedDiscBase hg (by rw [mem_sphere_zero_iff_norm.mp r.2]; norm_num)
      have hqr := isEmbedding_handleToEuc4.injective (G.stage.injOn_base ⟨q, hq, rfl⟩ ⟨r.1, hr_pb, rfl⟩ hr.symm)
      have h1 : ‖(r.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r.2
      rw [← hqr] at h1; linarith
    · rcases mem_iUnion.mp hyT with ⟨j, hj⟩
      exact ⟨by rw [G.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩),
        Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) hj⟩
  let G_cut : SmoothModelGrope4D b_cut (a + 1) :=
    { stage := S_cut
      childA := G.childA
      childB := G.childB
      childA_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro x ⟨hxA, hxS⟩; exact G.childA_inter_stage j ▸ ⟨hxA, (hScut_sub hxS).1⟩
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.childA j))
            (S_cut.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro x ⟨hxB, hxS⟩; exact G.childB_inter_stage j ▸ ⟨hxB, (hScut_sub hxS).1⟩
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.childB j))
            (S_cut.toThickened.basisB_subset j)
      child_body_pw := G.child_body_pw
      child_openCaps_disj_body := fun x =>
        (G.child_openCaps_disj_body x).mono_right
          (union_subset_union_left _ (union_subset_union_left _ (hScut_sub.trans sdiff_subset))) }
  refine ⟨G_cut, ?_, rfl, rfl, fun _ _ => rfl⟩
  rintro y ((hyS | hyA) | hyB)
  · exact ⟨Or.inl (Or.inl (hScut_sub hyS).1), (hScut_sub hyS).2⟩
  · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
    refine ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hj⟩)), fun hxb => ?_⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
      ⟨hj, G.stage.toThickened.bdry_subset hxb⟩
    rw [G.childA_inter_stage j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) ((G.stage.basisA_subset_bdry j hmem).1) hxb
  · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
    refine ⟨Or.inr (mem_iUnion.mpr ⟨j, hj⟩), fun hxb => ?_⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
      ⟨hj, G.stage.toThickened.bdry_subset hxb⟩
    rw [G.childB_inter_stage j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) ((G.stage.basisB_subset_bdry j hmem).1) hxb

lemma SmoothModelGrope4D.shrinkOuterCollar_disj_gt
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    Disjoint (SmoothModelGrope4D.bodyCarrier (G.shrinkOuterCollar hc0 hc).1)
      (G.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - c < ‖(p.1 : Euc2)‖})) := by
  let gA := G.stage.toThickened.genus
  have hgA : 1 ≤ gA := G.stage.genus_pos
  have hcut_base := (G.shrinkOuterCollar hc0 hc).2.2.2.2
  have htor_disj_gt : ∀ (l : Fin gA) (p : StandardHandle), 1 - c < ‖(p.1 : Euc2)‖ →
      G.stage.baseMap (handleToEuc4 p) ∉ G.stage.torusMap l '' modelPuncturedTorus4D := by
    intro l p hgt hyl
    have hp_punc : p ∈ puncturedDiscBase gA hgA :=
      stdCollar_norm_gt_half_in_puncturedDiscBase hgA (by linarith)
    have hmem : G.stage.baseMap (handleToEuc4 p) ∈
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase gA hgA)) ∩ (G.stage.torusMap l '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩, hyl⟩
    rw [G.stage.base_inter_torus l] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hInj := G.stage.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hgA l hq, rfl⟩ ⟨p, hp_punc, rfl⟩ hEq
    have hqp : (q.1 : Euc2) = p.1.1 := by simpa [handleToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hInj
    have hqlt : ‖(q.1 : Euc2)‖ < 1 / 2 := by
      have h1 : ‖(q.1 : Euc2) - punctureCenter gA l‖ = punctureRadius gA := hq
      have h2 := punctureBall_norm_lt_quarter hgA l h1.le
      linarith
    rw [hqp] at hqlt; linarith
  rw [Set.disjoint_left]; rintro y hyC ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hgt : 1 - c < ‖(p.1 : Euc2)‖ := hp
  have hp_punc : p ∈ puncturedDiscBase gA hgA :=
    stdCollar_norm_gt_half_in_puncturedDiscBase hgA (by change 1 / 2 ≤ ‖(p.1 : Euc2)‖; linarith)
  rcases hyC with (hyS | hyA) | hyB
  · rw [(G.shrinkOuterCollar hc0 hc).1.stage.thickening_eq] at hyS
    rcases hyS with ⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hyT
    · rw [hcut_base q hq] at hEq
      let q' : StandardHandle := (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 q))).1,
        mem_closedBall_zero_iff.mpr (by
          rw [collarShrink4D_norm_fst hc0.le hc]
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have h1 := (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp q.1.2)
          rw [collarShrink1D_one] at h1; linarith)⟩, q.2)
      have hq'Eq : collarShrink4D c (handleToEuc4 q) = handleToEuc4 q' := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 q))]
        exact congrArg euc2ProdToEuc4 (Prod.ext rfl ((collarShrink4D_snd c (handleToEuc4 q)).trans (by simp [handleToEuc4, q'])))
      have hq'_punc : q' ∈ puncturedDiscBase gA hgA := by
        intro l; by_cases hq2 : ‖(q.1 : Euc2)‖ ≤ 1 / 2
        · have : (q'.1 : Euc2) = q.1.1 := by
            change (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 q))).1 = q.1.1
            rw [collarShrink4D_eq_self (by simpa [handleToEuc4] using hq2)]; simp [handleToEuc4]
          rw [this]; exact hq l
        · push Not at hq2
          have h1 := (strictMono_collarShrink1D hc0.le hc).monotone hq2.le
          rw [collarShrink1D_eq_self le_rfl] at h1
          exact stdCollar_norm_gt_half_in_puncturedDiscBase hgA (by
            change 1 / 2 ≤ ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 q))).1‖
            rw [collarShrink4D_norm_fst hc0.le hc]
            simpa [handleToEuc4] using h1) l
      have hInj := G.stage.injOn_base ⟨q', hq'_punc, hq'Eq.symm⟩ ⟨p, hp_punc, rfl⟩ hEq
      have hn := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hInj
      rw [collarShrink4D_norm_fst hc0.le hc] at hn
      have hle := (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp q.1.2)
      rw [collarShrink1D_one] at hle; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hn; linarith
    · rcases mem_iUnion.mp hyT with ⟨l, hyl⟩; exact htor_disj_gt l p hgt hyl
  · rcases mem_iUnion.mp hyA with ⟨l, hyl⟩
    have hmem : G.stage.baseMap (handleToEuc4 p) ∈
        SmoothModelGrope4D.bodyCarrier (G.childA l) ∩ G.stage.toThickened.thickening :=
      ⟨hyl, by rw [G.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩⟩
    rw [G.childA_inter_stage l] at hmem
    exact htor_disj_gt l p hgt (G.stage.basisA_subset_bdry l hmem).1
  · rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
    have hmem : G.stage.baseMap (handleToEuc4 p) ∈
        SmoothModelGrope4D.bodyCarrier (G.childB l) ∩ G.stage.toThickened.thickening :=
      ⟨hyl, by rw [G.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩⟩
    rw [G.childB_inter_stage l] at hmem
    exact htor_disj_gt l p hgt (G.stage.basisB_subset_bdry l hmem).1

end GropeStdCollar

end Poincare4DModern.Core
