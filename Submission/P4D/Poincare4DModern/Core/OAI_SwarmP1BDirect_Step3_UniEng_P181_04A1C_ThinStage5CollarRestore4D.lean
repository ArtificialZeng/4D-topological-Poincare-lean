import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_02A_CoreAvoidKeptGA4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAIStageToSmoothModel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A1C:
# `Close3AStageThinOf` Stage-5 Cap Collar Standardization & Exact OAI Outlet Collar Gluing
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1C_ThinStage5CollarRestore4D`)

Connects the thinned Stage-5 balanced caps output by `04A1B` (`Close3AStageThinOf S_orig S_cur ρ_tot`)
directly into `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` and `Stage6Graft4D` in two
clean steps:
1. **`p1bStep3_uniEng_thinStage5_stdCollar`**:
   Given `Close3AStageThinOf S_orig S_cur ρ_tot` and any balanced cap `C` attached to
   `S_cur.toThickened.basis{A,B} j'` (disjoint on `OpenD2` from `S_cur.toThickened.thickening`),
   applies `exists_extCollar_blend_4d` with `F_out = S_orig.torusMap j ∘ torusNormalScale ρ_tot ∘ extBasisModel4D side`
   and `discSelfInterSignSum_eq_of_collarAgree`, yielding `C_std` with exact outer collar
   `S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))))`
   and identical double points, transversality, finiteness, triple-freeness, and `discSelfInterSignSum`.
2. **`p1bStep3_uniEng_thinStage5_cap_to_exactCollar`**:
   Constructs the exact closed-form `C^∞` right inverse `Q_ext` (using `p1bStep3_collarTwist` on
   `H_inv := (p1bStep3_pinchBridgeLift lam_tor)⁻¹`, `R = √((1 - ‖z‖)² + w.im²)`, and `arctan`) to
   glue `C_std` smoothly onto `Φ ∘ (r.outletCircle o).chart`, returning `C_ex : CInfFramedDisc b_ex`
   satisfying EVERY hypothesis of `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` (including
   exact collar germ `(Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8)`
   and **`discSelfInterSignSum orient C_ex = 0`**)!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private sub1E_clamp2D sub1E_clamp2D_norm_lt_one sub1E_clamp2D_zero sub1E_clamp2D_eq_self
  sub1E_clamp2D_inj sub1E_clamp2D_contDiff sub1E_clamp4D sub1E_clamp4D_contDiff
  sub1E_clamp4D_euc2Prod sub1E_clamp4D_bij_fderiv from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

section ThinStage5CollarRestore

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — `Close3AStageThinOf` Cap Exterior-Collar Standardization -/

set_option maxHeartbeats 2400000 in
/-- Standardizes the outer collar of any `SmoothCap4D` attached to a `Close3AStageThinOf`-thinned
surface `S_cur` (`Close3AStageThinOf S_orig S_cur ρ_tot`) so that on `{1 - δ / 4 ≤ ‖p.1‖}` it equals
`S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))))`,
preserving all double points, transversality, finiteness, triple-freeness, and `discSelfInterSignSum`! -/
theorem p1bStep3_uniEng_thinStage5_stdCollar
    (orient : SmoothOrientation4D M) {K : Set M} {b_S : FramedDiskBoundary M K}
    {S_orig S_cur : SmoothModelSurfaceStage4D b_S} {ρ_tot : ℝ}
    (hThin : Close3AStageThinOf S_orig S_cur ρ_tot)
    (j : Fin S_orig.toThickened.genus) (side : Bool)
    (C : SmoothCap4D (if side then S_cur.toThickened.basisB (j.cast hThin.hgen.symm)
      else S_cur.toThickened.basisA (j.cast hThin.hgen.symm)))
    (hC_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S_cur.toThickened.thickening)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam) (hVseam_K : Disjoint V_seam K)
    (hVseam_bdy : Set.range (if side then S_cur.toThickened.basisB (j.cast hThin.hgen.symm)
      else S_cur.toThickened.basisA (j.cast hThin.hgen.symm)).map ⊆ V_seam) :
    let j' : Fin S_cur.toThickened.genus := j.cast hThin.hgen.symm
    let b_cap := if side then S_cur.toThickened.basisB j' else S_cur.toThickened.basisA j'
    ∃ (C_std : SmoothCap4D b_cap) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → C_std.disc.framing p = C.disc.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        C_std.disc.framing p =
          S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))))) ∧
      C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_seam \ S_cur.toThickened.thickening) ∧
      Set.range C_std.disc.framing ⊆ Set.range C.disc.framing ∪ V_seam ∧
      (∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) ∧
      discSelfInterSignSum orient C_std.disc = discSelfInterSignSum orient C.disc := by
  classical
  let j' : Fin S_cur.toThickened.genus := j.cast hThin.hgen.symm
  let b_cap := if side then S_cur.toThickened.basisB j' else S_cur.toThickened.basisA j'
  have hρ0 : 0 < ρ_tot := hThin.hρ0
  have hρ1 : ρ_tot ≤ 1 := hThin.hρ1
  -- Step 1: Open injective neighborhood `W_tor` of `torusNormalScale ρ_tot '' modelPuncturedTorus4D` for `S_orig.torusMap j`.
  have htor_cpt : IsCompact modelPuncturedTorus4D := step1_isCompact_modelPuncturedTorus4D
  have htor_sub_open : modelPuncturedTorus4D ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, -, hEq⟩
    rw [← hEq]
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have hv0 : |v.1 0| < 2 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv) (by norm_num)
    have hv1 : |v.1 1| < 2 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv) (by norm_num)
    have h1pos : 0 < 1 + (1 / 4 : ℝ) * v.1 0 := by have := (abs_lt.mp hv0).1; linarith
    have h2pos : 0 < 1 + (1 / 4 : ℝ) * v.1 1 := by have := (abs_lt.mp hv1).1; linarith
    have h1 : ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).1‖ = 1 + (1 / 4 : ℝ) * v.1 0 := by
      simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos h1pos, hθ, mul_one]
    have h2 : ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).2‖ = 1 + (1 / 4 : ℝ) * v.1 1 := by
      simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos h2pos, hφ, mul_one]
    change 1 / 2 < _ ∧ _ < 3 / 2 ∧ 1 / 2 < _ ∧ _ < 3 / 2
    rw [h1, h2]; constructor <;> [linarith [(abs_lt.mp hv0).1]; constructor <;> [linarith [(abs_lt.mp hv0).2];
      constructor <;> [linarith [(abs_lt.mp hv1).1]; linarith [(abs_lt.mp hv1).2]]]]
  let K_sc : Set Euc4 := torusNormalScale ρ_tot '' modelPuncturedTorus4D
  have hKsc_cpt : IsCompact K_sc :=
    htor_cpt.image_of_continuousOn ((contDiffOn_torusNormalScale ρ_tot).continuousOn.mono htor_sub_open)
  have hKsc_sub_tor : K_sc ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩; exact torusNormalScale_mem_torus hρ0 hρ1 hz
  obtain ⟨W_tor, _, hWtor_open, hKsc_Wtor, hWtor_dom, htor_injW, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S_orig.isOpen_torusOpenDom j) hKsc_cpt
      (hKsc_sub_tor.trans (S_orig.torus_subset_dom j))
      (S_orig.contMDiffOn_torusMap j) (S_orig.bij_fderiv_torusMap j)
      ((S_orig.injOn_torus j).mono hKsc_sub_tor)
  -- Step 2: Exclude other pieces of `S_cur.toThickened.thickening` from `V_seam'` near `range b_cap.map`.
  let S_other : Set M :=
    (S_cur.baseMap '' (handleToEuc4 '' puncturedDiscBase S_cur.toThickened.genus S_cur.genus_pos)) ∪
    ⋃ l : {l : Fin S_cur.toThickened.genus // l ≠ j'}, S_cur.torusMap l.1 '' modelPuncturedTorus4D
  have hSother_closed : IsClosed S_other := by
    have hbase_cpt : IsCompact (S_cur.baseMap '' (handleToEuc4 '' puncturedDiscBase S_cur.toThickened.genus S_cur.genus_pos)) :=
      ((isCompact_puncturedDiscBase S_cur.toThickened.genus S_cur.genus_pos).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        ((S_cur.contMDiffOn_baseMap).continuousOn.mono S_cur.base_subset_dom)
    have htorl_cpt : ∀ l : {l : Fin S_cur.toThickened.genus // l ≠ j'}, IsCompact (S_cur.torusMap l.1 '' modelPuncturedTorus4D) := fun l =>
      htor_cpt.image_of_continuousOn ((S_cur.contMDiffOn_torusMap l.1).continuousOn.mono (S_cur.torus_subset_dom l.1))
    exact hbase_cpt.isClosed.union (isClosed_iUnion_of_finite fun l => (htorl_cpt l).isClosed)
  have hbcap_eq_cur : ∀ p : attachingRegion,
      b_cap.map p = S_cur.torusMap j' (if side then torusBasisBMap p else torusBasisAMap p) := fun p => by
    dsimp only [b_cap]; cases side
    · exact S_cur.basisA_eq j' p
    · exact S_cur.basisB_eq j' p
  have hbcap_tor_mem : ∀ p : attachingRegion, (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := fun p => by
    rw [← extBasisModel4D_seam side p]
    exact extBasisModel4D_mem_torus side
      (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2])
      (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
      (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
  have hbcap_eq_orig : ∀ p : attachingRegion,
      b_cap.map p = S_orig.torusMap j (torusNormalScale ρ_tot (if side then torusBasisBMap p else torusBasisAMap p)) := fun p => by
    rw [hbcap_eq_cur p]; exact hThin.htorus j (hbcap_tor_mem p)
  have hbcap_disj_Sother : Disjoint (Set.range b_cap.map) S_other := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    have hb_eq := hbcap_eq_cur p
    have htor_p := hbcap_tor_mem p
    rcases hmem with hbase | hother
    · have hinter : b_cap.map p ∈ (S_cur.baseMap '' (handleToEuc4 '' puncturedDiscBase S_cur.toThickened.genus S_cur.genus_pos)) ∩
          (S_cur.torusMap j' '' modelPuncturedTorus4D) := ⟨hbase, _, htor_p, hb_eq.symm⟩
      rw [S_cur.base_inter_torus j'] at hinter
      rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
      have hq' : ‖(q.1 : Euc2) - punctureCenter S_cur.toThickened.genus j'‖ = punctureRadius S_cur.toThickened.genus := hq
      let q_att : attachingRegion := ⟨(⟨(punctureRadius S_cur.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S_cur.toThickened.genus j'),
        by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (punctureRadius_pos S_cur.genus_pos), hq', inv_mul_cancel₀ (punctureRadius_pos S_cur.genus_pos).ne']⟩, q.2),
        by
          change (punctureRadius S_cur.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S_cur.toThickened.genus j') ∈ Metric.sphere (0 : Euc2) 1
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (punctureRadius_pos S_cur.genus_pos), hq', inv_mul_cancel₀ (punctureRadius_pos S_cur.genus_pos).ne']⟩
      have hseam := S_cur.seam_glue j' q_att
      have hpq : punctureSeamMap S_cur.toThickened.genus S_cur.genus_pos j' q_att = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter S_cur.toThickened.genus j' + punctureRadius S_cur.toThickened.genus •
            ((punctureRadius S_cur.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S_cur.toThickened.genus j')) = (q.1 : Euc2)
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_cur.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      rw [hpq, hqEq, hb_eq] at hseam
      let sp := S_cur.seamParam j' ⟨q_att.1.1.1, q_att.2⟩
      have htor_q : torusThickMap sp.1.1.1 sp.1.2.1 (q_att.1.2 : Euc2) ∈ modelPuncturedTorus4D :=
        ⟨(sp.1, q_att.1.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
      have heq_tor := S_cur.injOn_torus j' htor_p htor_q hseam
      have hsp_eq := sp.2
      change ‖(sp.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(sp.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 at hsp_eq
      have hinv_q := torusThickInv_leftInverse
        (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2)
        (mem_closedBall_zero_iff.mp q_att.1.2.2)
      have hdist_gt : (1 / 16 : ℝ) < ‖torusThickInvTheta (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 := by
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hp_dom : handleToEuc4 p.1 ∈ extBasisDom :=
            extBasisDom_of_band (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
              (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
              (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
          have hseam_f : extBasisModel4D false (handleToEuc4 p.1) = torusBasisAMap p := by
            simpa using extBasisModel4D_seam false p
          rw [← hseam_f]
          obtain ⟨_, _, hφ, _, _⟩ := extBasisModel4D_torusInv false hp_dom
          rw [hφ, euc4ToEuc2Prod_handleToEuc4]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcos : 0 < Real.cos ((p.1.2 : Euc2) 0 / 8) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))).1, Real.two_le_pi],
              by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))).2, Real.two_le_pi]⟩
          have h1 : 1 ≤ ‖rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0‖ := by
            have h0 := PiLp.norm_apply_le (rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0
            rw [Real.norm_eq_abs] at h0
            have hc : (rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0 < -1 := by
              rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]; change -Real.cos _ - 1 < -1; linarith
            exact (show 1 ≤ |(rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0| by
              rw [abs_of_neg (by linarith)]; linarith).trans h0
          nlinarith [sq_nonneg ‖torusThickInvTheta (extBasisModel4D false (handleToEuc4 p.1)) - torusBaseE0‖]
        · exact (torusBasisBMap_props p).2.2.2
      rw [heq_tor, hinv_q.1, hinv_q.2.1] at hdist_gt; linarith
    · rcases mem_iUnion.mp hother with ⟨⟨l, hne⟩, hl⟩
      exact Set.disjoint_left.mp (S_cur.torus_pw_disjoint hne) hl ⟨_, htor_p, hb_eq.symm⟩
  -- Step 3: Injectivity of `C.disc.extMap` on `W_C ⊇ K_seam` and compactness bound `r_dp < 1` on double points of `C`.
  obtain ⟨Uin, hUin_open, hHandle_Uin, hCin_bij⟩ := C.exists_open_bij_nhds
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKseam_cpt : IsCompact K_seam := by
    have hcl : IsClosed K_seam :=
      (isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hbd : Bornology.IsBounded K_seam :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_Uin : K_seam ⊆ Uin := fun z hz =>
    hHandle_Uin ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩), mem_univ _, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hC_inj_seam : Set.InjOn C.disc.extMap K_seam := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let p₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2⟩), mem_sphere_zero_iff_norm.mpr hz₁.1⟩
    let p₂ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2⟩), mem_sphere_zero_iff_norm.mpr hz₂.1⟩
    have hbEq : b_cap.map p₁ = b_cap.map p₂ := by
      rw [← C.disc.agrees_boundary p₁, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq, ← C.disc.extMap_eq]
      simpa only [p₁, p₂, handleToEuc4, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using hEq
    have h1 := congrArg (fun p : attachingRegion => handleToEuc4 p.1) (b_cap.isEmbedding.injective hbEq)
    simpa only [p₁, p₂, handleToEuc4, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using h1
  obtain ⟨W_C, _, hWC_open, hKseam_WC, -, hC_inj_WC, -, -, -, -⟩ :=
    exists_open_diffeo_of_compact_injOn hUin_open hKseam_cpt hKseam_Uin
      C.disc.contMDiff_extMap.contMDiffOn hCin_bij hC_inj_seam
  obtain ⟨η_C, hηC_pos, hηC_sub⟩ := hKseam_cpt.exists_thickening_subset_open hWC_open hKseam_WC
  obtain ⟨r_dp, hrdp_lt1, hrdp_bound⟩ : ∃ r_dp : ℝ, r_dp < 1 ∧
      ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        ‖(x : Euc2)‖ < r_dp ∧ ‖(y : Euc2)‖ < r_dp := by
    by_contra hno; push Not at hno
    have hex : ∀ n : ℕ, ∃ p : ClosedD2 × ClosedD2,
        p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2 ∧ 1 - 1 / ((n : ℝ) + 2) ≤ ‖(p.2 : Euc2)‖ := fun n => by
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      obtain ⟨x, y, hne, hEq, hge⟩ := hno (1 - 1 / ((n : ℝ) + 2)) hlt1
      by_cases hx : 1 - 1 / ((n : ℝ) + 2) ≤ ‖(x : Euc2)‖
      · exact ⟨(y, x), hne.symm, hEq.symm, hx⟩
      · exact ⟨(x, y), hne, hEq, hge (lt_of_not_ge hx)⟩
    choose seq hseq_ne hseq_eq hseq_norm using hex
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (seq n))
    have hx_lim : Tendsto (fun k => (seq (φ k)).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hφ_lim
    have hy_lim : Tendsto (fun k => (seq (φ k)).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hφ_lim
    have hy_norm1 : ‖(y : Euc2)‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp y.2)
      have hlim_lb : Tendsto (fun k : ℕ => 1 - 1 / ((φ k : ℝ) + 2)) atTop (𝓝 1) := by
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            simp [Function.comp]; ring_nf
        simpa using tendsto_const_nhds.sub (h10.comp hφ_mono.tendsto_atTop)
      exact le_of_tendsto_of_tendsto hlim_lb
        ((continuous_norm.comp continuous_subtype_val).continuousAt.tendsto.comp hy_lim)
        (Filter.Eventually.of_forall fun k => hseq_norm (φ k))
    have hcore_cont : Continuous C.disc.core := C.disc.framing.continuous.comp (continuous_id.prodMk continuous_const)
    have hxy_core : C.disc.core x = C.disc.core y :=
      tendsto_nhds_unique (hcore_cont.continuousAt.tendsto.comp hx_lim)
        ((hcore_cont.continuousAt.tendsto.comp hy_lim).congr fun k => (hseq_eq (φ k)).symm)
    have hy_bdy : C.disc.core y ∈ Set.range b_cap.map :=
      ⟨⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy_norm1⟩, (C.disc.agrees_boundary _).symm⟩
    have hx_norm1 : ‖(x : Euc2)‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp x.2)
      by_contra hlt; push Not at hlt
      have hx_open : C.disc.core x ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt, rfl⟩
      rw [hxy_core] at hx_open; exact Set.disjoint_left.mp C.open_disj_bdy hx_open hy_bdy
    have hxy_eq : x = y := by
      let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx_norm1⟩
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy_norm1⟩
      exact congrArg (fun p : attachingRegion => p.1.1) (b_cap.isEmbedding.injective
        ((C.disc.agrees_boundary px).symm.trans (hxy_core.trans (C.disc.agrees_boundary py))))
    let zy : Euc4 := handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hzy_WC : zy ∈ W_C := hKseam_WC ⟨by simp [zy, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm1],
      by simp [zy, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hlift_cont : Continuous (fun u : ClosedD2 => handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      isEmbedding_handleToEuc4.continuous.comp (continuous_id.prodMk continuous_const)
    have hx_ev : ∀ᶠ k in atTop, handleToEuc4 ((seq (φ k)).1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_C :=
      (hlift_cont.continuousAt.tendsto.comp (hxy_eq ▸ hx_lim)).eventually (hWC_open.mem_nhds hzy_WC)
    have hy_ev : ∀ᶠ k in atTop, handleToEuc4 ((seq (φ k)).2, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_C :=
      (hlift_cont.continuousAt.tendsto.comp hy_lim).eventually (hWC_open.mem_nhds hzy_WC)
    obtain ⟨k, hxk, hyk⟩ := (hx_ev.and hy_ev).exists
    have hExt_eq : C.disc.extMap (handleToEuc4 ((seq (φ k)).1, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 ((seq (φ k)).2, ⟨0, mem_closedBall_self zero_le_one⟩)) := by
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hseq_eq (φ k)
    exact hseq_ne (φ k) (congrArg Prod.fst (isEmbedding_handleToEuc4.injective (hC_inj_WC hxk hyk hExt_eq)))
  let r_in : ℝ := max (max (3 / 4) (1 - η_C / 2)) r_dp
  have hrin_ge : 3 / 4 ≤ r_in := (le_max_left _ _).trans (le_max_left _ _)
  have hrin_ge_η : 1 - η_C / 2 ≤ r_in := (le_max_right _ _).trans (le_max_left _ _)
  have hrin_ge_dp : r_dp ≤ r_in := le_max_right _ _
  have hrin_lt : r_in < 1 := max_lt (max_lt (by norm_num) (by linarith)) hrdp_lt1
  let K_in : Set Euc4 := {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_WC : K_in ⊆ W_C := fun z hz => by
    apply hηC_sub
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    let w : Euc4 := euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    refine Metric.mem_thickening_iff.mpr ⟨w, ⟨?_, ?_⟩, ?_⟩
    · simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    · simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hz.2.2]
    · rw [dist_eq_norm]
      have hdiff : z - w = euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · ext i; simp only [Prod.fst_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hu_pos.ne']
        · simp
      rw [hdiff]
      have hsq : ‖euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0)‖ ^ 2 =
          (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 := by
        let dx : Euc2 := (‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        have h1 : ‖dx‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
          dsimp only [dx]
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos,
            inv_mul_cancel₀ hu_pos.ne', mul_one, abs_of_nonpos (by linarith [hz.2.1])]; ring
        have h2 : ‖euc2ProdToEuc4 (dx, 0)‖ ^ 2 = ‖dx‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc2ProdToEuc4]
        rw [h2, h1]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0)),
        hz.1, hz.2.1]
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  let r_core : ℝ := (1 + r_in) / 2
  have hrcore_lt : r_core < 1 := by dsimp [r_core]; linarith
  let C_core : Set M := C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_core}
  have hCcore_closed : IsClosed C_core := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image C.disc.framing.continuous).isClosed
  have hbcap_disj_Ccore : Disjoint (Set.range b_cap.map) C_core := by
    rw [Set.disjoint_left]; rintro y hyb ⟨p, hp, rfl⟩
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrcore_lt), rfl⟩ hyb
  let V_seam' : Set M := (V_seam ∩ S_otherᶜ) ∩ C_coreᶜ
  have hVseam'_open : IsOpen V_seam' :=
    (hVseam_open.inter hSother_closed.isOpen_compl).inter hCcore_closed.isOpen_compl
  have hbcap_sub_Vseam' : Set.range b_cap.map ⊆ V_seam' := fun y hy =>
    ⟨⟨hVseam_bdy hy, Set.disjoint_left.mp hbcap_disj_Sother hy⟩, Set.disjoint_left.mp hbcap_disj_Ccore hy⟩
  -- Step 4: Invoke `exists_extCollar_blend_4d` with `F_out = S_orig.torusMap j ∘ torusNormalScale ρ_tot ∘ extBasisModel4D side`!
  let W_pre : Set Euc4 := torusThickOpenDom ∩ torusNormalScale ρ_tot ⁻¹' W_tor
  have hWpre_open : IsOpen W_pre :=
    (contDiffOn_torusNormalScale ρ_tot).continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom hWtor_open
  let Uout : Set Euc4 := extBasisDom ∩ extBasisModel4D side ⁻¹' W_pre
  have hUout_open : IsOpen Uout :=
    (contDiffOn_extBasisModel4D side).continuousOn.isOpen_inter_preimage isOpen_extBasisDom hWpre_open
  let F_out : Euc4 → M := fun z => S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side z))
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uout := fun z ⟨h1, h2, h3⟩ =>
    have hmem : extBasisModel4D side z ∈ modelPuncturedTorus4D := extBasisModel4D_mem_torus side h1 (by linarith) h3
    ⟨extBasisDom_of_band (by linarith) (by linarith) h3, htor_sub_open hmem, hKsc_Wtor ⟨_, hmem, rfl⟩⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    (((S_orig.contMDiffOn_torusMap j).mono hWtor_dom).comp
      ((contDiffOn_torusNormalScale ρ_tot).contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)).comp
      ((contDiffOn_extBasisModel4D side).contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    let y₁ := extBasisModel4D side z
    let y₂ := torusNormalScale ρ_tot y₁
    have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (S_orig.torusMap j y₂) ∘ S_orig.torusMap j) y₂ :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          ((S_orig.contMDiffOn_torusMap j).contMDiffAt ((S_orig.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2.2)))
    have hcd2 : ContDiffAt ℝ ∞ (torusNormalScale ρ_tot) y₁ :=
      (contDiffOn_torusNormalScale ρ_tot).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.2.1)
    have hcd3 : ContDiffAt ℝ ∞ (extBasisModel4D side) z :=
      (contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)
    have hcomp : (chartAt Euc4 (F_out z) ∘ F_out) =
        ((chartAt Euc4 (S_orig.torusMap j y₂) ∘ S_orig.torusMap j) ∘ torusNormalScale ρ_tot) ∘ extBasisModel4D side := rfl
    have h12 : DifferentiableAt ℝ ((chartAt Euc4 (S_orig.torusMap j y₂) ∘ S_orig.torusMap j) ∘ torusNormalScale ρ_tot) y₁ :=
      (hcd1.differentiableAt (by simp)).comp y₁ (hcd2.differentiableAt (by simp))
    rw [hcomp, fderiv_comp z h12 (hcd3.differentiableAt (by simp)),
      fderiv_comp y₁ (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    exact ((S_orig.bij_fderiv_torusMap j y₂ (hWtor_dom hz.2.2)).comp
      (torusNormalScale_bijective_fderiv hρ0 hρ1 hz.2.1)).comp (extBasisModel4D_bijective_fderiv side hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq =>
    extBasisModel4D_injOn side (hOut_sub hz₁).1 (hOut_sub hz₂).1
      (torusNormalScale_injOn hρ0 hρ1 (hOut_sub hz₁).2.1 (hOut_sub hz₂).2.1
        (htor_injW (hOut_sub hz₁).2.2 (hOut_sub hz₂).2.2 hEq))
  have hKin_sub_Uin : K_in ⊆ Uin := fun z hz =>
    hHandle_Uin ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_univ _, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C.disc.extMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hz_eq, C.disc.extMap_eq, C.disc.agrees_boundary p, hbcap_eq_orig p]
    change S_orig.torusMap j (torusNormalScale ρ_tot (if side then torusBasisBMap p else torusBasisAMap p)) =
      S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side (handleToEuc4 p.1)))
    rw [extBasisModel4D_seam side p]
  have hDisj : Disjoint
      (C.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨hz₁K, hz₁lt⟩, rfl⟩ ⟨z₂, hz₂, hEq⟩
    let p₁ : StandardHandle :=
      (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁K.2.1⟩,
        ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁K.2.2⟩)
    have hmem_open : C.disc.extMap z₁ ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      refine ⟨p₁, mem_ball_zero_iff.mpr hz₁lt, ?_⟩
      rw [← C.disc.extMap_eq p₁]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z₁)
    have hmem_tor : extBasisModel4D side z₂ ∈ modelPuncturedTorus4D :=
      extBasisModel4D_mem_torus side hz₂.1 (by linarith [hz₂.2.1]) hz₂.2.2
    have hmem_thick : F_out z₂ ∈ S_cur.toThickened.thickening := by
      rw [S_cur.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j', extBasisModel4D side z₂, hmem_tor, hThin.htorus j hmem_tor⟩)
    rw [hEq] at hmem_thick
    exact Set.disjoint_left.mp hC_disj hmem_open hmem_thick
  have hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hEq : F_out z = b_cap.map p := by
      rw [← hAgree z h1 h2, ← hz_eq, C.disc.extMap_eq, C.disc.agrees_boundary p]
    rw [hEq]; exact hbcap_sub_Vseam' ⟨p, rfl⟩
  obtain ⟨δ, Λ, W, F_std, hδ_pos, hδ_le8, hδ_le_rin, hΛ_pos, hΛ_le2,
    hW_open, hUin_W, hKin_W, hFstd_cd, hFstd_bij, hFstd_in, hFstd_out, hFstd_V, hFstd_lt1, hFstd_inj⟩ :=
    exists_extCollar_blend_4d (by linarith) hrin_lt (by norm_num) (by norm_num) zero_lt_one le_rfl
      hUout_open hUin_open hVseam'_open hKin_cpt hKin_sub_Uin (fun _ hz => hz.2.1) (fun _ hz => hz.2.2)
      Subset.rfl hOut_sub hFout_cd hFout_bij hFout_inj
      C.disc.contMDiff_extMap.contMDiffOn hCin_bij (hC_inj_WC.mono hKin_WC) hAgree hDisj hSeam_in_V
  have hrcore_lt_δ : r_core < 1 - δ := by dsimp [r_core]; linarith
  have hHandle_W : handleToEuc4 '' Set.univ ⊆ W := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact hUin_W (handleToEuc4 p) (hHandle_Uin ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle)
    · push Not at hle
      exact hKin_W ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq_handle⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hW_open hHandle_W hFstd_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_std (handleToEuc4 p)) ∘ F_std) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq_handle p]
    rw [hev.fderiv_eq]; exact hFstd_bij (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hOpen_sub : (fun p : StandardHandle => E_glob (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (V_seam \ S_cur.toThickened.thickening) := by
    rintro _ ⟨p, hp_open, rfl⟩
    dsimp only; rw [hE_eq_handle p]
    have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hp_v : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · left; refine ⟨p, hp_open, ?_⟩
      rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq]
    · push Not at hle; right
      have hV' : F_std (handleToEuc4 p) ∈ V_seam' :=
        hFstd_V (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_lt1.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_v)
      obtain ⟨q, hqU, _, hq_lt1, _, hqEq⟩ :=
        hFstd_lt1 (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_lt1)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_v)
      refine ⟨hV'.1.1, fun hthick => ?_⟩
      rw [S_cur.thickening_eq] at hthick
      rcases hthick with hbase | htorU
      · exact hV'.1.2 (Or.inl hbase)
      · rcases mem_iUnion.mp htorU with ⟨l, hl⟩
        by_cases hlj : l = j'
        · subst hlj
          rcases hl with ⟨y, hy_tor, hyEq⟩
          rw [hThin.htorus j hy_tor, hqEq] at hyEq
          have heq_sc := htor_injW (hKsc_Wtor ⟨y, hy_tor, rfl⟩) hqU.2.2 hyEq
          have heq_y := torusNormalScale_injOn hρ0 hρ1 (htor_sub_open hy_tor) hqU.2.1 heq_sc
          exact extBasisModel4D_not_mem_torus side hqU.1 hq_lt1 (heq_y ▸ hy_tor)
        · exact hV'.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, hlj⟩, hl⟩))
  have hbcap_sub_thick : Set.range b_cap.map ⊆ S_cur.toThickened.thickening := by
    rintro _ ⟨p, rfl⟩
    dsimp only [b_cap] at *; cases side
    · exact S_cur.toThickened.basisA_subset j' ⟨p, rfl⟩
    · exact S_cur.toThickened.basisB_subset j' ⟨p, rfl⟩
  let disc_std : CInfFramedDisc b_cap :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p),
        hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b_cap.map p
        have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have h2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        rw [hE_eq_handle p.1, hFstd_out (handleToEuc4 p.1)
          (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]; linarith)
          (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1])
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2),
          show collarLinMap Λ (handleToEuc4 p.1) = handleToEuc4 p.1 by
            simp [collarLinMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]]
        change S_orig.torusMap j (torusNormalScale ρ_tot (extBasisModel4D side (handleToEuc4 p.1))) = b_cap.map p
        rw [extBasisModel4D_seam side p, hbcap_eq_orig p]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK; rw [hE_eq_handle p] at hyK
        by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
        · rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq] at hyK
          exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hyK
        · push Not at hle
          have hV' := hFstd_V (handleToEuc4 p)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          exact Set.disjoint_left.mp hVseam_K hV'.1.1 hyK
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  let C_std : SmoothCap4D b_cap :=
    { disc := disc_std
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; intro y hy_open hy_bdy
        rcases hOpen_sub hy_open with hC_open | ⟨_, hnot_thick⟩
        · exact Set.disjoint_left.mp C.open_disj_bdy hC_open hy_bdy
        · exact hnot_thick (hbcap_sub_thick hy_bdy) }
  have hDP_lt : ∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
      ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ := by
    have haux : ∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y → ‖(x : Euc2)‖ < 1 - δ := by
      intro x y hne hEq; by_contra hge; push Not at hge
      let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEq' : F_std (handleToEuc4 px) = F_std (handleToEuc4 py) := by
        simpa [C_std, disc_std, FramedImmersedDisc.core, hE_eq_handle] using hEq
      have hpx_Kin : handleToEuc4 px ∈ K_in :=
        ⟨by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
          by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp x.2,
          by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      by_cases hy_core : ‖(y : Euc2)‖ ≤ r_core
      · have hmem_core : F_std (handleToEuc4 py) ∈ C_core := by
          rw [hFstd_in (handleToEuc4 py) (hHandle_W ⟨py, mem_univ _, rfl⟩)
            (by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith), C.disc.extMap_eq]
          exact ⟨py, hy_core, rfl⟩
        have hmem_V' : F_std (handleToEuc4 px) ∈ V_seam' :=
          hFstd_V (handleToEuc4 px)
            (by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hge)
            (by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp x.2)
            (by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])
        exact hmem_V'.2 (hEq' ▸ hmem_core)
      · push Not at hy_core
        have hpy_Kin : handleToEuc4 py ∈ K_in :=
          ⟨by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp [r_core] at hy_core; linarith,
            by simpa [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp y.2,
            by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
        exact hne (congrArg Prod.fst (isEmbedding_handleToEuc4.injective (hFstd_inj hpx_Kin hpy_Kin hEq')))
    exact fun x y hne hEq => ⟨haux x y hne hEq, haux y x hne.symm hEq.symm⟩
  have hev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap := fun z hz1 hz2 => by
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
    have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hO : IsOpen (W ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 - δ}) :=
      hW_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
    filter_upwards [hE_ev z ⟨p, mem_univ _, hpz⟩, hO.mem_nhds ⟨hHandle_W ⟨p, mem_univ _, hpz⟩, hz1⟩] with w hwE hwO
    change E_glob w = C.disc.extMap w; rw [hwE, hFstd_in w hwO.1 hwO.2.le]
  have hdp_iff : ∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y) := by
    intro x y hne; constructor
    · intro hEq; obtain ⟨hx, hy⟩ := hDP_lt x y hne hEq
      have hcx : C_std.disc.core x = C.disc.core x := by
        change E_glob (handleToEuc4 (x, _)) = C.disc.framing (x, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hx.le), C.disc.extMap_eq]
      have hcy : C_std.disc.core y = C.disc.core y := by
        change E_glob (handleToEuc4 (y, _)) = C.disc.framing (y, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hy.le), C.disc.extMap_eq]
      rw [← hcx, ← hcy]; exact hEq
    · intro hEq; obtain ⟨hx, hy⟩ := hrdp_bound x y hne hEq
      have hcx : C_std.disc.core x = C.disc.core x := by
        change E_glob (handleToEuc4 (x, _)) = C.disc.framing (x, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(x : Euc2)‖ ≤ 1 - δ)), C.disc.extMap_eq]
      have hcy : C_std.disc.core y = C.disc.core y := by
        change E_glob (handleToEuc4 (y, _)) = C.disc.framing (y, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(y : Euc2)‖ ≤ 1 - δ)), C.disc.extMap_eq]
      rw [hcx, hcy]; exact hEq
  have hSum_eq : discSelfInterSignSum orient C_std.disc = discSelfInterSignSum orient C.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    dsimp only
    have hset_eq : orderedDPSet4D (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0))) =
        orderedDPSet4D (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))) := by
      ext ⟨u, v⟩
      change (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ C_std.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_std.disc.extMap (euc2ProdToEuc4 (v, 0))) ↔
        (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ C.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (v, 0)))
      constructor
      · rintro ⟨hu, hv, huv, hEq⟩
        refine ⟨hu, hv, huv, ?_⟩
        have h1 := (hdp_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mp
          (by simpa only [← discCoreMap4D_eq_core, discCoreMap4D] using hEq)
        simpa only [← discCoreMap4D_eq_core, discCoreMap4D] using h1
      · rintro ⟨hu, hv, huv, hEq⟩
        refine ⟨hu, hv, huv, ?_⟩
        have h1 := (hdp_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mpr
          (by simpa only [← discCoreMap4D_eq_core, discCoreMap4D] using hEq)
        simpa only [← discCoreMap4D_eq_core, discCoreMap4D] using h1
    by_cases hfin : (orderedDPSet4D (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0)))).Finite
    · have hfin' : (orderedDPSet4D (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0)))).Finite :=
        hset_eq ▸ hfin
      simp only [hfin, hfin', ↓reduceDIte]
      congr 1
      have htoF : hfin'.toFinset = hfin.toFinset := by
        ext p; simp only [Set.Finite.mem_toFinset, hset_eq]
      rw [htoF]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hu, hv, huv, hEq⟩ := hfin.mem_toFinset.mp hp
      have hEq_std : C_std.disc.core ⟨p.1, hu⟩ = C_std.disc.core ⟨p.2, hv⟩ :=
        (hdp_iff ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => huv (congrArg Subtype.val h))).mpr
          (by simpa only [← discCoreMap4D_eq_core, discCoreMap4D] using hEq)
      obtain ⟨hu_lt, hv_lt⟩ := hDP_lt ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEq_std
      have hev_u : (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0))) =ᶠ[𝓝 p.1]
          (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))) := by
        have h1 := hev_in (euc2ProdToEuc4 (p.1, 0))
          (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_lt)
          (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
        exact ((euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).eventually h1
      have hev_v : (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0))) =ᶠ[𝓝 p.2]
          (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))) := by
        have h1 := hev_in (euc2ProdToEuc4 (p.2, 0))
          (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_lt)
          (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
        exact ((euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).eventually h1
      exact manifoldTransverseSign4D_congr_nhds orient hev_u hev_v
    · have hfin' : ¬ (orderedDPSet4D (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0)))).Finite :=
        fun h => hfin (hset_eq ▸ h)
      simp only [hfin, hfin', ↓reduceDIte]
  refine ⟨C_std, δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le2, ?_, hev_in, ?_, hOpen_sub, ?_, hdp_iff, hDP_lt, hSum_eq⟩
  · intro p hp; change E_glob (handleToEuc4 p) = C.disc.framing p
    rw [hE_eq_handle p, hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp), C.disc.extMap_eq]
  · intro p hp
    change E_glob (handleToEuc4 p) = F_out (collarLinMap Λ (handleToEuc4 p))
    rw [hE_eq_handle p, hFstd_out (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)]
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ Set.range C.disc.framing ∪ V_seam; rw [hE_eq_handle p]
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · left; refine ⟨p, ?_⟩
      rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq]
    · push Not at hle; right
      exact (hFstd_V (handleToEuc4 p)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1.1

/-! ## Section 2 — Inverse Pinch-Bridge Lift, Exact `torusNormalScale ∘ extBasisModel4D` Identity, & `Q_ext` Glue -/

/-- Exact `C^∞` 1D inverse `H_inv : ℝ → ℝ` of `p1bStep3_pinchBridgeLift lam`, with `deriv H_inv > 0`,
`H_inv (s + 1) = H_inv s + 1`, and `p1bStep3_pinchBridgeCircle lam (circleParam (H_inv s)) = circleParam s`! -/
private lemma u04A1C_pinchBridgeLift_inv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ H_inv : ℝ → ℝ,
      ContDiff ℝ ∞ H_inv ∧
      (∀ s : ℝ, 0 < deriv H_inv s) ∧
      (∀ s : ℝ, H_inv (s + 1) = H_inv s + 1) ∧
      (∀ s : ℝ, p1bStep3_pinchBridgeLift lam (H_inv s) = s) ∧
      (∀ t : ℝ, H_inv (p1bStep3_pinchBridgeLift lam t) = t) := by
  classical
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  set H := p1bStep3_pinchBridgeLift lam
  have hH_mono : StrictMono H := strictMono_of_deriv_pos hH_pos
  have hH_inj : Function.Injective H := hH_mono.injective
  have hH_add_int : ∀ (n : ℤ) (t : ℝ), H (t + n) = H t + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t; rw [show t + ((k + 1 : ℤ) : ℝ) = (t + (k : ℤ)) + 1 by push_cast; ring, hH_per, ih t]; push_cast; ring
    | pred k ih =>
      intro t
      have h2 := hH_per (t + ((-k - 1 : ℤ) : ℝ))
      rw [show t + ((-k - 1 : ℤ) : ℝ) + 1 = t + ((-k : ℤ) : ℝ) by push_cast; ring, ih t] at h2
      have : H (t + ((-k - 1 : ℤ) : ℝ)) = H t + ((-k : ℤ) : ℝ) - 1 := by linarith
      rw [this]; push_cast; ring
  have hH_surj : Function.Surjective H := fun s => by
    let a : ℤ := ⌊s - H 0⌋
    have ha_lo : H (a : ℝ) ≤ s := by
      have h1 := hH_add_int a 0; rw [zero_add] at h1; rw [h1]; linarith [Int.floor_le (s - H 0)]
    have ha_hi : s ≤ H ((a : ℝ) + 1) := by
      rw [hH_per]; have h1 := hH_add_int a 0; rw [zero_add] at h1; rw [h1]; linarith [Int.lt_floor_add_one (s - H 0)]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)
      hH_cd.continuous.continuousOn ⟨ha_lo, ha_hi⟩
    exact ⟨t, ht⟩
  let H_inv : ℝ → ℝ := Function.invFun H
  have hright : ∀ s : ℝ, H (H_inv s) = s := Function.rightInverse_invFun hH_surj
  have hleft : ∀ t : ℝ, H_inv (H t) = t := Function.leftInverse_invFun hH_inj
  have hper_inv : ∀ s : ℝ, H_inv (s + 1) = H_inv s + 1 := fun s =>
    hH_inj (by rw [hright, hH_per, hright])
  have hcd_deriv : ∀ s : ℝ, ContDiffAt ℝ ∞ H_inv s ∧ 0 < deriv H_inv s := fun s => by
    let t₀ := H_inv s
    have ht₀ : H t₀ = s := hright s
    have hsd : HasStrictDerivAt H (deriv H t₀) t₀ :=
      (hH_cd.contDiffAt (x := t₀)).hasStrictDerivAt_deriv (by simp)
    have hne : deriv H t₀ ≠ 0 := (hH_pos t₀).ne'
    let f_loc := hsd.localInverse H (deriv H t₀) t₀ hne
    have hfloc_right : ∀ᶠ y in 𝓝 s, H (f_loc y) = y := ht₀ ▸ hsd.eventually_right_inverse hne
    have hev : H_inv =ᶠ[𝓝 s] f_loc := hfloc_right.mono fun y hy => hH_inj ((hright y).trans hy.symm)
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv H t₀) hne)
    have hfd : HasFDerivAt H (L : ℝ →L[ℝ] ℝ) t₀ := by
      have h1 := hsd.hasDerivAt.hasFDerivAt
      convert h1 using 1; ext; simp [L]
    let ph := (hH_cd.contDiffAt (x := t₀)).toOpenPartialHomeomorph H hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (H t₀) := (hH_cd.contDiffAt (x := t₀)).to_localInverse hfd (by simp)
    have hsrc : s ∈ ph.target := ht₀ ▸ (hH_cd.contDiffAt (x := t₀)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev_ph : H_inv =ᶠ[𝓝 s] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with y hy
      exact hH_inj ((hright y).trans (ph.right_inv hy).symm)
    have hhd_loc : HasDerivAt f_loc (deriv H t₀)⁻¹ s := ht₀ ▸ (hsd.to_localInverse hne).hasDerivAt
    refine ⟨(ht₀ ▸ hph_cd).congr_of_eventuallyEq hev_ph, ?_⟩
    rw [hev.deriv_eq, hhd_loc.deriv]; exact inv_pos.mpr (hH_pos t₀)
  exact ⟨H_inv, contDiff_iff_contDiffAt.mpr fun s => (hcd_deriv s).1, fun s => (hcd_deriv s).2,
    hper_inv, hright, hleft⟩

/-- Exact formula for `p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn` composed with
`torusNormalScale ρ_tot ∘ extBasisModel4D side ∘ collarLinMap Λ` in `TorusFactor.outletCoordinates`! -/
private lemma u04A1C_oaiTorusPinched_thinExtBasis_eq
    {ρ_tor ρ_tot Λ sgn_par : ℝ}
    (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtot0 : 0 < ρ_tot) (hρtot1 : ρ_tot ≤ 1)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (side : Bool) {u v : Euc2}
    (hu_lo : 3 / 4 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 1) (hv0 : |v 0| ≤ 1) :
    let lam := 2 * Real.pi * ρ_tor
    let ρ_eff := ρ_tot * ρ_tor
    let amp := 1 + Λ * (1 - ‖u‖)
    let dir : Euc2 := ‖u‖⁻¹ • u
    let u_pinch : unitCircle :=
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
        ⟨dir, mem_sphere_zero_iff_norm.mpr (by
          have hpos : 0 < ‖u‖ := by linarith
          dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩)
    let f : TorusFactor := if side then .second else .first
    let sgn_ch : ℝ := if side then -sgn_par else sgn_par
    p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor sgn_par
        (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, v))))) =
      f.outletCoordinates
        ((1 - ρ_eff * amp * Real.cos (v 1 / 8)) • u_pinch.val,
         ⟨(ρ_tor / 8) * v 0, sgn_ch * (ρ_eff * amp * Real.sin (v 1 / 8))⟩) := by
  intro lam ρ_eff amp dir u_pinch f sgn_ch
  have hu_pos : 0 < ‖u‖ := by linarith
  have hlam0 : 0 < lam := by positivity
  have hlam8 : lam ≤ 1 / 8 := by
    dsimp [lam]
    have ha : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) := mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have hb : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρtor_lt16 : ρ_tor < 1 / 16 := lt_of_le_of_lt hρtor_le (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi])
  have hρeff0 : 0 < ρ_eff := mul_pos hρtot0 hρtor0
  have hρeff_lt16 : ρ_eff < 1 / 16 := by nlinarith
  have hdir1 : ‖dir‖ = 1 := by
    dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let r_cl : ℝ := 1 - Λ * (1 - ‖u‖)
  have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith
  have hcl_eq : collarLinMap Λ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (r_cl • dir, v) := by
    unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, r_cl, dir, smul_smul]
  have hnorm_cl : ‖r_cl • dir‖ = r_cl := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcl_pos, hdir1, mul_one]
  have hamp_eq : 2 - r_cl = amp := by dsimp [r_cl, amp]; ring
  have hamp_pos : 0 < amp := by dsimp [amp]; nlinarith
  have hamp_le2 : amp ≤ 3 / 2 := by dsimp [amp]; nlinarith
  let cross : Euc2 := rotAngle2D (v 0 / 8) torusAntiE0
  have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
  have hrot_cross : p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) =
      circleParam ((ρ_tor / 8) * v 0) := by
    have hv0_bd : |(1 / 8 : ℝ) * v 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hlam_v0 : |lam * ((1 / 8 : ℝ) * v 0)| < Real.pi / 2 := by
      have h1 : |lam * ((1 / 8 : ℝ) * v 0)| ≤ (1 / 8) * (1 / 4) := by
        rw [abs_mul, abs_of_pos hlam0]; exact mul_le_mul hlam8 hv0_bd (abs_nonneg _) (by norm_num)
      linarith [Real.two_le_pi]
    apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    have hre_pos : 0 < (circleParam ((ρ_tor / 8) * v 0)).val.re := by
      rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
      refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
      have harg : 2 * Real.pi * ((ρ_tor / 8) * v 0) = lam * ((1 / 8 : ℝ) * v 0) := by dsimp [lam]; ring
      rw [harg]; exact hlam_v0
    rw [oaiCircleBridge_A9_eq_neg_of_re_pos hre_pos]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only [cross]
    rw [show v 0 / 8 = (1 / 8 : ℝ) * v 0 by ring, circlePinchMap_rotAntiE0 lam hv0_bd, rotAngle2D_torusAntiE0]
    have harg : lam * ((1 / 8 : ℝ) * v 0) = 2 * Real.pi * ((ρ_tor / 8) * v 0) := by dsimp [lam]; ring
    rw [harg]; ext i; fin_cases i
    · change -Real.cos _ = -((circleParam _).val.re); rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
    · change -Real.sin _ = -((circleParam _).val.im); rw [circleParam_val, Complex.exp_ofReal_mul_I_im]
  have h1m_pos : 0 < 1 - ρ_eff * amp * Real.cos (v 1 / 8) := by
    have hsub : ρ_eff * amp * Real.cos (v 1 / 8) ≤ ρ_eff * amp :=
      mul_le_of_le_one_right (mul_nonneg hρeff0.le hamp_pos.le) (Real.cos_le_one _)
    nlinarith
  have hnorm_rhs1 : ‖(1 - ρ_eff * amp * Real.cos (v 1 / 8)) • u_pinch.val‖ = 1 - ρ_eff * amp * Real.cos (v 1 / 8) := by
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit u_pinch, mul_one]
  have hrad_rhs1 : radialDirection ((1 - ρ_eff * amp * Real.cos (v 1 / 8)) • u_pinch.val) = u_pinch := by
    rw [radialDirection_smul h1m_pos, radialDirection_at u_pinch]
  rw [hcl_eq]
  cases side
  · simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, Bool.false_eq_true, ↓reduceIte, f, sgn_ch]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul, hamp_eq]
    have hv_norm_lt : ‖amp • rotAngle2D (v 1 / 8) torusBaseE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusBaseE0, mul_one]; linarith
    have hinv1 := torusThickMap_wide_inv_ext hdir1 hcross1 hv_norm_lt
    have hsc_eq : torusNormalScale ρ_tot (torusThickMap dir cross (amp • rotAngle2D (v 1 / 8) torusBaseE0)) =
        torusThickMap dir cross ((ρ_tot * amp) • rotAngle2D (v 1 / 8) torusBaseE0) := by
      unfold torusNormalScale; rw [hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2, smul_smul]
    rw [hsc_eq]
    have hv2_lt : ‖(ρ_tot * amp) • rotAngle2D (v 1 / 8) torusBaseE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρtot0.le hamp_pos.le), norm_rotAngle2D, p1bStep3_norm_torusBaseE0, mul_one]
      nlinarith
    have hinv2 := torusThickMap_wide_inv_ext hdir1 hcross1 hv2_lt
    unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
    rw [hinv2.2.1, hinv2.2.2.1, hinv2.2.2.2]; dsimp only
    rw [dite_eq_left hdir1, dite_eq_left hcross1]
    change ((u_pinch, _), _) = TorusFactor.first.outletCoordinates _
    rw [hrot_cross]; unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [id_eq]; rw [hrad_rhs1, hnorm_rhs1]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0, ρ_eff]; ring
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0, ρ_eff]; exact Or.inl (by ring)
  · simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, ↓reduceIte, f, sgn_ch]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul, hamp_eq]
    have hv_norm_lt : ‖amp • rotAngle2D (v 1 / 8) torusAntiE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusAntiE0, mul_one]; linarith
    have hinv1 := torusThickMap_wide_inv_ext hcross1 hdir1 hv_norm_lt
    have hsc_eq : torusNormalScale ρ_tot (torusThickMap cross dir (amp • rotAngle2D (v 1 / 8) torusAntiE0)) =
        torusThickMap cross dir ((ρ_tot * amp) • rotAngle2D (v 1 / 8) torusAntiE0) := by
      unfold torusNormalScale; rw [hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2, smul_smul]
    rw [hsc_eq]
    have hv2_lt : ‖(ρ_tot * amp) • rotAngle2D (v 1 / 8) torusAntiE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρtot0.le hamp_pos.le), norm_rotAngle2D, p1bStep3_norm_torusAntiE0, mul_one]
      nlinarith
    have hinv2 := torusThickMap_wide_inv_ext hcross1 hdir1 hv2_lt
    unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
    rw [hinv2.2.1, hinv2.2.2.1, hinv2.2.2.2]; dsimp only
    rw [dite_eq_left hcross1, dite_eq_left hdir1]
    change ((_, u_pinch), _) = TorusFactor.second.outletCoordinates _
    rw [hrot_cross]; unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [Prod.swap]; rw [hrad_rhs1, hnorm_rhs1]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0, ρ_eff]; ring
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0, ρ_eff]; exact Or.inl (by ring)

end ThinStage5CollarRestore

section EuclideanQHelpers

/-- Pure Euclidean radial + collar-twist core diffeomorphism data for `04A1C`. -/
private structure U04A1CTWAndFrData (ρ_tor ρ_tot δ Λ : ℝ) where
  f_inv : unitCircle → unitCircle
  TW_inv : ℂ → ℂ
  TW_euc : Euc2 → Euc2
  r_0 : ℝ
  r₁ : ℝ
  r₁_ovl : ℝ
  r_mid : ℝ
  r₂ : ℝ
  α_r : ℝ
  c_s : ℝ
  ψ_rad : ℝ → ℝ
  g_r : ℝ → ℝ
  f_r : ℝ → ℝ
  h_core : Euc2 → Euc2
  hr0_gt : 7 / 8 < r_0
  hr0_lt_r1 : r_0 < r₁
  hr₁_gt : 31 / 32 < r₁
  hr₁_lt_ovl : r₁ < r₁_ovl
  hrovl_lt_mid : r₁_ovl < r_mid
  hrmid_lt_r2 : r_mid < r₂
  hr2_lt : r₂ < 1 - ρ_tot * ρ_tor
  hr₁_eq : r₁ = 1 - (ρ_tot * ρ_tor) * (1 + Λ * (δ / 4))
  hr₁_ovl_eq : r₁_ovl = 1 - (ρ_tot * ρ_tor) * (1 + Λ * (3 / 4 * (δ / 4)))
  hrmid_eq : r_mid = 1 - (ρ_tot * ρ_tor) * (1 + Λ * (5 / 8 * (δ / 4)))
  hr₂_eq : r₂ = 1 - (ρ_tot * ρ_tor) * (1 + Λ * (1 / 2 * (δ / 4)))
  hr0_eq : 1 - r_0 = (ρ_tot * ρ_tor) * (1 + Λ * ((1 + δ / 4) / 2))
  h1m_2ρ_lt_rmid : 1 - 2 * (ρ_tot * ρ_tor) < r_mid
  h1m_r2_pos : 0 < 1 - r₂
  h1m_rmid_pos : 0 < 1 - r_mid
  hαr_pos : 0 < α_r
  hαr_eq : α_r = (1 - δ / 4) / (4 * r₁)
  hcs_pos : 0 < c_s
  hfinv_right : ∀ w : unitCircle, p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor) (f_inv w) = w
  hTW_circle : ∀ z : ℂ, 31 / 32 ≤ ‖z‖ → TW_inv z = (‖z‖ : ℂ) * (f_inv (radialDirection z)).val
  hTWe_def : ∀ u : Euc2, TW_euc u = euc2ToComplex_A9.symm (TW_inv (euc2ToComplex_A9 u))
  hTWe_cd : ContDiff ℝ ∞ TW_euc
  hTWe_norm : ∀ u : Euc2, ‖TW_euc u‖ = ‖u‖
  hψ_cd : ContDiff ℝ ∞ ψ_rad
  hψ_zero : ∀ r ≤ r_0, ψ_rad r = 0
  hψ_one : ∀ r, r₁ ≤ r → ψ_rad r = 1
  hψ_nn : ∀ r, 0 ≤ ψ_rad r
  hψ_le1 : ∀ r, ψ_rad r ≤ 1
  hgr_def : ∀ r, g_r r = 1 - ((1 - r) / (ρ_tot * ρ_tor) - 1) / Λ
  hgr_eq : ∀ r, g_r r = (1 - δ / 4) + c_s * (r - r₁)
  hhcore_def : ∀ u : Euc2, h_core u =
    if ‖u‖ ≤ r_0 then α_r • TW_euc u
    else (((1 - ψ_rad ‖u‖) * (α_r * ‖u‖) + ψ_rad ‖u‖ * g_r ‖u‖) / ‖u‖) • TW_euc u
  hhcore_cd : ContDiff ℝ ∞ h_core
  hhcore_inj : Function.Injective h_core
  hhcore_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ h_core u)
  hhcore_det_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ h_core u).toLinearMap
  hhcore_lt1 : ∀ u : Euc2, ‖u‖ < 1 - ρ_tot * ρ_tor → ‖h_core u‖ < 1
  hhcore_surj : ∀ y ∈ OpenD2, ∃ u : Euc2, ‖u‖ < 1 - ρ_tot * ρ_tor ∧ h_core u = y

set_option maxHeartbeats 1600000 in
private theorem u04A1C_build_TW_and_fr
    {ρ_tor ρ_tot δ Λ : ℝ}
    (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtot0 : 0 < ρ_tot) (hρtot1 : ρ_tot ≤ 1)
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    Nonempty (U04A1CTWAndFrData ρ_tor ρ_tot δ Λ) := by
  let lam : ℝ := 2 * Real.pi * ρ_tor
  let ρ_eff : ℝ := ρ_tot * ρ_tor
  have hlam0 : 0 < lam := by positivity
  have hlam8 : lam ≤ 1 / 8 := by
    dsimp [lam]
    have ha : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have hb : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hlam1 : lam ≤ 1 := by linarith
  have hρtor_lt48 : ρ_tor < 1 / 48 := lt_of_le_of_lt hρtor_le (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three])
  have hρeff0 : 0 < ρ_eff := mul_pos hρtot0 hρtor0
  have hρeff_lt48 : ρ_eff < 1 / 48 := by nlinarith only [hρtot0, hρtot1, hρtor0, hρtor_lt48]
  obtain ⟨H_inv, hHinv_cd, hHinv_pos, hHinv_per, hHinv_right, _⟩ :=
    u04A1C_pinchBridgeLift_inv hlam0 hlam1
  let f_inv : unitCircle → unitCircle := fun w => circleParam (H_inv (argumentLift 0 w))
  have hfinv_param : ∀ s : ℝ, f_inv (circleParam s) = circleParam (H_inv s) := fun s => by
    dsimp only [f_inv]
    have hpb := p1bStep3_pinchBridgeCircle_circleParam lam
    have hcirc : circleParam (argumentLift 0 (circleParam s)) = circleParam s := circleParam_argumentLift ..
    have heq_pb : p1bStep3_pinchBridgeCircle lam (circleParam (H_inv (argumentLift 0 (circleParam s)))) =
        p1bStep3_pinchBridgeCircle lam (circleParam (H_inv s)) := by
      rw [hpb, hpb, hHinv_right, hHinv_right, hcirc]
    exact p1bStep3_pinchBridgeCircle_injective hlam0 hlam1 heq_pb
  have hfinv_right : ∀ w : unitCircle, p1bStep3_pinchBridgeCircle lam (f_inv w) = w := fun w => by
    dsimp only [f_inv]; rw [p1bStep3_pinchBridgeCircle_circleParam, hHinv_right, circleParam_argumentLift]
  let TW_inv : ℂ → ℂ := p1bStep3_collarTwist (1 / 4) H_inv
  obtain ⟨hTW_cd, hTW_bij, hTW_inj⟩ :=
    p1bStep3_collarTwist_contDiff_bij_inj (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hHinv_cd hHinv_pos hHinv_per
  have hTW_norm : ∀ z : ℂ, ‖TW_inv z‖ = ‖z‖ :=
    p1bStep3_collarTwist_norm (by norm_num) (by norm_num) H_inv
  have hTW_id : ∀ z : ℂ, ‖z‖ ≤ 7 / 8 → TW_inv z = z := fun z hz =>
    p1bStep3_collarTwist_eq_id (by linarith)
  have hTW_circle : ∀ z : ℂ, 31 / 32 ≤ ‖z‖ → TW_inv z = (‖z‖ : ℂ) * (f_inv (radialDirection z)).val := fun z hz =>
    p1bStep3_collarTwist_eq_circle (by norm_num) (by norm_num) hfinv_param (by linarith)
  let TW_euc : Euc2 → Euc2 := fun u => euc2ToComplex_A9.symm (TW_inv (euc2ToComplex_A9 u))
  have hTWe_cd : ContDiff ℝ ∞ TW_euc :=
    euc2ToComplex_A9.symm.contDiff.comp (hTW_cd.comp euc2ToComplex_A9.contDiff)
  have hTWe_norm : ∀ u : Euc2, ‖TW_euc u‖ = ‖u‖ := fun u => by
    dsimp only [TW_euc]; rw [LinearIsometryEquiv.norm_map, hTW_norm, LinearIsometryEquiv.norm_map]
  have hTWe_inj : Function.Injective TW_euc :=
    euc2ToComplex_A9.symm.injective.comp (hTW_inj.comp euc2ToComplex_A9.injective)
  have hTWe_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ TW_euc u) := fun u => by
    have hd1 := euc2ToComplex_A9.toContinuousLinearEquiv.hasFDerivAt (x := u)
    have hd2 := (hTW_cd.differentiable (by simp) (euc2ToComplex_A9 u)).hasFDerivAt
    have hd3 := euc2ToComplex_A9.symm.toContinuousLinearEquiv.hasFDerivAt
      (x := p1bStep3_collarTwist (1 / 4) H_inv (euc2ToComplex_A9 u))
    have hfd : HasFDerivAt TW_euc
        ((euc2ToComplex_A9.symm.toContinuousLinearEquiv : ℂ →L[ℝ] Euc2).comp
          ((fderiv ℝ (p1bStep3_collarTwist (1 / 4) H_inv) (euc2ToComplex_A9 u)).comp
            (euc2ToComplex_A9.toContinuousLinearEquiv : Euc2 →L[ℝ] ℂ))) u :=
      hd3.comp u (hd2.comp u hd1)
    rw [hfd.fderiv]
    exact euc2ToComplex_A9.symm.bijective.comp ((hTW_bij _).comp euc2ToComplex_A9.bijective)
  have hTWe_det_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ TW_euc u).toLinearMap := by
    let D : Euc2 → ℝ := fun u => LinearMap.det (fderiv ℝ TW_euc u).toLinearMap
    have hD_cont : Continuous D := by
      have hfd_cont : Continuous (fun u : Euc2 => fderiv ℝ TW_euc u) := hTWe_cd.continuous_fderiv (by simp)
      have hM_eq : D = fun u => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ TW_euc u).toLinearMap) := by
        funext u; exact (LinearMap.det_toMatrix _ _).symm
      rw [hM_eq]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hcomp : (fun u : Euc2 => LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ TW_euc u).toLinearMap i j) =
          fun u => (fderiv ℝ TW_euc u) (EuclideanSpace.basisFun (Fin 2) ℝ j) i := by
        funext u; simp [LinearMap.toMatrix_apply]
      rw [hcomp]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ Euc2 (EuclideanSpace.basisFun (Fin 2) ℝ j)).continuous.comp hfd_cont)
    have hD_ne : ∀ u : Euc2, D u ≠ 0 := fun u => by
      let L : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ TW_euc u)
        (LinearMap.ker_eq_bot.mpr (hTWe_bij u).1) (LinearMap.range_eq_top.mpr (hTWe_bij u).2)
      have hmul : D u * LinearMap.det L.symm.toContinuousLinearMap.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]; change LinearMap.det (L.toLinearEquiv.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap) = 1
        simp [LinearEquiv.comp_coe]
      intro h0; rw [h0, zero_mul] at hmul; norm_num at hmul
    have hD0 : D 0 = 1 := by
      have hev : TW_euc =ᶠ[𝓝 (0 : Euc2)] id := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (by simp : ‖(0 : Euc2)‖ < 7 / 8)] with w hw
        dsimp only [TW_euc, id]
        rw [hTW_id _ (by rw [LinearIsometryEquiv.norm_map]; exact hw.le), LinearIsometryEquiv.symm_apply_apply]
      dsimp only [D]; rw [hev.fderiv_eq, fderiv_id]; exact LinearMap.det_id
    intro u
    by_contra hle; push Not at hle
    have hlt : D u < 0 := lt_of_le_of_ne hle (hD_ne u)
    have hconn : IsPreconnected (D '' Set.univ) := isPreconnected_univ.image D hD_cont.continuousOn
    have h0mem : (0 : ℝ) ∈ Icc (D u) (D 0) := ⟨hlt.le, by linarith⟩
    rcases (isPreconnected_iff_ordConnected.mp hconn).out ⟨u, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩ h0mem with ⟨w, -, hw⟩
    exact hD_ne w hw
  have hTWe_surj : Function.Surjective TW_euc := by
    have hopen : IsOpen (Set.range TW_euc) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨u, rfl⟩
      let L : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ TW_euc u)
        (LinearMap.ker_eq_bot.mpr (hTWe_bij u).1) (LinearMap.range_eq_top.mpr (hTWe_bij u).2)
      have hsd : HasStrictFDerivAt TW_euc (L : Euc2 →L[ℝ] Euc2) u :=
        (hTWe_cd.contDiffAt (x := u)).hasStrictFDerivAt_fderiv (by simp)
      have hmap := hsd.map_nhds_eq_of_equiv
      have himg : TW_euc '' Set.univ ∈ 𝓝 (TW_euc u) := by
        rw [← hmap]; exact Filter.image_mem_map Filter.univ_mem
      simpa only [Set.image_univ] using himg
    have hclosed : IsClosed (Set.range TW_euc) := by
      rw [← isSeqClosed_iff_isClosed]
      intro y_seq y hmem htend
      choose u_seq hu_seq using hmem
      have hbdd : ∃ R : ℝ, ∀ n, ‖u_seq n‖ ≤ R := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
        let R : ℝ := max (‖y‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k => ‖y_seq k‖)
        refine ⟨R, fun n => ?_⟩
        rw [← hTWe_norm (u_seq n), hu_seq n]
        by_cases hn : N ≤ n
        · have h1 : ‖y_seq n - y‖ < 1 := by simpa [dist_eq_norm] using hN n hn
          have h2 : ‖y_seq n‖ ≤ ‖y‖ + 1 := by
            have := norm_sub_norm_le (y_seq n) y; linarith only [this, h1]
          exact h2.trans (le_max_left _ _)
        · push Not at hn
          have hmem_f : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.le_sup' (f := fun k => ‖y_seq k‖) hmem_f).trans (le_max_right _ _)
      obtain ⟨R, hR⟩ := hbdd
      obtain ⟨u, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : Euc2) R).tendsto_subseq
        (fun n => mem_closedBall_zero_iff.mpr (hR n))
      have h1 : Filter.Tendsto (fun n => TW_euc (u_seq (φ n))) Filter.atTop (𝓝 (TW_euc u)) :=
        (hTWe_cd.continuous.tendsto u).comp hφ_tend
      have h2 : Filter.Tendsto (fun n => TW_euc (u_seq (φ n))) Filter.atTop (𝓝 y) := by
        have h2' : Filter.Tendsto (fun n => y_seq (φ n)) Filter.atTop (𝓝 y) := htend.comp hφ_mono.tendsto_atTop
        simpa only [hu_seq] using h2'
      exact ⟨u, tendsto_nhds_unique h1 h2⟩
    have huniv : Set.range TW_euc = Set.univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.range_nonempty TW_euc).ne_empty
    intro y
    have hy : y ∈ Set.range TW_euc := by rw [huniv]; exact mem_univ y
    exact hy
  let δ' : ℝ := δ / 4
  have hδ'0 : 0 < δ' := by dsimp [δ']; positivity
  have hδ'32 : δ' ≤ 1 / 32 := by dsimp [δ']; linarith
  let c_s : ℝ := 1 / (ρ_eff * Λ)
  have hcs_pos : 0 < c_s := by dsimp [c_s]; positivity
  have hcs_gt : (90 : ℝ) < c_s := by
    dsimp [c_s]; rw [lt_div_iff₀ (mul_pos hρeff0 hΛ0)]; nlinarith only [hρeff0, hρeff_lt48, hΛ0, hΛ2]
  let r₁ : ℝ := 1 - ρ_eff * (1 + Λ * δ')
  let r₁_ovl : ℝ := 1 - ρ_eff * (1 + Λ * (3 / 4 * δ'))
  let r_mid : ℝ := 1 - ρ_eff * (1 + Λ * (5 / 8 * δ'))
  let r₂ : ℝ := 1 - ρ_eff * (1 + Λ * (1 / 2 * δ'))
  have hρΛδ_pos : 0 < ρ_eff * Λ * δ' := mul_pos (mul_pos hρeff0 hΛ0) hδ'0
  have hr₁_gt : 31 / 32 < r₁ := by
    dsimp [r₁]; have : Λ * δ' ≤ 1 / 64 := by nlinarith only [hΛ0, hΛ2, hδ'0, hδ'32]
    nlinarith only [hρeff0, hρeff_lt48, this]
  have hr₁_lt_ovl : r₁ < r₁_ovl := by dsimp [r₁, r₁_ovl]; linarith only [hρΛδ_pos]
  have hrovl_lt_mid : r₁_ovl < r_mid := by dsimp [r₁_ovl, r_mid]; linarith only [hρΛδ_pos]
  have hrmid_lt_r2 : r_mid < r₂ := by dsimp [r_mid, r₂]; linarith only [hρΛδ_pos]
  have hr2_lt : r₂ < 1 - ρ_eff := by dsimp [r₂]; linarith only [hρΛδ_pos]
  have h1m_2ρ_lt_rmid : 1 - 2 * ρ_eff < r_mid := by
    have hΛδ : Λ * (5 / 8 * δ') < 1 := by nlinarith only [hΛ0, hΛ2, hδ'0, hδ'32]
    dsimp [r_mid]; nlinarith only [hρeff0, hΛδ]
  have h1m_r2_pos : 0 < 1 - r₂ := by
    rw [show 1 - r₂ = ρ_eff * (1 + Λ * (1 / 2 * δ')) by dsimp [r₂]; ring]; positivity
  have h1m_rmid_pos : 0 < 1 - r_mid := by
    rw [show 1 - r_mid = ρ_eff * (1 + Λ * (5 / 8 * δ')) by dsimp [r_mid]; ring]; positivity
  let r_0 : ℝ := r₁ - (1 - δ') / (2 * c_s)
  have hr0_lt_r1 : r_0 < r₁ := by
    dsimp [r_0]; have h1 : 0 < 1 - δ' := by linarith only [hδ'32]
    have : 0 < (1 - δ') / (2 * c_s) := div_pos h1 (by positivity)
    linarith only [this]
  have hr0_gt : 7 / 8 < r_0 := by
    have h1 : (1 - δ') / (2 * c_s) < 1 / 180 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hδ'0, hcs_gt]
    dsimp [r_0]; linarith only [hr₁_gt, h1]
  have hr0_eq : 1 - r_0 = ρ_eff * (1 + Λ * ((1 + δ') / 2)) := by
    dsimp only [r_0, r₁, c_s]; field_simp [hρeff0.ne', hΛ0.ne']; ring
  let α_r : ℝ := (1 - δ') / (4 * r₁)
  have hαr_pos : 0 < α_r := div_pos (by linarith only [hδ'32]) (by linarith only [hr₁_gt])
  let ψ_rad : ℝ → ℝ := fun r => Real.smoothTransition ((r - r_0) / (r₁ - r_0))
  have hψ_cd : ContDiff ℝ ∞ ψ_rad :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ_zero : ∀ r ≤ r_0, ψ_rad r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by linarith only [hr0_lt_r1]))
  have hψ_one : ∀ r, r₁ ≤ r → ψ_rad r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith only [hr0_lt_r1])]; linarith only [hr])
  have hψ_nn : ∀ r, 0 ≤ ψ_rad r := fun r => Real.smoothTransition.nonneg _
  have hψ_le1 : ∀ r, ψ_rad r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hψ_mono : Monotone ψ_rad := fun _ _ h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith only [h]) (by linarith only [hr0_lt_r1]))
  have hψ_deriv_nn : ∀ r, 0 ≤ deriv ψ_rad r := fun _ => hψ_mono.deriv_nonneg
  let g_r : ℝ → ℝ := fun r => 1 - ((1 - r) / ρ_eff - 1) / Λ
  let f_r : ℝ → ℝ := fun r => (1 - ψ_rad r) * (α_r * r) + ψ_rad r * g_r r
  have hgr_eq : ∀ r, g_r r = (1 - δ') + c_s * (r - r₁) := fun r => by
    dsimp only [g_r, c_s, r₁]; field_simp [hρeff0.ne', hΛ0.ne']; ring
  have hfr_cd : ContDiff ℝ ∞ f_r := by
    have hgr_cd : ContDiff ℝ ∞ g_r :=
      contDiff_const.sub (((contDiff_const.sub contDiff_id).div_const _).sub contDiff_const |>.div_const _)
    exact ((contDiff_const.sub hψ_cd).mul (contDiff_const.mul contDiff_id)).add (hψ_cd.mul hgr_cd)
  have hfr_le_r0 : ∀ r ≤ r_0, f_r r = α_r * r := fun r hr => by
    dsimp only [f_r]; rw [hψ_zero r hr]; ring
  have hfr_ge_r1 : ∀ r, r₁ ≤ r → f_r r = g_r r := fun r hr => by
    dsimp only [f_r]; rw [hψ_one r hr]; ring
  have hfr_deriv_pos : ∀ r : ℝ, 0 < deriv f_r r := fun r => by
    have hgr_d : HasDerivAt g_r c_s r := by
      have : g_r = fun x => (1 - δ') + c_s * (x - r₁) := funext hgr_eq
      rw [this]
      simpa using ((hasDerivAt_id r).sub_const r₁).const_mul c_s |>.const_add (1 - δ')
    have hψ_d : HasDerivAt ψ_rad (deriv ψ_rad r) r := (hψ_cd.differentiable (by simp) r).hasDerivAt
    have hfr_d : HasDerivAt f_r ((1 - ψ_rad r) * α_r + ψ_rad r * c_s + deriv ψ_rad r * (g_r r - α_r * r)) r := by
      have h1 := (hψ_d.const_sub 1).mul ((hasDerivAt_id r).const_mul α_r)
      have h2 := hψ_d.mul hgr_d
      convert h1.add h2 using 1
      · funext x; rfl
      · simp only [id]; ring
    rw [hfr_d.deriv]
    have hterm12 : 0 < (1 - ψ_rad r) * α_r + ψ_rad r * c_s := by
      have h0 := hψ_nn r; have h1 := hψ_le1 r
      by_cases hlt : ψ_rad r < 1
      · nlinarith [mul_nonneg h0 hcs_pos.le]
      · have heq1 : ψ_rad r = 1 := le_antisymm h1 (not_lt.mp hlt)
        rw [heq1]; linarith
    have hterm3 : 0 ≤ deriv ψ_rad r * (g_r r - α_r * r) := by
      by_cases hlo : r < r_0
      · have hev : ψ_rad =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlo) fun x hx => hψ_zero x (le_of_lt hx)
        rw [hev.deriv_eq, deriv_const]; simp
      · by_cases hhi : r₁ < r
        · have hev : ψ_rad =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hhi) fun x hx => hψ_one x (le_of_lt hx)
          rw [hev.deriv_eq, deriv_const]; simp
        · push Not at hlo hhi
          have hgr_lb : (1 - δ') / 2 ≤ g_r r := by
            rw [hgr_eq]
            have h1 : r - r₁ ≥ -((1 - δ') / (2 * c_s)) := by dsimp [r_0] at hlo; linarith
            have h2 : c_s * (r - r₁) ≥ -((1 - δ') / 2) := by
              have := mul_le_mul_of_nonneg_left h1 hcs_pos.le
              have heq : c_s * -((1 - δ') / (2 * c_s)) = -((1 - δ') / 2) := by field_simp [hcs_pos.ne']
              linarith
            linarith
          have hαr_ub : α_r * r ≤ (1 - δ') / 4 := by
            have h1 : α_r * r ≤ α_r * r₁ := mul_le_mul_of_nonneg_left hhi hαr_pos.le
            have h2 : α_r * r₁ = (1 - δ') / 4 := by dsimp [α_r]; field_simp [(by linarith : r₁ ≠ 0)]
            linarith
          exact mul_nonneg (hψ_deriv_nn r) (by linarith)
    linarith
  have hfr_mono : StrictMono f_r := strictMono_of_deriv_pos hfr_deriv_pos
  have hfr_zero : f_r 0 = 0 := by rw [hfr_le_r0 0 (by linarith)]; ring
  have hfr_pos : ∀ {r : ℝ}, 0 < r → 0 < f_r r := fun {r} hr => hfr_zero ▸ hfr_mono hr
  have hfr_end : f_r (1 - ρ_eff) = 1 := by
    rw [hfr_ge_r1 (1 - ρ_eff) (by linarith)]; dsimp [g_r]; field_simp [hρeff0.ne', hΛ0.ne']; ring
  let h_rad : Euc2 → Euc2 := fun u => if ‖u‖ ≤ r_0 then α_r • u else (f_r ‖u‖ / ‖u‖) • u
  have hhrad_eq_pos : ∀ u : Euc2, 0 < ‖u‖ → h_rad u = (f_r ‖u‖ / ‖u‖) • u := fun u hu => by
    dsimp only [h_rad]; split_ifs with hle
    · rw [hfr_le_r0 _ hle]; congr 1; field_simp [hu.ne']
    · rfl
  have hhrad_norm : ∀ u : Euc2, ‖h_rad u‖ = f_r ‖u‖ := fun u => by
    by_cases hu : u = 0
    · subst hu; dsimp [h_rad]; rw [norm_zero, ite_eq_left (by linarith), smul_zero, norm_zero, hfr_zero]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [hhrad_eq_pos u hpos, norm_smul, Real.norm_of_nonneg (div_nonneg (hfr_pos hpos).le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
  have hhrad_cd : ContDiff ℝ ∞ h_rad := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hlt : ‖u‖ < r_0
    · have hev : h_rad =ᶠ[𝓝 u] fun w => α_r • w :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw =>
          by unfold h_rad; exact ite_eq_left hw.le
      exact (contDiffAt_id.const_smul α_r).congr_of_eventuallyEq hev
    · push Not at hlt
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hev : h_rad =ᶠ[𝓝 u] fun w => (f_r ‖w‖ / ‖w‖) • w :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hu_ne) fun w hw => hhrad_eq_pos w (norm_pos_iff.mpr hw)
      exact (((hfr_cd.contDiffAt.comp u (contDiffAt_norm ℝ hu_ne)).div (contDiffAt_norm ℝ hu_ne) (by linarith)).smul
        contDiffAt_id).congr_of_eventuallyEq hev
  have hhrad_inj : Function.Injective h_rad := fun u₁ u₂ hEq => by
    have hn : ‖u₁‖ = ‖u₂‖ := hfr_mono.injective (by rw [← hhrad_norm u₁, ← hhrad_norm u₂, hEq])
    by_cases h0 : ‖u₁‖ = 0
    · exact (norm_eq_zero.mp h0).trans (norm_eq_zero.mp (hn.symm.trans h0)).symm
    · have hpos1 : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hpos2 : 0 < ‖u₂‖ := hn ▸ hpos1
      rw [hhrad_eq_pos u₁ hpos1, hhrad_eq_pos u₂ hpos2, ← hn] at hEq
      exact smul_right_injective Euc2 (div_pos (hfr_pos hpos1) hpos1).ne' hEq
  have hhrad_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ h_rad u) := fun u => by
    have hinj : Function.Injective (fderiv ℝ h_rad u) := by
      intro v₁ v₂ hEq; apply sub_eq_zero.mp; set v := v₁ - v₂
      have h0 : fderiv ℝ h_rad u v = 0 := by rw [map_sub, hEq, sub_self]
      by_cases hlt : ‖u‖ < r_0
      · have hev : h_rad =ᶠ[𝓝 u] ⇑(α_r • ContinuousLinearMap.id ℝ Euc2) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw =>
            by unfold h_rad; exact ite_eq_left hw.le
        rw [hev.fderiv_eq, (α_r • ContinuousLinearMap.id ℝ Euc2).fderiv] at h0
        exact smul_right_injective Euc2 hαr_pos.ne' (by simpa using h0)
      · push Not at hlt
        have hu_pos : 0 < ‖u‖ := by linarith only [hlt, hr0_gt]
        let γ : ℝ → Euc2 := h_rad ∘ fun t => u + t • v
        have hline : HasDerivAt (fun t : ℝ => u + t • v) v (0 : ℝ) := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
        have hγ0_raw := ((show u + (0 : ℝ) • v = u by simp) ▸
          (hhrad_cd.differentiable (by simp) u).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
        have hnr0 : HasDerivAt (fun t : ℝ => ‖u + t • v‖) (inner ℝ u v / ‖u‖) (0 : ℝ) := by
          have hsq_eq : (fun t : ℝ => ‖u + t • v‖ ^ 2) = fun t : ℝ => ‖u‖ ^ 2 + 2 * inner ℝ u v * t + ‖v‖ ^ 2 * t ^ 2 := by
            funext t; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
          have hsq_d : HasDerivAt (fun t : ℝ => ‖u + t • v‖ ^ 2) (2 * inner ℝ u v) (0 : ℝ) := by
            rw [hsq_eq]
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ u v)).const_add (‖u‖ ^ 2)
            have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)
            convert h1.add h2 using 1
            · funext t; rfl
            · norm_num
          have hrt := hsq_d.sqrt (by rw [zero_smul, add_zero]; exact (sq_pos_of_pos hu_pos).ne')
          rw [show (fun t : ℝ => Real.sqrt (‖u + t • v‖ ^ 2)) = fun t : ℝ => ‖u + t • v‖ from funext fun t => Real.sqrt_sq (norm_nonneg _)] at hrt
          convert hrt using 1; simp only [zero_smul, add_zero, Real.sqrt_sq hu_pos.le]; field_simp [hu_pos.ne']
        have hγ0_pos : 0 < ‖γ 0‖ := by
          change 0 < ‖h_rad (u + (0 : ℝ) • v)‖
          rw [zero_smul, add_zero, hhrad_norm]; exact hfr_pos hu_pos
        have hd_norm_zero : HasDerivAt (fun t : ℝ => ‖γ t‖) 0 (0 : ℝ) := by
          have hsq_d : HasDerivAt (fun t : ℝ => ‖γ t‖ ^ 2) 0 (0 : ℝ) := by
            have h1 := hγ0_raw.inner ℝ hγ0_raw
            rw [show (fun t : ℝ => inner ℝ ((h_rad ∘ fun s => u + s • v) t) ((h_rad ∘ fun s => u + s • v) t)) =
                fun t : ℝ => ‖γ t‖ ^ 2 from funext fun t => real_inner_self_eq_norm_sq (γ t)] at h1
            simpa [h0] using h1
          have hrt := hsq_d.sqrt (sq_pos_of_pos hγ0_pos).ne'
          rw [show (fun t : ℝ => Real.sqrt (‖γ t‖ ^ 2)) = fun t : ℝ => ‖γ t‖ from funext fun t => Real.sqrt_sq (norm_nonneg _)] at hrt
          simpa using hrt
        have hd_rhs : HasDerivAt (fun t : ℝ => f_r ‖u + t • v‖) (deriv f_r ‖u‖ * (inner ℝ u v / ‖u‖)) (0 : ℝ) := by
          have hfd : HasDerivAt f_r (deriv f_r ‖u‖) ‖u + (0 : ℝ) • v‖ := by
            simp only [zero_smul, add_zero]; exact (hfr_cd.differentiable (by simp) ‖u‖).hasDerivAt
          exact hfd.comp (0 : ℝ) hnr0
        rw [show (fun t : ℝ => ‖γ t‖) = fun t : ℝ => f_r ‖u + t • v‖ from funext fun t => hhrad_norm _] at hd_norm_zero
        have heq_d := hd_norm_zero.unique hd_rhs
        have hinner0 : inner ℝ u v / ‖u‖ = 0 := (mul_eq_zero.mp heq_d.symm).resolve_left (hfr_deriv_pos ‖u‖).ne'
        have hnr0_z : HasDerivAt (fun t : ℝ => ‖u + t • v‖) 0 (0 : ℝ) := hinner0 ▸ hnr0
        let sc : ℝ → ℝ := fun r => f_r r / r
        have hsc_d : HasDerivAt (fun t : ℝ => sc ‖u + t • v‖) 0 (0 : ℝ) := by
          have hd : HasDerivAt sc ((deriv f_r ‖u‖ * ‖u‖ - f_r ‖u‖ * 1) / ‖u‖ ^ 2) ‖u‖ :=
            (hfr_cd.differentiable (by simp) ‖u‖).hasDerivAt.div (hasDerivAt_id ‖u‖) hu_pos.ne'
          have h1 := (show HasDerivAt sc _ ‖u + (0 : ℝ) • v‖ by simpa using hd).comp (0 : ℝ) hnr0_z
          simpa [Function.comp_def] using h1
        have hprod := hsc_d.smul hline
        have hev_γ : γ =ᶠ[𝓝 (0 : ℝ)] fun t => sc ‖u + t • v‖ • (u + t • v) := by
          have hopen : IsOpen {t : ℝ | 0 < ‖u + t • v‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const)))
          filter_upwards [hopen.mem_nhds (by simpa using hu_pos)] with t ht
          exact hhrad_eq_pos (u + t • v) ht
        have hγ_d2 : HasDerivAt γ (sc ‖u‖ • v) (0 : ℝ) := by
          have h1 := hprod.congr_of_eventuallyEq hev_γ; simpa using h1
        have hγ0' : HasDerivAt γ 0 (0 : ℝ) := by simpa [γ, h0] using hγ0_raw
        exact smul_right_injective Euc2 (div_pos (hfr_pos hu_pos) hu_pos).ne' ((hγ_d2.unique hγ0').trans (smul_zero _).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hhrad_det_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ h_rad u).toLinearMap := by
    let D : Euc2 → ℝ := fun u => LinearMap.det (fderiv ℝ h_rad u).toLinearMap
    have hD_cont : Continuous D := by
      have hfd_cont : Continuous (fun u : Euc2 => fderiv ℝ h_rad u) := hhrad_cd.continuous_fderiv (by simp)
      have hM_eq : D = fun u => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h_rad u).toLinearMap) := by
        funext u; exact (LinearMap.det_toMatrix _ _).symm
      rw [hM_eq]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hcomp : (fun u : Euc2 => LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h_rad u).toLinearMap i j) =
          fun u => (fderiv ℝ h_rad u) (EuclideanSpace.basisFun (Fin 2) ℝ j) i := by
        funext u; simp [LinearMap.toMatrix_apply]
      rw [hcomp]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ Euc2 (EuclideanSpace.basisFun (Fin 2) ℝ j)).continuous.comp hfd_cont)
    have hD_ne : ∀ u : Euc2, D u ≠ 0 := fun u => by
      let L : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ h_rad u)
        (LinearMap.ker_eq_bot.mpr (hhrad_bij u).1) (LinearMap.range_eq_top.mpr (hhrad_bij u).2)
      have hmul : D u * LinearMap.det L.symm.toContinuousLinearMap.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]; change LinearMap.det (L.toLinearEquiv.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap) = 1
        simp [LinearEquiv.comp_coe]
      intro h0; rw [h0, zero_mul] at hmul; norm_num at hmul
    have hD0 : D 0 = α_r ^ 2 := by
      have hev : h_rad =ᶠ[𝓝 (0 : Euc2)] ⇑(α_r • ContinuousLinearMap.id ℝ Euc2) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(0 : Euc2)‖ < r_0 by rw [norm_zero]; linarith only [hr0_gt]))
          fun w hw => by unfold h_rad; exact ite_eq_left hw.le
      dsimp only [D]; rw [hev.fderiv_eq, (α_r • ContinuousLinearMap.id ℝ Euc2).fderiv]
      change LinearMap.det (α_r • LinearMap.id (R := ℝ) (M := Euc2)) = α_r ^ 2
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    intro u
    by_contra hle; push Not at hle
    have hlt : D u < 0 := lt_of_le_of_ne hle (hD_ne u)
    have hconn : IsPreconnected (D '' Set.univ) := isPreconnected_univ.image D hD_cont.continuousOn
    have h0mem : (0 : ℝ) ∈ Icc (D u) (D 0) := ⟨hlt.le, by rw [hD0]; positivity⟩
    rcases (isPreconnected_iff_ordConnected.mp hconn).out ⟨u, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩ h0mem with ⟨w, -, hw⟩
    exact hD_ne w hw
  let h_core : Euc2 → Euc2 := fun u => h_rad (TW_euc u)
  have hhcore_norm : ∀ u : Euc2, ‖h_core u‖ = f_r ‖u‖ := fun u => by dsimp [h_core]; rw [hhrad_norm, hTWe_norm]
  have hhcore_surj : ∀ y ∈ OpenD2, ∃ u : Euc2, ‖u‖ < 1 - ρ_eff ∧ h_core u = y := by
    intro y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    by_cases hy0 : y = 0
    · refine ⟨0, by rw [norm_zero]; linarith, ?_⟩
      have h0 : ‖h_core 0‖ = 0 := by rw [hhcore_norm, norm_zero, hfr_zero]
      rw [hy0]; exact norm_eq_zero.mp h0
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hmem_iv : ‖y‖ ∈ Icc (f_r 0) (f_r (1 - ρ_eff)) :=
        ⟨by rw [hfr_zero]; exact hy_pos.le, by rw [hfr_end]; exact hy1.le⟩
      obtain ⟨r, ⟨hr0, hr1⟩, hfr_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 - ρ_eff) hfr_cd.continuous.continuousOn hmem_iv
      have hr_pos : 0 < r := by
        by_contra hle; push Not at hle
        have hr_z : r = 0 := le_antisymm hle hr0
        rw [hr_z, hfr_zero] at hfr_eq; linarith
      have hr_lt : r < 1 - ρ_eff := by
        by_contra hge; push Not at hge
        have hr_e : r = 1 - ρ_eff := le_antisymm hr1 hge
        rw [hr_e, hfr_end] at hfr_eq; linarith
      let w : Euc2 := (r / ‖y‖) • y
      have hw_norm : ‖w‖ = r := by
        dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
      obtain ⟨u, hu_tw⟩ := hTWe_surj w
      have hu_norm : ‖u‖ = r := by rw [← hTWe_norm u, hu_tw, hw_norm]
      refine ⟨u, by rw [hu_norm]; exact hr_lt, ?_⟩
      dsimp only [h_core]; rw [hu_tw, hhrad_eq_pos w (by rw [hw_norm]; exact hr_pos), hw_norm, hfr_eq]
      dsimp only [w]; rw [smul_smul, show (‖y‖ / r) * (r / ‖y‖) = 1 by field_simp [hr_pos.ne', hy_pos.ne'], one_smul]
  refine ⟨⟨f_inv, TW_inv, TW_euc, r_0, r₁, r₁_ovl, r_mid, r₂, α_r, c_s, ψ_rad, g_r, f_r, h_core,
    hr0_gt, hr0_lt_r1, hr₁_gt, hr₁_lt_ovl, hrovl_lt_mid, hrmid_lt_r2, hr2_lt, rfl, rfl, rfl, rfl, hr0_eq,
    h1m_2ρ_lt_rmid, h1m_r2_pos, h1m_rmid_pos, hαr_pos, rfl, hcs_pos, hfinv_right, hTW_circle,
    fun _ => rfl, hTWe_cd, hTWe_norm, hψ_cd, hψ_zero, hψ_one, hψ_nn, hψ_le1, fun _ => rfl, hgr_eq,
    fun u => by dsimp only [h_core, h_rad, f_r]; rw [hTWe_norm],
    hhrad_cd.comp hTWe_cd, hhrad_inj.comp hTWe_inj,
    fun u => by
      change Function.Bijective (fderiv ℝ (h_rad ∘ TW_euc) u)
      rw [fderiv_comp u (hhrad_cd.differentiable (by simp) _) (hTWe_cd.differentiable (by simp) _)]
      exact (hhrad_bij _).comp (hTWe_bij u),
    fun u => by
      change 0 < LinearMap.det (fderiv ℝ (h_rad ∘ TW_euc) u).toLinearMap
      rw [fderiv_comp u (hhrad_cd.differentiable (by simp) _) (hTWe_cd.differentiable (by simp) _)]
      change 0 < LinearMap.det ((fderiv ℝ h_rad (TW_euc u)).toLinearMap.comp (fderiv ℝ TW_euc u).toLinearMap)
      rw [LinearMap.det_comp]; exact mul_pos (hhrad_det_pos _) (hTWe_det_pos u),
    fun u hu => by rw [hhcore_norm, ← hfr_end]; exact hfr_mono hu,
    hhcore_surj⟩⟩

/-- Pure Euclidean closed-form right-inverse `Q` and core diffeo `h_core` for `04A1C`. -/
private structure U04A1CQInverseData (ρ_tor ρ_tot sgn δ Λ : ℝ) (side : Bool) where
  Q : complexTwoSpace → Euc4
  h_core : Euc2 → Euc2
  r₁ : ℝ
  r₁_ovl : ℝ
  r_mid : ℝ
  r₂ : ℝ
  ε_im : ℝ
  hr₁_gt : 31 / 32 < r₁
  hr₁_lt_ovl : r₁ < r₁_ovl
  hrovl_lt_mid : r₁_ovl < r_mid
  hrmid_lt_r2 : r_mid < r₂
  hr2_lt : r₂ < 1 - ρ_tot * ρ_tor
  h1m_2ρ_lt_rmid : 1 - 2 * (ρ_tot * ρ_tor) < r_mid
  h1m_rmid_pos : 0 < 1 - r_mid
  hεim_pos : 0 < ε_im
  Q_cd : ContDiffOn ℝ ∞ Q {p : complexTwoSpace | ‖p.1‖ < 1 - (ρ_tot * ρ_tor) / 2}
  Q_bij : ∀ z : ℂ, ‖z‖ < 1 - (ρ_tot * ρ_tor) / 2 → Function.Bijective (fderiv ℝ Q (z, 0))
  Q_bij_open : IsOpen {p : complexTwoSpace | ‖p.1‖ < 1 - (ρ_tot * ρ_tor) / 2 ∧ Function.Bijective (fderiv ℝ Q p)}
  Q_zero_eq : ∀ u : Euc2, ‖u‖ ≤ 1 → Q (euc2ToComplex_A9 u, 0) = euc2ProdToEuc4 (h_core u, 0)
  h_core_cd : ContDiff ℝ ∞ h_core
  h_core_inj : Function.Injective h_core
  h_core_det_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ h_core u).toLinearMap
  h_core_lt1 : ∀ u : Euc2, ‖u‖ < 1 - ρ_tot * ρ_tor → ‖h_core u‖ < 1
  h_core_surj : ∀ y ∈ OpenD2, ∃ u : Euc2, ‖u‖ < 1 - ρ_tot * ρ_tor ∧ h_core u = y
  Q_pinch_ovl : ∀ p : complexTwoSpace, r₁_ovl < ‖p.1‖ → ‖p.1‖ < r₂ → |p.2.re| < ρ_tor / 16 → |p.2.im| < ε_im →
    1 - δ / 4 ≤ ‖(euc4ToEuc2Prod (Q p)).1‖ ∧ ‖(euc4ToEuc2Prod (Q p)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (Q p)).2‖ ≤ 1 ∧
      p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
        (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (Q p)))) =
        (if side then TorusFactor.second else TorusFactor.first).outletCoordinates p
  Q_pinch_zero : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 - ρ_tot * ρ_tor →
    1 - δ / 4 ≤ ‖(euc4ToEuc2Prod (Q (z, 0))).1‖ ∧ ‖(euc4ToEuc2Prod (Q (z, 0))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (Q (z, 0))).2‖ ≤ 1 ∧
      p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
        (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (Q (z, 0))))) =
        (if side then TorusFactor.second else TorusFactor.first).outletCoordinates (z, 0)
  Q_box_in_handle : ∀ p : complexTwoSpace, ‖p.1‖ < r_mid → |p.2.re| ≤ ρ_tor / 32 →
    |p.2.im| ≤ (ρ_tot * ρ_tor) * Λ * (δ / 4) / 32 → |p.2.im| ≤ (1 - r_mid) / 32 →
    ‖(euc4ToEuc2Prod (Q p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (Q p)).2‖ ≤ 1

set_option maxHeartbeats 1600000 in
private theorem u04A1C_build_Q_inverse
    {ρ_tor ρ_tot sgn δ Λ : ℝ}
    (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtot0 : 0 < ρ_tot) (hρtot1 : ρ_tot ≤ 1)
    (hsgn : |sgn| = 1)
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (side : Bool) :
    Nonempty (U04A1CQInverseData ρ_tor ρ_tot sgn δ Λ side) := by
  obtain ⟨T⟩ := u04A1C_build_TW_and_fr hρtor0 hρtor_le hρtot0 hρtot1 hδ0 hδ8 hΛ0 hΛ2
  let ρ_eff : ℝ := ρ_tot * ρ_tor
  let δ' : ℝ := δ / 4
  let sgn_ch : ℝ := if side then -sgn else sgn
  have hρeff0 : 0 < ρ_eff := mul_pos hρtot0 hρtor0
  have hδ'0 : 0 < δ' := by dsimp [δ']; positivity
  have hδ'32 : δ' ≤ 1 / 32 := by dsimp [δ']; linarith
  have hsgn_ch_abs : |sgn_ch| = 1 := by dsimp only [sgn_ch]; cases side <;> simp [hsgn]
  have hsgn_ch_sq : sgn_ch * sgn_ch = 1 := by
    have h1 : sgn_ch ^ 2 = 1 := by rw [← sq_abs, hsgn_ch_abs]; norm_num
    nlinarith
  have hsgn_ch_ne : sgn_ch ≠ 0 := fun h => by rw [h, abs_zero] at hsgn_ch_abs; norm_num at hsgn_ch_abs
  let ψ_den : ℝ → ℝ := fun r => Real.smoothTransition ((r - 1 / 4) / (1 / 4))
  have hψd_cd : ContDiff ℝ ∞ ψ_den :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψd_zero : ∀ r ≤ 1 / 4, ψ_den r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hψd_one : ∀ r, 1 / 2 ≤ r → ψ_den r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hψd_le1 : ∀ r, ψ_den r ≤ 1 := fun r => Real.smoothTransition.le_one _
  let den_Q : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 / 4 then 1 else 1 - ψ_den ‖z‖ * ‖z‖
  have hden_cd : ContDiff ℝ ∞ den_Q := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖z‖ < 1 / 4
    · have hev : den_Q =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun q hq =>
          by unfold den_Q; exact ite_eq_left hq.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hlt
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hev : den_Q =ᶠ[𝓝 z] fun q => 1 - ψ_den ‖q‖ * ‖q‖ :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hz_ne) fun q _ => by
          dsimp only [den_Q]; split_ifs with hle
          · rw [hψd_zero _ hle]; ring
          · rfl
      exact (contDiffAt_const.sub ((hψd_cd.contDiffAt.comp z (contDiffAt_norm ℝ hz_ne)).mul (contDiffAt_norm ℝ hz_ne))).congr_of_eventuallyEq hev
  have hden_pos : ∀ z : ℂ, ‖z‖ < 1 - ρ_eff / 2 → 0 < den_Q z := fun z hz => by
    dsimp only [den_Q]; split_ifs
    · norm_num
    · have := mul_le_mul_of_nonneg_right (hψd_le1 ‖z‖) (norm_nonneg z); linarith
  have hden_eq_outer : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → den_Q z = 1 - ‖z‖ := fun z hz => by
    dsimp only [den_Q]; rw [ite_eq_right (by linarith : ¬ ‖z‖ ≤ 1 / 4), hψd_one _ hz, one_mul]
  let R_p : complexTwoSpace → ℝ := fun p => Real.sqrt ((1 - ‖p.1‖) ^ 2 + p.2.im ^ 2)
  let g_w : complexTwoSpace → ℝ := fun p => 1 - (R_p p / ρ_eff - 1) / Λ
  let u_Q : complexTwoSpace → Euc2 := fun p =>
    if ‖p.1‖ ≤ T.r_0 then T.α_r • T.TW_euc (euc2ToComplex_A9.symm p.1)
    else (((1 - T.ψ_rad ‖p.1‖) * (T.α_r * ‖p.1‖) + T.ψ_rad ‖p.1‖ * g_w p) / ‖p.1‖) • T.TW_euc (euc2ToComplex_A9.symm p.1)
  let v_Q : complexTwoSpace → Euc2 := fun p =>
    WithLp.toLp 2 ![(8 / ρ_tor) * p.2.re, 8 * Real.arctan (sgn_ch * p.2.im / den_Q p.1)]
  let Q : complexTwoSpace → Euc4 := fun p => euc2ProdToEuc4 (u_Q p, v_Q p)
  let U_Q : Set complexTwoSpace := {p : complexTwoSpace | ‖p.1‖ < 1 - ρ_eff / 2}
  have hUQ_open : IsOpen U_Q := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have huQ_eq_pos : ∀ p : complexTwoSpace, 0 < ‖p.1‖ →
      u_Q p = (((1 - T.ψ_rad ‖p.1‖) * (T.α_r * ‖p.1‖) + T.ψ_rad ‖p.1‖ * g_w p) / ‖p.1‖) • T.TW_euc (euc2ToComplex_A9.symm p.1) := fun p hp => by
    dsimp only [u_Q]; split_ifs with hle
    · rw [T.hψ_zero _ hle]; congr 1; field_simp [hp.ne']; ring
    · rfl
  have hQ_cd : ContDiffOn ℝ ∞ Q U_Q := by
    have hvQ_cd : ContDiffOn ℝ ∞ v_Q U_Q := by
      intro p hp
      have hden_p : den_Q p.1 ≠ 0 := (hden_pos p.1 hp).ne'
      have harg_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => sgn_ch * q.2.im / den_Q q.1) p :=
        (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd)).div
          (hden_cd.contDiffAt.comp p contDiffAt_fst) hden_p
      have h0_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => (8 / ρ_tor) * q.2.re) p :=
        contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd)
      have h1_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => 8 * Real.arctan (sgn_ch * q.2.im / den_Q q.1)) p :=
        contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p harg_cd)
      have hmk : v_Q = fun q => ((8 / ρ_tor) * q.2.re) • euc2BasisFun 0 +
          (8 * Real.arctan (sgn_ch * q.2.im / den_Q q.1)) • euc2BasisFun 1 := by
        funext q; apply PiLp.ext; intro i; fin_cases i <;> simp [v_Q, euc2BasisFun, EuclideanSpace.basisFun_apply]
      rw [hmk]
      exact ((h0_cd.smul contDiffAt_const).add (h1_cd.smul contDiffAt_const)).contDiffWithinAt
    have huQ_cd : ContDiffOn ℝ ∞ u_Q U_Q := by
      intro p hp
      have htw_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => T.TW_euc (euc2ToComplex_A9.symm q.1)) p :=
        T.hTWe_cd.contDiffAt.comp p (euc2ToComplex_A9.symm.contDiff.contDiffAt.comp p contDiffAt_fst)
      by_cases hlt : ‖p.1‖ < T.r_0
      · have hev : u_Q =ᶠ[𝓝 p] fun q => T.α_r • T.TW_euc (euc2ToComplex_A9.symm q.1) :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hlt)
            fun q hq => by unfold u_Q; exact ite_eq_left hq.le
        exact (htw_cd.const_smul T.α_r).congr_of_eventuallyEq hev |>.contDiffWithinAt
      · push Not at hlt
        have hp1_pos : 0 < ‖p.1‖ := by linarith only [hlt, T.hr0_gt]
        have hp1_ne : p.1 ≠ 0 := norm_ne_zero_iff.mp hp1_pos.ne'
        have hnorm_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => ‖q.1‖) p :=
          (contDiffAt_norm ℝ hp1_ne).comp p contDiffAt_fst
        have hrad_pos : 0 < (1 - ‖p.1‖) ^ 2 + p.2.im ^ 2 := by
          have h1m : 0 < 1 - ‖p.1‖ := by change ‖p.1‖ < _ at hp; linarith
          positivity
        have hRp_cd : ContDiffAt ℝ ∞ R_p p :=
          (ContDiffAt.sqrt contDiffAt_id hrad_pos.ne').comp p
            (((contDiffAt_const.sub hnorm_cd).pow 2).add ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).pow 2))
        have hgw_cd : ContDiffAt ℝ ∞ g_w p :=
          contDiffAt_const.sub (((hRp_cd.div_const _).sub contDiffAt_const).div_const _)
        have hψp_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => T.ψ_rad ‖q.1‖) p := T.hψ_cd.contDiffAt.comp p hnorm_cd
        have hsc_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
            ((1 - T.ψ_rad ‖q.1‖) * (T.α_r * ‖q.1‖) + T.ψ_rad ‖q.1‖ * g_w q) / ‖q.1‖) p :=
          (((contDiffAt_const.sub hψp_cd).mul (contDiffAt_const.mul hnorm_cd)).add (hψp_cd.mul hgw_cd)).div
            hnorm_cd hp1_pos.ne'
        have hev : u_Q =ᶠ[𝓝 p] fun q =>
            (((1 - T.ψ_rad ‖q.1‖) * (T.α_r * ‖q.1‖) + T.ψ_rad ‖q.1‖ * g_w q) / ‖q.1‖) • T.TW_euc (euc2ToComplex_A9.symm q.1) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hp1_pos)
            fun q hq => huQ_eq_pos q hq
        exact (hsc_cd.smul htw_cd).congr_of_eventuallyEq hev |>.contDiffWithinAt
    exact euc2ProdToEuc4CLM.contDiff.contDiffOn.comp (huQ_cd.prodMk hvQ_cd) (fun _ _ => mem_univ _)
  have huQ_zero : ∀ u : Euc2, ‖u‖ ≤ 1 → u_Q (euc2ToComplex_A9 u, 0) = T.h_core u := fun u hu => by
    rw [T.hhcore_def u]; dsimp only [u_Q]
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]
    split_ifs with hle
    · rfl
    · congr 1
      have hRp : R_p (euc2ToComplex_A9 u, 0) = 1 - ‖u‖ := by
        dsimp only [R_p]; rw [LinearIsometryEquiv.norm_map]
        simp only [Complex.zero_im, sq, zero_mul, add_zero]
        exact Real.sqrt_mul_self (by linarith only [hu])
      have hgw : g_w (euc2ToComplex_A9 u, 0) = T.g_r ‖u‖ := by
        rw [T.hgr_def]; dsimp only [g_w]; rw [hRp]
      rw [hgw]
  have hQ_zero_eq : ∀ u : Euc2, ‖u‖ ≤ 1 → Q (euc2ToComplex_A9 u, 0) = euc2ProdToEuc4 (T.h_core u, 0) := fun u hu => by
    dsimp only [Q]; rw [huQ_zero u hu]
    have hv0 : v_Q (euc2ToComplex_A9 u, 0) = 0 := by apply PiLp.ext; intro i; fin_cases i <;> simp [v_Q]
    rw [hv0]
  have hQ_bij : ∀ z : ℂ, ‖z‖ < 1 - ρ_eff / 2 → Function.Bijective (fderiv ℝ Q (z, 0)) := fun z hz => by
    have hinj : Function.Injective (fderiv ℝ Q (z, 0)) := by
      intro w₁ w₂ hEq; apply sub_eq_zero.mp; set w := w₁ - w₂
      have h0 : fderiv ℝ Q (z, 0) w = 0 := by rw [map_sub, hEq, sub_self]
      have hQ_hd := (hQ_cd.contDiffAt (hUQ_open.mem_nhds (show (z, (0 : ℂ)) ∈ U_Q from hz))).differentiableAt (by simp) |>.hasFDerivAt
      have hvQ_hd : HasFDerivAt v_Q (euc4SndCLM.comp (fderiv ℝ Q (z, 0))) (z, 0) := by
        have hv_eq : euc4SndCLM ∘ Q = v_Q := funext fun p => by simp [Q, euc4SndCLM]
        simpa only [hv_eq] using (euc4SndCLM.hasFDerivAt.comp (z, (0 : ℂ)) hQ_hd)
      let lineW : ℝ → complexTwoSpace := fun t => (z, (0 : ℂ)) + t • w
      have hlineW : HasDerivAt lineW w (0 : ℝ) := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (z, (0 : ℂ))
      have hlineW0 : lineW 0 = (z, (0 : ℂ)) := by simp [lineW]
      have hv_line0 : HasDerivAt (v_Q ∘ lineW) 0 (0 : ℝ) := by
        have h1 : HasFDerivAt v_Q (euc4SndCLM.comp (fderiv ℝ Q (z, 0))) (lineW 0) := by rwa [hlineW0]
        have h2 := h1.comp_hasDerivAt (0 : ℝ) hlineW
        simpa only [ContinuousLinearMap.comp_apply, h0, map_zero] using h2
      have hw2_re : w.2.re = 0 := by
        have h0_a : HasDerivAt (fun t : ℝ => (v_Q (lineW t)) 0) 0 (0 : ℝ) := by
          change HasDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ (v_Q ∘ lineW)) 0 (0 : ℝ)
          simpa only [map_zero] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv_line0
        have h0_b : HasDerivAt (fun t : ℝ => (v_Q (lineW t)) 0) ((8 / ρ_tor) * w.2.re) (0 : ℝ) := by
          have heq : (fun t : ℝ => (v_Q (lineW t)) 0) = fun t => ((8 / ρ_tor) * w.2.re) * t := by
            funext t; simp [v_Q, lineW]; ring
          rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((8 / ρ_tor) * w.2.re)
        exact (mul_eq_zero.mp (h0_b.unique h0_a)).resolve_left (by positivity)
      have hw2_im : w.2.im = 0 := by
        have h1_a : HasDerivAt (fun t : ℝ => (v_Q (lineW t)) 1) 0 (0 : ℝ) := by
          change HasDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ (v_Q ∘ lineW)) 0 (0 : ℝ)
          simpa only [map_zero] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv_line0
        have hden_p : 0 < den_Q z := hden_pos z hz
        have hden_line : HasDerivAt (fun t : ℝ => den_Q (z + t • w.1)) (fderiv ℝ den_Q z w.1) (0 : ℝ) := by
          have h1 : HasDerivAt (fun t : ℝ => z + t • w.1) w.1 (0 : ℝ) := by
            simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w.1).const_add z
          have hden_at : HasFDerivAt den_Q (fderiv ℝ den_Q z) (z + (0 : ℝ) • w.1) := by
            simpa only [zero_smul, add_zero] using (hden_cd.differentiable (by simp) z).hasFDerivAt
          exact hden_at.comp_hasDerivAt (0 : ℝ) h1
        have hnum_line : HasDerivAt (fun t : ℝ => sgn_ch * (t * w.2.im)) (sgn_ch * w.2.im) (0 : ℝ) := by
          have heq : (fun t : ℝ => sgn_ch * (t * w.2.im)) = fun t => (sgn_ch * w.2.im) * t := by funext t; ring
          rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul (sgn_ch * w.2.im)
        have hdiv_line : HasDerivAt (fun t : ℝ => sgn_ch * (t * w.2.im) / den_Q (z + t • w.1))
            (sgn_ch * w.2.im / den_Q z) (0 : ℝ) := by
          have h1 := hnum_line.div hden_line (by simpa only [zero_smul, add_zero] using hden_p.ne')
          convert h1 using 1
          simp only [zero_smul, add_zero, zero_mul, mul_zero, sub_zero]
          field_simp [hden_p.ne']
        have harc_line : HasDerivAt (fun t : ℝ => Real.arctan (sgn_ch * (t * w.2.im) / den_Q (z + t • w.1)))
            (sgn_ch * w.2.im / den_Q z) (0 : ℝ) := by
          have h1 : HasDerivAt Real.arctan (1 / (1 + (0 : ℝ) ^ 2))
              (sgn_ch * ((0 : ℝ) * w.2.im) / den_Q (z + (0 : ℝ) • w.1)) := by
            simpa only [zero_mul, mul_zero, zero_div] using Real.hasDerivAt_arctan (0 : ℝ)
          have h2 := h1.comp (0 : ℝ) hdiv_line
          simpa only [Function.comp_def, sq, mul_zero, add_zero, div_one, one_mul] using h2
        have h1_b : HasDerivAt (fun t : ℝ => (v_Q (lineW t)) 1) (8 * (sgn_ch * w.2.im / den_Q z)) (0 : ℝ) := by
          have heq : (fun t : ℝ => (v_Q (lineW t)) 1) = fun t => 8 * Real.arctan (sgn_ch * (t * w.2.im) / den_Q (z + t • w.1)) := by
            funext t; simp [v_Q, lineW]
          rw [heq]; simpa using harc_line.const_mul (8 : ℝ)
        have hzero := h1_b.unique h1_a
        have hfac : 8 * (sgn_ch * w.2.im / den_Q z) = (8 * sgn_ch / den_Q z) * w.2.im := by ring
        rw [hfac] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hsgn_ch_ne) hden_p.ne')
      have hw2 : w.2 = 0 := Complex.ext hw2_re hw2_im
      let ι₁ : Euc2 →L[ℝ] complexTwoSpace :=
        (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap).prod 0
      have hslice_eq : (euc4FstCLM ∘ Q) ∘ ι₁ =ᶠ[𝓝 (euc2ToComplex_A9.symm z)] T.h_core := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (by rw [LinearIsometryEquiv.norm_map]; linarith only [hz, hρeff0] : ‖euc2ToComplex_A9.symm z‖ < 1)] with u hu
        simp only [Function.comp_def, Q, ι₁, ContinuousLinearMap.prod_apply, zero_apply]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_Q (euc2ToComplex_A9 u, 0), v_Q (euc2ToComplex_A9 u, 0)))).1 = T.h_core u
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact huQ_zero u hu.le
      have hslice_fd : fderiv ℝ T.h_core (euc2ToComplex_A9.symm z) (euc2ToComplex_A9.symm w.1) = 0 := by
        rw [← hslice_eq.fderiv_eq]
        have hcomp1 : HasFDerivAt ((euc4FstCLM ∘ Q) ∘ ι₁)
            ((euc4FstCLM.comp (fderiv ℝ Q (z, 0))).comp ι₁) (euc2ToComplex_A9.symm z) := by
          have hι : ι₁ (euc2ToComplex_A9.symm z) = (z, 0) := by
            apply Prod.ext; · exact LinearIsometryEquiv.apply_symm_apply _ _
            · rfl
          exact (euc4FstCLM.hasFDerivAt.comp _ (hι ▸ hQ_hd)).comp _ ι₁.hasFDerivAt
        rw [hcomp1.fderiv]
        have hιw : ι₁ (euc2ToComplex_A9.symm w.1) = w := by
          apply Prod.ext; · exact LinearIsometryEquiv.apply_symm_apply _ _
          · exact hw2.symm
        simp only [ContinuousLinearMap.comp_apply, hιw, h0, map_zero]
      have hw1 : w.1 = 0 := euc2ToComplex_A9.symm.injective
        ((T.hhcore_bij _).1 (by rw [hslice_fd, map_zero]) |>.trans (map_zero _).symm)
      exact Prod.ext hw1 hw2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj⟩
  have hQ_bij_open : IsOpen {p : complexTwoSpace | ‖p.1‖ < 1 - ρ_eff / 2 ∧ Function.Bijective (fderiv ℝ Q p)} := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let detQ : complexTwoSpace → ℝ := fun q =>
      LinearMap.det ((fderiv ℝ Q q).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)
    have hdetQ_cont : ContinuousAt detQ p := by
      have hfd_c : ContinuousAt (fderiv ℝ Q) p :=
        (hQ_cd.contDiffAt (hUQ_open.mem_nhds hp.1)).continuousAt_fderiv (by simp)
      have hdet_c : Continuous (fun L : complexTwoSpace →L[ℝ] Euc4 =>
          LinearMap.det (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) := by
        have heq : (fun L : complexTwoSpace →L[ℝ] Euc4 =>
            LinearMap.det (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) =
            fun L => Matrix.det (LinearMap.toMatrix b4 b4 (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) := by
          funext L; exact (LinearMap.det_toMatrix b4 _).symm
        rw [heq]; refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have hc : (fun L : complexTwoSpace →L[ℝ] Euc4 =>
            LinearMap.toMatrix b4 b4 (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap) i j) =
            fun L => (L (complexTwoToEuc4CLE_A8.symm (b4 j))) i := by
          funext L; simp [LinearMap.toMatrix_apply, b4]
        rw [hc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
          (ContinuousLinearMap.apply ℝ Euc4 (complexTwoToEuc4CLE_A8.symm (b4 j))).continuous
      exact hdet_c.continuousAt.comp hfd_c
    have hdet_ne : detQ p ≠ 0 := by
      let L0 : Euc4 →ₗ[ℝ] Euc4 :=
        (fderiv ℝ Q p).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap
      let e0 := LinearEquiv.ofBijective L0 (hp.2.comp complexTwoToEuc4CLE_A8.symm.bijective)
      intro h0
      have h1 : LinearMap.det (e0.toLinearMap.comp e0.symm.toLinearMap) = 1 := by
        rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact LinearMap.det_id
      rw [LinearMap.det_comp] at h1
      change detQ p * _ = 1 at h1
      rw [h0, zero_mul] at h1; norm_num at h1
    filter_upwards [hUQ_open.mem_nhds hp.1, hdetQ_cont.eventually_ne hdet_ne] with q hqU hqd
    refine ⟨hqU, ?_⟩
    let Lq : Euc4 →ₗ[ℝ] Euc4 :=
      (fderiv ℝ Q q).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap
    let Mq := LinearMap.toMatrix b4 b4 Lq
    have hdetM : IsUnit Mq.det := isUnit_iff_ne_zero.mpr (by rw [LinearMap.det_toMatrix]; exact hqd)
    have hLq_inj : Function.Injective Lq := by
      intro x₁ x₂ hEq
      have hmv : Mq.mulVec (b4.repr x₁) = Mq.mulVec (b4.repr x₂) := by
        rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hEq]
      have hmul := congrArg (Mq⁻¹.mulVec) hmv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mq hdetM,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact b4.repr.injective (DFunLike.ext' hmul)
    have hbij_c : Function.Bijective Lq := ⟨hLq_inj, LinearMap.injective_iff_surjective.mp hLq_inj⟩
    simpa [Lq, Function.comp_def] using hbij_c.comp complexTwoToEuc4CLE_A8.bijective
  have harctan_abs_le : ∀ x : ℝ, |Real.arctan x| ≤ |x| := by
    have hmono : Monotone (fun t : ℝ => t - Real.arctan t) := by
      apply monotone_of_deriv_nonneg
      · exact differentiable_id.sub ((Real.contDiff_arctan (n := ∞)).differentiable (by simp))
      · intro t
        have hd : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
        rw [hd.deriv, sub_nonneg]
        exact (div_le_one (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr (by linarith [sq_nonneg t])
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]
      have := hmono hx; simp only [Real.arctan_zero, sub_zero] at this; linarith
    · have hnn : 0 ≤ -x := by linarith
      have h1 : Real.arctan (-x) ≤ -x := by
        have := hmono hnn; simp only [Real.arctan_zero, sub_zero] at this; linarith
      have h2 : |Real.arctan x| = Real.arctan (-x) := by
        rw [show Real.arctan x = -Real.arctan (-x) by rw [Real.arctan_neg, neg_neg], abs_neg,
          abs_of_nonneg (Real.arctan_nonneg.mpr hnn)]
      rw [h2, abs_of_nonpos hx]; exact h1
  let ε_im : ℝ := min (ρ_eff * Λ * δ' / 64) ((1 - T.r₂) / 16)
  have hεim_pos : 0 < ε_im := lt_min (by positivity) (div_pos T.h1m_r2_pos (by norm_num))
  have hQ_pinch_ovl : ∀ p : complexTwoSpace, T.r₁_ovl < ‖p.1‖ → ‖p.1‖ < T.r₂ → |p.2.re| < ρ_tor / 16 → |p.2.im| < ε_im →
      1 - δ / 4 ≤ ‖(euc4ToEuc2Prod (Q p)).1‖ ∧ ‖(euc4ToEuc2Prod (Q p)).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (Q p)).2‖ ≤ 1 ∧
        p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
          (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (Q p)))) =
          (if side then TorusFactor.second else TorusFactor.first).outletCoordinates p := by
    intro p hlo hhi hre him
    have h1m_pos : 0 < 1 - ‖p.1‖ := by linarith only [hhi, T.hr2_lt, hρeff0]
    have hp1_pos : 0 < ‖p.1‖ := by linarith only [hlo, T.hr₁_gt, T.hr₁_lt_ovl]
    have hp1_ge_r1 : T.r₁ ≤ ‖p.1‖ := by linarith only [hlo, T.hr₁_lt_ovl]
    have hp1_ge_31 : 31 / 32 ≤ ‖p.1‖ := by linarith only [hlo, T.hr₁_gt, T.hr₁_lt_ovl]
    have hRp_ge : 1 - ‖p.1‖ ≤ R_p p := by
      dsimp only [R_p]
      calc 1 - ‖p.1‖ = Real.sqrt ((1 - ‖p.1‖) ^ 2) := (Real.sqrt_sq h1m_pos.le).symm
        _ ≤ Real.sqrt ((1 - ‖p.1‖) ^ 2 + p.2.im ^ 2) := Real.sqrt_le_sqrt (by linarith only [sq_nonneg p.2.im])
    have hRp_le : R_p p ≤ (1 - ‖p.1‖) + |p.2.im| := by
      dsimp only [R_p]
      rw [Real.sqrt_le_left (by linarith only [h1m_pos, abs_nonneg p.2.im])]
      nlinarith only [sq_abs p.2.im, abs_nonneg p.2.im, h1m_pos]
    have hRp_pos : 0 < R_p p := lt_of_lt_of_le h1m_pos hRp_ge
    have hgw_lt1 : g_w p < 1 - δ' / 2 := by
      have h1 : ρ_eff * (1 + Λ * (1 / 2 * δ')) < R_p p := by
        have h2 : 1 - T.r₂ = ρ_eff * (1 + Λ * (1 / 2 * δ')) := by rw [T.hr₂_eq]; ring
        linarith only [hhi, hRp_ge, h2]
      dsimp only [g_w]
      have h2 : 1 + Λ * (1 / 2 * δ') < R_p p / ρ_eff := by rw [lt_div_iff₀ hρeff0]; linarith only [h1]
      have h3 : (1 / 2) * δ' < (R_p p / ρ_eff - 1) / Λ := by rw [lt_div_iff₀ hΛ0]; linarith only [h2]
      linarith only [h3]
    have hgw_gt : 1 - δ' < g_w p := by
      have hε1 : |p.2.im| < ρ_eff * Λ * δ' / 64 := lt_of_lt_of_le him (min_le_left _ _)
      have h1 : R_p p < ρ_eff * (1 + Λ * δ') := by
        have h2 : 1 - T.r₁_ovl = ρ_eff * (1 + Λ * (3 / 4 * δ')) := by rw [T.hr₁_ovl_eq]; ring
        have h3 : ρ_eff * (1 + Λ * (3 / 4 * δ')) + ρ_eff * Λ * δ' / 64 < ρ_eff * (1 + Λ * δ') := by
          have : 0 < ρ_eff * Λ * δ' := mul_pos (mul_pos hρeff0 hΛ0) hδ'0
          linarith only [this]
        linarith only [hRp_le, hlo, hε1, h2, h3]
      dsimp only [g_w]
      have h2 : R_p p / ρ_eff < 1 + Λ * δ' := by rw [div_lt_iff₀ hρeff0]; linarith only [h1]
      have h3 : (R_p p / ρ_eff - 1) / Λ < δ' := by rw [div_lt_iff₀ hΛ0]; linarith only [h2]
      linarith only [h3]
    have huQ_eq : u_Q p = (g_w p / ‖p.1‖) • T.TW_euc (euc2ToComplex_A9.symm p.1) := by
      rw [huQ_eq_pos p hp1_pos, T.hψ_one _ hp1_ge_r1]; simp
    have huQ_norm : ‖u_Q p‖ = g_w p := by
      rw [huQ_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hgw_gt, hδ'32]) hp1_pos.le),
        T.hTWe_norm, LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hp1_pos.ne']
    have hvQ0 : |(v_Q p) 0| < 1 / 2 := by
      simp only [v_Q, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / ρ_tor)]
      have h1 : 8 / ρ_tor * |p.2.re| < 8 / ρ_tor * (ρ_tor / 16) := mul_lt_mul_of_pos_left hre (by positivity)
      have h2 : 8 / ρ_tor * (ρ_tor / 16) = 1 / 2 := by field_simp [hρtor0.ne']; ring
      linarith only [h1, h2]
    have hden_eq : den_Q p.1 = 1 - ‖p.1‖ := hden_eq_outer p.1 (by linarith only [hlo, T.hr₁_gt, T.hr₁_lt_ovl])
    have hvQ1 : |(v_Q p) 1| < 1 / 2 := by
      simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      rw [hden_eq]
      have hε2 : |p.2.im| < (1 - T.r₂) / 16 := lt_of_lt_of_le him (min_le_right _ _)
      have harg_le : |sgn_ch * p.2.im / (1 - ‖p.1‖)| < 1 / 16 := by
        rw [abs_div, abs_mul, hsgn_ch_abs, one_mul, abs_of_pos h1m_pos, div_lt_iff₀ h1m_pos]; linarith only [hε2, hhi]
      linarith only [harctan_abs_le (sgn_ch * p.2.im / (1 - ‖p.1‖)), harg_le]
    have hvQ_le1 : ‖v_Q p‖ ≤ 1 := by
      have hsq : ‖v_Q p‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        have h0 : (v_Q p 0) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith only [hvQ0, abs_nonneg (v_Q p 0)]
        have h1 : (v_Q p 1) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith only [hvQ1, abs_nonneg (v_Q p 1)]
        linarith only [h0, h1]
      nlinarith only [hsq, norm_nonneg (v_Q p)]
    refine ⟨by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4] using (by dsimp only [δ'] at hgw_gt; linarith only [huQ_norm, hgw_gt] : 1 - δ / 4 ≤ ‖u_Q p‖),
      by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [huQ_norm, hgw_lt1, hδ'0] : ‖u_Q p‖ ≤ 1),
      by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4] using hvQ_le1, ?_⟩
    have heq_pinch := u04A1C_oaiTorusPinched_thinExtBasis_eq hρtor0 hρtor_le hρtot0 hρtot1 hΛ0 hΛ2 side
      (sgn_par := sgn) (u := u_Q p) (v := v_Q p) (by linarith only [huQ_norm, hgw_gt, hδ'32])
      (by linarith only [huQ_norm, hgw_lt1, hδ'0]) (by linarith only [hvQ0])
    dsimp only at heq_pinch
    change p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
      (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u_Q p, v_Q p))))) = _
    rw [heq_pinch]; congr 1
    let t : ℝ := sgn_ch * p.2.im / (1 - ‖p.1‖)
    have hv1_eq : (v_Q p) 1 / 8 = Real.arctan t := by
      simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, hden_eq, t]; ring
    have hamp_eq : ρ_eff * (1 + Λ * (1 - ‖u_Q p‖)) = R_p p := by
      rw [huQ_norm]; dsimp only [g_w]; field_simp [hρeff0.ne', hΛ0.ne']; ring
    have hsqrt_t : Real.sqrt (1 + t ^ 2) = R_p p / (1 - ‖p.1‖) := by
      have h1 : 1 + t ^ 2 = ((1 - ‖p.1‖) ^ 2 + p.2.im ^ 2) / (1 - ‖p.1‖) ^ 2 := by
        dsimp only [t]
        have hs2 : sgn_ch ^ 2 = 1 := by nlinarith only [hsgn_ch_sq]
        field_simp [h1m_pos.ne']; nlinarith only [hs2]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq h1m_pos.le]
    have hcos_term : 1 - ρ_eff * (1 + Λ * (1 - ‖u_Q p‖)) * Real.cos ((v_Q p) 1 / 8) = ‖p.1‖ := by
      rw [hamp_eq, hv1_eq, Real.cos_arctan, hsqrt_t]; field_simp [hRp_pos.ne', h1m_pos.ne']; ring
    have hsin_term : sgn_ch * (ρ_eff * (1 + Λ * (1 - ‖u_Q p‖)) * Real.sin ((v_Q p) 1 / 8)) = p.2.im := by
      rw [hamp_eq, hv1_eq, Real.sin_arctan, hsqrt_t]
      have h1 : R_p p * (t / (R_p p / (1 - ‖p.1‖))) = t * (1 - ‖p.1‖) := by field_simp [hRp_pos.ne', h1m_pos.ne']
      rw [h1]; dsimp only [t]
      have h2 : sgn_ch * (sgn_ch * p.2.im / (1 - ‖p.1‖) * (1 - ‖p.1‖)) = (sgn_ch * sgn_ch) * p.2.im := by
        field_simp [h1m_pos.ne']
      rw [h2, hsgn_ch_sq, one_mul]
    have hre_term : ρ_tor / 8 * (v_Q p) 0 = p.2.re := by
      simp only [v_Q, Matrix.cons_val_zero]; field_simp [hρtor0.ne']
    have hdir_mem : ‖u_Q p‖⁻¹ • u_Q p ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [huQ_norm, hgw_gt, hδ'32] : 0 < ‖u_Q p‖),
        inv_mul_cancel₀ (by linarith only [huQ_norm, hgw_gt, hδ'32] : ‖u_Q p‖ ≠ 0)])
    have hdir_eq : (unitCircleEquivBoundaryS1_A9.symm ⟨‖u_Q p‖⁻¹ • u_Q p, hdir_mem⟩) = T.f_inv (radialDirection p.1) := by
      apply Subtype.ext
      change euc2ToComplex_A9 (‖u_Q p‖⁻¹ • u_Q p) = (T.f_inv (radialDirection p.1)).val
      rw [huQ_norm, huQ_eq, smul_smul,
        show (g_w p)⁻¹ * (g_w p / ‖p.1‖) = ‖p.1‖⁻¹ by field_simp [(by linarith only [hgw_gt, hδ'32] : g_w p ≠ 0), hp1_pos.ne']]
      rw [map_smul, T.hTWe_def, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [T.hTW_circle p.1 hp1_ge_31, Complex.real_smul, ← mul_assoc]
      have h1 : ((‖p.1‖⁻¹ : ℝ) : ℂ) * (‖p.1‖ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hp1_pos.ne'
      rw [h1, one_mul]
    have hupinch_eq : p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
        (unitCircleEquivBoundaryS1_A9.symm ⟨‖u_Q p‖⁻¹ • u_Q p, hdir_mem⟩) = radialDirection p.1 := by
      rw [hdir_eq, T.hfinv_right]
    apply Prod.ext
    · dsimp only [ρ_eff] at hcos_term
      rw [hcos_term, hupinch_eq]; exact scale_radialDirection p.1
    · exact Complex.ext hre_term (by dsimp only [sgn_ch, ρ_eff] at hsin_term; exact hsin_term)
  have hQ_pinch_zero : ∀ z : ℂ, T.r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 - ρ_eff →
      1 - δ / 4 ≤ ‖(euc4ToEuc2Prod (Q (z, 0))).1‖ ∧ ‖(euc4ToEuc2Prod (Q (z, 0))).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (Q (z, 0))).2‖ ≤ 1 ∧
        p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
          (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (Q (z, 0))))) =
          (if side then TorusFactor.second else TorusFactor.first).outletCoordinates (z, 0) := by
    intro z hlo hhi
    have h1m_pos : 0 < 1 - ‖z‖ := by linarith only [hhi, hρeff0]
    have hz_pos : 0 < ‖z‖ := by linarith only [hlo, T.hr₁_gt]
    have hz_ge_31 : 31 / 32 ≤ ‖z‖ := by linarith only [hlo, T.hr₁_gt]
    have hRp_eq : R_p (z, 0) = 1 - ‖z‖ := by
      dsimp only [R_p]; simp only [Complex.zero_im, sq, zero_mul, add_zero, Real.sqrt_mul_self h1m_pos.le]
    have hgw_eq : g_w (z, 0) = T.g_r ‖z‖ := by rw [T.hgr_def]; dsimp only [g_w]; rw [hRp_eq]
    have hgw_ge : 1 - δ' ≤ g_w (z, 0) := by
      dsimp only [δ']; rw [hgw_eq, T.hgr_eq]; nlinarith only [hlo, T.hcs_pos]
    have hgw_le : g_w (z, 0) ≤ 1 := by
      rw [hgw_eq, T.hgr_def]
      have h1 : 1 ≤ (1 - ‖z‖) / ρ_eff := (one_le_div hρeff0).mpr (by linarith only [hhi])
      have h2 : 0 ≤ ((1 - ‖z‖) / ρ_eff - 1) / Λ := div_nonneg (by linarith only [h1]) hΛ0.le
      linarith only [h2]
    have huQ_eq : u_Q (z, 0) = (g_w (z, 0) / ‖z‖) • T.TW_euc (euc2ToComplex_A9.symm z) := by
      rw [huQ_eq_pos (z, 0) hz_pos, T.hψ_one _ hlo]; simp
    have huQ_norm : ‖u_Q (z, 0)‖ = g_w (z, 0) := by
      rw [huQ_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hgw_ge, hδ'32]) hz_pos.le),
        T.hTWe_norm, LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hz_pos.ne']
    have hvQ_zero : v_Q (z, 0) = 0 := by apply PiLp.ext; intro i; fin_cases i <;> simp [v_Q]
    refine ⟨by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4] using (by dsimp only [δ'] at hgw_ge; linarith only [huQ_norm, hgw_ge] : 1 - δ / 4 ≤ ‖u_Q (z, 0)‖),
      by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [huQ_norm, hgw_le] : ‖u_Q (z, 0)‖ ≤ 1),
      by simpa only [Q, euc4ToEuc2Prod_euc2ProdToEuc4, hvQ_zero, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1), ?_⟩
    have heq_pinch := u04A1C_oaiTorusPinched_thinExtBasis_eq hρtor0 hρtor_le hρtot0 hρtot1 hΛ0 hΛ2 side
      (sgn_par := sgn) (u := u_Q (z, 0)) (v := v_Q (z, 0)) (by linarith only [huQ_norm, hgw_ge, hδ'32])
      (by linarith only [huQ_norm, hgw_le]) (by rw [hvQ_zero]; simp)
    dsimp only at heq_pinch
    change p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
      (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u_Q (z, 0), v_Q (z, 0)))))) = _
    rw [heq_pinch]; congr 1
    have hamp_eq : ρ_eff * (1 + Λ * (1 - ‖u_Q (z, 0)‖)) = 1 - ‖z‖ := by
      rw [huQ_norm, ← hRp_eq]; dsimp only [g_w]; field_simp [hρeff0.ne', hΛ0.ne']; ring
    have hdir_mem : ‖u_Q (z, 0)‖⁻¹ • u_Q (z, 0) ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [huQ_norm, hgw_ge, hδ'32] : 0 < ‖u_Q (z, 0)‖),
        inv_mul_cancel₀ (by linarith only [huQ_norm, hgw_ge, hδ'32] : ‖u_Q (z, 0)‖ ≠ 0)])
    have hdir_eq : (unitCircleEquivBoundaryS1_A9.symm ⟨‖u_Q (z, 0)‖⁻¹ • u_Q (z, 0), hdir_mem⟩) = T.f_inv (radialDirection z) := by
      apply Subtype.ext
      change euc2ToComplex_A9 (‖u_Q (z, 0)‖⁻¹ • u_Q (z, 0)) = (T.f_inv (radialDirection z)).val
      rw [huQ_norm, huQ_eq, smul_smul,
        show (g_w (z, 0))⁻¹ * (g_w (z, 0) / ‖z‖) = ‖z‖⁻¹ by field_simp [(by linarith only [hgw_ge, hδ'32] : g_w (z, 0) ≠ 0), hz_pos.ne']]
      rw [map_smul, T.hTWe_def, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [T.hTW_circle z hz_ge_31, Complex.real_smul, ← mul_assoc]
      have h1 : ((‖z‖⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hz_pos.ne'
      rw [h1, one_mul]
    have hupinch_eq : p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
        (unitCircleEquivBoundaryS1_A9.symm ⟨‖u_Q (z, 0)‖⁻¹ • u_Q (z, 0), hdir_mem⟩) = radialDirection z := by
      rw [hdir_eq, T.hfinv_right]
    apply Prod.ext
    · dsimp only [ρ_eff] at hamp_eq
      rw [hvQ_zero]; simp only [PiLp.zero_apply, zero_div, Real.cos_zero, mul_one, hamp_eq, sub_sub_cancel, hupinch_eq]
      exact scale_radialDirection z
    · rw [hvQ_zero]; exact Complex.ext (by simp) (by simp)
  have hQ_box_in_handle : ∀ p : complexTwoSpace, ‖p.1‖ < T.r_mid → |p.2.re| ≤ ρ_tor / 32 →
      |p.2.im| ≤ ρ_eff * Λ * δ' / 32 → |p.2.im| ≤ (1 - T.r_mid) / 32 →
      ‖(euc4ToEuc2Prod (Q p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (Q p)).2‖ ≤ 1 := by
    intro p hlt hre him1 him2
    simp only [Q, euc4ToEuc2Prod_euc2ProdToEuc4]
    constructor
    · by_cases hr0 : ‖p.1‖ ≤ T.r_0
      · dsimp only [u_Q]; rw [ite_eq_left hr0, norm_smul, Real.norm_of_nonneg T.hαr_pos.le, T.hTWe_norm, LinearIsometryEquiv.norm_map]
        have h1 : T.α_r * ‖p.1‖ ≤ T.α_r * T.r₁ := mul_le_mul_of_nonneg_left (by linarith only [hr0, T.hr0_lt_r1]) T.hαr_pos.le
        have h2 : T.α_r * T.r₁ = (1 - δ') / 4 := by
          dsimp only [δ']; rw [T.hαr_eq]; field_simp [(by linarith only [T.hr₁_gt] : T.r₁ ≠ 0)]
        linarith only [h1, h2, hδ'0]
      · push Not at hr0
        have hp1_pos : 0 < ‖p.1‖ := by linarith only [hr0, T.hr0_gt]
        have h1m_pos : 0 < 1 - ‖p.1‖ := by linarith only [hlt, T.hrmid_lt_r2, T.hr2_lt, hρeff0]
        have hRp_ge : 1 - ‖p.1‖ ≤ R_p p := by
          dsimp only [R_p]
          calc 1 - ‖p.1‖ = Real.sqrt ((1 - ‖p.1‖) ^ 2) := (Real.sqrt_sq h1m_pos.le).symm
            _ ≤ Real.sqrt ((1 - ‖p.1‖) ^ 2 + p.2.im ^ 2) := Real.sqrt_le_sqrt (by linarith only [sq_nonneg p.2.im])
        have hRp_le : R_p p ≤ (1 - ‖p.1‖) + |p.2.im| := by
          dsimp only [R_p]; rw [Real.sqrt_le_left (by linarith only [h1m_pos, abs_nonneg p.2.im])]
          nlinarith only [sq_abs p.2.im, abs_nonneg p.2.im, h1m_pos]
        have hgw_le1 : g_w p ≤ 1 := by
          dsimp only [g_w]
          have h1 : 1 ≤ R_p p / ρ_eff := (one_le_div hρeff0).mpr (by linarith only [hlt, T.hrmid_lt_r2, T.hr2_lt, hRp_ge])
          have h2 : 0 ≤ (R_p p / ρ_eff - 1) / Λ := div_nonneg (by linarith only [h1]) hΛ0.le
          linarith only [h2]
        have hgw_nn : 0 ≤ g_w p := by
          have hRp_ub : R_p p ≤ ρ_eff * (1 + Λ * ((1 + δ') / 2 + δ' / 32)) := by
            have h1 : 1 - ‖p.1‖ < 1 - T.r_0 := by linarith only [hr0]
            have h3 : (1 - T.r_0) + ρ_eff * Λ * δ' / 32 = ρ_eff * (1 + Λ * ((1 + δ') / 2 + δ' / 32)) := by
              rw [T.hr0_eq]; ring
            linarith only [hRp_le, h1, him1, h3]
          dsimp only [g_w]
          have h1 : R_p p / ρ_eff ≤ 1 + Λ * ((1 + δ') / 2 + δ' / 32) := (div_le_iff₀ hρeff0).mpr (by linarith only [hRp_ub])
          have h2 : (R_p p / ρ_eff - 1) / Λ ≤ (1 + δ') / 2 + δ' / 32 := (div_le_iff₀ hΛ0).mpr (by linarith only [h1])
          linarith only [h2, hδ'32]
        have hα_le1 : T.α_r * ‖p.1‖ ≤ 1 := by
          have h3 : T.α_r < 1 / 2 := by
            rw [T.hαr_eq, div_lt_iff₀ (by linarith only [T.hr₁_gt])]; linarith only [T.hr₁_gt, hδ0]
          have h4 : ‖p.1‖ < 1 := by linarith only [hlt, T.hrmid_lt_r2, T.hr2_lt, hρeff0]
          nlinarith only [T.hαr_pos, h3, hp1_pos, h4]
        have hnum_nn : 0 ≤ (1 - T.ψ_rad ‖p.1‖) * (T.α_r * ‖p.1‖) + T.ψ_rad ‖p.1‖ * g_w p :=
          add_nonneg (mul_nonneg (by linarith only [T.hψ_le1 ‖p.1‖]) (mul_nonneg T.hαr_pos.le hp1_pos.le))
            (mul_nonneg (T.hψ_nn ‖p.1‖) hgw_nn)
        have hnum_le1 : (1 - T.ψ_rad ‖p.1‖) * (T.α_r * ‖p.1‖) + T.ψ_rad ‖p.1‖ * g_w p ≤ 1 := by
          have h1 : (1 - T.ψ_rad ‖p.1‖) * (T.α_r * ‖p.1‖) ≤ (1 - T.ψ_rad ‖p.1‖) * 1 :=
            mul_le_mul_of_nonneg_left hα_le1 (by linarith only [T.hψ_le1 ‖p.1‖])
          have h2 : T.ψ_rad ‖p.1‖ * g_w p ≤ T.ψ_rad ‖p.1‖ * 1 :=
            mul_le_mul_of_nonneg_left hgw_le1 (T.hψ_nn ‖p.1‖)
          linarith only [h1, h2]
        rw [huQ_eq_pos p hp1_pos, norm_smul, Real.norm_of_nonneg (div_nonneg hnum_nn hp1_pos.le),
          T.hTWe_norm, LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hp1_pos.ne']
        exact hnum_le1
    · have hv0 : |(v_Q p) 0| < 1 / 2 := by
        simp only [v_Q, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / ρ_tor)]
        have h1 : 8 / ρ_tor * |p.2.re| ≤ 8 / ρ_tor * (ρ_tor / 32) := mul_le_mul_of_nonneg_left hre (by positivity)
        have h2 : 8 / ρ_tor * (ρ_tor / 32) = 1 / 4 := by field_simp [hρtor0.ne']; ring
        linarith only [h1, h2]
      have hden_ge : 1 - T.r_mid ≤ den_Q p.1 := by
        dsimp only [den_Q]; split_ifs
        · linarith only [T.hr₁_gt, T.hr₁_lt_ovl, T.hrovl_lt_mid]
        · have h1 := mul_le_mul_of_nonneg_right (hψd_le1 ‖p.1‖) (norm_nonneg p.1)
          linarith only [h1, hlt]
      have hden_p : 0 < den_Q p.1 := lt_of_lt_of_le T.h1m_rmid_pos hden_ge
      have hv1 : |(v_Q p) 1| < 1 / 2 := by
        simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have harc := harctan_abs_le (sgn_ch * p.2.im / den_Q p.1)
        have harg : |sgn_ch * p.2.im / den_Q p.1| ≤ 1 / 32 := by
          rw [abs_div, abs_mul, hsgn_ch_abs, one_mul, abs_of_pos hden_p, div_le_iff₀ hden_p]
          linarith only [him2, hden_ge]
        linarith only [harc, harg]
      have hsq : ‖v_Q p‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        have h0 : (v_Q p 0) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith only [hv0, abs_nonneg (v_Q p 0)]
        have h1 : (v_Q p 1) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1, abs_nonneg (v_Q p 1)]
        linarith only [h0, h1]
      nlinarith only [hsq, norm_nonneg (v_Q p)]
  exact ⟨⟨Q, T.h_core, T.r₁, T.r₁_ovl, T.r_mid, T.r₂, ε_im,
    T.hr₁_gt, T.hr₁_lt_ovl, T.hrovl_lt_mid, T.hrmid_lt_r2, T.hr2_lt, T.h1m_2ρ_lt_rmid, T.h1m_rmid_pos, hεim_pos,
    hQ_cd, hQ_bij, hQ_bij_open, hQ_zero_eq, T.hhcore_cd, T.hhcore_inj, T.hhcore_det_pos, T.hhcore_lt1, T.hhcore_surj,
    hQ_pinch_ovl, hQ_pinch_zero, hQ_box_in_handle⟩⟩

/-- Pure Euclidean box-clamping diffeomorphism `Φ_cl : Euc4 → complexTwoSpace` for `04A1C`. -/
private structure U04A1CBoxClampData (ρ_n : ℝ) where
  Φ_cl : Euc4 → complexTwoSpace
  Φ_cl_cd : ContDiff ℝ ∞ Φ_cl
  Φ_cl_box : ∀ z : Euc4, ‖(Φ_cl z).1‖ ≤ 1 + ρ_n ∧ ‖(Φ_cl z).2‖ ≤ 2 * ρ_n
  Φ_cl_eq : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ρ_n / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_n / 2 →
    Φ_cl z = complexTwoToEuc4CLE_A8.symm z
  Φ_cl_core : ∀ u : Euc2, ‖u‖ ≤ 1 → Φ_cl (euc2ProdToEuc4 (u, 0)) = (euc2ToComplex_A9 u, 0)
  Φ_cl_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ Φ_cl (handleToEuc4 p))
  Φ_cl_att_norm : ∀ p : attachingRegion, ‖(Φ_cl (handleToEuc4 p.1)).1‖ = 1
  Φ_cl_att_inj : ∀ p₁ p₂ : attachingRegion, Φ_cl (handleToEuc4 p₁.1) = Φ_cl (handleToEuc4 p₂.1) → p₁ = p₂

set_option maxHeartbeats 800000 in
private theorem u04A1C_build_boxClamp {ρ_n : ℝ} (hρn_pos : 0 < ρ_n) :
    Nonempty (U04A1CBoxClampData ρ_n) := by
  let radClamp (R₁ R₂ : ℝ) (x : Euc2) : Euc2 :=
    let t : ℝ := Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
    let denom : ℝ := Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2))
    denom⁻¹ • x
  have hrc_cd : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ContDiff ℝ ∞ (radClamp R₁ R₂) := by
    intro R₁ R₂ _ _
    have hden_pos : ∀ x : Euc2, 0 < 1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2) := fun x =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have ht_cd : ContDiff ℝ ∞ (fun x : Euc2 => Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))) :=
      Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
    have harg_cd : ContDiff ℝ ∞ (fun x : Euc2 =>
        1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2)) :=
      contDiff_const.add (ht_cd.mul (hnsq.div_const _))
    have hsq_cd : ContDiff ℝ ∞ (fun x : Euc2 =>
        Real.sqrt (1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2))) :=
      harg_cd.sqrt fun x => (hden_pos x).ne'
    exact (hsq_cd.inv fun x => (Real.sqrt_pos.mpr (hden_pos x)).ne').smul contDiff_id
  have hrc_eq : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ∀ x : Euc2, ‖x‖ ≤ R₁ → radClamp R₁ R₂ x = x := by
    intro R₁ R₂ hR1 hR12 x hx
    have hnp : (‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith)
    simp only [radClamp, Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul]
  have hrc_le : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ∀ x : Euc2, ‖radClamp R₁ R₂ x‖ ≤ R₂ := by
    intro R₁ R₂ hR1 hR12 x
    have hR2 : 0 < R₂ := lt_trans hR1 hR12
    set t := Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have harg_ge1 : 1 ≤ 1 + t * (‖x‖ ^ 2 / R₂ ^ 2) := by
      linarith [mul_nonneg ht0 (div_nonneg (sq_nonneg ‖x‖) (sq_nonneg R₂))]
    have hden_ge1 : 1 ≤ Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) := Real.sqrt_le_sqrt harg_ge1
    have hden_pos : 0 < Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) := by linarith
    change ‖(Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)))⁻¹ • x‖ ≤ R₂
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden_pos, inv_mul_eq_div, div_le_iff₀ hden_pos]
    by_cases hx : ‖x‖ ≤ R₂
    · nlinarith [norm_nonneg x]
    · push Not at hx
      have hge1 : 1 ≤ (‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) := (one_le_div (by nlinarith)).mpr (by nlinarith)
      have ht1 : t = 1 := Real.smoothTransition.one_of_one_le hge1
      rw [ht1, one_mul]
      have hsq : ‖x‖ ^ 2 ≤ (R₂ * Real.sqrt (1 + ‖x‖ ^ 2 / R₂ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hR2).ne']
        nlinarith [sq_nonneg R₂]
      nlinarith [norm_nonneg x, mul_nonneg hR2.le (Real.sqrt_nonneg (1 + ‖x‖ ^ 2 / R₂ ^ 2))]
  let cV : ℝ := 2 * ρ_n
  have hcV_pos : 0 < cV := by dsimp [cV]; linarith
  let clampV : Euc2 → Euc2 := fun v => cV • sub1E_clamp2D (cV⁻¹ • v)
  have hclV_cd : ContDiff ℝ ∞ clampV :=
    (sub1E_clamp2D_contDiff.comp (contDiff_id.const_smul cV⁻¹)).const_smul cV
  have hclV_lt : ∀ v : Euc2, ‖clampV v‖ < 2 * ρ_n := fun v => by
    dsimp only [clampV, cV]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [sub1E_clamp2D_norm_lt_one ((2 * ρ_n)⁻¹ • v)]
  have hclV_zero : clampV 0 = 0 := by simp [clampV, sub1E_clamp2D_zero]
  have hclV_eq : ∀ v : Euc2, ‖v‖ ≤ ρ_n / 2 → clampV v = v := fun v hv => by
    dsimp only [clampV]
    have hnorm : ‖cV⁻¹ • v‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcV_pos.le), inv_mul_le_iff₀ hcV_pos]
      dsimp [cV]; linarith
    rw [sub1E_clamp2D_eq_self hnorm, smul_smul, mul_inv_cancel₀ hcV_pos.ne', one_smul]
  have hclV_inj : Function.Injective clampV := fun v₁ v₂ hEq => by
    have h1 := smul_right_injective Euc2 hcV_pos.ne' hEq
    exact smul_right_injective Euc2 (inv_ne_zero hcV_pos.ne') (sub1E_clamp2D_inj h1)
  let Φ_cl : Euc4 → complexTwoSpace := fun z =>
    (euc2ToComplex_A9 (radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1),
     euc2ToComplex_A9 (clampV (euc4ToEuc2Prod z).2))
  have hΦcl_euc2Prod_symm : ∀ u v : Euc2,
      complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, v)) = (euc2ToComplex_A9 u, euc2ToComplex_A9 v) := by
    intro u v
    apply complexTwoToEuc4CLE_A8.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, complexTwoToEuc4CLE_A8_apply]
    have hinv : ∀ w : Euc2, complexToEuc2CLE_A8 (euc2ToComplex_A9 w) = w := fun w => by
      apply PiLp.ext; intro i; fin_cases i <;> simp [complexToEuc2CLE_A8, mkEuc2, euc2ToComplex_A9]
    rw [hinv, hinv]
  have hscaleV_bij : ∀ c : ℝ, c ≠ 0 → ∀ z : Euc4, Function.Bijective (fderiv ℝ (scaleV4D c) z) := by
    intro c hc z
    let L : Euc4 ≃L[ℝ] Euc4 :=
      { toFun := scaleV4D c
        invFun := scaleV4D c⁻¹
        map_add' := fun x y => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, mul_add]
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4] <;> ring
        left_inv := fun x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, inv_mul_cancel_left₀ hc]
        right_inv := fun x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, mul_inv_cancel_left₀ hc]
        continuous_toFun := (contDiff_scaleV4D c).continuous
        continuous_invFun := (contDiff_scaleV4D c⁻¹).continuous }
    change Function.Bijective (fderiv ℝ L.toContinuousLinearMap z)
    rw [L.toContinuousLinearMap.fderiv]; exact L.bijective
  refine ⟨⟨Φ_cl,
    (euc2ToComplex_A9.contDiff.comp ((hrc_cd (by linarith) (by linarith)).comp euc4FstCLM.contDiff)).prodMk
      (euc2ToComplex_A9.contDiff.comp (hclV_cd.comp euc4SndCLM.contDiff)),
    fun z => by simp only [Φ_cl, LinearIsometryEquiv.norm_map]; exact ⟨hrc_le (by linarith) (by linarith) _, (hclV_lt _).le⟩,
    fun z h1 h2 => by
      have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod z).1 :=
        hrc_eq (by linarith) (by linarith) _ h1
      simp only [Φ_cl, hrc1, hclV_eq _ h2]
      rw [← hΦcl_euc2Prod_symm, euc2ProdToEuc4_euc4ToEuc2Prod],
    fun u hu => by
      have hrc_u : radClamp (1 + ρ_n / 2) (1 + ρ_n) u = u := hrc_eq (by linarith) (by linarith) u (by linarith)
      simp only [Φ_cl, euc4ToEuc2Prod_euc2ProdToEuc4, hrc_u, hclV_zero, map_zero],
    fun p => by
      let Ψ_loc : Euc4 → complexTwoSpace := fun z =>
        complexTwoToEuc4CLE_A8.symm (scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ z)))
      have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 + ρ_n / 2 := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [mem_closedBall_zero_iff.mp p.1.2]
      have hev : Φ_cl =ᶠ[𝓝 (handleToEuc4 p)] Ψ_loc := by
        filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with z hz
        have h1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod z).1 :=
          hrc_eq (by linarith) (by linarith) _ hz.le
        dsimp only [Φ_cl, Ψ_loc]; rw [h1]
        have hsc : scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ z)) =
            euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, clampV (euc4ToEuc2Prod z).2) := by
          simp only [scaleV4D, sub1E_clamp4D_euc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4, clampV]
        rw [hsc, hΦcl_euc2Prod_symm]
      rw [hev.fderiv_eq]
      have hfd : fderiv ℝ Ψ_loc (handleToEuc4 p) =
          (complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap).comp
            ((fderiv ℝ (scaleV4D cV) (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p)))).comp
              ((fderiv ℝ sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p))).comp
                (fderiv ℝ (scaleV4D cV⁻¹) (handleToEuc4 p)))) := by
        have hd1 := ((contDiff_scaleV4D cV⁻¹).differentiable (by simp) (handleToEuc4 p)).hasFDerivAt
        have hd2 := (sub1E_clamp4D_contDiff.differentiable (by simp) (scaleV4D cV⁻¹ (handleToEuc4 p))).hasFDerivAt
        have hd3 := ((contDiff_scaleV4D cV).differentiable (by simp) (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p)))).hasFDerivAt
        have hd4 := complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap.hasFDerivAt
          (x := scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p))))
        exact (hd4.comp (handleToEuc4 p) (hd3.comp (handleToEuc4 p) (hd2.comp (handleToEuc4 p) hd1))).fderiv
      rw [hfd]
      exact complexTwoToEuc4CLE_A8.symm.bijective.comp ((hscaleV_bij cV hcV_pos.ne' _).comp
        ((sub1E_clamp4D_bij_fderiv _).comp (hscaleV_bij cV⁻¹ (inv_ne_zero hcV_pos.ne') _))),
    fun p => by
      have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p.1.1.1 = p.1.1.1 := hrc_eq (by linarith) (by linarith) _ (by linarith)
      simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hrc1, LinearIsometryEquiv.norm_map, hu1],
    fun p₁ p₂ hΦEq => by
      have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p₁.1.1.1 = p₁.1.1.1 :=
        hrc_eq (by linarith) (by linarith) _ (by linarith [mem_sphere_zero_iff_norm.mp p₁.2])
      have hrc2 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p₂.1.1.1 = p₂.1.1.1 :=
        hrc_eq (by linarith) (by linarith) _ (by linarith [mem_sphere_zero_iff_norm.mp p₂.2])
      have hfst : p₁.1.1.1 = p₂.1.1.1 := by
        have := congrArg Prod.fst hΦEq
        simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hrc1, hrc2] at this
        exact euc2ToComplex_A9.injective this
      have hsnd : p₁.1.2.1 = p₂.1.2.1 := by
        have := congrArg Prod.snd hΦEq
        simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this
        exact hclV_inj (euc2ToComplex_A9.injective this)
      exact Subtype.ext (Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd))⟩⟩

end EuclideanQHelpers

section ExactCollarGlue

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3600000 in
/-- **Exact OAI Stage-5 Outlet Collar Restoration (`p1bStep3_uniEng_thinStage5_cap_to_exactCollar`)**:
Glues an explicit closed-form `C^∞` inverse `Q_ext` onto ANY balanced, self-transverse, finite-DP,
triple-free `C_std` whose outer collar `{1 - δ / 4 ≤ ‖p.1‖}` matches
`Φ (r.chart (Prod.map (r.sites.torusInclusion p_site) id (p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor) ρ_tor sgn (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))))))`,
yielding `C_ex : CInfFramedDisc b_ex` satisfying ALL hypotheses of
`l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` (including exact collar germ
`(Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8)` and
**`discSelfInterSignSum orient C_ex = 0`**)! -/
theorem p1bStep3_uniEng_thinStage5_cap_to_exactCollar
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (r : FramedSurface) (p_site : ScaledDisk) (side : Bool)
    (g : FramedCircle)
    (hg_chart : g.chart = r.chart ∘ r.sites.outletChart p_site (if side then .second else .first) 1)
    {W_amb : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W_amb)
    (hΦ_bij : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W_amb)
    (hW_obs : Disjoint (Φ '' W_amb) K_obs)
    {ρ_tor ρ_tot sgn δ Λ : ℝ}
    (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtot0 : 0 < ρ_tot) (hρtot1 : ρ_tot ≤ 1)
    (hsgn : |sgn| = 1)
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    {b_std : FramedDiskBoundary M K_obs}
    (C_std : SmoothCap4D b_std)
    (hC_col : ∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
      C_std.disc.framing p =
        Φ (r.chart (Prod.map (r.sites.torusInclusion p_site) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn
            (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))))))))
    (hC_dp_open : ∀ u v : ClosedD2, u ≠ v → C_std.disc.core u = C_std.disc.core v →
      ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1)
    (hC_transv : ∀ u v : ClosedD2, u ≠ v → C_std.disc.core u = C_std.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C_std.disc) (discCoreMap4D C_std.disc) u.1 v.1)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_std.disc.core p.1 = C_std.disc.core p.2}.Finite)
    (hC_nt : ∀ u v w : ClosedD2, C_std.disc.core u = C_std.disc.core v →
      C_std.disc.core u = C_std.disc.core w → u = v ∨ u = w ∨ v = w)
    (hC_bal : discSelfInterSignSum orient C_std.disc = 0)
    (hg_ann_dif : DiffeoOn g.chart (closedUnitAnnulus (1 - 2 * (ρ_tot * ρ_tor)) ×ˢ ({(0 : ℂ)} : Set ℂ)))
    (hg_ann_W : g.chart '' (closedUnitAnnulus (1 - 2 * (ρ_tot * ρ_tor)) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_amb)
    (hC_disj_outer : Disjoint (C_std.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
      (Φ '' (g.chart '' ({z : ℂ | 1 - ρ_tot * ρ_tor ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    {Ω_int : Set M}
    (hC_in_Ω : C_std.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Ω_int)
    (hg_in_Ω : Φ '' (g.chart '' ({z : ℂ | 1 - ρ_tot * ρ_tor ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ Ω_int) :
    ∃ (b_ex : FramedDiskBoundary M K_obs) (C_ex : CInfFramedDisc b_ex),
      (Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ u ∈ ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_ex.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_ex.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C_ex u = discCoreMap4D C_ex v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C_ex = 0 ∧
      (∀ u : Euc2, ‖u‖ < 1 → C_ex.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int) ∧
      Set.range C_ex.core ⊆ Set.range C_std.disc.core ∪
        Φ '' (g.chart '' (closedUnitAnnulus (1 - ρ_tot * ρ_tor) ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  classical
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  obtain ⟨D⟩ := u04A1C_build_Q_inverse hρtor0 hρtor_le hρtot0 hρtot1 hsgn hδ0 hδ8 hΛ0 hΛ2 side
  let ρ_eff : ℝ := ρ_tot * ρ_tor
  let δ' : ℝ := δ / 4
  have hρeff0 : 0 < ρ_eff := mul_pos hρtot0 hρtor0
  have hδ'0 : 0 < δ' := by dsimp [δ']; positivity
  let U_Q : Set complexTwoSpace := {p : complexTwoSpace | ‖p.1‖ < 1 - ρ_eff / 2}
  have hUQ_open : IsOpen U_Q := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  let U_ovl : Set complexTwoSpace :=
    {p : complexTwoSpace | D.r₁_ovl < ‖p.1‖ ∧ ‖p.1‖ < D.r₂ ∧ |p.2.re| < ρ_tor / 16 ∧ |p.2.im| < D.ε_im}
  have hUovl_o : IsOpen U_ovl :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp (Complex.reCLM.continuous.comp continuous_snd)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (Complex.imCLM.continuous.comp continuous_snd)) continuous_const)))
  have houtlet_chart_eq : ∀ q : complexTwoSpace,
      r.sites.outletChart p_site (if side then .second else .first) 1 q =
        Prod.map (r.sites.torusInclusion p_site) id ((if side then TorusFactor.second else TorusFactor.first).outletCoordinates q) := by
    intro q
    simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal, Pi.one_apply, planeRotation]
    change Prod.map (r.sites.torusInclusion p_site) id
      ((if side then TorusFactor.second else TorusFactor.first).outletCoordinates (q.1, (1 : ℂ) * q.2)) = _
    simp
  have hAgree_ovl : ∀ p ∈ U_ovl, C_std.disc.extMap (D.Q p) = Φ (g.chart p) := by
    intro p ⟨hlo, hhi, hre, him⟩
    obtain ⟨hu_ge, hu_le, hv_le, hpinch⟩ := D.Q_pinch_ovl p hlo hhi hre him
    let q : StandardHandle :=
      (⟨(euc4ToEuc2Prod (D.Q p)).1, mem_closedBall_zero_iff.mpr hu_le⟩,
       ⟨(euc4ToEuc2Prod (D.Q p)).2, mem_closedBall_zero_iff.mpr hv_le⟩)
    have hq_eq : handleToEuc4 q = D.Q p := euc2ProdToEuc4_euc4ToEuc2Prod (D.Q p)
    rw [← hq_eq, C_std.disc.extMap_eq q, hC_col q hu_ge, hq_eq, hpinch, ← houtlet_chart_eq,
      ← Function.comp_apply (f := r.chart), ← hg_chart]
  have hAgree_zero : ∀ z : ℂ, D.r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 - ρ_eff →
      C_std.disc.extMap (D.Q (z, 0)) = Φ (g.chart (z, 0)) := by
    intro z hlo hhi
    obtain ⟨hu_ge, hu_le, hv_le, hpinch⟩ := D.Q_pinch_zero z hlo hhi
    let q : StandardHandle :=
      (⟨(euc4ToEuc2Prod (D.Q (z, 0))).1, mem_closedBall_zero_iff.mpr hu_le⟩,
       ⟨(euc4ToEuc2Prod (D.Q (z, 0))).2, mem_closedBall_zero_iff.mpr hv_le⟩)
    have hq_eq : handleToEuc4 q = D.Q (z, 0) := euc2ProdToEuc4_euc4ToEuc2Prod (D.Q (z, 0))
    rw [← hq_eq, C_std.disc.extMap_eq q, hC_col q hu_ge, hq_eq, hpinch, ← houtlet_chart_eq,
      ← Function.comp_apply (f := r.chart), ← hg_chart]
  let F_c : complexTwoSpace → M := fun p =>
    if ‖p.1‖ < D.r_mid then C_std.disc.extMap (D.Q p) else Φ (g.chart p)
  let K_out_c : Set complexTwoSpace := closedUnitAnnulus (1 - 2 * ρ_eff) ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKout_cpt : IsCompact K_out_c :=
    (isCompact_closedUnitDisk.of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedUnitDisk_iff.mpr h.2).prod isCompact_singleton
  obtain ⟨O_g, hOg_open, hKout_Og, hOg_diffeo⟩ := hg_ann_dif.extends_to_open hKout_cpt
  let O_gW : Set complexTwoSpace := O_g ∩ g.chart ⁻¹' W_amb
  have hOgW_open : IsOpen O_gW := hOg_diffeo.cont.isOpen_inter_preimage hOg_open hWo
  have hKout_OgW : K_out_c ⊆ O_gW := fun p hp => ⟨hKout_Og hp, hg_ann_W ⟨p, hp, rfl⟩⟩
  obtain ⟨U_Cbij, hUCbij_o, hUCbij_sub, hUCbij⟩ := C_std.exists_open_bij_nhds
  let U_Qbij : Set complexTwoSpace := {p : complexTwoSpace | ‖p.1‖ < 1 - ρ_eff / 2 ∧ Function.Bijective (fderiv ℝ D.Q p)}
  have hQ_UC : IsOpen (U_Q ∩ D.Q ⁻¹' U_Cbij) := D.Q_cd.continuousOn.isOpen_inter_preimage hUQ_open hUCbij_o
  let U_in_c : Set complexTwoSpace := U_Qbij ∩ (U_Q ∩ D.Q ⁻¹' U_Cbij) ∩ {p : complexTwoSpace | ‖p.1‖ < D.r₂}
  have hUin_c_o : IsOpen U_in_c :=
    (D.Q_bij_open.inter hQ_UC).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  let U_out_c : Set complexTwoSpace :=
    O_gW ∩ {p : complexTwoSpace | 1 - 2 * ρ_eff < ‖p.1‖} ∩
      (U_ovl ∪ {p : complexTwoSpace | D.r_mid < ‖p.1‖})
  let U_tot : Set complexTwoSpace :=
    (U_in_c ∩ {p : complexTwoSpace | ‖p.1‖ < D.r_mid}) ∪ U_out_c
  have hUout_c_o : IsOpen U_out_c :=
    (hOgW_open.inter (isOpen_lt continuous_const (continuous_norm.comp continuous_fst))).inter
      (hUovl_o.union (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)))
  have hUtot_o : IsOpen U_tot :=
    (hUin_c_o.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).union hUout_c_o
  have hFc_out_eq : ∀ p ∈ U_out_c, F_c p = Φ (g.chart p) := fun p hp => by
    dsimp only [F_c]; split_ifs with hlt
    · exact hAgree_ovl p (hp.2.resolve_right fun h => by linarith only [hlt, show D.r_mid < ‖p.1‖ from h])
    · rfl
  have hFc_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ F_c U_tot := by
    intro p hp
    rcases hp with hpi | hpo
    · have hmd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (C_std.disc.extMap ∘ D.Q) p :=
        C_std.disc.contMDiff_extMap.contMDiffAt.comp p (D.Q_cd.contDiffAt (hUQ_open.mem_nhds hpi.1.1.1.1)).contMDiffAt
      exact (hmd.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hpi.2) fun q hq => by
          dsimp only [F_c]; split_ifs; rfl; exact absurd hq ‹_›)).contMDiffWithinAt
    · have hmd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ g.chart) p :=
        (hΦ_cd.contMDiffAt (hWo.mem_nhds hpo.1.1.2)).comp p (hOg_diffeo.localDiffeoAt p hpo.1.1.1).smoothAt.contDiffAt.contMDiffAt
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_c_o.mem_nhds hpo) hFc_out_eq)).contMDiffWithinAt
  have hFc_bij : ∀ p ∈ U_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_c p) ∘ F_c) p) := by
    intro p hp
    rcases hp with hpi | hpo
    · have hpi_eq : F_c p = C_std.disc.extMap (D.Q p) := by
        dsimp only [F_c]; split_ifs; rfl; exact absurd hpi.2 ‹_›
      have hev : (chartAt Euc4 (F_c p) ∘ F_c) =ᶠ[𝓝 p]
          ((chartAt Euc4 (C_std.disc.extMap (D.Q p)) ∘ C_std.disc.extMap) ∘ D.Q) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hpi.2] with q hq
        have hq_eq : F_c q = C_std.disc.extMap (D.Q q) := by
          dsimp only [F_c]; split_ifs; rfl; exact absurd hq ‹_›
        simp only [Function.comp_def, hpi_eq, hq_eq]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (C_std.disc.extMap (D.Q p)) ∘ C_std.disc.extMap) (D.Q p) :=
        contMDiffAt_iff_contDiffAt.mp <|
          (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C_std.disc.contMDiff_extMap.contMDiffAt
      rw [hev.fderiv_eq, fderiv_comp p (hcd1.differentiableAt (by simp))
        ((D.Q_cd.contDiffAt (hUQ_open.mem_nhds hpi.1.1.1.1)).differentiableAt (by simp))]
      exact (hUCbij (D.Q p) hpi.1.1.2.2).comp hpi.1.1.1.2
    · have hev : (chartAt Euc4 (F_c p) ∘ F_c) =ᶠ[𝓝 p] ((chartAt Euc4 (Φ (g.chart p)) ∘ Φ) ∘ g.chart) := by
        filter_upwards [hUout_c_o.mem_nhds hpo] with q hq
        simp only [Function.comp_def, hFc_out_eq q hq, hFc_out_eq p hpo]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ (g.chart p)) ∘ Φ) (g.chart p) :=
        contMDiffAt_iff_contDiffAt.mp <|
          (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_cd.contMDiffAt (hWo.mem_nhds hpo.1.1.2))
      have hld := hOg_diffeo.localDiffeoAt p hpo.1.1.1
      have hld_bij : Function.Bijective (fderiv ℝ g.chart p) := by
        rw [← differential_eq_fderiv]; exact hld.iso.bijective
      rw [hev.fderiv_eq, fderiv_comp p (hcd1.differentiableAt (by simp))
        (hld.smoothAt.contDiffAt.differentiableAt (by simp))]
      exact (hΦ_bij (g.chart p) hpo.1.1.2).comp hld_bij
  have hZero_sub_Utot : zeroSlice closedUnitDisk ⊆ U_tot := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    by_cases hlt : ‖z‖ < D.r_mid
    · left
      have hu_lt : ‖euc2ToComplex_A9.symm z‖ < 1 - ρ_eff := by
        rw [LinearIsometryEquiv.norm_map]; linarith only [hlt, D.hrmid_lt_r2, D.hr2_lt]
      have hQ_eq : D.Q (z, 0) = euc2ProdToEuc4 (D.h_core (euc2ToComplex_A9.symm z), 0) := by
        have := D.Q_zero_eq (euc2ToComplex_A9.symm z) (by rw [LinearIsometryEquiv.norm_map]; exact hz1)
        rwa [LinearIsometryEquiv.apply_symm_apply] at this
      have hQ_mem : D.Q (z, 0) ∈ U_Cbij := by
        rw [hQ_eq]; apply hUCbij_sub
        exact ⟨(⟨D.h_core (euc2ToComplex_A9.symm z), mem_closedBall_zero_iff.mpr (D.h_core_lt1 _ hu_lt).le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
      have hlt_UQ : ‖z‖ < 1 - ρ_eff / 2 := by linarith only [hlt, D.hrmid_lt_r2, D.hr2_lt, hρeff0]
      exact ⟨⟨⟨⟨hlt_UQ, D.Q_bij z hlt_UQ⟩, ⟨hlt_UQ, hQ_mem⟩⟩, by change ‖z‖ < D.r₂; linarith only [hlt, D.hrmid_lt_r2]⟩, hlt⟩
    · push Not at hlt; right
      have h12 : 1 - 2 * ρ_eff < ‖z‖ := lt_of_lt_of_le D.h1m_2ρ_lt_rmid hlt
      have hmem_K : (z, (0 : ℂ)) ∈ K_out_c := ⟨⟨h12.le, hz1⟩, rfl⟩
      refine ⟨⟨hKout_OgW hmem_K, h12⟩, ?_⟩
      by_cases hgt : D.r_mid < ‖z‖
      · exact Or.inr hgt
      · left; exact ⟨by change D.r₁_ovl < ‖z‖; linarith only [D.hrovl_lt_mid, hlt],
          by change ‖z‖ < D.r₂; linarith only [D.hrmid_lt_r2, hgt],
          by simp [hρtor0], by simp [D.hεim_pos]⟩
  have hAtt_sub_Uout : attachingCircle ⊆ U_out_c := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hzw; subst hw0
    refine ⟨⟨hKout_OgW ⟨⟨by linarith only [hρeff0, hz1], hz1.le⟩, rfl⟩,
      by change 1 - 2 * ρ_eff < ‖z‖; linarith only [hρeff0, hz1]⟩,
      Or.inr (by change D.r_mid < ‖z‖; linarith only [D.hrmid_lt_r2, D.hr2_lt, hρeff0, hz1])⟩
  have hK0_cpt : IsCompact (zeroSlice closedUnitDisk) := isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨δ_U, hδU_pos, hδU_thick⟩ := hK0_cpt.exists_thickening_subset_open hUtot_o hZero_sub_Utot
  let ρ_n : ℝ := min (δ_U / 4) (min (ρ_eff * Λ * δ' / 64) (min (ρ_tor / 64) ((1 - D.r_mid) / 64)))
  have hρn_pos : 0 < ρ_n :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (div_pos D.h1m_rmid_pos (by norm_num))))
  have hρn_δ : ρ_n ≤ δ_U / 4 := min_le_left _ _
  have hρn_im : ρ_n ≤ ρ_eff * Λ * δ' / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hρn_re : ρ_n ≤ ρ_tor / 64 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρn_mid : ρ_n ≤ (1 - D.r_mid) / 64 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hBox_in_Utot : ∀ p : complexTwoSpace, ‖p.1‖ ≤ 1 + ρ_n → ‖p.2‖ ≤ 2 * ρ_n → p ∈ U_tot := by
    intro p hz hw
    apply hδU_thick; rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖p.1‖ ≤ 1
    · refine ⟨(p.1, 0), ⟨mem_closedUnitDisk_iff.mpr hz1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
      linarith only [hw, hρn_δ, hδU_pos]
    · push Not at hz1
      have hp1_pos : 0 < ‖p.1‖ := by linarith only [hz1]
      let z1 : ℂ := (‖p.1‖⁻¹ : ℝ) • p.1
      have hz1_norm : ‖z1‖ = 1 := by
        dsimp [z1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp1_pos, inv_mul_cancel₀ hp1_pos.ne']
      refine ⟨(z1, 0), ⟨mem_closedUnitDisk_iff.mpr hz1_norm.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_zero_right]
      have hd1 : dist p.1 z1 < δ_U := by
        rw [dist_eq_norm, show p.1 - z1 = ((1 - ‖p.1‖⁻¹ : ℝ) : ℂ) * p.1 by dsimp [z1]; push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hp1_pos.ne']
        linarith only [hz, hρn_δ, hδU_pos]
      exact max_lt hd1 (by linarith only [hw, hρn_δ, hδU_pos])
  have hBox_not_K : ∀ p : complexTwoSpace, ‖p.1‖ ≤ 1 + ρ_n → ‖p.2‖ ≤ 2 * ρ_n → F_c p ∉ K_obs := by
    intro p hz hw
    by_cases hlt : ‖p.1‖ < D.r_mid
    · dsimp only [F_c]; rw [ite_eq_left hlt]
      have him : |p.2.im| ≤ 2 * ρ_n := (Complex.abs_im_le_norm p.2).trans hw
      have hre : |p.2.re| ≤ 2 * ρ_n := (Complex.abs_re_le_norm p.2).trans hw
      obtain ⟨hu_le1, hv_le1⟩ := D.Q_box_in_handle p hlt (by linarith only [hre, hρn_re])
        (by dsimp only [ρ_eff, δ'] at hρn_im; linarith only [him, hρn_im]) (by linarith only [him, hρn_mid])
      let q : StandardHandle :=
        (⟨(euc4ToEuc2Prod (D.Q p)).1, mem_closedBall_zero_iff.mpr hu_le1⟩,
         ⟨(euc4ToEuc2Prod (D.Q p)).2, mem_closedBall_zero_iff.mpr hv_le1⟩)
      have hq_eq : handleToEuc4 q = D.Q p := euc2ProdToEuc4_euc4ToEuc2Prod (D.Q p)
      exact Set.disjoint_left.mp C_std.disc.disjoint_K ⟨q, (hq_eq ▸ C_std.disc.extMap_eq q).symm⟩
    · push Not at hlt
      dsimp only [F_c]; rw [ite_eq_right (not_lt.mpr hlt)]
      rcases hBox_in_Utot p hz hw with hpi | hpo
      · exact absurd hpi.2 (not_lt.mpr hlt)
      · exact Set.disjoint_left.mp hW_obs ⟨g.chart p, hpo.1.1.2, rfl⟩
  obtain ⟨B⟩ := u04A1C_build_boxClamp hρn_pos
  let E_ex : Euc4 → M := F_c ∘ B.Φ_cl
  have hEex_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_ex := fun z =>
    (hFc_cd.contMDiffAt (hUtot_o.mem_nhds (hBox_in_Utot _ (B.Φ_cl_box z).1 (B.Φ_cl_box z).2))).comp z
      B.Φ_cl_cd.contMDiff.contMDiffAt
  have hEex_not_K : ∀ z : Euc4, E_ex z ∉ K_obs := fun z => hBox_not_K _ (B.Φ_cl_box z).1 (B.Φ_cl_box z).2
  have hEex_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_ex (handleToEuc4 p)) ∘ E_ex) (handleToEuc4 p)) := by
    intro p
    have hp_Utot : B.Φ_cl (handleToEuc4 p) ∈ U_tot := hBox_in_Utot _ (B.Φ_cl_box _).1 (B.Φ_cl_box _).2
    have hcd_fc : ContDiffAt ℝ ∞ (chartAt Euc4 (F_c (B.Φ_cl (handleToEuc4 p))) ∘ F_c) (B.Φ_cl (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFc_cd.contMDiffAt (hUtot_o.mem_nhds hp_Utot))
    have hcomp : (chartAt Euc4 (E_ex (handleToEuc4 p)) ∘ E_ex) =
        (chartAt Euc4 (F_c (B.Φ_cl (handleToEuc4 p))) ∘ F_c) ∘ B.Φ_cl := rfl
    rw [hcomp, fderiv_comp _ (hcd_fc.differentiableAt (by simp)) (B.Φ_cl_cd.differentiable (by simp) _)]
    exact (hFc_bij _ hp_Utot).comp (B.Φ_cl_bij p)
  have hEex_collar : (Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (E_ex ∘ complexTwoToEuc4CLE_A8) := by
    let V_col : Set complexTwoSpace :=
      U_out_c ∩ {p : complexTwoSpace | ‖p.1‖ < 1 + ρ_n / 2} ∩ {p : complexTwoSpace | ‖p.2‖ < ρ_n / 2}
    have hVcol_o : IsOpen V_col :=
      (hUout_c_o.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hAtt_Vcol : attachingCircle ⊆ V_col := fun p hp => by
      obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hp
      exact ⟨⟨hAtt_sub_Uout hp, by change ‖p.1‖ < _; linarith only [hz1, hρn_pos]⟩,
        by change ‖p.2‖ < _; rw [hw0, norm_zero]; positivity⟩
    refine Filter.eventually_of_mem (hVcol_o.mem_nhdsSet.mpr hAtt_Vcol) fun p hp => ?_
    change Φ (g.chart p) = F_c (B.Φ_cl (complexTwoToEuc4CLE_A8 p))
    have h1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ ≤ 1 + ρ_n / 2 := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      exact (show ‖p.1‖ < 1 + ρ_n / 2 from hp.1.2).le
    have h2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).2‖ ≤ ρ_n / 2 := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      exact (show ‖p.2‖ < ρ_n / 2 from hp.2).le
    rw [B.Φ_cl_eq _ h1 h2, ContinuousLinearEquiv.symm_apply_apply, hFc_out_eq p hp.1.1]
  have hb_att_in_Uout : ∀ p : attachingRegion, B.Φ_cl (handleToEuc4 p.1) ∈ U_out_c := by
    intro p
    have hp_norm1 : ‖(B.Φ_cl (handleToEuc4 p.1)).1‖ = 1 := B.Φ_cl_att_norm p
    rcases hBox_in_Utot _ (B.Φ_cl_box (handleToEuc4 p.1)).1 (B.Φ_cl_box (handleToEuc4 p.1)).2 with hpi | hpo
    · exfalso; have hlt : ‖(B.Φ_cl (handleToEuc4 p.1)).1‖ < D.r_mid := hpi.2
      linarith only [hp_norm1, hlt, D.hrmid_lt_r2, D.hr2_lt, hρeff0]
    · exact hpo
  have hb_inj : Function.Injective (fun p : attachingRegion => E_ex (handleToEuc4 p.1)) := by
    intro p₁ p₂ hEq
    have h1 := hb_att_in_Uout p₁; have h2 := hb_att_in_Uout p₂
    have hEq' : Φ (g.chart (B.Φ_cl (handleToEuc4 p₁.1))) = Φ (g.chart (B.Φ_cl (handleToEuc4 p₂.1))) := by
      simpa only [E_ex, Function.comp_def, hFc_out_eq _ h1, hFc_out_eq _ h2] using hEq
    exact B.Φ_cl_att_inj p₁ p₂ (hOg_diffeo.injOn h1.1.1.1 h2.1.1.1 (hΦ_inj h1.1.1.2 h2.1.1.2 hEq'))
  let b_ex : FramedDiskBoundary M K_obs :=
    { map := fun p : attachingRegion => E_ex (handleToEuc4 p.1)
      isEmbedding := (hEex_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hb_inj |>.isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ => by subst hp; exact hEex_not_K _ }
  let C_ex : CInfFramedDisc b_ex :=
    cinfFramedDisc_of_global_smooth_l4 b_ex E_ex hEex_cd (fun _ => rfl)
      (Set.disjoint_left.mpr fun _ ⟨z, _, hz⟩ => by subst hz; exact hEex_not_K z) hEex_bij
  have hCore_Fc : ∀ u : Euc2, ‖u‖ ≤ 1 → discCoreMap4D C_ex u = F_c (euc2ToComplex_A9 u, 0) := fun u hu => by
    change F_c (B.Φ_cl (euc2ProdToEuc4 (u, 0))) = F_c (euc2ToComplex_A9 u, 0)
    rw [B.Φ_cl_core u hu]
  have hCore_in : ∀ u : Euc2, ‖u‖ < 1 - ρ_eff →
      discCoreMap4D C_ex u = discCoreMap4D C_std.disc (D.h_core u) := by
    intro u hu
    rw [hCore_Fc u (by linarith only [hu, hρeff0])]
    by_cases hlt : ‖u‖ < D.r_mid
    · dsimp only [F_c]; rw [LinearIsometryEquiv.norm_map, ite_eq_left hlt,
        D.Q_zero_eq u (by linarith only [hu, hρeff0])]; rfl
    · push Not at hlt
      dsimp only [F_c]; rw [LinearIsometryEquiv.norm_map, ite_eq_right (not_lt.mpr hlt)]
      rw [← hAgree_zero (euc2ToComplex_A9 u)
        (by rw [LinearIsometryEquiv.norm_map]; linarith only [hlt, D.hr₁_lt_ovl, D.hrovl_lt_mid])
        (by rw [LinearIsometryEquiv.norm_map]; exact hu.le),
        D.Q_zero_eq u (by linarith only [hu, hρeff0])]; rfl
  have hCore_out : ∀ u : Euc2, 1 - ρ_eff ≤ ‖u‖ → ‖u‖ ≤ 1 →
      discCoreMap4D C_ex u = Φ (g.chart (euc2ToComplex_A9 u, 0)) := by
    intro u hlo hhi
    rw [hCore_Fc u hhi]; dsimp only [F_c]
    rw [LinearIsometryEquiv.norm_map, ite_eq_right (by linarith only [hlo, D.hrmid_lt_r2, D.hr2_lt] : ¬ ‖u‖ < D.r_mid)]
  have hDP_in : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 - ρ_eff ∧ ‖v‖ < 1 - ρ_eff := by
    intro u hu v hv huv hEq
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    by_cases hu_in : ‖u‖ < 1 - ρ_eff
    · refine ⟨hu_in, ?_⟩
      by_contra hv_ge; push Not at hv_ge
      rw [hCore_in u hu_in, hCore_out v hv_ge hv1] at hEq
      have hmemL : discCoreMap4D C_std.disc (D.h_core u) ∈ C_std.disc.core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} :=
        ⟨⟨D.h_core u, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hu_in).le⟩, mem_ball_zero_iff.mpr (D.h_core_lt1 u hu_in),
          (discCoreMap4D_eq_core C_std.disc _).symm⟩
      have hmemR : Φ (g.chart (euc2ToComplex_A9 v, 0)) ∈
          Φ '' (g.chart '' ({z : ℂ | 1 - ρ_eff ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
        ⟨g.chart (euc2ToComplex_A9 v, 0), ⟨(euc2ToComplex_A9 v, 0),
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; exact hv_ge, by rw [LinearIsometryEquiv.norm_map]; exact hv1⟩, rfl⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hC_disj_outer hmemL (hEq ▸ hmemR)
    · push Not at hu_in; exfalso
      by_cases hv_in : ‖v‖ < 1 - ρ_eff
      · rw [hCore_out u hu_in hu1, hCore_in v hv_in] at hEq
        have hmemL : discCoreMap4D C_std.disc (D.h_core v) ∈ C_std.disc.core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} :=
          ⟨⟨D.h_core v, mem_closedBall_zero_iff.mpr (D.h_core_lt1 v hv_in).le⟩, mem_ball_zero_iff.mpr (D.h_core_lt1 v hv_in),
            (discCoreMap4D_eq_core C_std.disc _).symm⟩
        have hmemR : Φ (g.chart (euc2ToComplex_A9 u, 0)) ∈
            Φ '' (g.chart '' ({z : ℂ | 1 - ρ_eff ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
          ⟨g.chart (euc2ToComplex_A9 u, 0), ⟨(euc2ToComplex_A9 u, 0),
            ⟨⟨by rw [LinearIsometryEquiv.norm_map]; exact hu_in, by rw [LinearIsometryEquiv.norm_map]; exact hu1⟩, rfl⟩, rfl⟩, rfl⟩
        exact Set.disjoint_left.mp hC_disj_outer hmemL (hEq.symm ▸ hmemR)
      · push Not at hv_in
        rw [hCore_out u hu_in hu1, hCore_out v hv_in hv1] at hEq
        have hm1 : (euc2ToComplex_A9 u, (0 : ℂ)) ∈ K_out_c :=
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; linarith only [hu_in, hρeff0], by rw [LinearIsometryEquiv.norm_map]; exact hu1⟩, rfl⟩
        have hm2 : (euc2ToComplex_A9 v, (0 : ℂ)) ∈ K_out_c :=
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; linarith only [hv_in, hρeff0], by rw [LinearIsometryEquiv.norm_map]; exact hv1⟩, rfl⟩
        have hgEq := hΦ_inj (hKout_OgW hm1).2 (hKout_OgW hm2).2 hEq
        have hpEq := hOg_diffeo.injOn (hKout_OgW hm1).1 (hKout_OgW hm2).1 hgEq
        exact huv (euc2ToComplex_A9.injective (congrArg Prod.fst hpEq))
  have hSign_eq : ∀ u v : Euc2, ‖u‖ < 1 - ρ_eff → ‖v‖ < 1 - ρ_eff →
      discCoreMap4D C_ex u = discCoreMap4D C_ex v →
      manifoldTransverseSign4D orient (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v =
        manifoldTransverseSign4D orient (discCoreMap4D C_std.disc) (discCoreMap4D C_std.disc) (D.h_core u) (D.h_core v) := by
    intro u v hu hv hEq
    have hev_u : discCoreMap4D C_ex =ᶠ[𝓝 u] (discCoreMap4D C_std.disc ∘ D.h_core) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hu) fun w hw => hCore_in w hw
    have hev_v : discCoreMap4D C_ex =ᶠ[𝓝 v] (discCoreMap4D C_std.disc ∘ D.h_core) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hv) fun w hw => hCore_in w hw
    rw [manifoldTransverseSign4D_congr_nhds orient hev_u hev_v]
    have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_std.disc) :=
      C_std.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_std.disc (D.h_core u)) ∘ discCoreMap4D C_std.disc) (D.h_core u) :=
      (contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          hcore_cd.contMDiffAt).differentiableAt (by simp)
    have hEq_bal : discCoreMap4D C_std.disc (D.h_core u) = discCoreMap4D C_std.disc (D.h_core v) := by
      rw [← hCore_in u hu, ← hCore_in v hv]; exact hEq
    have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_std.disc (D.h_core u)) ∘ discCoreMap4D C_std.disc) (D.h_core v) := by
      rw [hEq_bal]
      exact (contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          hcore_cd.contMDiffAt).differentiableAt (by simp)
    have hdet_u := D.h_core_det_pos u
    have hdet_v := D.h_core_det_pos v
    rw [manifoldTransverseSign4D_comp_diffeo_left orient hα_diff (D.h_core_cd.differentiable (by simp) u) hdet_u.ne',
      ite_eq_left hdet_u, one_mul,
      manifoldTransverseSign4D_comp_diffeo_right orient hβ_diff (D.h_core_cd.differentiable (by simp) v) hdet_v.ne',
      ite_eq_left hdet_v, one_mul]
  have hDP_fin_bal : (orderedDPSet4D (discCoreMap4D C_std.disc)).Finite := by
    refine (hC_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hb, hab, hEq⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h => hab (congrArg Subtype.val h),
      by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
  have hDP_fin_ex : (orderedDPSet4D (discCoreMap4D C_ex)).Finite := by
    have hinj2 : Function.Injective (fun p : Euc2 × Euc2 => (D.h_core p.1, D.h_core p.2)) :=
      fun p₁ p₂ hEq => Prod.ext (D.h_core_inj (congrArg Prod.fst hEq)) (D.h_core_inj (congrArg Prod.snd hEq))
    refine hDP_fin_bal.preimage hinj2.injOn |>.subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    obtain ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq
    refine ⟨mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hur).le,
      mem_closedBall_zero_iff.mpr (D.h_core_lt1 v hvr).le,
      fun h => huv (D.h_core_inj h), ?_⟩
    rw [← hCore_in u hur, ← hCore_in v hvr]; exact hEq
  have hSum_zero : discSelfInterSignSum orient C_ex = 0 := by
    rw [← hC_bal]
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x => C_ex.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_ex from rfl,
      show (fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_std.disc from rfl]
    simp only [hDP_fin_ex, hDP_fin_bal, ↓reduceDIte]; congr 1
    refine Finset.sum_bij (fun p _ => (D.h_core p.1, D.h_core p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_ex.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 hu p.2 hv huv hEq
      exact hDP_fin_bal.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (D.h_core_lt1 p.1 hur).le,
        mem_closedBall_zero_iff.mpr (D.h_core_lt1 p.2 hvr).le,
        fun h => huv (D.h_core_inj h),
        by rw [← hCore_in p.1 hur, ← hCore_in p.2 hvr]; exact hEq⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (D.h_core_inj (congrArg Prod.fst hEq)) (D.h_core_inj (congrArg Prod.snd hEq))
    · intro q hq
      obtain ⟨ha, hb, hab, hEq⟩ := hDP_fin_bal.mem_toFinset.mp hq
      have hopen := hC_dp_open ⟨q.1, ha⟩ ⟨q.2, hb⟩ (fun h => hab (congrArg Subtype.val h))
        (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)
      obtain ⟨u, hur, huEq⟩ := D.h_core_surj q.1 (mem_ball_zero_iff.mpr hopen.1)
      obtain ⟨v, hvr, hvEq⟩ := D.h_core_surj q.2 (mem_ball_zero_iff.mpr hopen.2)
      refine ⟨(u, v), hDP_fin_ex.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith only [hur, hρeff0]),
        mem_closedBall_zero_iff.mpr (by linarith only [hvr, hρeff0]),
        fun h => hab (by have huv : u = v := h; rw [← huEq, ← hvEq, huv]), ?_⟩, Prod.ext huEq hvEq⟩
      rw [hCore_in u hur, hCore_in v hvr, huEq, hvEq]; exact hEq
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_ex.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 hu p.2 hv huv hEq
      exact hSign_eq p.1 p.2 hur hvr hEq
  refine ⟨b_ex, C_ex, hEex_collar,
    fun u hu => hEex_bij (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    fun u hu v hv huv hEq => let ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq; ⟨by linarith only [hur, hρeff0], by linarith only [hvr, hρeff0]⟩,
    fun u hu v hv huv hEq => ?_,
    fun u hu v hv w hw h12 h13 => ?_,
    hSum_zero, ?_, ?_⟩
  · obtain ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq
    have hEq_bal : discCoreMap4D C_std.disc (D.h_core u) = discCoreMap4D C_std.disc (D.h_core v) := by
      rw [← hCore_in u hur, ← hCore_in v hvr]; exact hEq
    have htr_bal := hC_transv ⟨D.h_core u, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hur).le⟩
      ⟨D.h_core v, mem_closedBall_zero_iff.mpr (D.h_core_lt1 v hvr).le⟩
      (fun h => huv (D.h_core_inj (congrArg Subtype.val h)))
      (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq_bal)
    have hsgn_ne := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_bal).mpr htr_bal
    rw [← hSign_eq u v hur hvr hEq] at hsgn_ne
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn_ne
  · by_contra hnot; push Not at hnot
    obtain ⟨hur, hvr⟩ := hDP_in u hu v hv hnot.1 h12
    obtain ⟨_, hwr⟩ := hDP_in u hu w hw hnot.2.1 h13
    have h12' : C_std.disc.core ⟨D.h_core u, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hur).le⟩ =
        C_std.disc.core ⟨D.h_core v, mem_closedBall_zero_iff.mpr (D.h_core_lt1 v hvr).le⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← hCore_in u hur, ← hCore_in v hvr]; exact h12
    have h13' : C_std.disc.core ⟨D.h_core u, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hur).le⟩ =
        C_std.disc.core ⟨D.h_core w, mem_closedBall_zero_iff.mpr (D.h_core_lt1 w hwr).le⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← hCore_in u hur, ← hCore_in w hwr]; exact h13
    rcases hC_nt _ _ _ h12' h13' with h | h | h
    · exact hnot.1 (D.h_core_inj (congrArg Subtype.val h))
    · exact hnot.2.1 (D.h_core_inj (congrArg Subtype.val h))
    · exact hnot.2.2 (D.h_core_inj (congrArg Subtype.val h))
  · intro u hu
    change discCoreMap4D C_ex u ∈ Ω_int
    by_cases hur : ‖u‖ < 1 - ρ_eff
    · rw [hCore_in u hur]
      exact hC_in_Ω ⟨⟨D.h_core u, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u hur).le⟩,
        mem_ball_zero_iff.mpr (D.h_core_lt1 u hur), (discCoreMap4D_eq_core C_std.disc _).symm⟩
    · push Not at hur
      rw [hCore_out u hur hu.le]
      exact hg_in_Ω ⟨g.chart (euc2ToComplex_A9 u, 0), ⟨(euc2ToComplex_A9 u, 0),
        ⟨⟨by rw [LinearIsometryEquiv.norm_map]; exact hur, by rw [LinearIsometryEquiv.norm_map]; exact hu⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨u, rfl⟩
    rw [← discCoreMap4D_eq_core]
    by_cases hur : ‖(u : Euc2)‖ < 1 - ρ_eff
    · left; rw [hCore_in u.1 hur]
      exact ⟨⟨D.h_core u.1, mem_closedBall_zero_iff.mpr (D.h_core_lt1 u.1 hur).le⟩, (discCoreMap4D_eq_core C_std.disc _).symm⟩
    · push Not at hur
      right; rw [hCore_out u.1 hur (mem_closedBall_zero_iff.mp u.2)]
      refine ⟨g.chart (euc2ToComplex_A9 u.1, 0), ⟨(euc2ToComplex_A9 u.1, 0), ⟨?_, rfl⟩, rfl⟩, rfl⟩
      change 1 - ρ_eff ≤ ‖euc2ToComplex_A9 u.1‖ ∧ ‖euc2ToComplex_A9 u.1‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map]
      exact ⟨hur, mem_closedBall_zero_iff.mp u.2⟩

end ExactCollarGlue

#print axioms p1bStep3_uniEng_thinStage5_stdCollar
#print axioms p1bStep3_uniEng_thinStage5_cap_to_exactCollar

end Poincare4DModern.Core
