import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Route B 05B:
# Surface-Stage Base & Torus Full-Thickening Expulsion (`OAI_SwarmP1BDirect_Step3A_RouteB_05B_SurfaceThickeningExpel4D`)

Given any generic 2-disc cap `C : SmoothCap4D b_C` that ALREADY avoids:
- a closed protected set `K_prot`,
- `S.toThickened.coreSurface`,
- `⋃ j, (range (basisA j).map ∪ range (basisB j).map)`, and
- `⋃ j, (A_slab(j, w₀) ∪ B_slab(j, w₀))` for some `0 < w₀ < 1 / 16`
(the exact output of `FillTwist_03C2b1b.p1bStep3_clear_surfaceStage_core_and_slabs`),

this module expels `C.disc.core` off the ENTIRE 4D thickening:
- `S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p | ‖(p.1 : Euc2)‖ ≤ R_cut}))`, AND
- `⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D`,
for ANY `R_cut ∈ [1/2, 1]`, via compactly supported ambient diffeomorphisms inside `Ω_S \ K_prot`:
- **`R_cut = 1`** clears ALL of `S.toThickened.thickening` (Stage-2 of a height-2 grope),
- **`R_cut = 3 / 4`** clears ALL of Stage-1's inner base `{‖u‖ ≤ 3/4}` + all Stage-1 tori while
  fixing `{v = 0}` (hence Stage-1's outer base core `{3/4 ≤ ‖u‖, v = 0}`) and `range b_S.map`!

Architecture:
1. **`routeB_exists_torus_radialExpel_rayPres`**: ray-preserving enhancement of
   `p1bStep3_exists_torus_radialExpel` (`FillTwist_03C2a`) adding `∃ t ∈ Ioc 0 1, y = F (torusThickMap θ φ (t • v))`.
2. **`routeB_expel_single_torus_thickening`**: combines `coneExpel_A`, `coneExpel_B`, and
   `routeB_exists_torus_radialExpel_rayPres` to clear `S.torusMap j '' modelPuncturedTorus4D`
   inside `(S.torusMap j '' W_j) \ (K_prot ∪ S.baseMap '' puncturedDiscBase)`.
3. **`routeB_expel_surfaceStage_base_and_tori`**: runs `p1bStep3_exists_radialExpel_euc4` on the
   base (`‖u‖ ≤ R_cut`) followed by `routeB_expel_single_torus_thickening` across `j : Fin g`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop Poincare4DModern.Outer

open private ft03c2_comp_hasDerivAt_eq ft03c2_apply_symm ft03c2_symm_apply
  ft03c2_rc2D_eq_self_of_psi_eq ft03c2_rc2D_zero_s ft03c2_rc2D_norm ft03c2_rc2D_unit
  ft03c2_contDiff_rc2D ft03c2_rc2D_radInv_deriv_inj ft03c2_rc2D_radInv_bij
  ft03c2_contDiff_torusThickMap ft03c2_contDiffOn_torusThickInv
  ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0 ft03c2_abs_le_norm
  ft03c2_coneCutoff_bnd ft03c2_coneCutoff_zero ft03c2_coneCutoff_one ft03c2_contDiffAt_coneCutoff
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D

open private ft03c2b_torusDist_ge_of_neg_half
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D

section RouteBSurfaceExpel

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 0 — Elementary Helpers -/

private lemma rb05b_apply_compact_diffeo
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_work K_supp : Set M} (hKs_cpt : IsCompact K_supp) (hKs_sub : K_supp ⊆ Ω_work)
    (hΩ_obs : Disjoint Ω_work K_obs) (hΩ_bdy : Disjoint Ω_work (range b_C.map))
    (Φ : SmoothDiffeo4D M) (hΦ_out : ∀ x ∉ K_supp, Φ x = x) :
    ∃ C' : SmoothCap4D b_C,
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  have hK : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
    by_cases hyK : y ∈ K_supp
    · have hΦK : Φ y ∈ K_supp := by
        by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
      exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
    · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C.disc.disjoint_K hy hKo
  have hO_bdy : range b_C.map ⊆ K_suppᶜ := disjoint_right.mp (hΩ_bdy.mono_left hKs_sub)
  obtain ⟨hG', hsi', hgm'⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C Φ
    hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hGen
  let hfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p :=
    fun p => hΦ_out _ (hO_bdy (mem_range_self p))
  let C' := C.mapDiffeoRel Φ hK hfix
  refine ⟨C', by change range (Φ ∘ C.disc.framing) = _; exact Set.range_comp _ _, ?_,
    by change range (Φ ∘ C.disc.core) = _; exact Set.range_comp _ _,
    fun _ => rfl, hG', hsi', hgm'⟩
  rintro _ ⟨p, rfl⟩
  by_cases hyK : C.disc.framing p ∈ K_supp
  · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
  · left; change Φ (C.disc.framing p) ∈ _; rw [hΦ_out _ hyK]; exact mem_range_self p

private lemma rb05b_diffeo_disj_fixed {Φ : SmoothDiffeo4D M} {A Z : Set M}
    (hAZ : Disjoint A Z) (hfix : ∀ x ∈ Z, Φ x = x) :
    Disjoint (Φ '' A) Z := by
  rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ hz
  exact disjoint_left.mp hAZ ha ((Φ.injective (hfix _ hz)).symm ▸ hz)

private lemma rb05b_euc4_sub_norm_sq (u₁ v₁ u₂ v₂ : Euc2) :
    ‖euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u₂, v₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

private lemma rb05b_euc4_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
  ring

private lemma rb05b_mkEuc2_norm_sq (a b : ℝ) : ‖mkEuc2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2, Real.norm_eq_abs, sq_abs]

private lemma rb05b_euc2_norm_sq (v : Euc2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma rb05b_mem_basisA_of_cone {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {θ φ v : Euc2} (hθn : ‖θ‖ = 1) (hφn : ‖φ‖ = 1) (hvn : ‖v‖ = 1)
    (hφ0 : φ 0 < 1) (hv0 : 0 < v 0)
    (hcone : ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-v))‖ ≤ 1 / 8) :
    S.torusMap j (torusThickMap θ φ v) ∈ range (S.toThickened.basisA j).map := by
  let β := torusUnitAngle φ
  let σ := torusUnitAngle (-v)
  let w : Euc2 := mkEuc2 (8 * β) (8 * σ)
  have hw_le : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
      rw [rb05b_mkEuc2_norm_sq]
      have h1 : β ^ 2 + σ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← rb05b_mkEuc2_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hcone 2
      nlinarith
    nlinarith [norm_nonneg w]
  let p : attachingRegion :=
    ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθn.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw_le⟩),
      mem_sphere_zero_iff_norm.mpr hθn⟩
  refine ⟨p, ?_⟩
  rw [S.basisA_eq j p]
  congr 1
  unfold torusBasisAMap
  have h1 : (1 / 8 : ℝ) * w 0 = β := by simp [w, mkEuc2]
  have h2 : (1 / 8 : ℝ) * w 1 = σ := by simp [w, mkEuc2]
  change torusThickMap θ (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
    (rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0) = torusThickMap θ φ v
  rw [h1, h2, rotAngle2D_torusUnitAngle hφn hφ0]
  have hv_neg : rotAngle2D σ torusAntiE0 = -v :=
    rotAngle2D_torusUnitAngle (by rwa [norm_neg]) (by simp; linarith)
  have hv_pos : rotAngle2D σ torusBaseE0 = v := by
    have hneg : rotAngle2D σ torusBaseE0 = -(rotAngle2D σ torusAntiE0) := by
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
    rw [hneg, hv_neg, neg_neg]
  rw [hv_pos]

private lemma rb05b_mem_basisB_of_cone {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {θ φ v : Euc2} (hθn : ‖θ‖ = 1) (hφn : ‖φ‖ = 1) (hvn : ‖v‖ = 1)
    (hθ0 : θ 0 < 1) (hv0 : v 0 < 0)
    (hcone : ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle v)‖ ≤ 1 / 8) :
    S.torusMap j (torusThickMap θ φ v) ∈ range (S.toThickened.basisB j).map := by
  let α := torusUnitAngle θ
  let σ := torusUnitAngle v
  let w : Euc2 := mkEuc2 (8 * α) (8 * σ)
  have hw_le : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
      rw [rb05b_mkEuc2_norm_sq]
      have h1 : α ^ 2 + σ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← rb05b_mkEuc2_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hcone 2
      nlinarith
    nlinarith [norm_nonneg w]
  let p : attachingRegion :=
    ⟨(⟨φ, mem_closedBall_zero_iff.mpr hφn.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw_le⟩),
      mem_sphere_zero_iff_norm.mpr hφn⟩
  refine ⟨p, ?_⟩
  rw [S.basisB_eq j p]
  congr 1
  unfold torusBasisBMap
  have h1 : (1 / 8 : ℝ) * w 0 = α := by simp [w, mkEuc2]
  have h2 : (1 / 8 : ℝ) * w 1 = σ := by simp [w, mkEuc2]
  change torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) φ
    (rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) = torusThickMap θ φ v
  rw [h1, h2, rotAngle2D_torusUnitAngle hθn hθ0, rotAngle2D_torusUnitAngle hvn (by linarith)]

private lemma rb05b_not_basis_of_outside_cones {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {c_lo : ℝ} (hc_gt : 1 / 8 < c_lo)
    {z : Euc4} (hz_mod : z ∈ modelPuncturedTorus4D)
    (hdom : z ∈ torusThickOpenDom)
    (hnA : ¬((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
      ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
        (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo))
    (hnB : ¬((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
      ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
        (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo)) :
    S.torusMap j z ∉ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map := by
  rintro (⟨p, hEq⟩ | ⟨p, hEq⟩)
  · rw [S.basisA_eq j p] at hEq
    have hzeq : torusBasisAMap p = z := S.injOn_torus j (torusBasisAMap_mem_model p) hz_mod hEq
    let φp := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0
    let vp := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0
    have hφn : ‖φp‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hvn : ‖vp‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
    have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.2) hφn (by linarith : ‖vp‖ < 2)
    have hφz : torusThickInvPhi z = φp := by rw [← hzeq]; exact hi.2.1
    have hvz : torusThickInvV z = vp := by rw [← hzeq]; exact hi.2.2
    have hw1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have ha0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [ft03c2_abs_le_norm p.1.2.1 0]
    have ha1 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [ft03c2_abs_le_norm p.1.2.1 1]
    have hφ_lt : φp 0 < 0 := by
      simp only [φp, rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hv_gt : 0 < vp 0 := by
      simp only [vp, rotAngle2D, torusBaseE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
    have hang_φ : torusUnitAngle φp = (1 / 8 : ℝ) * (p.1.2 : Euc2) 0 :=
      torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
    have hneg_vp : -vp = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0 := by
      ext i; fin_cases i <;> simp [vp, rotAngle2D, torusBaseE0, torusAntiE0]
    have hang_v : torusUnitAngle (-(‖vp‖⁻¹ • vp)) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 1 := by
      rw [hvn, inv_one, one_smul, hneg_vp]
      exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
    apply hnA; rw [hφz, hvz]
    refine ⟨hφ_lt, hv_gt, ?_⟩
    rw [hang_φ, hang_v]
    have hsq : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [rb05b_mkEuc2_norm_sq]
      have h2 := rb05b_euc2_norm_sq p.1.2.1
      nlinarith [norm_nonneg p.1.2.1]
    have hle : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ≤ 1 / 8 := by
      nlinarith [norm_nonneg (mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1))]
    linarith
  · rw [S.basisB_eq j p] at hEq
    have hzeq : torusBasisBMap p = z := S.injOn_torus j (torusBasisBMap_mem_model p) hz_mod hEq
    let θp := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0
    let vp := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0
    have hθn : ‖θp‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hvn : ‖vp‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hi := ft03c2_torusThickInv_leftInverse hθn (mem_sphere_zero_iff_norm.mp p.2) (by linarith : ‖vp‖ < 2)
    have hθz : torusThickInvTheta z = θp := by rw [← hzeq]; exact hi.1
    have hvz : torusThickInvV z = vp := by rw [← hzeq]; exact hi.2.2
    have hw1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have ha0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [ft03c2_abs_le_norm p.1.2.1 0]
    have ha1 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [ft03c2_abs_le_norm p.1.2.1 1]
    have hθ_lt : θp 0 < 0 := by
      simp only [θp, rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hv_lt : vp 0 < 0 := by
      simp only [vp, rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
    have hang_θ : torusUnitAngle θp = (1 / 8 : ℝ) * (p.1.2 : Euc2) 0 :=
      torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
    have hang_v : torusUnitAngle (‖vp‖⁻¹ • vp) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 1 := by
      rw [hvn, inv_one, one_smul]
      exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
    apply hnB; rw [hθz, hvz]
    refine ⟨hθ_lt, hv_lt, ?_⟩
    rw [hang_θ, hang_v]
    have hsq : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [rb05b_mkEuc2_norm_sq]
      have h2 := rb05b_euc2_norm_sq p.1.2.1
      nlinarith [norm_nonneg p.1.2.1]
    have hle : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ≤ 1 / 8 := by
      nlinarith [norm_nonneg (mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1))]
    linarith

/-! ## Section 1 — Ray-Preserving Cone-Gated Torus Radial Expulsion -/

set_option maxHeartbeats 1200000 in
/-- Ray-preserving enhancement of `p1bStep3_exists_torus_radialExpel` (`FillTwist_03C2a`):
adds the exact ray-contraction property `∃ t ∈ Ioc 0 1, y = F (torusThickMap θ φ (t • v))` for
EVERY `(θ, φ, v)` with `‖v‖ ≤ 1`, guaranteeing that already-cleared seam neighborhoods and
`c_hi`-cones around `basisA / basisB` remain 100% cleared under `Φ`! -/
theorem routeB_exists_torus_radialExpel_rayPres
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε_r R_r δ_seam c_lo c_hi : ℝ}
    (hε0 : 0 < ε_r) (hε1 : ε_r < 1) (h1R : 1 < R_r) (hR2 : R_r < 3 / 2)
    (hδ0 : 0 < δ_seam) (hclo : 0 < c_lo) (hch : c_lo < c_hi) (hchi : c_hi < 1 / 4)
    (hK_sub_W : ft03c2_torusT2Support ε_r R_r δ_seam c_lo ⊆ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' ft03c2_torusT2Support ε_r R_r δ_seam c_lo, Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        Φ y = F (torusThickMap θ φ v) →
        ∃ t ∈ Ioc (0 : ℝ) 1, y = F (torusThickMap θ φ (t • v))) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        (1 / 16 : ℝ) + 2 * δ_seam ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        ¬(φ 0 < 0 ∧ 0 < v 0 ∧
            ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ < c_hi) →
        ¬(θ 0 < 0 ∧ v 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ < c_hi) →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v₀ : Euc2, ‖v₀‖ < ε_r ∧ y = F (torusThickMap θ φ v₀)) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_1, hψ_le_id, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hε0 hε1 h1R
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  let K_T2 := ft03c2_torusT2Support ε_r R_r δ_seam c_lo
  have hKT2_cpt : IsCompact K_T2 := ft03c2_torusT2Support_isCompact hε0 (by linarith)
  let χs (θ φ : Euc2) : ℝ :=
    Real.smoothTransition ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
  let χang (θ φ v : Euc2) : ℝ :=
    if v = 0 then 0 else
      χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
  have hχ_bnd (θ φ v : Euc2) : χang θ φ v ∈ Icc (0 : ℝ) 1 := by
    dsimp [χang]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · have h1 := Real.smoothTransition.nonneg ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h2 := Real.smoothTransition.le_one ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h3 := ft03c2_coneCutoff_bnd c_lo c_hi φ (-(‖v‖⁻¹ • v))
      have h4 := ft03c2_coneCutoff_bnd c_lo c_hi θ (‖v‖⁻¹ • v)
      constructor
      · exact mul_nonneg (mul_nonneg h1 h3.1) h4.1
      · calc χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h2 h3.2 h3.1 zero_le_one) h4.2 h4.1 (by norm_num)
          _ = 1 := by ring
  have hχ_rad (θ φ v : Euc2) (t : ℝ) (ht : 0 < t) : χang θ φ (t • v) = χang θ φ v := by
    by_cases hv : v = 0
    · simp [hv, χang]
    · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
      have hu : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
          show t⁻¹ * ‖v‖⁻¹ * t = ‖v‖⁻¹ by field_simp [ht.ne']]
      dsimp [χang]; rw [if_neg htv, if_neg hv, hu]
  let U_v : Set Euc4 := torusThickOpenDom ∩ {z | ε_r / 8 < ‖torusThickInvV z‖} ∩ {z | ‖torusThickInvV z‖ < 7 / 4}
  have hUv_o : IsOpen U_v := by
    have ⟨_, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := ε_r / 8))
    have h2 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (7 / 4 : ℝ)))
    convert h1.inter h2 using 1; ext z; simp [U_v, and_left_comm, and_comm]
  let H : Euc4 → Euc4 := fun z =>
    if z ∈ torusThickOpenDom then
      torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
        (ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) (torusThickInvV z))
    else z
  have hH_id : ∀ z ∉ K_T2, H z = z := fun z hz => by
    dsimp only [H]; split_ifs with hdom
    · suffices hrc : ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) = torusThickInvV z by
        rw [hrc]; exact torusThickMap_rightInverse hdom
      by_cases hlo : ‖torusThickInvV z‖ ≤ ε_r / 4
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ hlo)
      · push Not at hlo
        by_cases hhi : R_r ≤ ‖torusThickInvV z‖
        · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hhi)
        · push Not at hhi
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith)
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
          suffices hχ0 : χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = 0 by
            rw [hχ0]; exact ft03c2_rc2D_zero_s ψ _
          by_cases hds : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ 1 / 16 + δ_seam
          · dsimp [χang, χs]; rw [if_neg hvne, Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), zero_mul, zero_mul]
          · push Not at hds
            have hnot_both : ((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
                  (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo) ∨
              ((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
                  (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo) := by
              by_contra hno; push Not at hno
              exact hz ⟨hdom, hlo.le, hhi.le, hds.le,
                fun h => by linarith [hno.1 h.1 h.2.1, h.2.2],
                fun h => by linarith [hno.2 h.1 h.2.1, h.2.2]⟩
            dsimp [χang]; rw [if_neg hvne]
            rcases hnot_both with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hφn (by rwa [norm_neg]) h1
                (by simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
                    linarith [mul_pos (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2])
                h3.le, mul_zero, zero_mul]
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hθn homn h1
                (by simp only [PiLp.smul_apply, smul_eq_mul]
                    exact mul_neg_of_pos_of_neg (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2)
                h3.le, mul_zero]
    · rfl
  have hχ_cd_on : ContDiffOn ℝ ∞
      (fun z => χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) U_v := fun z hz => by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hvne : torusThickInvV z ≠ 0 :=
      norm_pos_iff.mp (by have hz2 : ε_r / 8 < ‖torusThickInvV z‖ := hz.1.2; linarith)
    have hvna : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖) z :=
      (contDiffAt_norm ℝ (n := ∞) hvne).comp z hva
    have homa : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖⁻¹ • torusThickInvV y) z :=
      (hvna.inv (norm_ne_zero_iff.mpr hvne)).smul hva
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1.1
    have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
    have hsq_a : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) z := by
      let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
      have hfsq : ContDiff ℝ ∞ fsq :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have heq : (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) =
          fun y => fsq (torusThickInvTheta y - torusBaseE0) + fsq (torusThickInvPhi y - torusBaseE0) := by
        funext y; simp [fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [heq]
      exact (hfsq.contDiffAt.comp z (hθa.sub contDiffAt_const)).add
        (hfsq.contDiffAt.comp z (hφa.sub contDiffAt_const))
    have hcs : ContDiffAt ℝ ∞ (fun y => χs (torusThickInvTheta y) (torusThickInvPhi y)) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z ((hsq_a.sub contDiffAt_const).div_const δ_seam)
    have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp z (hφa.prodMk homa.neg)
    have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp z (hθa.prodMk homa)
    exact (((hcs.mul hcA).mul hcB).congr_of_eventuallyEq (by
      filter_upwards [hUv_o.mem_nhds hz] with y hy
      dsimp [χang]
      rw [if_neg (norm_pos_iff.mp (by have hy2 : ε_r / 8 < ‖torusThickInvV y‖ := hy.1.2; linarith))])).contDiffWithinAt
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzv : z ∈ U_v
    · have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hrc := (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp z
        ((hχ_cd_on.contDiffAt (hUv_o.mem_nhds hzv)).prodMk hva)
      exact (ft03c2_contDiff_torusThickMap.contDiffAt.comp z ((hθa.prodMk hφa).prodMk hrc)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUv_o.mem_nhds hzv) fun y hy => by dsimp [H]; rw [if_pos hy.1.1])
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds fun hk =>
          hzv ⟨⟨hk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hk.2.1]⟩,
               show ‖torusThickInvV z‖ < 7 / 4 by linarith [hk.2.2.1]⟩) hH_id)
  have hH_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) (hv2 : ‖torusThickInvV z‖ < 2) :
      H z ∈ torusThickOpenDom ∧
      torusThickInvTheta (H z) = torusThickInvTheta z ∧
      torusThickInvPhi (H z) = torusThickInvPhi z ∧
      torusThickInvV (H z) =
        ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    let v' := ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
      (torusThickInvV z)
    have hv'2 : ‖v'‖ < 2 := by
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _)]
      have hψl : ψ ‖torusThickInvV z‖ < 2 := by
        calc ψ ‖torusThickInvV z‖ < ψ 2 := hψ_sm hv2
          _ = 2 := hψ_hi 2 (by linarith)
      have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
      have hmax : (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
          χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ ≤
          max ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖) := by
        nlinarith [le_max_left ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖),
          le_max_right ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖), hb.1, hb.2]
      exact lt_of_le_of_lt hmax (max_lt hv2 hψl)
    have hHz : H z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) v' := by
      dsimp [H]; rw [if_pos hz]
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv'2
    exact ⟨hHz ▸ ft03c2_torusThickMap_mem_openDom hθn hφn hv'2,
      hHz ▸ hi.1, hHz ▸ hi.2.1, hHz ▸ hi.2.2⟩
  have hH_in_KT2 {z : Euc4} (hz : z ∈ K_T2) : H z ∈ K_T2 := by
    have hc := hH_coords hz.1 (by linarith [hz.2.2.1])
    have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hu := ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) hvne
    have hnorm : ‖torusThickInvV (H z)‖ =
        (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
        χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ := by
      rw [hc.2.2.2]; exact ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _) (torusThickInvV z)
    have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
    have hlo : ε_r / 4 ≤ ‖torusThickInvV (H z)‖ := by
      rw [hnorm]
      have : ε_r / 4 ≤ ψ ‖torusThickInvV z‖ := by
        rw [← hψ_lo (ε_r / 4) le_rfl]; exact hψ_sm.monotone hz.2.1
      nlinarith [hb.1, hb.2, hz.2.1]
    have hhi : ‖torusThickInvV (H z)‖ ≤ R_r := by
      rw [hnorm]
      have : ψ ‖torusThickInvV z‖ ≤ R_r := by
        rw [← hψ_hi R_r le_rfl]; exact hψ_sm.monotone hz.2.2.1
      nlinarith [hb.1, hb.2, hz.2.2.1]
    have hvp' : 0 < ‖torusThickInvV (H z)‖ := by linarith
    have hv0_eq : (torusThickInvV (H z)) 0 =
        (‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹) * (torusThickInvV z) 0 := by
      have := congrArg (fun w : Euc2 => (‖torusThickInvV (H z)‖ • w) 0) (hc.2.2.2 ▸ hu)
      simp only [smul_smul, mul_inv_cancel₀ hvp'.ne', one_smul, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have hsc_pos : 0 < ‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹ :=
      mul_pos hvp' (inv_pos.mpr (by linarith [hz.2.1]))
    refine ⟨hc.1, hlo, hhi, by rw [hc.2.1, hc.2.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.1
      rw [hc.2.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, (mul_pos_iff_of_pos_left hsc_pos).mp (hv0_eq ▸ h2), h3⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.2
      rw [hc.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, by nlinarith [hv0_eq, h2, hsc_pos], h3⟩
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      by_cases h1 : z₁ ∈ K_T2 <;> by_cases h2 : z₂ ∈ K_T2
      · have c1 := hH_coords h1.1 (by linarith [h1.2.2.1])
        have c2 := hH_coords h2.1 (by linarith [h2.2.2.1])
        have hθe : torusThickInvTheta z₁ = torusThickInvTheta z₂ := by rw [← c1.2.1, ← c2.2.1, hEq]
        have hφe : torusThickInvPhi z₁ = torusThickInvPhi z₂ := by rw [← c1.2.2.1, ← c2.2.2.1, hEq]
        have hve : torusThickInvV z₁ = torusThickInvV z₂ := by
          have := c1.2.2.2.symm.trans ((congrArg torusThickInvV hEq).trans c2.2.2.2)
          rw [hθe, hφe] at this
          exact (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (hχ_bnd _ _) (hχ_rad _ _)).1 this
        rw [← torusThickMap_rightInverse h1.1, ← torusThickMap_rightInverse h2.1, hθe, hφe, hve]
      · rw [hH_id z₂ h2] at hEq; exact absurd (hEq ▸ hH_in_KT2 h1) h2
      · rw [hH_id z₁ h1] at hEq; exact absurd (hEq.symm ▸ hH_in_KT2 h2) h1
      · rwa [hH_id z₁ h1, hH_id z₂ h2] at hEq
    · intro y
      by_cases hy : y ∈ K_T2
      · have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hy.1
        obtain ⟨v, hv⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
          (hχ_bnd (torusThickInvTheta y) (torusThickInvPhi y))
          (hχ_rad (torusThickInvTheta y) (torusThickInvPhi y))).2 (torusThickInvV y)
        have hv' : ft03c2_rc2D ψ (χang (torusThickInvTheta y) (torusThickInvPhi y) v) v = torusThickInvV y := hv
        have hv_le : ‖v‖ ≤ R_r := by
          by_contra hgt; push Not at hgt
          rw [ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hgt.le)] at hv'
          linarith [show ‖v‖ = ‖torusThickInvV y‖ from congrArg norm hv', hy.2.2.1]
        let z := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v
        have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
        refine ⟨z, ?_⟩
        dsimp [H]; rw [if_pos hdom, hi.1, hi.2.1, hi.2.2, hv']; exact torusThickMap_rightInverse hy.1
      · exact ⟨y, hH_id y hy⟩
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    by_cases hzk : z ∈ K_T2
    · have hzv : z ∈ U_v :=
        ⟨⟨hzk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hzk.2.1]⟩,
         show ‖torusThickInvV z‖ < 7 / 4 by linarith [hzk.2.2.1]⟩
      have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hinj : Injective (fderiv ℝ H z) := fun a b hab => by
        let dz : Euc4 := a - b
        have hdz0 : fderiv ℝ H z dz = 0 := by simp [dz, map_sub, hab]
        let γ : ℝ → Euc4 := fun t => z + t • dz
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_d : HasDerivAt γ dz 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
        have hHγ0 : HasDerivAt (fun t => H (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq (hH_cd.differentiable (by simp) z).hasFDerivAt hγ_d hγ0
          rwa [hdz0] at hc
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_v :=
          hγ_d.continuousAt.preimage_mem_nhds (hUv_o.mem_nhds (hγ0.symm ▸ hzv))
        have hHz_d : H z ∈ torusThickOpenDom := (hH_in_KT2 hzk).1
        have hθ_d0 : HasDerivAt (fun t => torusThickInvTheta (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.1.symm)
        have hφ_d0 : HasDerivAt (fun t => torusThickInvPhi (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.1.symm)
        have hrc_d0 : HasDerivAt (fun t => ft03c2_rc2D ψ
            (χang (torusThickInvTheta (γ t)) (torusThickInvPhi (γ t)) (torusThickInvV (γ t)))
            (torusThickInvV (γ t))) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.2.symm)
        let dv : Euc2 := fderiv ℝ torusThickInvV z dz
        have hdv_def : HasDerivAt (fun t => torusThickInvV (γ t)) dv 0 :=
          ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzk.1)).differentiableAt (by simp)).hasFDerivAt
            hγ_d hγ0
        let p0 : (Euc2 × Euc2) × Euc2 := ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z)
        let G3 : (Euc2 × Euc2) × Euc2 → Euc2 := fun p => ft03c2_rc2D ψ (χang p.1.1 p.1.2 p.2) p.2
        have hG3_cd : ContDiffAt ℝ ∞ G3 p0 := by
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hzk.1
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hzk.2.1])
          have hvn : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖) p0 :=
            (contDiffAt_norm ℝ (n := ∞) hvne).comp p0 contDiffAt_snd
          have hom : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖⁻¹ • p.2) p0 :=
            (hvn.inv (norm_ne_zero_iff.mpr hvne)).smul contDiffAt_snd
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
          let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
          have hfsq : ContDiff ℝ ∞ fsq :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
          have hcs : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) p0 := by
            have heq : (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) = fun p =>
                Real.smoothTransition ((fsq (p.1.1 - torusBaseE0) + fsq (p.1.2 - torusBaseE0) - (1 / 16 + δ_seam)) / δ_seam) := by
              funext p; simp [χs, fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            rw [heq]
            exact Real.smoothTransition.contDiff.contDiffAt.comp p0
              ((((hfsq.contDiffAt.comp p0 ((contDiffAt_fst.comp p0 contDiffAt_fst).sub contDiffAt_const)).add
                (hfsq.contDiffAt.comp p0 ((contDiffAt_snd.comp p0 contDiffAt_fst).sub contDiffAt_const))).sub
                  contDiffAt_const).div_const δ_seam)
          have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp p0
            ((contDiffAt_snd.comp p0 contDiffAt_fst).prodMk hom.neg)
          have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp p0
            ((contDiffAt_fst.comp p0 contDiffAt_fst).prodMk hom)
          have hχa : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χang p.1.1 p.1.2 p.2) p0 :=
            ((hcs.mul hcA).mul hcB).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hvne) fun p hp => by
                dsimp [χang]; rw [if_neg hp])
          exact (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp p0 (hχa.prodMk contDiffAt_snd)
        have hG3_d := (hG3_cd.differentiableAt (by simp)).hasFDerivAt
        have hc1 := ft03c2_comp_hasDerivAt_eq hG3_d ((hθ_d0.prodMk hφ_d0).prodMk hdv_def)
          (by simp [p0, hγ0])
        have hval : fderiv ℝ G3 p0 ((0, 0), dv) = 0 := hc1.unique hrc_d0
        have hlin : HasDerivAt (fun t : ℝ => ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z + t • dv))
            ((0, 0), dv) 0 :=
          ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_const (0 : ℝ) _)).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add (torusThickInvV z))
        have hrc_d1 : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ
            (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z + t • dv))
            (torusThickInvV z + t • dv)) 0 (0 : ℝ) := by
          have hc2 := ft03c2_comp_hasDerivAt_eq hG3_d hlin (by simp [p0])
          rw [hval] at hc2; exact hc2
        have hdv0 : dv = 0 :=
          ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
            (hχ_bnd _ _) (hχ_rad _ _) hrc_d1
        have hv_d0 : HasDerivAt (fun t => torusThickInvV (γ t)) 0 0 := hdv0 ▸ hdv_def
        have hγ_d0 : HasDerivAt γ 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            (ft03c2_contDiff_torusThickMap.differentiable (by simp) _).hasFDerivAt
            ((hθ_d0.prodMk hφ_d0).prodMk hv_d0) rfl
          rw [show ((0, 0), 0) = (0 : (Euc2 × Euc2) × Euc2) from rfl, map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (torusThickMap_rightInverse ht.1.1).symm)
        exact sub_eq_zero.mp (hγ_d.unique hγ_d0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hev : H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds hzk) hH_id
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
  obtain ⟨Φ_c, hΦc_eq, _, _, hΦci_out, _⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hKT2_cpt hK_sub_W hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  refine ⟨Φ_c.symm, hΦci_out, ?_, ?_⟩
  · -- Ray-preserving contraction of `Φ_c.symm⁻¹ = Φ_c`:
    intro y θ φ v hθn hφn hv1 hzW hΦy
    let z := torusThickMap θ φ v
    have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW] at this; exact this
    by_cases hv0 : v = 0
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      have hnotK : z ∉ K_T2 := fun hk => by
        have h1 := hk.2.1; rw [hi.2.2, hv0, norm_zero] at h1; linarith
      rw [hy, hH_id z hnotK, one_smul]
    · have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set s := χang θ φ v
      have hs := hχ_bnd θ φ v
      have hψ_pos : 0 < ψ ‖v‖ := by rw [← hψ0]; exact hψ_sm hvpos
      have hψ_le : ψ ‖v‖ ≤ ‖v‖ := hψ_le_id ‖v‖ (norm_nonneg v) hv1
      let t : ℝ := ((1 - s) * ‖v‖ + s * ψ ‖v‖) / ‖v‖
      have ht_pos : 0 < t := div_pos (by nlinarith [hs.1, hs.2, hvpos, hψ_pos]) hvpos
      have ht_le1 : t ≤ 1 := (div_le_one hvpos).mpr (by nlinarith [hs.1, hs.2, hψ_le])
      refine ⟨t, ⟨ht_pos, ht_le1⟩, ?_⟩
      have hrc_eq : ft03c2_rc2D ψ s v = t • v := by
        have hnorm_rc : ‖ft03c2_rc2D ψ s v‖ = t * ‖v‖ := by
          rw [ft03c2_rc2D_norm hψ_sm hψ0 hs, show t * ‖v‖ = (1 - s) * ‖v‖ + s * ψ ‖v‖ by
            dsimp [t]; exact div_mul_cancel₀ _ hvpos.ne']
        have hunit_rc := ft03c2_rc2D_unit hψ_sm hψ0 hs hv0
        have hpos_rc : 0 < ‖ft03c2_rc2D ψ s v‖ := by rw [hnorm_rc]; exact mul_pos ht_pos hvpos
        have := congrArg (fun w : Euc2 => ‖ft03c2_rc2D ψ s v‖ • w) hunit_rc
        change ‖ft03c2_rc2D ψ s v‖ • (‖ft03c2_rc2D ψ s v‖⁻¹ • ft03c2_rc2D ψ s v) =
          ‖ft03c2_rc2D ψ s v‖ • (‖v‖⁻¹ • v) at this
        simp only [smul_smul, mul_inv_cancel₀ hpos_rc.ne', one_smul] at this
        rw [this, hnorm_rc, mul_inv_cancel_right₀ hvpos.ne']
      rw [hy]; congr 1
      have hH_eq : H z = torusThickMap θ φ (t • v) := by
        rw [← torusThickMap_rightInverse hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hi.1, hi.2.1, hi.2.2, hrc_eq]
      exact hH_eq
  · -- Expulsion outside seam and `c_hi`-cones:
    intro y θ φ v hθn hφn hv1 hzW hds hnA hnB hΦy
    let z := torusThickMap θ φ v
    have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    by_cases hv_sm : ‖v‖ < ε_r
    · by_cases hzk : z ∈ K_T2
      · have hy : y = F (H z) := by
          have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzk)] at this; exact this
        have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
        have hvne : v ≠ 0 := norm_pos_iff.mp (by
          have h1 : ε_r / 4 ≤ ‖torusThickInvV z‖ := hzk.2.1; rw [hi.2.2] at h1; linarith)
        have hχ1 : χang θ φ v = 1 := by
          dsimp [χang]; rw [if_neg hvne]
          have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
          have h2 : ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
            ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnA ⟨ha, by
              simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
              exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hvne))).mp (by linarith), hc'⟩
          have h3 : ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v) = 1 :=
            ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnB ⟨ha, by
              simp only [PiLp.smul_apply, smul_eq_mul] at hb
              nlinarith [inv_pos.mpr (norm_pos_iff.mpr hvne)], hc'⟩
          rw [h1, h2, h3]; ring
        refine ⟨torusThickInvV (H z), ?_, ?_⟩
        · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
          linarith [hψ_sm.monotone hv1]
        · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])
      · have hy : y = F z := by
          have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW, hH_id z hzk] at this; exact this
        exact ⟨v, hv_sm, hy⟩
    · push Not at hv_sm
      have hzK : z ∈ K_T2 := by
        refine ⟨hdom, by rw [hi.2.2]; linarith, by rw [hi.2.2]; linarith,
          by rw [hi.1, hi.2.1]; linarith, ?_, ?_⟩
        · rw [hi.2.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnA ⟨h1, h2, h3.trans hch⟩
        · rw [hi.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnB ⟨h1, h2, h3.trans hch⟩
      have hy : y = F (H z) := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzK)] at this; exact this
      have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      have hvne : v ≠ 0 := norm_pos_iff.mp (by linarith)
      have hχ1 : χang θ φ v = 1 := by
        dsimp [χang]; rw [if_neg hvne]
        have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
        have h2 : ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnA ⟨ha, by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
            exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hvne))).mp (by linarith), hc'⟩
        have h3 : ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnB ⟨ha, by
            simp only [PiLp.smul_apply, smul_eq_mul] at hb
            nlinarith [inv_pos.mpr (norm_pos_iff.mpr hvne)], hc'⟩
        rw [h1, h2, h3]; ring
      refine ⟨torusThickInvV (H z), ?_, ?_⟩
      · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
        linarith [hψ_sm.monotone hv1]
      · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])

/-! ## Section 2 — Single Torus Full Thickening Expulsion (`routeB_expel_single_torus_thickening`) -/

set_option maxHeartbeats 2400000 in
/-- Expels `range C.disc.core` completely off `S.torusMap j '' modelPuncturedTorus4D`, supported
compactly inside `(S.torusMap j '' W_j) \ (K_prot ∪ S.baseMap '' puncturedDiscBase)`! -/
theorem routeB_expel_single_torus_thickening
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j : Fin S.toThickened.genus)
    {W_j : Set Euc4} {inv_j : M → Euc4} {ρ_big : ℝ}
    (_hρb0 : 0 < ρ_big) (_hρb16 : ρ_big ≤ 1 / 16)
    (hWj_o : IsOpen W_j) (hMod_W : modelPuncturedTorus4D ⊆ W_j)
    (hWj_S : W_j ⊆ S.torusOpenDom j) (hWj_tor : W_j ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (S.torusMap j '' W_j))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_j (S.torusMap j '' W_j))
    (hleft : ∀ z ∈ W_j, inv_j (S.torusMap j z) = z)
    (hright : ∀ y ∈ S.torusMap j '' W_j, S.torusMap j (inv_j y) = y)
    (hWA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_j)
    (hWB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_j)
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hW_obs : Disjoint (S.torusMap j '' W_j) K_obs)
    (hW_bdy : Disjoint (S.torusMap j '' W_j) (range b_C.map))
    {K_prot : Set M} (hKp_cl : IsClosed K_prot)
    (hKp_tor : ∀ z ∈ modelPuncturedTorus4D, S.torusMap j z ∈ K_prot →
      S.torusMap j z ∈ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
    (hC_Kp : Disjoint (range C.disc.core) K_prot)
    (hC_core : Disjoint (range C.disc.core) (S.torusMap j '' modelPuncturedTorusCore))
    (hC_seam : Disjoint (range C.disc.core) (S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j)))
    (hC_basis : Disjoint (range C.disc.core)
      (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map))
    {w₀ : ℝ} (hw0 : 0 < w₀) (hw0_16 : w₀ < 1 / 16)
    (hC_slabA : Disjoint (range C.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
      ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧ |torusUnitAngle φ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
      0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}))
    (hC_slabB : Disjoint (range C.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
      ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧ |torusUnitAngle θ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
      v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v})) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧
      K_supp ⊆ (S.torusMap j '' W_j) \
        (K_prot ∪ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core) (S.torusMap j '' modelPuncturedTorus4D) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let g := S.toThickened.genus
  let B_base : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g S.genus_pos)
  have hBbase_cpt : IsCompact B_base :=
    ((isCompact_puncturedDiscBase g S.genus_pos).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
  have hC_cpt : IsCompact (range C.disc.core) := isCompact_range C.disc.core.continuous
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j) W_j :=
    (S.contMDiffOn_torusMap j).mono hWj_S
  have hF_cont : ContinuousOn (S.torusMap j) W_j := hF_cd.continuousOn
  -- Open complement of `range C.disc.core` pulled back into `W_j`:
  let U_notC : Set Euc4 := W_j ∩ S.torusMap j ⁻¹' (range C.disc.core)ᶜ
  have hUnotC_o : IsOpen U_notC :=
    hF_cont.isOpen_inter_preimage hWj_o hC_cpt.isClosed.isOpen_compl
  -- Step 1: Compactness radius `ε_r ∈ (0, 1/4)` around `modelPuncturedTorusCore`:
  have hCore_cpt : IsCompact modelPuncturedTorusCore := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))
  have hCore_sub : modelPuncturedTorusCore ⊆ U_notC := fun z hz => by
    have hz_mod : z ∈ modelPuncturedTorus4D := by
      rcases hz with ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
    exact ⟨hMod_W hz_mod, fun hmem => disjoint_left.mp hC_core hmem ⟨z, hz, rfl⟩⟩
  obtain ⟨η_core, hηcore0, hηcore_sub⟩ := hCore_cpt.exists_thickening_subset_open hUnotC_o hCore_sub
  let ε_r : ℝ := min (1 / 8) (η_core / 2)
  have hεr0 : 0 < ε_r := lt_min (by norm_num) (by positivity)
  have hεr_lt4 : ε_r < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hC_no_smallV : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 → ‖v‖ < ε_r →
      S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθn hφn hds hvlt => by
    have hmem_core : torusThickMap θ φ 0 ∈ modelPuncturedTorusCore :=
      ⟨(⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩), hds, rfl⟩
    have hdist : dist (torusThickMap θ φ v) (torusThickMap θ φ 0) < η_core := by
      rw [dist_eq_norm]
      have hsq : ‖torusThickMap θ φ v - torusThickMap θ φ 0‖ ^ 2 = (1 / 16 : ℝ) * ‖v‖ ^ 2 := by
        unfold torusThickMap
        have h1 : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * (0 : Euc2) 0) • θ = ((1 / 4 : ℝ) * v 0) • θ := by
          rw [← sub_smul]; congr 1; simp
        have h2 : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * (0 : Euc2) 1) • φ = ((1 / 4 : ℝ) * v 1) • φ := by
          rw [← sub_smul]; congr 1; simp
        have hn := rb05b_euc4_sub_norm_sq ((1 + (1 / 4 : ℝ) * v 0) • θ) ((1 + (1 / 4 : ℝ) * v 1) • φ)
          ((1 + (1 / 4 : ℝ) * (0 : Euc2) 0) • θ) ((1 + (1 / 4 : ℝ) * (0 : Euc2) 1) • φ)
        rw [hn, h1, h2, norm_smul, norm_smul, hθn, hφn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, rb05b_euc2_norm_sq v]; ring
      have hle : ‖torusThickMap θ φ v - torusThickMap θ φ 0‖ ≤ ‖v‖ := by
        nlinarith [norm_nonneg (torusThickMap θ φ v - torusThickMap θ φ 0), norm_nonneg v]
      linarith [min_le_right (1 / 8 : ℝ) (η_core / 2)]
    exact (hηcore_sub (Metric.mem_thickening_iff.mpr ⟨_, hmem_core, hdist⟩)).2
  -- Step 2: Compactness seam width `δ_seam ∈ (0, 1/64)` from `hC_seam`:
  let T_seam : Set Euc4 := {z : Euc4 | z ∈ modelPuncturedTorus4D ∧
    ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 = 1 / 16}
  have hTseam_sub_U : T_seam ⊆ U_notC := fun z ⟨hz_mod, hdeq⟩ => by
    refine ⟨hMod_W hz_mod, fun hmem => disjoint_left.mp hC_seam hmem ?_⟩
    rcases hz_mod with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩
    have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by linarith [mem_closedBall_zero_iff.mp v.2] : ‖(v : Euc2)‖ < 2)
    rw [hi.1, hi.2.1] at hdeq
    let ξ : BoundaryS1 := (S.seamParam j).symm ⟨(θ, φ), hdeq⟩
    let p : attachingRegion := ⟨(⟨ξ.1, sphere_subset_closedBall ξ.2⟩, v), ξ.2⟩
    have hglue := S.seam_glue j p
    have hξ : S.seamParam j ⟨p.1.1.1, p.2⟩ = ⟨(θ, φ), hdeq⟩ := (S.seamParam j).apply_symm_apply _
    rw [hξ] at hglue
    have hmem_sm : punctureSeamMap g S.genus_pos j p ∈ punctureSeam g j := by
      change ‖(punctureCenter g j + punctureRadius g • p.1.1.1) - punctureCenter g j‖ = punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos S.genus_pos).le,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    exact ⟨handleToEuc4 (punctureSeamMap g S.genus_pos j p),
      ⟨punctureSeamMap g S.genus_pos j p, hmem_sm, rfl⟩, hglue⟩
  have hδseam_ex : ∃ δ_seam : ℝ, 0 < δ_seam ∧ δ_seam < 1 / 64 ∧
      ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * δ_seam →
        S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := by
    let K_bad : Set Euc4 := modelPuncturedTorus4D ∩ U_notCᶜ
    have hMod_cpt : IsCompact modelPuncturedTorus4D := by
      have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      exact (hcl.isCompact.prod isCompact_univ).image (ft03c2_contDiff_torusThickMap.continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd)))
    have hKbad_cpt : IsCompact K_bad := hMod_cpt.inter_right hUnotC_o.isClosed_compl
    by_cases hemp : K_bad = ∅
    · refine ⟨1 / 128, by norm_num, by norm_num, fun θ φ v hθn hφn hv1 hds _ => ?_⟩
      have hz_mod : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      have hmem : torusThickMap θ φ v ∈ U_notC := by
        by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hemp _ ⟨hz_mod, hnot⟩
      exact hmem.2
    · let fd : Euc4 → ℝ := fun z =>
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2
      have hfd_cont : ContinuousOn fd K_bad := by
        have ⟨hθc, hφc, _⟩ := ft03c2_contDiffOn_torusThickInv
        have hsub : K_bad ⊆ torusThickOpenDom := inter_subset_left.trans (hMod_W.trans hWj_tor)
        exact (((hθc.continuousOn.mono hsub).sub continuousOn_const).norm.pow 2).add
          (((hφc.continuousOn.mono hsub).sub continuousOn_const).norm.pow 2)
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hKbad_cpt.exists_isMinOn (nonempty_iff_ne_empty.mpr hemp) hfd_cont
      have hfd_gt : 1 / 16 < fd z₀ := by
        have hge : 1 / 16 ≤ fd z₀ := by
          rcases hz₀_mem.1 with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hds, _⟩, rfl⟩
          have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (by linarith [mem_closedBall_zero_iff.mp v.2] : ‖(v : Euc2)‖ < 2)
          dsimp [fd]; rwa [hi.1, hi.2.1]
        refine lt_of_le_of_ne hge fun hEq => hz₀_mem.2 (hTseam_sub_U ⟨hz₀_mem.1, hEq.symm⟩)
      let δ_s : ℝ := min (1 / 128) ((fd z₀ - 1 / 16) / 4)
      refine ⟨δ_s, lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num),
        fun θ φ v hθn hφn hv1 hds hle hCmem => ?_⟩
      have hz_mod : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      have hbad : torusThickMap θ φ v ∈ K_bad := ⟨hz_mod, fun hU => hU.2 hCmem⟩
      have hmin : fd z₀ ≤ fd (torusThickMap θ φ v) := hz₀_min hbad
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      have hfd_eq : fd (torusThickMap θ φ v) = ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        dsimp [fd]; rw [hi.1, hi.2.1]
      rw [hfd_eq] at hmin
      linarith [min_le_right (1 / 128 : ℝ) ((fd z₀ - 1 / 16) / 4)]
  obtain ⟨δ_seam, hδseam0, hδseam_lt, hC_no_seam⟩ := hδseam_ex
  -- Step 3: Compactness collar margin `δ₁ ∈ (0, min (1/32) ((1 - ε_r)/4))` around `basisA ∪ basisB`:
  have hAtt_cpt : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let K_bA : Set Euc4 := torusBasisAMap '' Set.univ
  let K_bB : Set Euc4 := torusBasisBMap '' Set.univ
  have hKbA_cpt : IsCompact K_bA := by
    refine isCompact_univ.image ?_
    unfold torusBasisAMap
    exact ft03c2_contDiff_torusThickMap.continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (contDiff_rotAngle2D.continuous.comp
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const))).prodMk
        (contDiff_rotAngle2D.continuous.comp
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const))))
  have hKbB_cpt : IsCompact K_bB := by
    refine isCompact_univ.image ?_
    unfold torusBasisBMap
    exact ft03c2_contDiff_torusThickMap.continuous.comp
      ((((contDiff_rotAngle2D.continuous.comp
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (contDiff_rotAngle2D.continuous.comp
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const))))
  have hKbAB_sub : K_bA ∪ K_bB ⊆ U_notC := by
    rintro z (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩)
    · exact ⟨hMod_W (torusBasisAMap_mem_model p), fun hCmem =>
        disjoint_left.mp hC_basis hCmem (Or.inl ⟨p, S.basisA_eq j p⟩)⟩
    · exact ⟨hMod_W (torusBasisBMap_mem_model p), fun hCmem =>
        disjoint_left.mp hC_basis hCmem (Or.inr ⟨p, S.basisB_eq j p⟩)⟩
  obtain ⟨η_b, hηb0, hηb_sub⟩ := (hKbA_cpt.union hKbB_cpt).exists_thickening_subset_open hUnotC_o hKbAB_sub
  let δ₁ : ℝ := min (1 / 32) (min ((1 - ε_r) / 4) (η_b / 8))
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hδ₁_32 : δ₁ ≤ 1 / 32 := min_le_left _ _
  have hδ₁_ε : δ₁ ≤ (1 - ε_r) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_η : δ₁ ≤ η_b / 8 := (min_le_right _ _).trans (min_le_right _ _)
  -- Helper: norm bound on `torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂`:
  have hTorus_dist : ∀ θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc2, ‖θ₁‖ = 1 → ‖φ₁‖ = 1 → ‖v₁‖ ≤ 1 →
      ‖θ₂‖ = 1 → ‖φ₂‖ = 1 → ‖v₂‖ ≤ 1 →
      dist (torusThickMap θ₁ φ₁ v₁) (torusThickMap θ₂ φ₂ v₂) ≤
        2 * ‖θ₁ - θ₂‖ + 2 * ‖φ₁ - φ₂‖ + ‖v₁ - v₂‖ := fun θ₁ φ₁ v₁ θ₂ φ₂ v₂ hθ1 hφ1 hv1 hθ2 hφ2 hv2 => by
    rw [dist_eq_norm]
    let a₁ : Euc2 := (1 + (1 / 4 : ℝ) * v₁ 0) • θ₁
    let a₂ : Euc2 := (1 + (1 / 4 : ℝ) * v₂ 0) • θ₂
    let b₁ : Euc2 := (1 + (1 / 4 : ℝ) * v₁ 1) • φ₁
    let b₂ : Euc2 := (1 + (1 / 4 : ℝ) * v₂ 1) • φ₂
    have hsq := rb05b_euc4_sub_norm_sq a₁ b₁ a₂ b₂
    have ha : ‖a₁ - a₂‖ ≤ (5 / 4 : ℝ) * ‖θ₁ - θ₂‖ + (1 / 4 : ℝ) * |v₁ 0 - v₂ 0| := by
      have hEq : a₁ - a₂ = (1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂) + ((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂ := by
        ext i; simp [a₁, a₂]; ring
      rw [hEq]
      calc ‖(1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂) + ((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂‖
          ≤ ‖(1 + (1 / 4 : ℝ) * v₁ 0) • (θ₁ - θ₂)‖ + ‖((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₂‖ := norm_add_le _ _
        _ = |1 + (1 / 4 : ℝ) * v₁ 0| * ‖θ₁ - θ₂‖ + |(1 / 4 : ℝ) * (v₁ 0 - v₂ 0)| * ‖θ₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (5 / 4 : ℝ) * ‖θ₁ - θ₂‖ + (1 / 4 : ℝ) * |v₁ 0 - v₂ 0| := by
            have hv0 : |v₁ 0| ≤ 1 := (ft03c2_abs_le_norm v₁ 0).trans hv1
            have hab : |1 + (1 / 4 : ℝ) * v₁ 0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2]⟩
            rw [hθ2, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            nlinarith [norm_nonneg (θ₁ - θ₂)]
    have hb : ‖b₁ - b₂‖ ≤ (5 / 4 : ℝ) * ‖φ₁ - φ₂‖ + (1 / 4 : ℝ) * |v₁ 1 - v₂ 1| := by
      have hEq : b₁ - b₂ = (1 + (1 / 4 : ℝ) * v₁ 1) • (φ₁ - φ₂) + ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₂ := by
        ext i; simp [b₁, b₂]; ring
      rw [hEq]
      calc ‖(1 + (1 / 4 : ℝ) * v₁ 1) • (φ₁ - φ₂) + ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₂‖
          ≤ ‖(1 + (1 / 4 : ℝ) * v₁ 1) • (φ₁ - φ₂)‖ + ‖((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₂‖ := norm_add_le _ _
        _ = |1 + (1 / 4 : ℝ) * v₁ 1| * ‖φ₁ - φ₂‖ + |(1 / 4 : ℝ) * (v₁ 1 - v₂ 1)| * ‖φ₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (5 / 4 : ℝ) * ‖φ₁ - φ₂‖ + (1 / 4 : ℝ) * |v₁ 1 - v₂ 1| := by
            have hv1' : |v₁ 1| ≤ 1 := (ft03c2_abs_le_norm v₁ 1).trans hv1
            have hab : |1 + (1 / 4 : ℝ) * v₁ 1| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hv1').1], by linarith [(abs_le.mp hv1').2]⟩
            rw [hφ2, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            nlinarith [norm_nonneg (φ₁ - φ₂)]
    have hnorm_sum : ‖torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
      have hE : torusThickMap θ₁ φ₁ v₁ = euc2ProdToEuc4 (a₁, b₁) := by
        ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, a₁, b₁]
      have hE2 : torusThickMap θ₂ φ₂ v₂ = euc2ProdToEuc4 (a₂, b₂) := by
        ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, a₂, b₂]
      rw [hE, hE2]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂)), norm_nonneg (a₁ - a₂), norm_nonneg (b₁ - b₂)]
    have hv0_le : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by simpa using ft03c2_abs_le_norm (v₁ - v₂) 0
    have hv1_le : |v₁ 1 - v₂ 1| ≤ ‖v₁ - v₂‖ := by simpa using ft03c2_abs_le_norm (v₁ - v₂) 1
    linarith [norm_nonneg (θ₁ - θ₂), norm_nonneg (φ₁ - φ₂), norm_nonneg (v₁ - v₂)]
  -- Helper: `‖rotAngle2D t₁ u - rotAngle2D t₂ u‖ ≤ |t₁ - t₂|` for unit `u`:
  have hRot_lip : ∀ t₁ t₂ : ℝ, ∀ u : Euc2, ‖u‖ = 1 →
      ‖rotAngle2D t₁ u - rotAngle2D t₂ u‖ ≤ |t₁ - t₂| := fun t₁ t₂ u hu => by
    have hsq : ‖rotAngle2D t₁ u - rotAngle2D t₂ u‖ ^ 2 =
        ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by
      rw [rb05b_euc2_norm_sq]; simp [rotAngle2D]; ring
    have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← rb05b_euc2_norm_sq, hu]; norm_num
    rw [hu2, mul_one] at hsq
    have hcos_sub : (Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2 =
        2 - 2 * Real.cos (t₁ - t₂) := by
      rw [Real.cos_sub]
      have h1 := Real.cos_sq_add_sin_sq t₁
      have h2 := Real.cos_sq_add_sin_sq t₂
      nlinarith
    have hbd := Real.one_sub_sq_div_two_le_cos (x := t₁ - t₂)
    have hle : ‖rotAngle2D t₁ u - rotAngle2D t₂ u‖ ^ 2 ≤ |t₁ - t₂| ^ 2 := by
      rw [hsq, hcos_sub, sq_abs]; linarith
    nlinarith [norm_nonneg (rotAngle2D t₁ u - rotAngle2D t₂ u), abs_nonneg (t₁ - t₂)]
  -- `δ₁`-neighborhoods of `basisA` and `basisB` are disjoint from `range C.disc.core`!
  have hC_no_nbhdA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → 1 - δ₁ ≤ ‖v‖ → ‖v‖ ≤ 1 →
      φ 0 < 0 → 0 < v 0 →
      ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ 1 / 8 + δ₁ →
      S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθn hφn hvlo hv1 hφ0 hv0 hcone => by
    have hvpos : 0 < ‖v‖ := by linarith
    let β := torusUnitAngle φ
    let σ := torusUnitAngle (-(‖v‖⁻¹ • v))
    let r_w := ‖mkEuc2 β σ‖
    let lam : ℝ := if r_w ≤ 1 / 8 then 1 else (1 / 8) / r_w
    have hlam0 : 0 ≤ lam := by dsimp [lam]; split_ifs <;> positivity
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h
      · exact le_rfl
      · push Not at h; exact (div_le_one (by linarith)).mpr h.le
    let β' := lam * β
    let σ' := lam * σ
    let φ' := rotAngle2D β' torusAntiE0
    let v' := rotAngle2D σ' torusBaseE0
    have hφ'n : ‖φ'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hv'n : ‖v'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
    have hcone' : ‖mkEuc2 β' σ'‖ ≤ 1 / 8 := by
      have hsq : ‖mkEuc2 β' σ'‖ ^ 2 = lam ^ 2 * r_w ^ 2 := by
        rw [rb05b_mkEuc2_norm_sq, rb05b_mkEuc2_norm_sq]; dsimp [β', σ']; ring
      have hle : lam * r_w ≤ 1 / 8 := by
        dsimp [lam]; split_ifs with h
        · linarith
        · push Not at h; rw [div_mul_cancel₀ _ (by linarith)]
      nlinarith [mul_nonneg hlam0 (show 0 ≤ r_w from norm_nonneg _), norm_nonneg (mkEuc2 β' σ')]
    have hmemA : torusThickMap θ φ' v' ∈ K_bA := by
      have hw_le : ‖mkEuc2 (8 * β') (8 * σ')‖ ≤ 1 := by
        have hsq : ‖mkEuc2 (8 * β') (8 * σ')‖ ^ 2 = 64 * ‖mkEuc2 β' σ'‖ ^ 2 := by
          rw [rb05b_mkEuc2_norm_sq, rb05b_mkEuc2_norm_sq]; ring
        nlinarith [norm_nonneg (mkEuc2 (8 * β') (8 * σ')), norm_nonneg (mkEuc2 β' σ')]
      refine ⟨⟨(⟨θ, mem_closedBall_zero_iff.mpr hθn.le⟩, ⟨mkEuc2 (8 * β') (8 * σ'), mem_closedBall_zero_iff.mpr hw_le⟩),
        mem_sphere_zero_iff_norm.mpr hθn⟩, trivial, ?_⟩
      unfold torusBasisAMap; congr 1 <;> simp [φ', v', mkEuc2]
    have hdiff_r : (1 - lam) * r_w ≤ δ₁ := by
      dsimp [lam]; split_ifs with h
      · linarith
      · push Not at h; rw [sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]; linarith
    have hβ_diff : |β - β'| ≤ δ₁ := by
      have h1 : |β - β'| = (1 - lam) * |β| := by
        rw [show β - β' = (1 - lam) * β by dsimp [β']; ring, abs_mul, abs_of_nonneg (by linarith)]
      have h2 : |β| ≤ r_w := by simpa [r_w, mkEuc2] using ft03c2_abs_le_norm (mkEuc2 β σ) 0
      rw [h1]; nlinarith
    have hσ_diff : |σ - σ'| ≤ δ₁ := by
      have h1 : |σ - σ'| = (1 - lam) * |σ| := by
        rw [show σ - σ' = (1 - lam) * σ by dsimp [σ']; ring, abs_mul, abs_of_nonneg (by linarith)]
      have h2 : |σ| ≤ r_w := by simpa [r_w, mkEuc2] using ft03c2_abs_le_norm (mkEuc2 β σ) 1
      rw [h1]; nlinarith
    have hφ_eq : φ = rotAngle2D β torusAntiE0 := (rotAngle2D_torusUnitAngle hφn (by linarith)).symm
    have hv_unit : ‖v‖⁻¹ • v = rotAngle2D σ torusBaseE0 := by
      have hvn1 : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hv0_lt : (-(‖v‖⁻¹ • v)) 0 < 1 := by
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; linarith [mul_pos (inv_pos.mpr hvpos) hv0]
      have hneg := (rotAngle2D_torusUnitAngle hvn1 hv0_lt).symm
      have hflip : rotAngle2D σ torusBaseE0 = -(rotAngle2D σ torusAntiE0) := by
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
      rw [hflip, ← hneg, neg_neg]
    have hdφ : ‖φ - φ'‖ ≤ δ₁ := by rw [hφ_eq]; exact (hRot_lip β β' torusAntiE0 ft03c2_norm_torusAntiE0).trans hβ_diff
    have hdv : ‖v - v'‖ ≤ 2 * δ₁ := by
      have h1 : ‖v - ‖v‖⁻¹ • v‖ = 1 - ‖v‖ := by
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hvpos).mpr hv1)),
          neg_sub, sub_mul, inv_mul_cancel₀ hvpos.ne', one_mul]
      have h2 : ‖‖v‖⁻¹ • v - v'‖ ≤ δ₁ := by rw [hv_unit]; exact (hRot_lip σ σ' torusBaseE0 ft03c2_norm_torusBaseE0).trans hσ_diff
      calc ‖v - v'‖ = ‖(v - ‖v‖⁻¹ • v) + (‖v‖⁻¹ • v - v')‖ := by abel_nf
        _ ≤ ‖v - ‖v‖⁻¹ • v‖ + ‖‖v‖⁻¹ • v - v'‖ := norm_add_le _ _
        _ ≤ 2 * δ₁ := by linarith
    have hdist : dist (torusThickMap θ φ v) (torusThickMap θ φ' v') < η_b := by
      have h := hTorus_dist θ φ v θ φ' v' hθn hφn hv1 hθn hφ'n hv'n.le
      rw [sub_self, norm_zero] at h; linarith
    exact (hηb_sub (Metric.mem_thickening_iff.mpr ⟨_, Or.inl hmemA, hdist⟩)).2
  have hC_no_nbhdB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → 1 - δ₁ ≤ ‖v‖ → ‖v‖ ≤ 1 →
      θ 0 < 0 → v 0 < 0 →
      ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ 1 / 8 + δ₁ →
      S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθn hφn hvlo hv1 hθ0 hv0 hcone => by
    have hvpos : 0 < ‖v‖ := by linarith
    let α := torusUnitAngle θ
    let σ := torusUnitAngle (‖v‖⁻¹ • v)
    let r_w := ‖mkEuc2 α σ‖
    let lam : ℝ := if r_w ≤ 1 / 8 then 1 else (1 / 8) / r_w
    have hlam0 : 0 ≤ lam := by dsimp [lam]; split_ifs <;> positivity
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h
      · exact le_rfl
      · push Not at h; exact (div_le_one (by linarith)).mpr h.le
    let α' := lam * α
    let σ' := lam * σ
    let θ' := rotAngle2D α' torusAntiE0
    let v' := rotAngle2D σ' torusAntiE0
    have hθ'n : ‖θ'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hv'n : ‖v'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hcone' : ‖mkEuc2 α' σ'‖ ≤ 1 / 8 := by
      have hsq : ‖mkEuc2 α' σ'‖ ^ 2 = lam ^ 2 * r_w ^ 2 := by
        rw [rb05b_mkEuc2_norm_sq, rb05b_mkEuc2_norm_sq]; dsimp [α', σ']; ring
      have hle : lam * r_w ≤ 1 / 8 := by
        dsimp [lam]; split_ifs with h
        · linarith
        · push Not at h; rw [div_mul_cancel₀ _ (by linarith)]
      nlinarith [mul_nonneg hlam0 (show 0 ≤ r_w from norm_nonneg _), norm_nonneg (mkEuc2 α' σ')]
    have hmemB : torusThickMap θ' φ v' ∈ K_bB := by
      have hw_le : ‖mkEuc2 (8 * α') (8 * σ')‖ ≤ 1 := by
        have hsq : ‖mkEuc2 (8 * α') (8 * σ')‖ ^ 2 = 64 * ‖mkEuc2 α' σ'‖ ^ 2 := by
          rw [rb05b_mkEuc2_norm_sq, rb05b_mkEuc2_norm_sq]; ring
        nlinarith [norm_nonneg (mkEuc2 (8 * α') (8 * σ')), norm_nonneg (mkEuc2 α' σ')]
      refine ⟨⟨(⟨φ, mem_closedBall_zero_iff.mpr hφn.le⟩, ⟨mkEuc2 (8 * α') (8 * σ'), mem_closedBall_zero_iff.mpr hw_le⟩),
        mem_sphere_zero_iff_norm.mpr hφn⟩, trivial, ?_⟩
      unfold torusBasisBMap; congr 1 <;> simp [θ', v', mkEuc2]
    have hdiff_r : (1 - lam) * r_w ≤ δ₁ := by
      dsimp [lam]; split_ifs with h
      · linarith
      · push Not at h; rw [sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]; linarith
    have hα_diff : |α - α'| ≤ δ₁ := by
      have h1 : |α - α'| = (1 - lam) * |α| := by
        rw [show α - α' = (1 - lam) * α by dsimp [α']; ring, abs_mul, abs_of_nonneg (by linarith)]
      have h2 : |α| ≤ r_w := by simpa [r_w, mkEuc2] using ft03c2_abs_le_norm (mkEuc2 α σ) 0
      rw [h1]; nlinarith
    have hσ_diff : |σ - σ'| ≤ δ₁ := by
      have h1 : |σ - σ'| = (1 - lam) * |σ| := by
        rw [show σ - σ' = (1 - lam) * σ by dsimp [σ']; ring, abs_mul, abs_of_nonneg (by linarith)]
      have h2 : |σ| ≤ r_w := by simpa [r_w, mkEuc2] using ft03c2_abs_le_norm (mkEuc2 α σ) 1
      rw [h1]; nlinarith
    have hθ_eq : θ = rotAngle2D α torusAntiE0 := (rotAngle2D_torusUnitAngle hθn (by linarith)).symm
    have hv_unit : ‖v‖⁻¹ • v = rotAngle2D σ torusAntiE0 :=
      (rotAngle2D_torusUnitAngle (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne'])
        (by simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith [inv_pos.mpr hvpos])).symm
    have hdθ : ‖θ - θ'‖ ≤ δ₁ := by rw [hθ_eq]; exact (hRot_lip α α' torusAntiE0 ft03c2_norm_torusAntiE0).trans hα_diff
    have hdv : ‖v - v'‖ ≤ 2 * δ₁ := by
      have h1 : ‖v - ‖v‖⁻¹ • v‖ = 1 - ‖v‖ := by
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hvpos).mpr hv1)),
          neg_sub, sub_mul, inv_mul_cancel₀ hvpos.ne', one_mul]
      have h2 : ‖‖v‖⁻¹ • v - v'‖ ≤ δ₁ := by rw [hv_unit]; exact (hRot_lip σ σ' torusAntiE0 ft03c2_norm_torusAntiE0).trans hσ_diff
      calc ‖v - v'‖ = ‖(v - ‖v‖⁻¹ • v) + (‖v‖⁻¹ • v - v')‖ := by abel_nf
        _ ≤ ‖v - ‖v‖⁻¹ • v‖ + ‖‖v‖⁻¹ • v - v'‖ := norm_add_le _ _
        _ ≤ 2 * δ₁ := by linarith
    have hdist : dist (torusThickMap θ φ v) (torusThickMap θ' φ v') < η_b := by
      have h := hTorus_dist θ φ v θ' φ v' hθn hφn hv1 hθ'n hφn hv'n.le
      rw [sub_self, norm_zero] at h; linarith
    exact (hηb_sub (Metric.mem_thickening_iff.mpr ⟨_, Or.inr hmemB, hdist⟩)).2
  -- Step 4: Parameters for `coneExpel_A`, `coneExpel_B`, and `radialExpel_rayPres`:
  let c_lo : ℝ := 1 / 8 + δ₁ / 4
  let c_hi : ℝ := 1 / 8 + δ₁ / 2
  let w_R : ℝ := 1 / 8 + 3 * δ₁ / 4
  let ε_w : ℝ := w₀ / 2
  let ε_r_R : ℝ := ε_r / 2
  let r_lo : ℝ := ε_r / 2
  let r_lo_in : ℝ := 3 * ε_r / 4
  let r_hi_in : ℝ := 1 - δ₁ / 2
  let r_hi_r : ℝ := 1 - δ₁ / 4
  have hεrR0 : 0 < ε_r_R := by dsimp [ε_r_R]; positivity
  have hεrR1 : ε_r_R < 1 := by dsimp [ε_r_R]; linarith
  have hr0 : 0 < r_lo := by dsimp [r_lo]; positivity
  have hr1 : r_lo < r_lo_in := by dsimp [r_lo, r_lo_in]; linarith
  have hr2 : r_lo_in < r_hi_in := by dsimp [r_lo_in, r_hi_in]; linarith
  have hr3 : r_hi_in < r_hi_r := by dsimp [r_hi_in, r_hi_r]; linarith
  have hr4 : r_hi_r < 1 := by dsimp [r_hi_r]; linarith
  have hw_pos : 0 < ε_w := by dsimp [ε_w]; positivity
  have hw_lt1 : ε_w < c_hi := by dsimp [ε_w, c_hi]; linarith
  have hw_lt2 : c_hi < w_R := by dsimp [c_hi, w_R]; linarith
  have hw_lt3 : w_R < 1 / 4 := by dsimp [w_R]; linarith
  -- Choose `R_r ∈ (1, 3/2)` so `ft03c2_torusT2Support ε_r_R R_r δ_seam c_lo ⊆ W_j` and avoids `K_prot ∪ B_base`:
  let U_safe : Set Euc4 := W_j ∩ S.torusMap j ⁻¹' (K_prot ∪ B_base)ᶜ
  have hUsafe_o : IsOpen U_safe := hF_cont.isOpen_inter_preimage hWj_o (hKp_cl.union hBbase_cpt.isClosed).isOpen_compl
  let K_T1 : Set Euc4 := ft03c2_torusT2Support ε_r_R 1 δ_seam c_lo
  have hKT1_cpt : IsCompact K_T1 := ft03c2_torusT2Support_isCompact hεrR0 (by norm_num)
  have hKT1_sub : K_T1 ⊆ U_safe := fun z hz => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
    have hds_z : (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 :=
      hz.2.2.2.1
    have hz_mod : z ∈ modelPuncturedTorus4D := by
      rw [← torusThickMap_rightInverse hz.1]
      exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hz.2.2.1⟩), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩
    refine ⟨hMod_W hz_mod, ?_⟩
    rintro (hKp | hBb)
    · exact rb05b_not_basis_of_outside_cones S j (by dsimp [c_lo]; linarith) hz_mod hz.1
        hz.2.2.2.2.1 hz.2.2.2.2.2 (hKp_tor z hz_mod hKp)
    · have hinter : S.torusMap j z ∈ B_base ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨hBb, ⟨z, hz_mod, rfl⟩⟩
      rw [S.base_inter_torus j] at hinter
      rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq⟩
      let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
            show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm,
            inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
      let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
      have hp_eq : punctureSeamMap g S.genus_pos j q = p := by
        ext i <;> simp only [punctureSeamMap, q, θ_u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hr0 : punctureRadius g ≠ 0 := (punctureRadius_pos S.genus_pos).ne'
        field_simp [hr0]; ring
      have hglue := S.seam_glue j q
      rw [hp_eq] at hglue
      let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
      have hz_eq : z = torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 :=
        S.injOn_torus j hz_mod ⟨(sp.1, q.1.2), ⟨sp.2.ge, trivial⟩, rfl⟩ (hEq.symm.trans hglue)
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2] : ‖q.1.2.1‖ < 2)
      have h16 : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 = 1 / 16 := by
        rw [hz_eq, hi.1, hi.2.1]; exact sp.2
      linarith [hz.2.2.2.1]
  obtain ⟨η_R, hηR0, hηR_sub⟩ := hKT1_cpt.exists_thickening_subset_open hUsafe_o hKT1_sub
  let R_r : ℝ := 1 + min (1 / 4) (η_R / 2)
  have h1R : 1 < R_r := by dsimp [R_r]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hηR0)]
  have hR2 : R_r < 3 / 2 := by dsimp [R_r]; linarith [min_le_left (1 / 4 : ℝ) (η_R / 2)]
  have hKT2_safe : ft03c2_torusT2Support ε_r_R R_r δ_seam c_lo ⊆ U_safe := fun z hz => by
    by_cases hv1 : ‖torusThickInvV z‖ ≤ 1
    · exact hKT1_sub ⟨hz.1, hz.2.1, hv1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
    · push Not at hv1
      have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
      let θ := torusThickInvTheta z; let φ := torusThickInvPhi z; let v := torusThickInvV z
      let v1 : Euc2 := ‖v‖⁻¹ • v
      have hv1_norm : ‖v1‖ = 1 := by
        dsimp [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      let z1 := torusThickMap θ φ v1
      have hdom1 := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith : ‖v1‖ < 2)
      have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v1‖ < 2)
      have hv1_unit : ‖v1‖⁻¹ • v1 = ‖v‖⁻¹ • v := by rw [hv1_norm, inv_one, one_smul]
      have hz1_in : z1 ∈ K_T1 := by
        refine ⟨hdom1, by rw [hi1.2.2, hv1_norm]; linarith, by rw [hi1.2.2, hv1_norm],
          by rw [hi1.1, hi1.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
        · rw [hi1.2.1, hi1.2.2, hv1_unit]; rintro ⟨h1, h2, h3⟩
          apply hz.2.2.2.2.1; refine ⟨h1, ?_, h3⟩
          simp only [v1, PiLp.smul_apply, smul_eq_mul] at h2
          exact (mul_pos_iff_of_pos_left (inv_pos.mpr (by linarith))).mp h2
        · rw [hi1.1, hi1.2.2, hv1_unit]; rintro ⟨h1, h2, h3⟩
          apply hz.2.2.2.2.2; refine ⟨h1, ?_, h3⟩
          simp only [v1, PiLp.smul_apply, smul_eq_mul] at h2
          nlinarith [inv_pos.mpr (show 0 < ‖v‖ by linarith)]
      have hdist : dist z z1 < η_R := by
        rw [dist_eq_norm, ← torusThickMap_rightInverse hz.1]
        have hsq : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v1‖ ^ 2 := by
          unfold torusThickMap
          have h1 : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ = ((1 / 4 : ℝ) * (v 0 - v1 0)) • θ := by
            rw [← sub_smul]; congr 1; ring
          have h2 : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ = ((1 / 4 : ℝ) * (v 1 - v1 1)) • φ := by
            rw [← sub_smul]; congr 1; ring
          have hn := rb05b_euc4_sub_norm_sq ((1 + (1 / 4 : ℝ) * v 0) • θ) ((1 + (1 / 4 : ℝ) * v 1) • φ)
            ((1 + (1 / 4 : ℝ) * v1 0) • θ) ((1 + (1 / 4 : ℝ) * v1 1) • φ)
          rw [hn, h1, h2, norm_smul, norm_smul, hθn, hφn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs, rb05b_euc2_norm_sq (v - v1)]
          simp only [PiLp.sub_apply]; ring
        have hvv1 : ‖v - v1‖ = ‖v‖ - 1 := by
          dsimp [v1]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr hv1.le)),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hle : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ≤ ‖v‖ - 1 := by
          rw [hvv1] at hsq
          nlinarith [norm_nonneg (torusThickMap θ φ v - torusThickMap θ φ v1)]
        have hlt : ‖v‖ - 1 ≤ R_r - 1 := by linarith [hz.2.2.1]
        linarith [min_le_right (1 / 4 : ℝ) (η_R / 2)]
      exact hηR_sub (Metric.mem_thickening_iff.mpr ⟨z1, hz1_in, hdist⟩)
  -- Step 5: Apply `Φ_A` (`coneExpel_A`) → `Φ_B` (`coneExpel_B`) → `Φ_R` (`radialExpel_rayPres`)!
  obtain ⟨Φ_A, hΦA_out, hΦA_exp, hΦA_pres⟩ :=
    p1bStep3_exists_torus_coneExpel_A hWj_o hWj_tor hFW_o hF_cd hinv_cd hleft hright
      hr0 hr1 hr2 hr3 hr4 hw_pos hw_lt1 hw_lt2 hw_lt3
      (fun θ φ v hθn hφn hφ0 ha hv1 => hWA θ φ v hθn hφn hφ0 ha (by linarith))
  let K_A : Set M := S.torusMap j '' (modelPuncturedTorus4D ∩
    {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_hi_r ∧
      (torusThickInvPhi z) 0 ≤ -(1 / 2)})
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hcl.isCompact.prod isCompact_univ).image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hKA_cpt : IsCompact K_A := by
    have ⟨_, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hsub_dom : modelPuncturedTorus4D ⊆ torusThickOpenDom := hMod_W.trans hWj_tor
    have hcl_in : IsClosed {z : Euc4 | z ∈ modelPuncturedTorus4D ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvPhi z) 0 ≤ -(1 / 2)} := by
      refine isClosed_iff_forall_filter.mpr fun x l _ hmem hl => ?_
      have hmem' := Filter.le_principal_iff.mp hmem
      have hx_mod : x ∈ modelPuncturedTorus4D :=
        hMod_cpt.isClosed.mem_of_tendsto hl (Filter.mem_of_superset hmem' fun z hz => hz.1)
      have hx_dom : x ∈ torusThickOpenDom := hsub_dom hx_mod
      have hv_t : Filter.Tendsto (fun z => ‖torusThickInvV z‖) l (𝓝 ‖torusThickInvV x‖) :=
        ((hvc.continuousOn.norm.continuousAt (isOpen_torusThickOpenDom.mem_nhds hx_dom)).tendsto).comp hl
      have hφ_t : Filter.Tendsto (fun z => (torusThickInvPhi z) 0) l (𝓝 ((torusThickInvPhi x) 0)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
          (hφc.continuousOn.continuousAt (isOpen_torusThickOpenDom.mem_nhds hx_dom))).tendsto).comp hl
      exact ⟨hx_mod, ge_of_tendsto hv_t (Filter.mem_of_superset hmem' fun z hz => hz.2.1),
        le_of_tendsto hv_t (Filter.mem_of_superset hmem' fun z hz => hz.2.2.1),
        le_of_tendsto hφ_t (Filter.mem_of_superset hmem' fun z hz => hz.2.2.2)⟩
    have hEq_A : modelPuncturedTorus4D ∩ {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvPhi z) 0 ≤ -(1 / 2)} =
        {z : Euc4 | z ∈ modelPuncturedTorus4D ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
          ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvPhi z) 0 ≤ -(1 / 2)} := by
      ext z; constructor
      · rintro ⟨hm, _, h1, h2, h3⟩; exact ⟨hm, h1, h2, h3⟩
      · rintro ⟨hm, h1, h2, h3⟩; exact ⟨hm, hsub_dom hm, h1, h2, h3⟩
    rw [show K_A = S.torusMap j '' _ from rfl, hEq_A]
    exact (hMod_cpt.of_isClosed_subset hcl_in fun _ h => h.1).image_of_continuousOn
      (hF_cont.mono (by exact fun _ h => hMod_W h.1))
  have hKA_sub : K_A ⊆ (S.torusMap j '' W_j) \ (K_prot ∪ B_base) := by
    rintro _ ⟨z, ⟨hz_mod, _, _, hv_hi, hφ_neg⟩, rfl⟩
    refine ⟨⟨z, hMod_W hz_mod, rfl⟩, ?_⟩
    rintro (hKp | hBb)
    · rcases hKp_tor z hz_mod hKp with ⟨p, hEq⟩ | ⟨p, hEq⟩
      · rw [S.basisA_eq j p] at hEq
        have hzeq := S.injOn_torus j (torusBasisAMap_mem_model p) hz_mod hEq
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
          rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
        have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.2)
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ < 2 by linarith)
        have : ‖torusThickInvV z‖ = 1 := by rw [← hzeq]; change ‖torusThickInvV (torusThickMap _ _ _)‖ = 1; rw [hi.2.2, hvn]
        linarith
      · rw [S.basisB_eq j p] at hEq
        have hzeq := S.injOn_torus j (torusBasisBMap_mem_model p) hz_mod hEq
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hi := ft03c2_torusThickInv_leftInverse
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2)
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ < 2 by linarith)
        have : ‖torusThickInvV z‖ = 1 := by rw [← hzeq]; change ‖torusThickInvV (torusThickMap _ _ _)‖ = 1; rw [hi.2.2, hvn]
        linarith
    · have hinter : S.torusMap j z ∈ B_base ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨hBb, ⟨z, hz_mod, rfl⟩⟩
      rw [S.base_inter_torus j] at hinter
      rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq⟩
      let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
            show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm,
            inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
      let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
      have hp_eq : punctureSeamMap g S.genus_pos j q = p := by
        ext i <;> simp only [punctureSeamMap, q, θ_u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hr0 : punctureRadius g ≠ 0 := (punctureRadius_pos S.genus_pos).ne'
        field_simp [hr0]; ring
      have hglue := S.seam_glue j q; rw [hp_eq] at hglue
      let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
      have hz_eq := S.injOn_torus j hz_mod ⟨(sp.1, q.1.2), ⟨sp.2.ge, trivial⟩, rfl⟩ (hEq.symm.trans hglue)
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2] : ‖q.1.2.1‖ < 2)
      have h16 : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 = 1 / 16 := by
        rw [hz_eq, hi.1, hi.2.1]; exact sp.2
      have hge := ft03c2b_torusDist_ge_of_neg_half hφ_neg
      nlinarith [sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖]
  have hΦA_outK : ∀ x ∉ K_A, Φ_A x = x := fun x hx => hΦA_out x fun ⟨z, ⟨hz_int, hdom, h1, h2, _, h4⟩, hEq⟩ =>
    hx ⟨z, ⟨by rcases hz_int with ⟨⟨q, v⟩, ⟨hd, _⟩, rfl⟩; exact ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hd, trivial⟩, rfl⟩,
      hdom, h1, h2, h4⟩, hEq⟩
  obtain ⟨C₁, hFr₁, _, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁⟩ :=
    rb05b_apply_compact_diffeo orient C hGen hKA_cpt (hKA_sub.trans sdiff_subset) hW_obs hW_bdy Φ_A hΦA_outK
  have hC₁_Kp : Disjoint (range C₁.disc.core) K_prot := by
    rw [hCo₁]; exact rb05b_diffeo_disj_fixed hC_Kp fun x hx => hΦA_outK x fun hK => (hKA_sub hK).2 (Or.inl hx)
  -- Now apply `Φ_B` (`coneExpel_B`):
  obtain ⟨Φ_B, hΦB_out, hΦB_exp, hΦB_pres⟩ :=
    p1bStep3_exists_torus_coneExpel_B hWj_o hWj_tor hFW_o hF_cd hinv_cd hleft hright
      hr0 hr1 hr2 hr3 hr4 hw_pos hw_lt1 hw_lt2 hw_lt3
      (fun θ φ v hθn hφn hθ0 ha hv1 => hWB θ φ v hθn hφn hθ0 ha (by linarith))
  let K_B : Set M := S.torusMap j '' (modelPuncturedTorus4D ∩
    {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_hi_r ∧
      (torusThickInvTheta z) 0 ≤ -(1 / 2)})
  have hKB_cpt : IsCompact K_B := by
    have ⟨hθc, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hsub_dom : modelPuncturedTorus4D ⊆ torusThickOpenDom := hMod_W.trans hWj_tor
    have hcl_in : IsClosed {z : Euc4 | z ∈ modelPuncturedTorus4D ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvTheta z) 0 ≤ -(1 / 2)} := by
      refine isClosed_iff_forall_filter.mpr fun x l _ hmem hl => ?_
      have hmem' := Filter.le_principal_iff.mp hmem
      have hx_mod : x ∈ modelPuncturedTorus4D :=
        hMod_cpt.isClosed.mem_of_tendsto hl (Filter.mem_of_superset hmem' fun z hz => hz.1)
      have hx_dom : x ∈ torusThickOpenDom := hsub_dom hx_mod
      have hv_t : Filter.Tendsto (fun z => ‖torusThickInvV z‖) l (𝓝 ‖torusThickInvV x‖) :=
        ((hvc.continuousOn.norm.continuousAt (isOpen_torusThickOpenDom.mem_nhds hx_dom)).tendsto).comp hl
      have hθ_t : Filter.Tendsto (fun z => (torusThickInvTheta z) 0) l (𝓝 ((torusThickInvTheta x) 0)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
          (hθc.continuousOn.continuousAt (isOpen_torusThickOpenDom.mem_nhds hx_dom))).tendsto).comp hl
      exact ⟨hx_mod, ge_of_tendsto hv_t (Filter.mem_of_superset hmem' fun z hz => hz.2.1),
        le_of_tendsto hv_t (Filter.mem_of_superset hmem' fun z hz => hz.2.2.1),
        le_of_tendsto hθ_t (Filter.mem_of_superset hmem' fun z hz => hz.2.2.2)⟩
    have hEq_B : modelPuncturedTorus4D ∩ {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvTheta z) 0 ≤ -(1 / 2)} =
        {z : Euc4 | z ∈ modelPuncturedTorus4D ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
          ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvTheta z) 0 ≤ -(1 / 2)} := by
      ext z; constructor
      · rintro ⟨hm, _, h1, h2, h3⟩; exact ⟨hm, h1, h2, h3⟩
      · rintro ⟨hm, h1, h2, h3⟩; exact ⟨hm, hsub_dom hm, h1, h2, h3⟩
    rw [show K_B = S.torusMap j '' _ from rfl, hEq_B]
    exact (hMod_cpt.of_isClosed_subset hcl_in fun _ h => h.1).image_of_continuousOn
      (hF_cont.mono (by exact fun _ h => hMod_W h.1))
  have hKB_sub : K_B ⊆ (S.torusMap j '' W_j) \ (K_prot ∪ B_base) := by
    rintro _ ⟨z, ⟨hz_mod, _, _, hv_hi, hθ_neg⟩, rfl⟩
    refine ⟨⟨z, hMod_W hz_mod, rfl⟩, ?_⟩
    rintro (hKp | hBb)
    · rcases hKp_tor z hz_mod hKp with ⟨p, hEq⟩ | ⟨p, hEq⟩
      · rw [S.basisA_eq j p] at hEq
        have hzeq := S.injOn_torus j (torusBasisAMap_mem_model p) hz_mod hEq
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
          rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
        have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.2)
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ < 2 by linarith)
        have : ‖torusThickInvV z‖ = 1 := by rw [← hzeq]; change ‖torusThickInvV (torusThickMap _ _ _)‖ = 1; rw [hi.2.2, hvn]
        linarith
      · rw [S.basisB_eq j p] at hEq
        have hzeq := S.injOn_torus j (torusBasisBMap_mem_model p) hz_mod hEq
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hi := ft03c2_torusThickInv_leftInverse
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2)
          (show ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ < 2 by linarith)
        have : ‖torusThickInvV z‖ = 1 := by rw [← hzeq]; change ‖torusThickInvV (torusThickMap _ _ _)‖ = 1; rw [hi.2.2, hvn]
        linarith
    · have hinter : S.torusMap j z ∈ B_base ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨hBb, ⟨z, hz_mod, rfl⟩⟩
      rw [S.base_inter_torus j] at hinter
      rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq⟩
      let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
            show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm,
            inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
      let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
      have hp_eq : punctureSeamMap g S.genus_pos j q = p := by
        ext i <;> simp only [punctureSeamMap, q, θ_u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hr0 : punctureRadius g ≠ 0 := (punctureRadius_pos S.genus_pos).ne'
        field_simp [hr0]; ring
      have hglue := S.seam_glue j q; rw [hp_eq] at hglue
      let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
      have hz_eq := S.injOn_torus j hz_mod ⟨(sp.1, q.1.2), ⟨sp.2.ge, trivial⟩, rfl⟩ (hEq.symm.trans hglue)
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2] : ‖q.1.2.1‖ < 2)
      have h16 : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 = 1 / 16 := by
        rw [hz_eq, hi.1, hi.2.1]; exact sp.2
      have hge := ft03c2b_torusDist_ge_of_neg_half hθ_neg
      nlinarith [sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖]
  have hΦB_outK : ∀ x ∉ K_B, Φ_B x = x := fun x hx => hΦB_out x fun ⟨z, ⟨hz_int, hdom, h1, h2, _, h4⟩, hEq⟩ =>
    hx ⟨z, ⟨by rcases hz_int with ⟨⟨q, v⟩, ⟨hd, _⟩, rfl⟩; exact ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hd, trivial⟩, rfl⟩,
      hdom, h1, h2, h4⟩, hEq⟩
  obtain ⟨C₂, hFr₂, _, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂⟩ :=
    rb05b_apply_compact_diffeo orient C₁ hG₁ hKB_cpt (hKB_sub.trans sdiff_subset) hW_obs hW_bdy Φ_B hΦB_outK
  have hC₂_Kp : Disjoint (range C₂.disc.core) K_prot := by
    rw [hCo₂]; exact rb05b_diffeo_disj_fixed hC₁_Kp fun x hx => hΦB_outK x fun hK => (hKB_sub hK).2 (Or.inl hx)
  -- Helper: pointwise fixed-ness of `Φ_A` on `v 0 ≤ 0` or `‖v‖ < r_lo` or `d < 9/4`:
  have hΦA_fix_of : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      (‖v‖ < r_lo ∨ v 0 ≤ 0 ∨ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 9 / 4) →
      Φ_A (S.torusMap j (torusThickMap θ φ v)) = S.torusMap j (torusThickMap θ φ v) :=
    fun θ φ v hθn hφn hv1 hds hcond => by
      refine hΦA_out _ fun ⟨z, ⟨hz_int, _, hrl, _, hv0_pos, hφ_neg⟩, hEq⟩ => ?_
      have hz_mod : z ∈ modelPuncturedTorus4D := by
        rcases hz_int with ⟨⟨q, w⟩, ⟨hd, _⟩, rfl⟩; exact ⟨(q, w), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hd, trivial⟩, rfl⟩
      have hmod_this : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus j hz_mod hmod_this hEq
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      rw [hzeq, hi.2.2] at hrl hv0_pos
      rw [hzeq, hi.2.1] at hφ_neg
      rcases hcond with h1 | h2 | h3
      · linarith
      · linarith
      · have hge := ft03c2b_torusDist_ge_of_neg_half hφ_neg
        nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
  have hΦB_fix_of : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      (‖v‖ < r_lo ∨ 0 ≤ v 0 ∨ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 9 / 4) →
      Φ_B (S.torusMap j (torusThickMap θ φ v)) = S.torusMap j (torusThickMap θ φ v) :=
    fun θ φ v hθn hφn hv1 hds hcond => by
      refine hΦB_out _ fun ⟨z, ⟨hz_int, _, hrl, _, hv0_neg, hθ_neg⟩, hEq⟩ => ?_
      have hz_mod : z ∈ modelPuncturedTorus4D := by
        rcases hz_int with ⟨⟨q, w⟩, ⟨hd, _⟩, rfl⟩; exact ⟨(q, w), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hd, trivial⟩, rfl⟩
      have hmod_this : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus j hz_mod hmod_this hEq
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      rw [hzeq, hi.2.2] at hrl hv0_neg
      rw [hzeq, hi.1] at hθ_neg
      rcases hcond with h1 | h2 | h3
      · linarith
      · linarith
      · have hge := ft03c2b_torusDist_ge_of_neg_half hθ_neg
        nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
  -- Verify ALL 4 cleared regions for `C₂`:
  have hC₂_no_smallV : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 → ‖v‖ < ε_r_R →
      S.torusMap j (torusThickMap θ φ v) ∉ range C₂.disc.core := fun θ φ v hθn hφn hds hvlt hmem => by
    rw [hCo₂, hCo₁] at hmem
    rcases hmem with ⟨_, ⟨y, hyC, rfl⟩, hEq⟩
    have hfixB := hΦB_fix_of θ φ v hθn hφn (by linarith) hds (Or.inl hvlt)
    have hfixA := hΦA_fix_of θ φ v hθn hφn (by linarith) hds (Or.inl hvlt)
    have hy_eq : y = S.torusMap j (torusThickMap θ φ v) :=
      Φ_A.injective ((Φ_B.injective (hEq.trans hfixB.symm)).trans hfixA.symm)
    exact hC_no_smallV θ φ v hθn hφn hds (by dsimp [ε_r_R] at hvlt; linarith) (hy_eq ▸ hyC)
  have hC₂_no_seam : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * δ_seam →
      S.torusMap j (torusThickMap θ φ v) ∉ range C₂.disc.core := fun θ φ v hθn hφn hv1 hds hle hmem => by
    rw [hCo₂, hCo₁] at hmem
    rcases hmem with ⟨_, ⟨y, hyC, rfl⟩, hEq⟩
    have hlt94 : ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 9 / 4 := by linarith
    have hfixB := hΦB_fix_of θ φ v hθn hφn hv1 hds (Or.inr (Or.inr hlt94))
    have hfixA := hΦA_fix_of θ φ v hθn hφn hv1 hds (Or.inr (Or.inr hlt94))
    have hy_eq : y = S.torusMap j (torusThickMap θ φ v) :=
      Φ_A.injective ((Φ_B.injective (hEq.trans hfixB.symm)).trans hfixA.symm)
    exact hC_no_seam θ φ v hθn hφn hv1 hds hle (hy_eq ▸ hyC)
  have hC₂_no_coneA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      φ 0 < 0 → 0 < v 0 →
      ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ < c_hi →
      S.torusMap j (torusThickMap θ φ v) ∉ range C₂.disc.core := fun θ φ v hθn hφn hv1 hds hφ0 hv0 hcone hmem => by
    by_cases hv_sm : ‖v‖ < ε_r_R
    · exact hC₂_no_smallV θ φ v hθn hφn hds hv_sm hmem
    · push Not at hv_sm
      rw [hCo₂, hCo₁] at hmem
      rcases hmem with ⟨_, ⟨y, hyC, rfl⟩, hEq⟩
      have hfixB := hΦB_fix_of θ φ v hθn hφn hv1 hds (Or.inr (Or.inl hv0.le))
      have hΦAy : Φ_A y = S.torusMap j (torusThickMap θ φ v) := Φ_B.injective (hEq.trans hfixB.symm)
      have hzW : torusThickMap θ φ v ∈ W_j :=
        hMod_W ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      by_cases hv_lo : ‖v‖ < r_lo_in
      · obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hy_eq, hcond⟩ := hΦA_pres y θ φ v hθn hφn hv1 hzW hΦAy
        obtain ⟨hφ₀_neg, _, _⟩ := hcond hφ0 hv0 hcone.le
        have hds0 : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hφ₀_neg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
        exact hC_no_smallV θ φ₀ v₀ hθn hφ₀n hds0 (by dsimp [r_lo_in] at hv_lo; linarith) (hy_eq ▸ hyC)
      · push Not at hv_lo
        by_cases hv_mid : ‖v‖ ≤ r_hi_in
        · obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hφ₀_neg, hv₀_pos, hcone0, hy_eq⟩ :=
            hΦA_exp y θ φ v hθn hφn hv_lo hv_mid hφ0 hv0 hcone.le hΦAy
          have hβ0 : |torusUnitAngle φ₀| ≤ w₀ := by
            have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ₀) (torusUnitAngle (-(‖v₀‖⁻¹ • v₀)))) 0
            simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero] at this
            dsimp [ε_w, mkEuc2] at hcone0; linarith [hw0]
          have hσ0 : |torusUnitAngle (-(‖v₀‖⁻¹ • v₀))| ≤ w₀ := by
            have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ₀) (torusUnitAngle (-(‖v₀‖⁻¹ • v₀)))) 1
            simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
            dsimp [ε_w, mkEuc2] at hcone0; linarith [hw0]
          have hv₀_pos_n : 0 < ‖v₀‖ := by dsimp [r_lo_in] at hv_lo; linarith
          have hv₀1_le : |v₀ 1| ≤ w₀ := by
            have hrot := rotAngle2D_torusUnitAngle
              (by rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos_n.le), inv_mul_cancel₀ hv₀_pos_n.ne'] :
                ‖-(‖v₀‖⁻¹ • v₀)‖ = 1)
              (by simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; linarith [mul_pos (inv_pos.mpr hv₀_pos_n) hv₀_pos])
            have h1 := congrArg (fun w : Euc2 => w 1) hrot
            simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1
            have hv1_eq : v₀ 1 = ‖v₀‖ * Real.sin (torusUnitAngle (-(‖v₀‖⁻¹ • v₀))) := by
              have hsin : -Real.sin (torusUnitAngle (-(‖v₀‖⁻¹ • v₀))) = -(‖v₀‖⁻¹ * v₀ 1) := by linarith
              have hmul := congrArg (fun x => ‖v₀‖ * x) (neg_inj.mp hsin)
              dsimp only at hmul
              rw [← mul_assoc, mul_inv_cancel₀ hv₀_pos_n.ne', one_mul] at hmul; exact hmul.symm
            rw [hv1_eq, abs_mul, abs_of_pos hv₀_pos_n]
            calc ‖v₀‖ * |Real.sin (torusUnitAngle (-(‖v₀‖⁻¹ • v₀)))|
                ≤ 1 * |torusUnitAngle (-(‖v₀‖⁻¹ • v₀))| :=
                  mul_le_mul (by linarith) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
              _ ≤ w₀ := by linarith
          exact disjoint_left.mp hC_slabA (hy_eq ▸ hyC)
            ⟨torusThickMap θ φ₀ v₀, ⟨θ, φ₀, v₀, hθn, hφ₀n, by linarith, hβ0, hv₀1_le, hv₀_pos.le, by linarith, rfl⟩, rfl⟩
        · push Not at hv_mid
          obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hy_eq, hcond⟩ := hΦA_pres y θ φ v hθn hφn hv1 hzW hΦAy
          obtain ⟨hφ₀_neg, hv₀_pos, hcone0⟩ := hcond hφ0 hv0 hcone.le
          exact hC_no_nbhdA θ φ₀ v₀ hθn hφ₀n (by dsimp [r_hi_in] at hv_mid; linarith) (by linarith)
            (by linarith) hv₀_pos (by dsimp [c_hi] at hcone; linarith) (hy_eq ▸ hyC)
  have hC₂_no_coneB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      θ 0 < 0 → v 0 < 0 →
      ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ < c_hi →
      S.torusMap j (torusThickMap θ φ v) ∉ range C₂.disc.core := fun θ φ v hθn hφn hv1 hds hθ0 hv0 hcone hmem => by
    by_cases hv_sm : ‖v‖ < ε_r_R
    · exact hC₂_no_smallV θ φ v hθn hφn hds hv_sm hmem
    · push Not at hv_sm
      rw [hCo₂, hCo₁] at hmem
      rcases hmem with ⟨_, ⟨y, hyC, rfl⟩, hEq⟩
      have hzW : torusThickMap θ φ v ∈ W_j :=
        hMod_W ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hds, trivial⟩, rfl⟩
      by_cases hv_lo : ‖v‖ < r_lo_in
      · obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hΦAy, hcond⟩ := hΦB_pres (Φ_A y) θ φ v hθn hφn hv1 hzW hEq
        obtain ⟨hθ₀_neg, hv₀_neg, _⟩ := hcond hθ0 hv0 hcone.le
        have hds0 : (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hθ₀_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
        have hfixA := hΦA_fix_of θ₀ φ v₀ hθ₀n hφn (by linarith) hds0 (Or.inr (Or.inl hv₀_neg.le))
        have hy_eq : y = S.torusMap j (torusThickMap θ₀ φ v₀) := Φ_A.injective (hΦAy.trans hfixA.symm)
        exact hC_no_smallV θ₀ φ v₀ hθ₀n hφn hds0 (by dsimp [r_lo_in] at hv_lo; linarith) (hy_eq ▸ hyC)
      · push Not at hv_lo
        by_cases hv_mid : ‖v‖ ≤ r_hi_in
        · obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hθ₀_neg, hv₀_neg, hcone0, hΦAy⟩ :=
            hΦB_exp (Φ_A y) θ φ v hθn hφn hv_lo hv_mid hθ0 hv0 hcone.le hEq
          have hds0 : (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
            have := ft03c2b_torusDist_ge_of_neg_half hθ₀_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
          have hfixA := hΦA_fix_of θ₀ φ v₀ hθ₀n hφn (by linarith) hds0 (Or.inr (Or.inl hv₀_neg.le))
          have hy_eq : y = S.torusMap j (torusThickMap θ₀ φ v₀) := Φ_A.injective (hΦAy.trans hfixA.symm)
          have hα0 : |torusUnitAngle θ₀| ≤ w₀ := by
            have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle θ₀) (torusUnitAngle (‖v₀‖⁻¹ • v₀))) 0
            simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero] at this
            dsimp [ε_w, mkEuc2] at hcone0; linarith [hw0]
          have hσ0 : |torusUnitAngle (‖v₀‖⁻¹ • v₀)| ≤ w₀ := by
            have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle θ₀) (torusUnitAngle (‖v₀‖⁻¹ • v₀))) 1
            simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
            dsimp [ε_w, mkEuc2] at hcone0; linarith [hw0]
          have hv₀_pos_n : 0 < ‖v₀‖ := by dsimp [r_lo_in] at hv_lo; linarith
          have hv₀1_le : |v₀ 1| ≤ w₀ := by
            have hrot := rotAngle2D_torusUnitAngle
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos_n.le), inv_mul_cancel₀ hv₀_pos_n.ne'] :
                ‖‖v₀‖⁻¹ • v₀‖ = 1)
              (by simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith [inv_pos.mpr hv₀_pos_n])
            have h1 := congrArg (fun w : Euc2 => w 1) hrot
            simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              PiLp.smul_apply, smul_eq_mul] at h1
            have hv1_eq : v₀ 1 = -(‖v₀‖ * Real.sin (torusUnitAngle (‖v₀‖⁻¹ • v₀))) := by
              have hsin : -Real.sin (torusUnitAngle (‖v₀‖⁻¹ • v₀)) = ‖v₀‖⁻¹ * v₀ 1 := by linarith
              have hmul := congrArg (fun x => ‖v₀‖ * x) hsin
              dsimp only at hmul
              rw [← mul_assoc, mul_inv_cancel₀ hv₀_pos_n.ne', one_mul] at hmul; linarith
            rw [hv1_eq, abs_neg, abs_mul, abs_of_pos hv₀_pos_n]
            calc ‖v₀‖ * |Real.sin (torusUnitAngle (‖v₀‖⁻¹ • v₀))|
                ≤ 1 * |torusUnitAngle (‖v₀‖⁻¹ • v₀)| :=
                  mul_le_mul (by linarith) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
              _ ≤ w₀ := by linarith
          exact disjoint_left.mp hC_slabB (hy_eq ▸ hyC)
            ⟨torusThickMap θ₀ φ v₀, ⟨θ₀, φ, v₀, hθ₀n, hφn, by linarith, hα0, hv₀1_le, hv₀_neg.le, by linarith, rfl⟩, rfl⟩
        · push Not at hv_mid
          obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hΦAy, hcond⟩ := hΦB_pres (Φ_A y) θ φ v hθn hφn hv1 hzW hEq
          obtain ⟨hθ₀_neg, hv₀_neg, hcone0⟩ := hcond hθ0 hv0 hcone.le
          have hds0 : (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
            have := ft03c2b_torusDist_ge_of_neg_half hθ₀_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
          have hfixA := hΦA_fix_of θ₀ φ v₀ hθ₀n hφn (by linarith) hds0 (Or.inr (Or.inl hv₀_neg.le))
          have hy_eq : y = S.torusMap j (torusThickMap θ₀ φ v₀) := Φ_A.injective (hΦAy.trans hfixA.symm)
          exact hC_no_nbhdB θ₀ φ v₀ hθ₀n hφn (by dsimp [r_hi_in] at hv_mid; linarith) (by linarith)
            (by linarith) hv₀_neg (by dsimp [c_hi] at hcone; linarith) (hy_eq ▸ hyC)
  -- Step 6: Apply `Φ_R` (`routeB_exists_torus_radialExpel_rayPres`)!
  obtain ⟨Φ_R, hΦR_out, hΦR_ray, hΦR_exp⟩ :=
    routeB_exists_torus_radialExpel_rayPres (c_hi := c_hi) hWj_o hWj_tor hFW_o hF_cd hinv_cd hleft hright
      hεrR0 hεrR1 h1R hR2 hδseam0 (by dsimp [c_lo]; positivity) (by dsimp [c_lo, c_hi]; linarith)
      (by dsimp [c_hi]; linarith [hδ₁_32]) (hKT2_safe.trans inter_subset_left)
  let K_R : Set M := S.torusMap j '' ft03c2_torusT2Support ε_r_R R_r δ_seam c_lo
  have hKR_cpt : IsCompact K_R :=
    (ft03c2_torusT2Support_isCompact hεrR0 (by linarith)).image_of_continuousOn
      (hF_cont.mono (hKT2_safe.trans inter_subset_left))
  have hKR_sub : K_R ⊆ (S.torusMap j '' W_j) \ (K_prot ∪ B_base) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, (hKT2_safe hz).1, rfl⟩, (hKT2_safe hz).2⟩
  obtain ⟨C₃, hFr₃, _, hCo₃, hCopt₃, hG₃, hsi₃, hgm₃⟩ :=
    rb05b_apply_compact_diffeo orient C₂ hG₂ hKR_cpt (hKR_sub.trans sdiff_subset) hW_obs hW_bdy Φ_R hΦR_out
  have hC₃_Kp : Disjoint (range C₃.disc.core) K_prot := by
    rw [hCo₃]; exact rb05b_diffeo_disj_fixed hC₂_Kp fun x hx => hΦR_out x fun hK => (hKR_sub hK).2 (Or.inl hx)
  -- Verify `Disjoint (range C₃.disc.core) (S.torusMap j '' modelPuncturedTorus4D)` in 4 clean cases!
  have hC₃_disj_tor : Disjoint (range C₃.disc.core) (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [hCo₃, disjoint_left]
    rintro _ ⟨y, hyC₂, hΦRy⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hds, _⟩, rfl⟩, hEq⟩
    have hθn : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφn : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hzW : torusThickMap θ.1 φ.1 v.1 ∈ W_j := hMod_W ⟨((θ, φ), v), ⟨hds, trivial⟩, rfl⟩
    have hΦeq : Φ_R y = S.torusMap j (torusThickMap θ.1 φ.1 v.1) := hΦRy.trans hEq.symm
    by_cases hsm : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + 2 * δ_seam
    · obtain ⟨t, ⟨ht0, ht1⟩, hy_eq⟩ := hΦR_ray y θ.1 φ.1 v.1 hθn hφn hv1 hzW hΦeq
      have htv1 : ‖t • v.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg v.1]
      exact hC₂_no_seam θ.1 φ.1 (t • v.1) hθn hφn htv1 hds hsm.le (hy_eq ▸ hyC₂)
    · push Not at hsm
      by_cases hcA : φ.1 0 < 0 ∧ 0 < v.1 0 ∧
          ‖mkEuc2 (torusUnitAngle φ.1) (torusUnitAngle (-(‖v.1‖⁻¹ • v.1)))‖ < c_hi
      · obtain ⟨t, ⟨ht0, ht1⟩, hy_eq⟩ := hΦR_ray y θ.1 φ.1 v.1 hθn hφn hv1 hzW hΦeq
        have htv1 : ‖t • v.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg v.1]
        have htv0 : 0 < (t • v.1) 0 := by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos ht0 hcA.2.1
        have hunit : ‖t • v.1‖⁻¹ • (t • v.1) = ‖v.1‖⁻¹ • v.1 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_inv, smul_smul,
            show t⁻¹ * ‖v.1‖⁻¹ * t = ‖v.1‖⁻¹ by field_simp [ht0.ne']]
        exact hC₂_no_coneA θ.1 φ.1 (t • v.1) hθn hφn htv1 hds hcA.1 htv0 (hunit.symm ▸ hcA.2.2) (hy_eq ▸ hyC₂)
      · by_cases hcB : θ.1 0 < 0 ∧ v.1 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ.1) (torusUnitAngle (‖v.1‖⁻¹ • v.1))‖ < c_hi
        · obtain ⟨t, ⟨ht0, ht1⟩, hy_eq⟩ := hΦR_ray y θ.1 φ.1 v.1 hθn hφn hv1 hzW hΦeq
          have htv1 : ‖t • v.1‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg v.1]
          have htv0 : (t • v.1) 0 < 0 := by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht0 hcB.2.1
          have hunit : ‖t • v.1‖⁻¹ • (t • v.1) = ‖v.1‖⁻¹ • v.1 := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_inv, smul_smul,
              show t⁻¹ * ‖v.1‖⁻¹ * t = ‖v.1‖⁻¹ by field_simp [ht0.ne']]
          exact hC₂_no_coneB θ.1 φ.1 (t • v.1) hθn hφn htv1 hds hcB.1 htv0 (hunit.symm ▸ hcB.2.2) (hy_eq ▸ hyC₂)
        · obtain ⟨v₀, hv₀_lt, hy_eq⟩ := hΦR_exp y θ.1 φ.1 v.1 hθn hφn hv1 hzW hsm hcA hcB hΦeq
          exact hC₂_no_smallV θ.1 φ.1 v₀ hθn hφn hds hv₀_lt (hy_eq ▸ hyC₂)
  let K_tot : Set M := K_A ∪ K_B ∪ K_R
  let Φ_tot : SmoothDiffeo4D M := (Φ_A.trans Φ_B).trans Φ_R
  have hKtot_sub : K_tot ⊆ (S.torusMap j '' W_j) \ (K_prot ∪ B_base) :=
    union_subset (union_subset hKA_sub hKB_sub) hKR_sub
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    change Φ_R (Φ_B (Φ_A x)) = x
    rw [hΦA_outK x fun h => hx (Or.inl (Or.inl h)),
      hΦB_outK x fun h => hx (Or.inl (Or.inr h)),
      hΦR_out x fun h => hx (Or.inr h)]
  have hFr_tot : range C₃.disc.framing = Φ_tot '' range C.disc.framing := by
    rw [hFr₃, hFr₂, hFr₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
  refine ⟨K_tot, Φ_tot, C₃, (hKA_cpt.union hKB_cpt).union hKR_cpt, hKtot_sub, hΦtot_out, hFr_tot, ?_,
    by rw [hCo₃, hCo₂, hCo₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
    fun u => by rw [hCopt₃, hCopt₂, hCopt₁]; rfl,
    hG₃, hsi₃.trans (hsi₂.trans hsi₁), hgm₃.trans (hgm₂.trans hgm₁), hC₃_Kp, hC₃_disj_tor⟩
  rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
  by_cases hyK : y ∈ K_tot
  · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
  · left; rw [hΦtot_out y hyK]; exact hy

/-! ## Section 3 — Full Surface-Stage Base (`‖u‖ ≤ R_cut`) & Torus Thickening Expulsion -/

private lemma rb05b_punctureCenter_dist_ge {g : ℕ} (hg : 1 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    4 * punctureRadius g ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_nat : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
    have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have h0 : |(punctureCenter g j₁ - punctureCenter g j₂) 0| =
      (2 / (8 * (g : ℝ))) * |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
    have hsub : (punctureCenter g j₁ - punctureCenter g j₂) 0 =
        (2 / (8 * (g : ℝ))) * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) := by
      simp only [punctureCenter, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
      field_simp [hg'.ne']; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
  have hle := ft03c2_abs_le_norm (punctureCenter g j₁ - punctureCenter g j₂) 0
  rw [h0] at hle
  have h4r : 4 * punctureRadius g = 2 / (8 * (g : ℝ)) := by
    unfold punctureRadius; field_simp [hg'.ne']; ring
  nlinarith [show (0 : ℝ) < 2 / (8 * (g : ℝ)) by positivity]

private lemma rb05b_baseCutoff_smooth {g : ℕ} (hg : 1 ≤ g) {R_cut δ_u : ℝ}
    (hR_lo : 1 / 2 ≤ R_cut) (hδ0 : 0 < δ_u) (hδ_small : δ_u < punctureRadius g / 2) :
    ∃ χ : Euc2 → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ u : Euc2, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u : Euc2, ‖u‖ ≤ R_cut → (∀ j : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j‖) → χ u = 1) ∧
      (∀ u : Euc2, χ u ≠ 0 →
        ‖u‖ ≤ R_cut + δ_u ∧ ∀ j : Fin g, punctureRadius g - δ_u ≤ ‖u - punctureCenter g j‖) := by
  let r_p := punctureRadius g
  have hrp0 : 0 < r_p := punctureRadius_pos hg
  let f_out : Euc2 → ℝ := fun u => Real.smoothTransition ((R_cut + δ_u - ‖u‖) / δ_u)
  let f_in (j : Fin g) : Euc2 → ℝ := fun u =>
    Real.smoothTransition ((‖u - punctureCenter g j‖ - (r_p - δ_u)) / δ_u)
  let χ : Euc2 → ℝ := fun u => f_out u * ∏ j : Fin g, f_in j u
  have hfout_cd : ContDiff ℝ ∞ f_out := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < R_cut / 2
    · have hev : f_out =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with w hw
        dsimp [f_out]
        exact Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hu
      have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; linarith
      exact Real.smoothTransition.contDiff.contDiffAt.comp u
        ((contDiffAt_const.sub (contDiffAt_norm ℝ hne)).div_const δ_u)
  have hfin_cd (j : Fin g) : ContDiff ℝ ∞ (f_in j) := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u - punctureCenter g j‖ < r_p - δ_u
    · have hev : f_in j =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hu] with w hw
        change ‖w - punctureCenter g j‖ < r_p - δ_u at hw
        dsimp [f_in]
        exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hu
      have hne : u - punctureCenter g j ≠ 0 := fun h => by rw [h, norm_zero] at hu; linarith
      exact Real.smoothTransition.contDiff.contDiffAt.comp u
        ((((contDiffAt_norm ℝ hne).comp u (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_const).div_const δ_u)
  have hprod_cd : ∀ s : Finset (Fin g), ContDiff ℝ ∞ (fun u => ∏ j ∈ s, f_in j u) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      have : (fun u => ∏ j ∈ insert a s, f_in j u) = fun u => f_in a u * ∏ j ∈ s, f_in j u := by
        funext u; exact Finset.prod_insert ha
      rw [this]; exact (hfin_cd a).mul ih
  have hχ_cd : ContDiff ℝ ∞ χ := hfout_cd.mul (hprod_cd Finset.univ)
  refine ⟨χ, hχ_cd, fun u => ?_, fun u huR hup => ?_, fun u hne => ?_⟩
  · have h1 : 0 ≤ f_out u := Real.smoothTransition.nonneg _
    have h2 : f_out u ≤ 1 := Real.smoothTransition.le_one _
    have h34 : ∀ s : Finset (Fin g), 0 ≤ (∏ j ∈ s, f_in j u) ∧ (∏ j ∈ s, f_in j u) ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 := Real.smoothTransition.nonneg ((‖u - punctureCenter g a‖ - (r_p - δ_u)) / δ_u)
        have ha1 := Real.smoothTransition.le_one ((‖u - punctureCenter g a‖ - (r_p - δ_u)) / δ_u)
        exact ⟨mul_nonneg ha0 ih.1, by nlinarith⟩
    have h3 : 0 ≤ ∏ j : Fin g, f_in j u := (h34 Finset.univ).1
    have h4 : ∏ j : Fin g, f_in j u ≤ 1 := (h34 Finset.univ).2
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  · dsimp only [χ]
    have h1 : f_out u = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
    have h2 : ∀ j : Fin g, f_in j u = 1 := fun j =>
      Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith [hup j]))
    simp [h1, h2]
  · constructor
    · by_contra hgt; push Not at hgt
      apply hne; dsimp [χ, f_out]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), zero_mul]
    · intro j; by_contra hlt; push Not at hlt
      apply hne; dsimp [χ]
      have hj0 : f_in j u = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]

private lemma rb05b_exists_torus_pushOff_openEmb
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb) :
    ∃ (W_big : Fin S.toThickened.genus → Set Euc4) (inv_big : Fin S.toThickened.genus → M → Euc4)
      (ρ_big : ℝ),
      0 < ρ_big ∧ ρ_big ≤ 1 / 16 ∧
      (∀ j, IsOpen (W_big j) ∧ modelPuncturedTorus4D ⊆ W_big j ∧
        W_big j ⊆ S.torusOpenDom j ∧ W_big j ⊆ torusThickOpenDom ∧
        IsOpen (S.torusMap j '' W_big j) ∧
        S.torusMap j '' W_big j ⊆ V_amb ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big j) (S.torusMap j '' W_big j) ∧
        (∀ z ∈ W_big j, inv_big j (S.torusMap j z) = z) ∧
        (∀ y ∈ S.torusMap j '' W_big j, S.torusMap j (inv_big j y) = y)) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus =>
        Disjoint (S.torusMap j₁ '' W_big j₁) (S.torusMap j₂ '' W_big j₂)) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hcl.isCompact.prod isCompact_univ).image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have htor_sub_tdom : modelPuncturedTorus4D ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
    exact ft03c2_torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by linarith [mem_closedBall_zero_iff.mp v.2])
  have hKtor_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  have hδ_h : ∀ j : Fin g, ∃ δ > 0,
      Metric.thickening δ (S.torusMap j '' modelPuncturedTorus4D) ⊆
        V_amb ∩ (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ := fun j => by
    have hcl : IsClosed (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun l => (hKtor_cpt l.1).isClosed
    refine (hKtor_cpt j).exists_thickening_subset_open (hVamb_open.inter hcl.isOpen_compl) fun y hy => ⟨hVamb_tor j hy, ?_⟩
    intro hU; rcases mem_iUnion.mp hU with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl hy
  choose δ_h hδh_pos hδh_sub using hδ_h
  let sδ : Finset ℝ := Finset.univ.image δ_h
  have hsδ_ne : sδ.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let δ_all : ℝ := sδ.min' hsδ_ne
  have hδall_pos : 0 < δ_all := by
    dsimp only [δ_all]; rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδh_pos j
  have hδall_le : ∀ j : Fin g, δ_all ≤ δ_h j := fun j =>
    Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let V_j : Fin g → Set M := fun j => Metric.thickening (δ_all / 2) (S.torusMap j '' modelPuncturedTorus4D)
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun _ => Metric.isOpen_thickening
  have hVj_sub : ∀ j : Fin g, V_j j ⊆ V_amb := fun j =>
    (Metric.thickening_mono (by linarith only [hδall_pos, hδall_le j]) _).trans ((hδh_sub j).trans inter_subset_left)
  have hVj_pw : Pairwise (fun j₁ j₂ : Fin g => Disjoint (V_j j₁) (V_j j₂)) := fun j k hjk => by
    dsimp only; rw [Set.disjoint_left]; intro x hxj hxk
    rcases Metric.mem_thickening_iff.mp hxj with ⟨a, ha, hda⟩
    rcases Metric.mem_thickening_iff.mp hxk with ⟨b, hb, hdb⟩
    have hab : dist b a < δ_h j := by
      calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm b x]
        _ < δ_all / 2 + δ_all / 2 := add_lt_add hdb hda
        _ = δ_all := by ring
        _ ≤ δ_h j := hδall_le j
    exact (hδh_sub j (Metric.mem_thickening_iff.mpr ⟨a, ha, hab⟩)).2 (mem_iUnion.mpr ⟨⟨k, Ne.symm hjk⟩, hb⟩)
  have hW_ex : ∀ j : Fin g, ∃ (W : Set Euc4) (inv : M → Euc4) (δ : ℝ),
      0 < δ ∧ IsOpen W ∧ modelPuncturedTorus4D ⊆ W ∧
      W ⊆ S.torusOpenDom j ∧ W ⊆ torusThickOpenDom ∧
      IsOpen (S.torusMap j '' W) ∧ S.torusMap j '' W ⊆ V_j j ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (S.torusMap j '' W) ∧
      (∀ z ∈ W, inv (S.torusMap j z) = z) ∧
      (∀ y ∈ S.torusMap j '' W, S.torusMap j (inv y) = y) ∧
      Metric.thickening δ modelPuncturedTorus4D ⊆ W := fun j => by
    let U0 : Set Euc4 := (S.torusOpenDom j ∩ torusThickOpenDom) ∩ S.torusMap j ⁻¹' V_j j
    have hU0_open : IsOpen U0 :=
      (S.contMDiffOn_torusMap j).continuousOn.mono inter_subset_left |>.isOpen_inter_preimage
        ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom) (hVj_open j)
    have htor_U0 : modelPuncturedTorus4D ⊆ U0 := fun z hz =>
      ⟨⟨S.torus_subset_dom j hz, htor_sub_tdom hz⟩,
        Metric.self_subset_thickening (by positivity) _ ⟨z, hz, rfl⟩⟩
    obtain ⟨W, inv, hW_open, htor_W, hW_U0, -, hFW_open, hinv_cd, hleft, hright⟩ :=
      exists_open_diffeo_of_compact_injOn hU0_open htor_cpt htor_U0
        ((S.contMDiffOn_torusMap j).mono (inter_subset_left.trans inter_subset_left))
        (fun z hz => S.bij_fderiv_torusMap j z hz.1.1) (S.injOn_torus j)
    obtain ⟨δ, hδ0, hδ_sub⟩ := htor_cpt.exists_thickening_subset_open hW_open htor_W
    exact ⟨W, inv, δ, hδ0, hW_open, htor_W, fun _ hz => (hW_U0 hz).1.1, fun _ hz => (hW_U0 hz).1.2,
      hFW_open, by rintro _ ⟨z, hz, rfl⟩; exact (hW_U0 hz).2, hinv_cd, hleft, hright, hδ_sub⟩
  choose W_big inv_big δ_W hδW_pos hW_open htor_W hW_dom hW_tdom hFW_open hFW_Vj hinv_cd hleft hright hδW_sub using hW_ex
  let sW : Finset ℝ := Finset.univ.image δ_W
  have hsW_ne : sW.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let ρ_big : ℝ := min (1 / 16) (sW.min' hsW_ne)
  have hρbig_pos : 0 < ρ_big := by
    refine lt_min (by norm_num) ?_
    rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδW_pos j
  have hρbig_le16 : ρ_big ≤ 1 / 16 := min_le_left _ _
  have hthick_mem : ∀ (j : Fin g) (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j := fun j θ φ v hθ hφ hpunct hv => by
    let v1 : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv1_le : ‖v1‖ ≤ 1 := by
      dsimp only [v1]; split_ifs with h
      · exact h
      · push Not at h
        have hpos : 0 < ‖v‖ := lt_trans zero_lt_one h
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hv_diff : ‖v - v1‖ ≤ ρ_big := by
      dsimp only [v1]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hρbig_pos.le
      · push Not at h
        have hpos : 0 < ‖v‖ := lt_trans zero_lt_one h
        have hsub : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [h]),
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith only [hv]
    have hm1 : torusThickMap θ φ v1 ∈ modelPuncturedTorus4D :=
      ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v1, mem_closedBall_zero_iff.mpr hv1_le⟩), ⟨hpunct, trivial⟩, rfl⟩
    apply hδW_sub j
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ φ v1, hm1, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v1‖ ^ 2 := by
      unfold torusThickMap
      have h1 : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ = ((1 / 4 : ℝ) * (v 0 - v1 0)) • θ := by
        rw [← sub_smul]; congr 1; ring
      have h2 : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ = ((1 / 4 : ℝ) * (v 1 - v1 1)) • φ := by
        rw [← sub_smul]; congr 1; ring
      have hn := rb05b_euc4_sub_norm_sq ((1 + (1 / 4 : ℝ) * v 0) • θ) ((1 + (1 / 4 : ℝ) * v 1) • φ)
        ((1 + (1 / 4 : ℝ) * v1 0) • θ) ((1 + (1 / 4 : ℝ) * v1 1) • φ)
      rw [hn, h1, h2, norm_smul, norm_smul, hθ, hφ, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, rb05b_euc2_norm_sq]
      simp only [PiLp.sub_apply]; ring
    have hnorm : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ = (1 / 4 : ℝ) * ‖v - v1‖ := by
      nlinarith only [hsq, norm_nonneg (torusThickMap θ φ v - torusThickMap θ φ v1), norm_nonneg (v - v1)]
    rw [hnorm]
    have hρ_δ : ρ_big ≤ δ_W j := (min_le_right _ _).trans (Finset.min'_le sW _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    linarith only [hv_diff, hρ_δ, hδW_pos j]
  refine ⟨W_big, inv_big, ρ_big, hρbig_pos, hρbig_le16,
    fun j => ⟨hW_open j, htor_W j, hW_dom j, hW_tdom j, hFW_open j, (hFW_Vj j).trans (hVj_sub j), hinv_cd j, hleft j, hright j⟩,
    fun j₁ j₂ hne => (hVj_pw hne).mono (hFW_Vj j₁) (hFW_Vj j₂), ?_, ?_⟩
  · intro j θ φ v hθ hφ hθ0 hα hv
    have hle := ft03c2_theta0_le_neg_half hθ hθ0 hα
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have := ft03c2b_torusDist_ge_of_neg_half hle; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv
  · intro j θ φ v hθ hφ hφ0 hβ hv
    have hle := ft03c2_theta0_le_neg_half hφ hφ0 hβ
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have := ft03c2b_torusDist_ge_of_neg_half hle; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv

set_option maxHeartbeats 2400000 in
/-- **Surface-Stage Base (`‖u‖ ≤ R_cut`) & All-Tori Full Thickening Expulsion
(`routeB_expel_surfaceStage_base_and_tori`)**:
Given a generic cap `C` already avoiding `K_prot`, `S.toThickened.coreSurface`, `basisA / basisB`,
and `A_slab / B_slab` of width `w₀ ∈ (0, 1/16)` on every handle `j : Fin g`, expels `range C.disc.core`
completely off:
1. `S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p | ‖(p.1 : Euc2)‖ ≤ R_cut}))`,
2. `⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D`, and
3. `S.toThickened.coreSurface` (preserved because base radial expulsion fixes `v = 0` pointwise!),
for ANY `R_cut ∈ [1/2, 1]` (`R_cut = 1` for Stage-2 full thickening; `R_cut = 3/4` for Stage-1)! -/
theorem routeB_expel_surfaceStage_base_and_tori
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {R_cut : ℝ} (hR_lo : 1 / 2 ≤ R_cut) (hR_hi : R_cut ≤ 1)
    {Ω_S K_prot : Set M}
    {b_C : FramedDiskBoundary M K_obs}
    (hΩS_o : IsOpen Ω_S) (hS_sub_Ω : S.toThickened.thickening ⊆ Ω_S)
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bdy : Disjoint Ω_S (range b_C.map))
    (hKp_cl : IsClosed K_prot)
    (hKp_disj_base : Disjoint K_prot
      (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}))))
    (hKp_tor : ∀ j : Fin S.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S.torusMap j z ∈ K_prot →
      S.torusMap j z ∈ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_Kp : Disjoint (range C.disc.core) K_prot)
    (hC_core : Disjoint (range C.disc.core) S.toThickened.coreSurface)
    (hC_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map))
    {w₀ : ℝ} (hw0 : 0 < w₀) (hw0_16 : w₀ < 1 / 16)
    (hC_slabA : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
        ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧ |torusUnitAngle φ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
        0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}))
    (hC_slabB : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
        ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧ |torusUnitAngle θ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
        v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v})) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S \ K_prot ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core) S.toThickened.coreSurface ∧
      Disjoint (range C'.disc.core)
        (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
          {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}))) ∧
      Disjoint (range C'.disc.core) (⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let g := S.toThickened.genus
  let hg := S.genus_pos
  let r_p := punctureRadius g
  have hrp0 : 0 < r_p := punctureRadius_pos hg
  let K_slabA (j : Fin g) : Set M := S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
    ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧ |torusUnitAngle φ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
    0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}
  let K_slabB (j : Fin g) : Set M := S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
    ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧ |torusUnitAngle θ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
    v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}
  -- Compactness and base-disjointness of `K_slabA j ∪ K_slabB j ∪ basisA j ∪ basisB j`:
  have hSlabs_cpt_disj (j : Fin g) :
      IsCompact (K_slabA j ∪ K_slabB j) ∧
      Disjoint (K_slabA j ∪ K_slabB j) (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := by
    let VA : Set ClosedD2 := {v : ClosedD2 | |(v.1 : Euc2) 1| ≤ w₀ ∧ 0 ≤ (v.1 : Euc2) 0}
    let VB : Set ClosedD2 := {v : ClosedD2 | |(v.1 : Euc2) 1| ≤ w₀ ∧ (v.1 : Euc2) 0 ≤ 0}
    have hVA_cpt : IsCompact VA :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs continuous_const).inter
        (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val))).isCompact
    have hVB_cpt : IsCompact VB :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val) continuous_const)).isCompact
    let gA : (BoundaryS1 × ℝ) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 (rotAngle2D p.1.2 torusAntiE0) p.2.1
    let gB : (BoundaryS1 × ℝ) × ClosedD2 → Euc4 := fun p => torusThickMap (rotAngle2D p.1.2 torusAntiE0) p.1.1.1 p.2.1
    have hgA_cont : Continuous gA := ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hgB_cont : Continuous gB := ft03c2_contDiff_torusThickMap.continuous.comp
      (((contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hZA_eq : {z : Euc4 | ∃ θ φ v : Euc2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧
        |torusUnitAngle φ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧ 0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v} =
        gA '' ((Set.univ ×ˢ Icc (-w₀) w₀) ×ˢ VA) := by
      ext z; constructor
      · rintro ⟨θ, φ, v, hθn, hφn, hφ0, hβ, hv1, hv0, hvn, rfl⟩
        refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, torusUnitAngle φ),
          ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨⟨trivial, abs_le.mp hβ⟩, hv1, hv0⟩, ?_⟩
        dsimp [gA]; rw [rotAngle2D_torusUnitAngle hφn hφ0]
      · rintro ⟨⟨⟨θ, β⟩, v⟩, ⟨⟨-, hβ⟩, hv1, hv0⟩, rfl⟩
        have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hβa : |β| ≤ w₀ := abs_le.mpr hβ
        have hφ0 : (rotAngle2D β torusAntiE0) 0 < 1 := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
          linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
        exact ⟨θ.1, rotAngle2D β torusAntiE0, v.1, mem_sphere_zero_iff_norm.mp θ.2, hφn, hφ0,
          by rw [torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])]; exact hβa,
          hv1, hv0, mem_closedBall_zero_iff.mp v.2, rfl⟩
    have hZB_eq : {z : Euc4 | ∃ θ φ v : Euc2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧
        |torusUnitAngle θ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧ v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v} =
        gB '' ((Set.univ ×ˢ Icc (-w₀) w₀) ×ˢ VB) := by
      ext z; constructor
      · rintro ⟨θ, φ, v, hθn, hφn, hθ0, hα, hv1, hv0, hvn, rfl⟩
        refine ⟨((⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩, torusUnitAngle θ),
          ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨⟨trivial, abs_le.mp hα⟩, hv1, hv0⟩, ?_⟩
        dsimp [gB]; rw [rotAngle2D_torusUnitAngle hθn hθ0]
      · rintro ⟨⟨⟨φ, α⟩, v⟩, ⟨⟨-, hα⟩, hv1, hv0⟩, rfl⟩
        have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hαa : |α| ≤ w₀ := abs_le.mpr hα
        have hθ0 : (rotAngle2D α torusAntiE0) 0 < 1 := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
          linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
        exact ⟨rotAngle2D α torusAntiE0, φ.1, v.1, hθn, mem_sphere_zero_iff_norm.mp φ.2, hθ0,
          by rw [torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])]; exact hαa,
          hv1, hv0, mem_closedBall_zero_iff.mp v.2, rfl⟩
    have hZA_mod : gA '' ((Set.univ ×ˢ Icc (-w₀) w₀) ×ˢ VA) ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨⟨⟨θ, β⟩, v⟩, ⟨⟨-, hβ⟩, -, -⟩, rfl⟩
      have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hφ_neg : (rotAngle2D β torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β, (abs_le.mpr hβ)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
      have hdist : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D β torusAntiE0 - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
      exact ⟨((θ, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩), v), ⟨hdist, trivial⟩, rfl⟩
    have hZB_mod : gB '' ((Set.univ ×ˢ Icc (-w₀) w₀) ×ˢ VB) ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨⟨⟨φ, α⟩, v⟩, ⟨⟨-, hα⟩, -, -⟩, rfl⟩
      have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hθ_neg : (rotAngle2D α torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α, (abs_le.mpr hα)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
      have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
      exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, φ), v), ⟨hdist, trivial⟩, rfl⟩
    have hKA_c : IsCompact (K_slabA j) := by
      dsimp only [K_slabA]; rw [hZA_eq]
      exact (((isCompact_univ.prod isCompact_Icc).prod hVA_cpt).image hgA_cont).image_of_continuousOn
        ((S.contMDiffOn_torusMap j).continuousOn.mono (hZA_mod.trans (S.torus_subset_dom j)))
    have hKB_c : IsCompact (K_slabB j) := by
      dsimp only [K_slabB]; rw [hZB_eq]
      exact (((isCompact_univ.prod isCompact_Icc).prod hVB_cpt).image hgB_cont).image_of_continuousOn
        ((S.contMDiffOn_torusMap j).continuousOn.mono (hZB_mod.trans (S.torus_subset_dom j)))
    refine ⟨hKA_c.union hKB_c, ?_⟩
    rw [disjoint_left]; intro y hyS hyB
    have hyT : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
      rcases hyS with hA | hB
      · dsimp only [K_slabA] at hA; rw [hZA_eq] at hA; exact image_mono hZA_mod hA
      · dsimp only [K_slabB] at hB; rw [hZB_eq] at hB; exact image_mono hZB_mod hB
    have hinter : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hyB, hyT⟩
    rw [S.base_inter_torus j] at hinter
    rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq_b⟩
    let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrp0,
          show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm, inv_mul_cancel₀ hrp0.ne'])⟩
    let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
    have hp_eq : punctureSeamMap g hg j q = p := by
      ext i <;> simp only [punctureSeamMap, q, θ_u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hr0 : punctureRadius g ≠ 0 := hrp0.ne'
      field_simp [hr0]; ring
    have hglue := S.seam_glue j q; rw [hp_eq] at hglue
    let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
    have hsp2 : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
    have hmod2 : torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(sp.1, q.1.2), ⟨hsp2.ge, trivial⟩, rfl⟩
    have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
      (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2] : ‖q.1.2.1‖ < 2)
    rcases hyS with ⟨_, ⟨θ, φ, v, hθn, hφn, hφ0, hβ, _, _, hvn, rfl⟩, hEq_t⟩ |
        ⟨_, ⟨θ, φ, v, hθn, hφn, hθ0, hα, _, _, hvn, rfl⟩, hEq_t⟩
    · have hφ_neg := ft03c2_theta0_le_neg_half hφn hφ0 (hβ.trans (by linarith))
      have hdist : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
      have hmod1 : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist.le, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus j hmod1 hmod2 (hEq_t.trans (hEq_b.symm.trans hglue))
      have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      have hθe : θ = sp.1.1.1 := by rw [← hi1.1, hzeq, hi2.1]
      have hφe : φ = sp.1.2.1 := by rw [← hi1.2.1, hzeq, hi2.2.1]
      rw [hθe, hφe] at hdist; linarith [hsp2]
    · have hθ_neg := ft03c2_theta0_le_neg_half hθn hθ0 (hα.trans (by linarith))
      have hdist : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
      have hmod1 : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist.le, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus j hmod1 hmod2 (hEq_t.trans (hEq_b.symm.trans hglue))
      have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      have hθe : θ = sp.1.1.1 := by rw [← hi1.1, hzeq, hi2.1]
      have hφe : φ = sp.1.2.1 := by rw [← hi1.2.1, hzeq, hi2.2.1]
      rw [hθe, hφe] at hdist; linarith [hsp2]
  have hBasis_disj_base (j : Fin g) :
      Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := by
    rw [disjoint_left]; intro y hyB hyBase
    have hyT : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
      rcases hyB with hA | hB
      · exact (S.basisA_subset_bdry j hA).1
      · exact (S.basisB_subset_bdry j hB).1
    have hinter : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hyBase, hyT⟩
    rw [S.base_inter_torus j] at hinter
    rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq_b⟩
    let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrp0,
          show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm, inv_mul_cancel₀ hrp0.ne'])⟩
    let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
    have hp_eq : punctureSeamMap g hg j q = p := by
      ext i <;> simp only [punctureSeamMap, q, θ_u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hr0 : punctureRadius g ≠ 0 := hrp0.ne'
      field_simp [hr0]; ring
    have hglue := S.seam_glue j q; rw [hp_eq] at hglue
    let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
    have hsp2 : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
    have hmod2 : torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(sp.1, q.1.2), ⟨hsp2.ge, trivial⟩, rfl⟩
    have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
      (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2] : ‖q.1.2.1‖ < 2)
    rcases hyB with ⟨r, hEq_r⟩ | ⟨r, hEq_r⟩
    · rw [S.basisA_eq j r] at hEq_r
      have hzeq := S.injOn_torus j (torusBasisAMap_mem_model r) hmod2 (hEq_r.trans (hEq_b.symm.trans hglue))
      have hφ_neg : (rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have ha : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          linarith [ft03c2_abs_le_norm r.1.2.1 0, mem_closedBall_zero_iff.mp r.1.2.2]
        have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      have hi1 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp r.2)
        (show ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
        (show ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusBaseE0‖ < 2 by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]; norm_num)
      have hφe : sp.1.2.1 = rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 := by
        rw [← hi2.2.1, ← hzeq]; exact hi1.2.1
      have := ft03c2b_torusDist_ge_of_neg_half (hφe ▸ hφ_neg)
      nlinarith [sq_nonneg ‖sp.1.1.1 - torusBaseE0‖, hsp2]
    · rw [S.basisB_eq j r] at hEq_r
      have hzeq := S.injOn_torus j (torusBasisBMap_mem_model r) hmod2 (hEq_r.trans (hEq_b.symm.trans hglue))
      have hθ_neg : (rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have ha : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          linarith [ft03c2_abs_le_norm r.1.2.1 0, mem_closedBall_zero_iff.mp r.1.2.2]
        have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      have hi1 := ft03c2_torusThickInv_leftInverse
        (show ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0‖ = 1 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
        (mem_sphere_zero_iff_norm.mp r.2)
        (show ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusAntiE0‖ < 2 by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]; norm_num)
      have hθe : sp.1.1.1 = rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 := by
        rw [← hi2.1, ← hzeq]; exact hi1.1
      have := ft03c2b_torusDist_ge_of_neg_half (hθe ▸ hθ_neg)
      nlinarith [sq_nonneg ‖sp.1.2.1 - torusBaseE0‖, hsp2]
  -- Step 1: Base radial expulsion on `puncturedDiscBase g hg ∩ {‖u‖ ≤ R_cut}`!
  let P_base_cut : Set StandardHandle := puncturedDiscBase g hg ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}
  have hPbc_cpt : IsCompact P_base_cut :=
    (isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)
  let K_base0 : Set Euc4 := handleToEuc4 '' P_base_cut
  have hKb0_cpt : IsCompact K_base0 := hPbc_cpt.image isEmbedding_handleToEuc4.continuous
  have hKb0_dom : K_base0 ⊆ S.baseOpenDom := (image_mono inter_subset_left).trans S.base_subset_dom
  obtain ⟨W_base0, inv_base, hWb0_o, hKb0_W, hWb0_dom, _, hFWb0_o, hinv_b_cd, hleft_b, hright_b⟩ :=
    exists_open_diffeo_of_compact_injOn S.isOpen_baseOpenDom hKb0_cpt hKb0_dom
      S.contMDiffOn_baseMap S.bij_fderiv_baseMap (S.injOn_base.mono (image_mono inter_subset_left))
  -- Helper: every puncture seam lies inside `P_base_cut` (since `‖u‖ < 1/4 ≤ 1/2 ≤ R_cut` and centers are `4 r_p` apart):
  have hSeam_sub_Pbc : ∀ j : Fin g, punctureSeam g j ⊆ P_base_cut := fun j p hp => by
    have hnorm : ‖p.1.1 - punctureCenter g j‖ = r_p := hp
    refine ⟨fun l => ?_, (punctureBall_norm_lt_quarter hg j hnorm.le).le.trans (by linarith)⟩
    by_cases hlj : l = j
    · rw [hlj, hnorm]
    · have hdist_c := rb05b_punctureCenter_dist_ge hg hlj
      have htri : ‖punctureCenter g l - punctureCenter g j‖ ≤
          ‖punctureCenter g l - p.1.1‖ + ‖p.1.1 - punctureCenter g j‖ := by
        have := norm_add_le (punctureCenter g l - p.1.1) (p.1.1 - punctureCenter g j)
        simpa [sub_add_sub_cancel] using this
      rw [norm_sub_rev (punctureCenter g l) p.1.1] at htri
      linarith
  -- Find `ε_b ∈ (0, 1/2]` around `K_b0_core := handleToEuc4 '' (P_base_cut ∩ {v = 0})` avoiding `range C.disc.core`:
  let K_b0_core : Set Euc4 := handleToEuc4 '' (P_base_cut ∩ {p : StandardHandle | (p.2 : Euc2) = 0})
  have hKb0c_cpt : IsCompact K_b0_core :=
    (hPbc_cpt.inter_right (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
      isEmbedding_handleToEuc4.continuous
  have hUnotC_b_o : IsOpen (W_base0 ∩ S.baseMap ⁻¹' (range C.disc.core)ᶜ) :=
    ((S.contMDiffOn_baseMap.mono hWb0_dom).continuousOn).isOpen_inter_preimage hWb0_o
      (isCompact_range C.disc.core.continuous).isClosed.isOpen_compl
  have hKb0c_sub : K_b0_core ⊆ W_base0 ∩ S.baseMap ⁻¹' (range C.disc.core)ᶜ := by
    rintro _ ⟨p, ⟨hpP, hpv⟩, rfl⟩
    refine ⟨hKb0_W ⟨p, hpP, rfl⟩, fun hmem => disjoint_left.mp hC_core hmem ?_⟩
    rw [S.coreSurface_eq]
    exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hpP.1, hpv⟩, rfl⟩, rfl⟩
  obtain ⟨η_c, hηc0, hηc_sub⟩ := hKb0c_cpt.exists_thickening_subset_open hUnotC_b_o hKb0c_sub
  let ε_b : ℝ := min (1 / 2) (η_c / 2)
  have hεb0 : 0 < ε_b := lt_min (by norm_num) (by positivity)
  have hεb_lt1 : ε_b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  -- Protect `K_core_far := S.toThickened.coreSurface \ U_thinCore` so `Φ_base` fixes ALL of `coreSurface` pointwise!
  let U_thinCore : Set M := S.baseMap '' (W_base0 ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < ε_b / 4})
  have hUthin_eq : U_thinCore = (S.baseMap '' W_base0) ∩ inv_base ⁻¹' {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < ε_b / 4} := by
    ext y; constructor
    · rintro ⟨z, ⟨hzW, hzv⟩, rfl⟩
      exact ⟨⟨z, hzW, rfl⟩, by change ‖(euc4ToEuc2Prod (inv_base (S.baseMap z))).2‖ < ε_b / 4; rw [hleft_b z hzW]; exact hzv⟩
    · rintro ⟨⟨z, hzW, rfl⟩, hzv⟩
      change ‖(euc4ToEuc2Prod (inv_base (S.baseMap z))).2‖ < ε_b / 4 at hzv
      exact ⟨z, ⟨hzW, by rwa [hleft_b z hzW] at hzv⟩, rfl⟩
  have hUthin_o : IsOpen U_thinCore := by
    rw [hUthin_eq]
    exact hinv_b_cd.continuousOn.isOpen_inter_preimage hFWb0_o (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hTorCore_cpt : IsCompact modelPuncturedTorusCore := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))
  have hCoreS_cl : IsClosed S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]
    have h1 : IsCompact (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))) :=
      (((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S.base_subset_dom))
    have h2 : IsCompact (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore) :=
      isCompact_iUnion fun j => hTorCore_cpt.image_of_continuousOn
        ((S.contMDiffOn_torusMap j).continuousOn.mono (fun z hz => by
          rcases hz with ⟨q, hq, rfl⟩
          exact S.torus_subset_dom j ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
    exact (h1.union h2).isClosed
  let K_core_far : Set M := S.toThickened.coreSurface \ U_thinCore
  have hKcf_cl : IsClosed K_core_far := hCoreS_cl.inter hUthin_o.isClosed_compl
  have hKcf_disj_Kb0 : Disjoint K_core_far (S.baseMap '' K_base0) := by
    rw [disjoint_left]
    rintro y ⟨hyCore, hyNotU⟩ ⟨_, ⟨p, hpP, rfl⟩, rfl⟩
    apply hyNotU
    rw [S.coreSurface_eq] at hyCore
    rcases hyCore with ⟨_, ⟨p₁, ⟨hp1, hp1v⟩, rfl⟩, hEq⟩ | hyT
    · have hzEq := S.injOn_base ⟨p₁, hp1, rfl⟩ ⟨p, hpP.1, rfl⟩ hEq
      refine ⟨handleToEuc4 p, ⟨hKb0_W ⟨p, hpP, rfl⟩, ?_⟩, rfl⟩
      rw [← hzEq]
      have h0 : (euc4ToEuc2Prod (handleToEuc4 p₁)).2 = 0 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1v
      change ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).2‖ < ε_b / 4
      rw [h0, norm_zero]; positivity
    · rcases mem_iUnion.mp hyT with ⟨j, _, ⟨q, hq, rfl⟩, hEq⟩
      have hmod_q : torusThickMap q.1.1 q.2.1 0 ∈ modelPuncturedTorus4D :=
        ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
      have hinter : S.baseMap (handleToEuc4 p) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, hpP.1, rfl⟩, rfl⟩, ⟨_, hmod_q, hEq⟩⟩
      rw [S.base_inter_torus j] at hinter
      rcases hinter with ⟨_, ⟨p', hp'_sm, rfl⟩, hEq_b⟩
      let θ_u : BoundaryS1 := ⟨r_p⁻¹ • (p'.1.1 - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrp0,
            show ‖p'.1.1 - punctureCenter g j‖ = r_p from hp'_sm, inv_mul_cancel₀ hrp0.ne'])⟩
      let q' : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p'.2), θ_u.2⟩
      have hp'_eq : punctureSeamMap g hg j q' = p' := by
        ext i <;> simp only [punctureSeamMap, q', θ_u, r_p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hr0 : punctureRadius g ≠ 0 := hrp0.ne'
        field_simp [hr0]; ring
      have hglue := S.seam_glue j q'; rw [hp'_eq] at hglue
      let sp := S.seamParam j ⟨q'.1.1.1, q'.2⟩
      have hmod2 : torusThickMap sp.1.1.1 sp.1.2.1 q'.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨(sp.1, q'.1.2), ⟨sp.2.ge, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus j hmod2 hmod_q (hglue.symm.trans (hEq_b.trans hEq.symm))
      have hi1 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (by linarith [mem_closedBall_zero_iff.mp q'.1.2.2] : ‖q'.1.2.1‖ < 2)
      have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.1.2)
        (mem_sphere_zero_iff_norm.mp q.2.2) (by norm_num : ‖(0 : Euc2)‖ < 2)
      have hv0 : p'.2.1 = 0 := by
        change q'.1.2.1 = 0
        rw [← hi1.2.2, hzeq, hi2.2.2]
      refine ⟨handleToEuc4 p', ⟨hKb0_W ⟨p', hSeam_sub_Pbc j hp'_sm, rfl⟩, ?_⟩, hEq_b⟩
      have h0 : (euc4ToEuc2Prod (handleToEuc4 p')).2 = 0 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv0
      change ‖(euc4ToEuc2Prod (handleToEuc4 p')).2‖ < ε_b / 4
      rw [h0, norm_zero]; positivity
  let K_avoid_base : Set M := K_prot ∪ (⋃ j : Fin g, K_slabA j ∪ K_slabB j) ∪
    (⋃ j : Fin g, range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map) ∪ K_core_far
  have hKav_cl : IsClosed K_avoid_base :=
    ((hKp_cl.union (isCompact_iUnion fun j => (hSlabs_cpt_disj j).1).isClosed).union
      (isCompact_iUnion fun j => (isCompact_range (S.toThickened.basisA j).isEmbedding.continuous).union
        (isCompact_range (S.toThickened.basisB j).isEmbedding.continuous)).isClosed).union hKcf_cl
  let W_base : Set Euc4 := W_base0 ∩ S.baseMap ⁻¹' (Ω_S \ K_avoid_base)
  have hWb_o : IsOpen W_base :=
    ((S.contMDiffOn_baseMap.mono hWb0_dom).continuousOn).isOpen_inter_preimage hWb0_o (hΩS_o.sdiff hKav_cl)
  have hKb0_Wb : K_base0 ⊆ W_base := fun z hz => by
    refine ⟨hKb0_W hz, ?_, ?_⟩
    · exact hS_sub_Ω (by rw [S.thickening_eq]; exact Or.inl ⟨z, image_mono inter_subset_left hz, rfl⟩)
    · rintro (((hKp | hSl) | hBs) | hCf)
      · exact disjoint_left.mp hKp_disj_base hKp ⟨z, hz, rfl⟩
      · rcases mem_iUnion.mp hSl with ⟨j, hj⟩
        exact disjoint_left.mp (hSlabs_cpt_disj j).2 hj ⟨z, image_mono inter_subset_left hz, rfl⟩
      · rcases mem_iUnion.mp hBs with ⟨j, hj⟩
        exact disjoint_left.mp (hBasis_disj_base j) hj ⟨z, image_mono inter_subset_left hz, rfl⟩
      · exact disjoint_left.mp hKcf_disj_Kb0 hCf ⟨z, hz, rfl⟩
  have hFWb_o : IsOpen (S.baseMap '' W_base) := by
    have hEq : S.baseMap '' W_base = (S.baseMap '' W_base0) ∩ (Ω_S \ K_avoid_base) := by
      ext y; constructor
      · rintro ⟨z, ⟨hzW, hzΩ⟩, rfl⟩; exact ⟨⟨z, hzW, rfl⟩, hzΩ⟩
      · rintro ⟨⟨z, hzW, rfl⟩, hyΩ⟩; exact ⟨z, ⟨hzW, hyΩ⟩, rfl⟩
    rw [hEq]; exact hFWb0_o.inter (hΩS_o.sdiff hKav_cl)
  obtain ⟨η_b, hηb0, hηb_sub⟩ := hKb0_cpt.exists_thickening_subset_open hWb_o hKb0_Wb
  let δ_u : ℝ := min (r_p / 4) (η_b / 4)
  let R_base : ℝ := 1 + min (1 / 4) (η_b / 4)
  have hδu0 : 0 < δ_u := lt_min (by positivity) (by positivity)
  have h1Rb : 1 < R_base := by dsimp [R_base]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < η_b / 4)]
  -- Build compact box `K_b_box ⊆ W_base` containing the support of `χ_base`:
  let K_b_box : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ R_cut + δ_u ∧
      (∀ j : Fin g, r_p - δ_u ≤ ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ R_base}
  have hKbb_cpt : IsCompact K_b_box := by
    have hKbb_eq : K_b_box = {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ R_cut + δ_u} ∩
        ((⋂ j : Fin g, {z : Euc4 | r_p - δ_u ≤ ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}) ∩
          {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ≤ R_base}) := by
      ext z; simp [K_b_box]
    have hcl : IsClosed K_b_box := by
      rw [hKbb_eq]
      exact (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        ((isClosed_iInter fun j => isClosed_le continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := rb05b_euc4_norm_sq z
    have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 2 := by
      have : r_p ≤ 1 / 16 := by
        unfold r_p punctureRadius
        have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [hz.1, min_le_left (r_p / 4) (η_b / 4)]
    have h2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 2 := by linarith [hz.2.2, min_le_left (1 / 4 : ℝ) (η_b / 4)]
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
  have hKbb_Wb : K_b_box ⊆ W_base := fun z hz => by
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    have hu'_ex : ∃ u' : Euc2, ‖u'‖ ≤ R_cut ∧ (∀ j : Fin g, r_p ≤ ‖u' - punctureCenter g j‖) ∧ ‖u - u'‖ ≤ δ_u := by
      by_cases huR : R_cut < ‖u‖
      · have hup : 0 < ‖u‖ := by linarith
        let u' : Euc2 := (R_cut / ‖u‖) • u
        have hu'n : ‖u'‖ = R_cut := by
          dsimp [u']; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hup.le), div_mul_cancel₀ _ hup.ne']
        refine ⟨u', hu'n.le, fun j => ?_, ?_⟩
        · by_contra hlt; push Not at hlt
          linarith [punctureBall_norm_lt_quarter hg j hlt.le]
        · have h1 : u - u' = (1 - R_cut / ‖u‖) • u := by dsimp [u']; rw [sub_smul, one_smul]
          rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hup).mpr huR.le)),
            sub_mul, one_mul, div_mul_cancel₀ _ hup.ne']; linarith [hz.1]
      · push Not at huR
        by_cases hall : ∀ j : Fin g, r_p ≤ ‖u - punctureCenter g j‖
        · exact ⟨u, huR, hall, by rw [sub_self, norm_zero]; exact hδu0.le⟩
        · push Not at hall
          obtain ⟨j₀, hj₀_lt⟩ := hall
          have hge : r_p - δ_u ≤ ‖u - punctureCenter g j₀‖ := hz.2.1 j₀
          have hdp : 0 < ‖u - punctureCenter g j₀‖ := by linarith [min_le_left (r_p / 4) (η_b / 4)]
          let u' : Euc2 := punctureCenter g j₀ + (r_p / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀)
          have hu'j0 : ‖u' - punctureCenter g j₀‖ = r_p := by
            rw [show u' - punctureCenter g j₀ = (r_p / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀) by
              dsimp [u']; abel, norm_smul, Real.norm_of_nonneg (div_nonneg hrp0.le hdp.le), div_mul_cancel₀ _ hdp.ne']
          refine ⟨u', (punctureBall_norm_lt_quarter hg j₀ hu'j0.le).le.trans (by linarith), fun l => ?_, ?_⟩
          · by_cases hlj : l = j₀
            · rw [hlj, hu'j0]
            · have hdist_c := rb05b_punctureCenter_dist_ge hg hlj
              have htri : ‖punctureCenter g l - punctureCenter g j₀‖ ≤
                  ‖punctureCenter g l - u'‖ + ‖u' - punctureCenter g j₀‖ := by
                have := norm_add_le (punctureCenter g l - u') (u' - punctureCenter g j₀)
                simpa [sub_add_sub_cancel] using this
              rw [norm_sub_rev (punctureCenter g l) u'] at htri
              linarith
          · have h1 : u - u' = (1 - r_p / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀) := by
              dsimp [u']; rw [sub_smul, one_smul]; abel
            rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_div hdp).mpr hj₀_lt.le)),
              neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hdp.ne']; linarith
    obtain ⟨u', hu'R, hu'p, hdu⟩ := hu'_ex
    let v' : Euc2 := if ‖v‖ ≤ 1 then v else (1 / ‖v‖) • v
    have hv'n : ‖v'‖ ≤ 1 := by
      dsimp [v']; split_ifs with hv1
      · exact hv1
      · push Not at hv1; rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith)), div_mul_cancel₀ _ (by linarith)]
    have hdv : ‖v - v'‖ ≤ η_b / 4 := by
      dsimp [v']; split_ifs with hv1
      · rw [sub_self, norm_zero]; positivity
      · push Not at hv1
        rw [show v - (1 / ‖v‖) • v = (1 - 1 / ‖v‖) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hv1.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
        linarith [hz.2.2, min_le_right (1 / 4 : ℝ) (η_b / 4)]
    have hp_mem : (⟨u', mem_closedBall_zero_iff.mpr (hu'R.trans hR_hi)⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'n⟩) ∈ P_base_cut :=
      ⟨hu'p, hu'R⟩
    have hdist : dist z (euc2ProdToEuc4 (u', v')) < η_b := by
      rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      have hsq := rb05b_euc4_sub_norm_sq u v u' v'
      have hdu' : ‖u - u'‖ ≤ η_b / 4 := hdu.trans (min_le_right _ _)
      have hle : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u', v')‖ ^ 2 ≤ (η_b / 2) ^ 2 := by
        nlinarith [norm_nonneg (u - u'), norm_nonneg (v - v')]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u', v'))]
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u', v'), ⟨_, hp_mem, rfl⟩, hdist⟩)
  -- Build smooth cutoff `χ_base` and apply `p1bStep3_exists_radialExpel_euc4`:
  obtain ⟨χ_base, hχ_cd, hχ_bnd, hχ_one, hχ_supp⟩ :=
    rb05b_baseCutoff_smooth hg hR_lo hδu0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨Φ_base, hΦb_out, hΦb_fix, hΦb_exp, _⟩ :=
    p1bStep3_exists_radialExpel_euc4 hWb_o hKbb_cpt hKbb_Wb hFWb_o
      ((S.contMDiffOn_baseMap.mono hWb0_dom).mono inter_subset_left)
      (hinv_b_cd.mono (image_mono inter_subset_left))
      (fun z hz => hleft_b z hz.1)
      (fun y hy => hright_b y (image_mono inter_subset_left hy))
      hεb0 hεb_lt1 h1Rb hχ_cd hχ_bnd
      (fun z hne hvR => ⟨(hχ_supp _ hne).1, (hχ_supp _ hne).2, hvR⟩)
  let K_base_supp : Set M := S.baseMap '' K_b_box
  have hKbs_cpt : IsCompact K_base_supp :=
    hKbb_cpt.image_of_continuousOn (((S.contMDiffOn_baseMap.mono hWb0_dom).continuousOn).mono (hKbb_Wb.trans inter_subset_left))
  have hKbs_sub_av : K_base_supp ⊆ Ω_S \ K_avoid_base := by
    rintro _ ⟨z, hz, rfl⟩; exact (hKbb_Wb hz).2
  have hKbs_sub_Kp : K_base_supp ⊆ Ω_S \ K_prot :=
    hKbs_sub_av.trans (sdiff_subset_sdiff_right (fun x hx => Or.inl (Or.inl (Or.inl hx))))
  obtain ⟨C_base, hFr_b, _, hCo_b, hCopt_b, hG_b, hsi_b, hgm_b⟩ :=
    rb05b_apply_compact_diffeo orient C hGen hKbs_cpt (hKbs_sub_Kp.trans sdiff_subset) hΩ_obs hΩ_bdy Φ_base hΦb_out
  -- Verify `C_base` preserves `K_prot`, `K_slabA/B`, `basisA/B`, `coreSurface`, AND clears `S.baseMap '' K_base0`:
  have hCb_Kp : Disjoint (range C_base.disc.core) K_prot := by
    rw [hCo_b]; exact rb05b_diffeo_disj_fixed hC_Kp fun x hx =>
      hΦb_out x fun hK => (hKbs_sub_av hK).2 (Or.inl (Or.inl (Or.inl hx)))
  have hCb_slabA (j : Fin g) : Disjoint (range C_base.disc.core) (K_slabA j) := by
    rw [hCo_b]; exact rb05b_diffeo_disj_fixed (hC_slabA j) fun x hx =>
      hΦb_out x fun hK => (hKbs_sub_av hK).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hx⟩))))
  have hCb_slabB (j : Fin g) : Disjoint (range C_base.disc.core) (K_slabB j) := by
    rw [hCo_b]; exact rb05b_diffeo_disj_fixed (hC_slabB j) fun x hx =>
      hΦb_out x fun hK => (hKbs_sub_av hK).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hx⟩))))
  have hCb_basis (j : Fin g) :
      Disjoint (range C_base.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map) := by
    rw [hCo_b]; exact rb05b_diffeo_disj_fixed (hC_basis j) fun x hx =>
      hΦb_out x fun hK => (hKbs_sub_av hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hx⟩)))
  have hCb_core : Disjoint (range C_base.disc.core) S.toThickened.coreSurface := by
    rw [hCo_b]; refine rb05b_diffeo_disj_fixed hC_core fun y hy => ?_
    by_cases hyK : y ∈ K_base_supp
    · have hyU : y ∈ U_thinCore := by
        by_contra hnot; exact (hKbs_sub_av hyK).2 (Or.inr ⟨hy, hnot⟩)
      rcases hyK with ⟨z₂, hz₂, rfl⟩
      rcases hyU with ⟨z₁, ⟨hz1W, hz1v⟩, hEq⟩
      have hzEq : z₂ = z₁ := by
        have h1 := hleft_b z₂ (hKbb_Wb hz₂).1
        have h2 := hleft_b z₁ hz1W
        rw [← h1, ← hEq, h2]
      exact hΦb_fix z₂ (hKbb_Wb hz₂) (Or.inr (Or.inl (by rw [hzEq]; exact hz1v.le)))
    · exact hΦb_out y hyK
  have hCb_disj_Kb0 : Disjoint (range C_base.disc.core) (S.baseMap '' K_base0) := by
    rw [hCo_b, disjoint_left]
    rintro _ ⟨y, hyC, hΦy⟩ ⟨_, ⟨p, hpP, rfl⟩, hEq⟩
    have hzW : handleToEuc4 p ∈ W_base := hKb0_Wb ⟨p, hpP, rfl⟩
    have hχ1 : χ_base (euc4ToEuc2Prod (handleToEuc4 p)).1 = 1 := by
      have hu : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by
        simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hu]; exact hχ_one p.1.1 hpP.2 hpP.1
    have hv1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      have hv : (euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1 := by
        simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hv]; exact mem_closedBall_zero_iff.mp p.2.2
    obtain ⟨v₀, _, hv0_lt, hy_eq⟩ := hΦb_exp y (handleToEuc4 p) hzW hχ1 hv1 (hΦy.trans hEq.symm)
    have hu : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by
      simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hu] at hy_eq
    have hp0_mem : handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ K_b0_core :=
      ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨⟨hpP.1, hpP.2⟩, rfl⟩, rfl⟩
    have hdist : dist (euc2ProdToEuc4 (p.1.1, v₀)) (handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)) < η_c := by
      rw [dist_eq_norm]
      change ‖euc2ProdToEuc4 (p.1.1, v₀) - euc2ProdToEuc4 (p.1.1, 0)‖ < η_c
      have hsq := rb05b_euc4_sub_norm_sq p.1.1 v₀ p.1.1 0
      rw [sub_self, norm_zero, sub_zero] at hsq
      have hle : ‖euc2ProdToEuc4 (p.1.1, v₀) - euc2ProdToEuc4 (p.1.1, 0)‖ ≤ ‖v₀‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (p.1.1, v₀) - euc2ProdToEuc4 (p.1.1, 0)), norm_nonneg v₀]
      linarith [min_le_right (1 / 2 : ℝ) (η_c / 2)]
    exact (hηc_sub (Metric.mem_thickening_iff.mpr ⟨_, hp0_mem, hdist⟩)).2 (hy_eq ▸ hyC)
  -- Step 2: Pairwise-disjoint open embeddings around all `g` handles and inductive torus expulsion!
  obtain ⟨W_big, inv_big, ρ_big, hρb0, hρb16, hWb_spec, hWb_pw, hWb_B, hWb_A⟩ :=
    rb05b_exists_torus_pushOff_openEmb S Ω_S hΩS_o (fun j =>
      ((subset_iUnion (fun l : Fin g => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right).trans
        (S.thickening_eq ▸ hS_sub_Ω))
  let B_base : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)
  have hTorLoop : ∀ m : ℕ, m ≤ g →
      ∃ (K_m : Set M) (Φ_m : SmoothDiffeo4D M) (C_m : SmoothCap4D b_C),
        IsCompact K_m ∧
        K_m ⊆ (⋃ l : Fin g, if l.1 < m then S.torusMap l '' W_big l else ∅) \ (K_prot ∪ B_base) ∧
        (∀ x ∉ K_m, Φ_m x = x) ∧
        range C_m.disc.framing = Φ_m '' range C_base.disc.framing ∧
        range C_m.disc.core = Φ_m '' range C_base.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_m.disc u = Φ_m (discCoreMap4D C_base.disc u)) ∧
        P1BStep2GenericCap orient C_m ∧
        discSelfInterSignSum orient C_m.disc = discSelfInterSignSum orient C_base.disc ∧
        ((C_m.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_base.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_m.disc.core) K_prot ∧
        Disjoint (range C_m.disc.core) S.toThickened.coreSurface ∧
        Disjoint (range C_m.disc.core) (S.baseMap '' K_base0) ∧
        (∀ l : Fin g, l.1 < m → Disjoint (range C_m.disc.core) (S.torusMap l '' modelPuncturedTorus4D)) ∧
        (∀ l : Fin g, m ≤ l.1 →
          Disjoint (range C_m.disc.core) (K_slabA l) ∧
          Disjoint (range C_m.disc.core) (K_slabB l) ∧
          Disjoint (range C_m.disc.core) (range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C_base, isCompact_empty, empty_subset _,
        fun _ _ => rfl, by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl],
        fun _ => rfl, hG_b, rfl, Filter.EventuallyEq.rfl,
        hCb_Kp, hCb_core, hCb_disj_Kb0, fun l hl => absurd hl (Nat.not_lt_zero _),
        fun l _ => ⟨hCb_slabA l, hCb_slabB l, hCb_basis l⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨K_m, Φ_m, C_m, hKm_cpt, hKm_sub, hΦm_out, hFr_m, hCo_m, hCopt_m, hG_m, hsi_m, hgm_m,
        hCm_Kp, hCm_core, hCm_Kb0, hCm_done, hCm_rem⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin g := ⟨m, hm⟩
      obtain ⟨hWj_o, hMod_W, hWj_S, hWj_tor, hFW_o, hFW_Ω, hinv_cd, hleft_j, hright_j⟩ := hWb_spec j
      obtain ⟨hCm_sA, hCm_sB, hCm_bs⟩ := hCm_rem j le_rfl
      have hCm_jcore : Disjoint (range C_m.disc.core) (S.torusMap j '' modelPuncturedTorusCore) :=
        hCm_core.mono_right (by rw [S.coreSurface_eq]; exact (subset_iUnion (fun l : Fin g => S.torusMap l '' modelPuncturedTorusCore) j).trans subset_union_right)
      have hCm_jseam : Disjoint (range C_m.disc.core) (S.baseMap '' (handleToEuc4 '' punctureSeam g j)) :=
        hCm_Kb0.mono_right (image_mono (image_mono (hSeam_sub_Pbc j)))
      obtain ⟨K_j, Φ_j, C_next, hKj_cpt, hKj_sub, hΦj_out, hFr_j, _, hCo_j, hCopt_j, hG_j, hsi_j, hgm_j,
        hCn_Kp, hCn_jtor⟩ :=
        routeB_expel_single_torus_thickening orient S j hρb0 hρb16
          hWj_o hMod_W hWj_S hWj_tor hFW_o hinv_cd hleft_j hright_j
          (hWb_A j) (hWb_B j) C_m hG_m
          (hΩ_obs.mono_left hFW_Ω) (hΩ_bdy.mono_left hFW_Ω)
          hKp_cl (hKp_tor j) hCm_Kp hCm_jcore hCm_jseam hCm_bs hw0 hw0_16 hCm_sA hCm_sB
      have hΦj_fix_base : ∀ x ∈ B_base, Φ_j x = x := fun x hx =>
        hΦj_out x fun hK => (hKj_sub hK).2 (Or.inr hx)
      have hΦj_fix_other : ∀ l : Fin g, l ≠ j → ∀ x ∈ S.torusMap l '' W_big l, Φ_j x = x := fun l hne x hx =>
        hΦj_out x fun hK => disjoint_left.mp (hWb_pw hne) hx (hKj_sub hK).1
      have hCn_Kb0 : Disjoint (range C_next.disc.core) (S.baseMap '' K_base0) := by
        rw [hCo_j]; exact rb05b_diffeo_disj_fixed hCm_Kb0 fun x hx =>
          hΦj_fix_base x (image_mono (image_mono inter_subset_left) hx)
      have hCn_core : Disjoint (range C_next.disc.core) S.toThickened.coreSurface := by
        rw [S.coreSurface_eq, disjoint_union_right]
        refine ⟨?_, disjoint_iUnion_right.mpr fun l => ?_⟩
        · rw [hCo_j]; exact rb05b_diffeo_disj_fixed
            (hCm_core.mono_right (by rw [S.coreSurface_eq]; exact subset_union_left))
            fun x hx => hΦj_fix_base x (image_mono (image_mono inter_subset_left) hx)
        · by_cases hlj : l = j
          · rw [hlj]
            exact hCn_jtor.mono_right (image_mono fun z hz => by
              rcases hz with ⟨q, hq, rfl⟩
              exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)
          · rw [hCo_j]; exact rb05b_diffeo_disj_fixed
              (hCm_core.mono_right (by rw [S.coreSurface_eq]; exact (subset_iUnion (fun k : Fin g => S.torusMap k '' modelPuncturedTorusCore) l).trans subset_union_right))
              fun x hx => hΦj_fix_other l hlj x (image_mono (fun z hz => by
                rcases hz with ⟨q, hq, rfl⟩
                exact (hWb_spec l).2.1 ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩) hx)
      have hCn_done : ∀ l : Fin g, l.1 < m + 1 → Disjoint (range C_next.disc.core) (S.torusMap l '' modelPuncturedTorus4D) := by
        intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
        · have hne : l ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [hCo_j]; exact rb05b_diffeo_disj_fixed (hCm_done l hlt) fun x hx =>
            hΦj_fix_other l hne x (image_mono (hWb_spec l).2.1 hx)
        · have hlj : l = j := Fin.ext heq
          rw [hlj]; exact hCn_jtor
      have hCn_rem : ∀ l : Fin g, m + 1 ≤ l.1 →
          Disjoint (range C_next.disc.core) (K_slabA l) ∧
          Disjoint (range C_next.disc.core) (K_slabB l) ∧
          Disjoint (range C_next.disc.core) (range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map) := by
        intro l hl
        have hne : l ≠ j := fun h => by rw [h] at hl; dsimp [j] at hl; omega
        obtain ⟨hsA, hsB, hbs⟩ := hCm_rem l (Nat.le_of_succ_le hl)
        have hsubA : K_slabA l ⊆ S.torusMap l '' W_big l := by
          rintro _ ⟨_, ⟨θ, φ, v, hθn, hφn, hφ0, hβ, _, _, hvn, rfl⟩, rfl⟩
          exact ⟨_, hWb_A l θ φ v hθn hφn hφ0 (hβ.trans (by linarith)) (by linarith), rfl⟩
        have hsubB : K_slabB l ⊆ S.torusMap l '' W_big l := by
          rintro _ ⟨_, ⟨θ, φ, v, hθn, hφn, hθ0, hα, _, _, hvn, rfl⟩, rfl⟩
          exact ⟨_, hWb_B l θ φ v hθn hφn hθ0 (hα.trans (by linarith)) (by linarith), rfl⟩
        have hsubBs : range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map ⊆ S.torusMap l '' W_big l :=
          union_subset ((S.basisA_subset_bdry l).trans (sdiff_subset.trans (image_mono (hWb_spec l).2.1)))
            ((S.basisB_subset_bdry l).trans (sdiff_subset.trans (image_mono (hWb_spec l).2.1)))
        rw [hCo_j]
        exact ⟨rb05b_diffeo_disj_fixed hsA fun x hx => hΦj_fix_other l hne x (hsubA hx),
          rb05b_diffeo_disj_fixed hsB fun x hx => hΦj_fix_other l hne x (hsubB hx),
          rb05b_diffeo_disj_fixed hbs fun x hx => hΦj_fix_other l hne x (hsubBs hx)⟩
      refine ⟨K_m ∪ K_j, Φ_m.trans Φ_j, C_next, hKm_cpt.union hKj_cpt, ?_, ?_, ?_, ?_,
        fun u => by rw [hCopt_j, hCopt_m]; rfl, hG_j, hsi_j.trans hsi_m, hgm_j.trans hgm_m,
        hCn_Kp, hCn_core, hCn_Kb0, hCn_done, hCn_rem⟩
      · refine union_subset ?_ ?_
        · intro x hx
          obtain ⟨hxU, hxN⟩ := hKm_sub hx
          refine ⟨?_, hxN⟩
          rcases mem_iUnion.mp hxU with ⟨l, hl⟩
          split_ifs at hl with hlt
          · exact mem_iUnion.mpr ⟨l, by rw [if_pos (Nat.lt_succ_of_lt hlt)]; exact hl⟩
          · exact False.elim hl
        · intro x hx
          obtain ⟨hxW, hxN⟩ := hKj_sub hx
          exact ⟨mem_iUnion.mpr ⟨j, by rw [if_pos (Nat.lt_succ_self m)]; exact hxW⟩, hxN⟩
      · intro x hx
        change Φ_j (Φ_m x) = x
        rw [hΦm_out x fun h => hx (Or.inl h), hΦj_out x fun h => hx (Or.inr h)]
      · rw [hFr_j, hFr_m]; ext y; simp [SmoothDiffeo4D.trans]
      · rw [hCo_j, hCo_m]; ext y; simp [SmoothDiffeo4D.trans]
  obtain ⟨K_tor, Φ_tor, C_fin, hKt_cpt, hKt_sub, hΦt_out, hFr_t, hCo_t, hCopt_t, hG_t, hsi_t, hgm_t,
    hCf_Kp, hCf_core, hCf_Kb0, hCf_tor, _⟩ := hTorLoop g le_rfl
  let K_tot : Set M := K_base_supp ∪ K_tor
  let Φ_tot : SmoothDiffeo4D M := Φ_base.trans Φ_tor
  have hKt_sub_ΩKp : K_tor ⊆ Ω_S \ K_prot := fun x hx => by
    obtain ⟨hxU, hxN⟩ := hKt_sub hx
    refine ⟨?_, fun hKp => hxN (Or.inl hKp)⟩
    rcases mem_iUnion.mp hxU with ⟨l, hl⟩
    split_ifs at hl with _
    · exact (hWb_spec l).2.2.2.2.2.1 hl
    · exact False.elim hl
  have hKtot_sub : K_tot ⊆ Ω_S \ K_prot := union_subset hKbs_sub_Kp hKt_sub_ΩKp
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    change Φ_tor (Φ_base x) = x
    rw [hΦb_out x fun h => hx (Or.inl h), hΦt_out x fun h => hx (Or.inr h)]
  have hFr_tot : range C_fin.disc.framing = Φ_tot '' range C.disc.framing := by
    rw [hFr_t, hFr_b]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
  refine ⟨K_tot, Φ_tot, C_fin, hKbs_cpt.union hKt_cpt, hKtot_sub, hΦtot_out, hFr_tot, ?_,
    by rw [hCo_t, hCo_b]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
    fun u => by rw [hCopt_t, hCopt_b]; rfl,
    hG_t, hsi_t.trans hsi_b, hgm_t.trans hgm_b, hCf_Kp, hCf_core, hCf_Kb0,
    disjoint_iUnion_right.mpr fun l => hCf_tor l l.2⟩
  rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
  by_cases hyK : y ∈ K_tot
  · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
  · left; rw [hΦtot_out y hyK]; exact hy

end RouteBSurfaceExpel

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_exists_torus_radialExpel_rayPres
#print axioms Poincare4DModern.Core.routeB_expel_single_torus_thickening
#print axioms Poincare4DModern.Core.routeB_expel_surfaceStage_base_and_tori


