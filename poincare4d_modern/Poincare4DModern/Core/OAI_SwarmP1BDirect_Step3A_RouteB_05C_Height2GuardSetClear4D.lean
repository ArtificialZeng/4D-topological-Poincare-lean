import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_05A_LeafCapClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_05B_SurfaceThickeningExpel4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Route B 05C:
# Full Height-2 Grope Guard-Set Clearing (`OAI_SwarmP1BDirect_Step3A_RouteB_05C_Height2GuardSetClear4D`)

Combines:
- `RouteB_05A` (`routeB_clear_height2Grope_all_leafCaps`),
- `FillTwist_03C2b1b` (`p1bStep3_clear_surfaceStage_core_and_slabs`), and
- `RouteB_05B` (`routeB_expel_surfaceStage_base_and_tori`)

to clear ANY generic 2-disc cap `C : SmoothCap4D b_C` off ALL 6 pieces of
`p1bStep3_height2Grope_guardSet G r_L` via a single compactly supported ambient diffeomorphism
inside any open neighborhood `Ω_G ⊇ G.grope.carrier` avoiding `K_obs ∪ range b_C.map`,
preserving `P1BStep2GenericCap`, exact `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ:
1. **`routeB_clear_single_surfaceStage_full_or_cut`**: clears a single `SmoothModelSurfaceStage4D`
   for any `R_cut ∈ [1/2, 1]` (`R_cut = 1` clears all of `S.toThickened.thickening`; `R_cut = 3/4`
   clears Stage-1 inner base + all tori + coreSurface).
2. **`routeB_clear_single_height2Grope_guardSet`**: bottom-up cascade (leaf caps → Stage-2 surfaces
   with `R_cut = 1` → Stage-1 surface with `R_cut = 3/4`) clearing all 6 pieces of
   `p1bStep3_height2Grope_guardSet G r_L`.
3. **`routeB_clear_finset_height2Grope_guardSets`**: clears any finite family of pairwise-disjoint
   `P1BStep3OutletHeight2Grope` guard sets inside pairwise-disjoint open neighborhoods `Ω a`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private ft03c2b1b_basis_disj_coreSurface ft03c2b1b_basis_disj_torusInt
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D
open private ft03c2_abs_le_norm ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D
open private ft03c2b_torusDist_ge_of_neg_half
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D

section RouteBGuardSetClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Basis-vs-Base Disjointness & Single-Stage Full/Cut Clearing -/

private lemma rb05c_basis_disj_base {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  have hrp0 : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
  rw [disjoint_left]; intro y hyB hyBase
  have hyT : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
    rcases hyB with hA | hB
    · exact (S.basisA_subset_bdry j hA).1
    · exact (S.basisB_subset_bdry j hB).1
  have hinter : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
      (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyBase, hyT⟩
  rw [S.base_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨p, hp_sm, rfl⟩, hEq_b⟩
  let g := S.toThickened.genus
  let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrp0,
        show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp_sm, inv_mul_cancel₀ hrp0.ne'])⟩
  let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
  have hp_eq : punctureSeamMap g S.genus_pos j q = p := by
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

/-- **Single Surface Stage Full/Cut Clearing (`routeB_clear_single_surfaceStage_full_or_cut`)**:
Combines `p1bStep3_clear_surfaceStage_core_and_slabs` (`FillTwist_03C2b1b`) and
`routeB_expel_surfaceStage_base_and_tori` (`RouteB_05B`) on any `SmoothModelSurfaceStage4D b_S`
for any `R_cut ∈ [1/2, 1]`. -/
theorem routeB_clear_single_surfaceStage_full_or_cut
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {R_cut : ℝ} (hR_lo : 1 / 2 ≤ R_cut) (hR_hi : R_cut ≤ 1)
    {Ω_S K_prot : Set M} {b_C : FramedDiskBoundary M K_obs}
    (hΩS_o : IsOpen Ω_S) (hKp_cpt : IsCompact K_prot)
    (hS_sub_Ω : S.toThickened.thickening ⊆ Ω_S)
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bdy : Disjoint Ω_S (range b_C.map))
    (hKp_inter_S : K_prot ∩ S.toThickened.thickening ⊆
      ⋃ j : Fin S.toThickened.genus, range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_Kp : Disjoint (range C.disc.core) K_prot)
    (hC_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S ∧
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
  have hCore_sub_th : S.toThickened.coreSurface ⊆ S.toThickened.thickening := by
    rw [S.coreSurface_eq, S.thickening_eq]
    refine union_subset ((image_mono (image_mono inter_subset_left)).trans subset_union_left) ?_
    refine (iUnion_mono fun j => image_mono fun z hz => ?_).trans subset_union_right
    rcases hz with ⟨q, hq, rfl⟩
    exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
  have hKp_disj_core : Disjoint K_prot S.toThickened.coreSurface := by
    rw [disjoint_left]; intro y hyKp hyCore
    rcases mem_iUnion.mp (hKp_inter_S ⟨hyKp, hCore_sub_th hyCore⟩) with ⟨j, hj⟩
    exact disjoint_left.mp (ft03c2b1b_basis_disj_coreSurface S j) hj hyCore
  have hKp_disj_int : ∀ j : Fin S.toThickened.genus, Disjoint K_prot (S.torusMap j '' modelPuncturedTorus4DInt) := by
    intro j; rw [disjoint_left]; intro y hyKp hyInt
    have hyTh : y ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
      rcases hyInt with ⟨_, ⟨⟨q, v⟩, ⟨hd, _⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hd, trivial⟩, rfl⟩, rfl⟩
    rcases mem_iUnion.mp (hKp_inter_S ⟨hyKp, hyTh⟩) with ⟨l, hl⟩
    exact disjoint_left.mp (ft03c2b1b_basis_disj_torusInt S l j) hl hyInt
  have hKp_disj_base : Disjoint K_prot
      (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}))) := by
    rw [disjoint_left]; intro y hyKp hyBase
    have hyB : y ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      image_mono (image_mono inter_subset_left) hyBase
    have hyTh : y ∈ S.toThickened.thickening := by rw [S.thickening_eq]; exact Or.inl hyB
    rcases mem_iUnion.mp (hKp_inter_S ⟨hyKp, hyTh⟩) with ⟨j, hj⟩
    exact disjoint_left.mp (rb05c_basis_disj_base S j) hj hyB
  have hKp_tor : ∀ j : Fin S.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S.torusMap j z ∈ K_prot →
      S.torusMap j z ∈ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map := by
    intro j z hz hmem
    have hyTh : S.torusMap j z ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, hz, rfl⟩⟩)
    rcases mem_iUnion.mp (hKp_inter_S ⟨hmem, hyTh⟩) with ⟨l, hl⟩
    have hlj : l = j := by
      by_contra hne
      have hyl : S.torusMap j z ∈ S.torusMap l '' modelPuncturedTorus4D := by
        rcases hl with hA | hB
        · exact (S.basisA_subset_bdry l hA).1
        · exact (S.basisB_subset_bdry l hB).1
      exact disjoint_left.mp (S.torus_pw_disjoint hne) hyl ⟨z, hz, rfl⟩
    subst hlj; exact hl
  -- Step A: Clear `coreSurface` and torus `A/B`-slabs (`FillTwist_03C2b1b`).
  obtain ⟨K₁, Φ₁, C₁, w₀, hK₁_cpt, hK₁_sub, hΦ₁_out, hFr₁, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁, hw0, hw0_16, hDisj₁⟩ :=
    p1bStep3_clear_surfaceStage_core_and_slabs orient S hΩS_o hKp_cpt hS_sub_Ω hΩ_obs hΩ_bdy
      hKp_disj_core hKp_disj_int C hGen hC_Kp hC_basis
  have hC₁_Kp : Disjoint (range C₁.disc.core) K_prot :=
    hDisj₁.mono_right (subset_union_left.trans subset_union_left)
  have hC₁_core : Disjoint (range C₁.disc.core) S.toThickened.coreSurface :=
    hDisj₁.mono_right (subset_union_right.trans subset_union_left)
  have hC₁_basis (j : Fin S.toThickened.genus) :
      Disjoint (range C₁.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map) := by
    rw [disjoint_left]; intro y hyC hyB
    refine disjoint_left.mp hDisj₁ hyC (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
    rcases hyB with hA | hB
    · exact Or.inl (Or.inr hA)
    · exact Or.inr hB
  have hC₁_slabA (j : Fin S.toThickened.genus) : Disjoint (range C₁.disc.core) (p1bStep3_torusSlabA S j w₀) := by
    rw [disjoint_left]; intro y hyC hy
    exact disjoint_left.mp hDisj₁ hyC (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inl hy))⟩))
  have hC₁_slabB (j : Fin S.toThickened.genus) : Disjoint (range C₁.disc.core) (p1bStep3_torusSlabB S j w₀) := by
    rw [disjoint_left]; intro y hyC hy
    exact disjoint_left.mp hDisj₁ hyC (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inr hy))⟩))
  -- Step B: Expel base (`‖u‖ ≤ R_cut`) and all `g` torus thickenings (`RouteB_05B`).
  obtain ⟨K₂, Φ₂, C₂, hK₂_cpt, hK₂_sub, hΦ₂_out, hFr₂, _, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂,
      hC₂_Kp, hC₂_core, hC₂_base, hC₂_tor⟩ :=
    routeB_expel_surfaceStage_base_and_tori orient S hR_lo hR_hi hΩS_o hS_sub_Ω hΩ_obs hΩ_bdy
      hKp_cpt.isClosed hKp_disj_base hKp_tor C₁ hG₁ hC₁_Kp hC₁_core hC₁_basis hw0 hw0_16 hC₁_slabA hC₁_slabB
  let K_tot : Set M := K₁ ∪ K₂
  let Φ_tot : SmoothDiffeo4D M := Φ₁.trans Φ₂
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    change Φ₂ (Φ₁ x) = x
    rw [hΦ₁_out x fun h => hx (Or.inl h), hΦ₂_out x fun h => hx (Or.inr h)]
  have hFr_tot : range C₂.disc.framing = Φ_tot '' range C.disc.framing := by
    rw [hFr₂, hFr₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
  refine ⟨K_tot, Φ_tot, C₂, hK₁_cpt.union hK₂_cpt, union_subset hK₁_sub (hK₂_sub.trans sdiff_subset),
    hΦtot_out, hFr_tot, ?_,
    by rw [hCo₂, hCo₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
    fun u => by rw [hCopt₂, hCopt₁]; rfl,
    hG₂, hsi₂.trans hsi₁, hgm₂.trans hgm₁, hC₂_Kp, hC₂_core, hC₂_base, hC₂_tor⟩
  rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
  by_cases hyK : y ∈ K_tot
  · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
  · left; rw [hΦtot_out y hyK]; exact hy

/-! ## Section 2 — Single Height-2 Grope Full 6-Piece Guard-Set Clearing -/

set_option maxHeartbeats 3200000 in
/-- **Single Height-2 Grope Guard-Set Clearing (`routeB_clear_single_height2Grope_guardSet`)**:
Clears ANY generic 2-disc cap `C : SmoothCap4D b_C` off ALL 6 pieces of
`p1bStep3_height2Grope_guardSet G r_L` inside any open neighborhood `Ω_G ⊇ G.grope.carrier`
avoiding `K_obs ∪ range b_C.map`, via a single compactly supported ambient diffeomorphism
preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ! -/
theorem routeB_clear_single_height2Grope_guardSet
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G : Set M} (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs)
    (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hG_sub_Ω : G.grope.carrier ⊆ Ω_G) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (p1bStep3_height2Grope_guardSet G r_L) := by
  classical
  have : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let S₁ := G.grope.stage
  let g₁ := S₁.toThickened.genus
  let K_leaf : Set M :=
    (⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
    (⋃ i : GropeLeafCapIndex G.grope,
      (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖})
  have hKleaf_cpt : IsCompact K_leaf :=
    (isCompact_iUnion fun i => isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
      (isCompact_iUnion fun i =>
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
          (gropeLeafCap G.grope i).disc.framing.continuous)
  -- Helper: any point of `K_leaf ∩ G.grope.bodyCarrier` lies on `range (gropeLeafBoundary G.grope i).map`!
  have hKleaf_inter_body : ∀ y ∈ K_leaf, y ∈ G.grope.bodyCarrier →
      ∃ i : GropeLeafCapIndex G.grope, y ∈ range (gropeLeafBoundary G.grope i).map := by
    intro y hyL hyB
    have hfr : ∃ i : GropeLeafCapIndex G.grope, y ∈ range (gropeLeafCap G.grope i).disc.framing := by
      rcases hyL with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨i, hi⟩
        exact ⟨i, (gropeLeafCap G.grope i).disc.range_core_subset hi⟩
      · rcases mem_iUnion.mp h2 with ⟨i, hi⟩
        exact ⟨i, image_subset_range _ _ hi⟩
    obtain ⟨i, ⟨p, rfl⟩⟩ := hfr
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact absurd hyB (disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      exact ⟨i, ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩⟩
  -- Helper: every Stage-2 child thickening lies inside `G.grope.bodyCarrier` and `Ω_G`.
  have hChildA_th_body (j₁ : Fin g₁) :
      (G.grope.childA j₁).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) :=
    subset_union_left.trans subset_union_left
  have hChildB_th_body (j₁ : Fin g₁) :
      (G.grope.childB j₁).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁) :=
    subset_union_left.trans subset_union_left
  have hChildA_body_G (j₁ : Fin g₁) :
      SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) ⊆ G.grope.bodyCarrier :=
    (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childA l)) j₁).trans
      (subset_union_right.trans subset_union_left)
  have hChildB_body_G (j₁ : Fin g₁) :
      SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁) ⊆ G.grope.bodyCarrier :=
    (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childB l)) j₁).trans subset_union_right
  -- Helper: every leaf boundary `range (gropeLeafBoundary G.grope i).map` lies inside `K_leaf`!
  have hLeafBdy_sub_Kleaf (i : GropeLeafCapIndex G.grope) :
      range (gropeLeafBoundary G.grope i).map ⊆ K_leaf := by
    rintro _ ⟨q, rfl⟩
    right; refine mem_iUnion.mpr ⟨i, q.1, ?_, (gropeLeafCap G.grope i).disc.agrees_boundary q⟩
    change r_L i ≤ ‖(q.1.1 : Euc2)‖
    rw [mem_sphere_zero_iff_norm.mp q.2]; exact (hrL_lt1 i).le
  -- Helper: Stage-2 `basisA/B` of `childA j₁` or `childB j₁` is contained in `K_leaf`!
  have hBasis_childA_sub_Kleaf (j₁ : Fin g₁) (j₂ : Fin (G.grope.childA j₁).stage.toThickened.genus) :
      range ((G.grope.childA j₁).stage.toThickened.basisA j₂).map ∪
      range ((G.grope.childA j₁).stage.toThickened.basisB j₂).map ⊆ K_leaf :=
    union_subset (hLeafBdy_sub_Kleaf ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩)
      (hLeafBdy_sub_Kleaf ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩)
  have hBasis_childB_sub_Kleaf (j₁ : Fin g₁) (j₂ : Fin (G.grope.childB j₁).stage.toThickened.genus) :
      range ((G.grope.childB j₁).stage.toThickened.basisA j₂).map ∪
      range ((G.grope.childB j₁).stage.toThickened.basisB j₂).map ⊆ K_leaf :=
    union_subset (hLeafBdy_sub_Kleaf ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩)
      (hLeafBdy_sub_Kleaf ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩)
  -- Helper: `K_leaf` meets `(childA j₁).stage.toThickened.thickening` ONLY in its `basisA/B`!
  have hKleaf_inter_childA (j₁ : Fin g₁) :
      K_leaf ∩ (G.grope.childA j₁).stage.toThickened.thickening ⊆
        ⋃ j₂ : Fin (G.grope.childA j₁).stage.toThickened.genus,
          range ((G.grope.childA j₁).stage.toThickened.basisA j₂).map ∪
          range ((G.grope.childA j₁).stage.toThickened.basisB j₂).map := by
    intro y hy
    have hyL : y ∈ K_leaf := hy.1
    have hyTh : y ∈ (G.grope.childA j₁).stage.toThickened.thickening := hy.2
    obtain ⟨i, hi⟩ := hKleaf_inter_body y hyL (hChildA_body_G j₁ (hChildA_th_body j₁ hyTh))
    match i, hi with
    | ⟨l₁, Sum.inl ⟨j₂, Sum.inl _⟩⟩, hi =>
      by_cases hlj : l₁ = j₁
      · subst hlj; exact mem_iUnion.mpr ⟨j₂, Or.inl hi⟩
      · exfalso
        have hpw := G.grope.child_body_pw (show (Sum.inl l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inl j₁ by simpa using hlj)
        exact disjoint_left.mp hpw (hChildA_th_body l₁ ((G.grope.childA l₁).stage.toThickened.basisA_subset j₂ hi))
          (hChildA_th_body j₁ hyTh)
    | ⟨l₁, Sum.inl ⟨j₂, Sum.inr _⟩⟩, hi =>
      by_cases hlj : l₁ = j₁
      · subst hlj; exact mem_iUnion.mpr ⟨j₂, Or.inr hi⟩
      · exfalso
        have hpw := G.grope.child_body_pw (show (Sum.inl l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inl j₁ by simpa using hlj)
        exact disjoint_left.mp hpw (hChildA_th_body l₁ ((G.grope.childA l₁).stage.toThickened.basisB_subset j₂ hi))
          (hChildA_th_body j₁ hyTh)
    | ⟨l₁, Sum.inr ⟨j₂, Sum.inl _⟩⟩, hi =>
      exfalso
      have hpw := G.grope.child_body_pw (show (Sum.inr l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inl j₁ by simp)
      exact disjoint_left.mp hpw (hChildB_th_body l₁ ((G.grope.childB l₁).stage.toThickened.basisA_subset j₂ hi))
        (hChildA_th_body j₁ hyTh)
    | ⟨l₁, Sum.inr ⟨j₂, Sum.inr _⟩⟩, hi =>
      exfalso
      have hpw := G.grope.child_body_pw (show (Sum.inr l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inl j₁ by simp)
      exact disjoint_left.mp hpw (hChildB_th_body l₁ ((G.grope.childB l₁).stage.toThickened.basisB_subset j₂ hi))
        (hChildA_th_body j₁ hyTh)
  have hKleaf_inter_childB (j₁ : Fin g₁) :
      K_leaf ∩ (G.grope.childB j₁).stage.toThickened.thickening ⊆
        ⋃ j₂ : Fin (G.grope.childB j₁).stage.toThickened.genus,
          range ((G.grope.childB j₁).stage.toThickened.basisA j₂).map ∪
          range ((G.grope.childB j₁).stage.toThickened.basisB j₂).map := by
    intro y hy
    have hyL : y ∈ K_leaf := hy.1
    have hyTh : y ∈ (G.grope.childB j₁).stage.toThickened.thickening := hy.2
    obtain ⟨i, hi⟩ := hKleaf_inter_body y hyL (hChildB_body_G j₁ (hChildB_th_body j₁ hyTh))
    match i, hi with
    | ⟨l₁, Sum.inl ⟨j₂, Sum.inl _⟩⟩, hi =>
      exfalso
      have hpw := G.grope.child_body_pw (show (Sum.inl l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simp)
      exact disjoint_left.mp hpw (hChildA_th_body l₁ ((G.grope.childA l₁).stage.toThickened.basisA_subset j₂ hi))
        (hChildB_th_body j₁ hyTh)
    | ⟨l₁, Sum.inl ⟨j₂, Sum.inr _⟩⟩, hi =>
      exfalso
      have hpw := G.grope.child_body_pw (show (Sum.inl l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simp)
      exact disjoint_left.mp hpw (hChildA_th_body l₁ ((G.grope.childA l₁).stage.toThickened.basisB_subset j₂ hi))
        (hChildB_th_body j₁ hyTh)
    | ⟨l₁, Sum.inr ⟨j₂, Sum.inl _⟩⟩, hi =>
      by_cases hlj : l₁ = j₁
      · subst hlj; exact mem_iUnion.mpr ⟨j₂, Or.inl hi⟩
      · exfalso
        have hpw := G.grope.child_body_pw (show (Sum.inr l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simpa using hlj)
        exact disjoint_left.mp hpw (hChildB_th_body l₁ ((G.grope.childB l₁).stage.toThickened.basisA_subset j₂ hi))
          (hChildB_th_body j₁ hyTh)
    | ⟨l₁, Sum.inr ⟨j₂, Sum.inr _⟩⟩, hi =>
      by_cases hlj : l₁ = j₁
      · subst hlj; exact mem_iUnion.mpr ⟨j₂, Or.inr hi⟩
      · exfalso
        have hpw := G.grope.child_body_pw (show (Sum.inr l₁ : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simpa using hlj)
        exact disjoint_left.mp hpw (hChildB_th_body l₁ ((G.grope.childB l₁).stage.toThickened.basisB_subset j₂ hi))
          (hChildB_th_body j₁ hyTh)
  -- Step 1: Clear all leaf caps (`RouteB_05A`)!
  obtain ⟨K_1, Φ_1, C_1, hK1_cpt, hK1_sub, hΦ1_out, hFr1, _, hCo1, hCopt1, hG1, hsi1, hgm1, _, hC1_leaf⟩ :=
    routeB_clear_height2Grope_all_leafCaps orient G r_L δ_L hrL_lo hrL_lt1 hδL_pos hδL_small
      hCol_bij hCol_inj hCol_disj_in C hGen hΩ_open hΩ_obs hΩ_bdy hG_sub_Ω
      isClosed_empty (empty_disjoint _) (disjoint_empty _)
  -- Step 2A: Clear all Stage-2 `childA j₁` thickenings (`R_cut = 1`)!
  have hLoopA : ∀ m : ℕ, m ≤ g₁ →
      ∃ (K_m : Set M) (Φ_m : SmoothDiffeo4D M) (C_m : SmoothCap4D b_C),
        IsCompact K_m ∧ K_m ⊆ Ω_G ∧ (∀ x ∉ K_m, Φ_m x = x) ∧
        range C_m.disc.framing = Φ_m '' range C_1.disc.framing ∧
        range C_m.disc.core = Φ_m '' range C_1.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_m.disc u = Φ_m (discCoreMap4D C_1.disc u)) ∧
        P1BStep2GenericCap orient C_m ∧
        discSelfInterSignSum orient C_m.disc = discSelfInterSignSum orient C_1.disc ∧
        ((C_m.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_1.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_m.disc.core)
          (K_leaf ∪ ⋃ l : Fin g₁, if l.1 < m then (G.grope.childA l).stage.toThickened.thickening else ∅) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C_1, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl,
        hG1, rfl, EventuallyEq.rfl, ?_⟩
      exact hC1_leaf.mono_right (union_subset Subset.rfl (iUnion_subset fun _ => by simp))
    | succ m ih =>
      intro hm
      obtain ⟨K_m, Φ_m, C_m, hKm_cpt, hKm_sub, hΦm_out, hFr_m, hCo_m, hCopt_m, hG_m, hsi_m, hgm_m, hCm_disj⟩ :=
        ih (Nat.le_of_succ_le hm)
      let j₁ : Fin g₁ := ⟨m, hm⟩
      let S₂ := (G.grope.childA j₁).stage
      let K_p : Set M := K_leaf ∪ ⋃ l : Fin g₁, if l.1 < m then (G.grope.childA l).stage.toThickened.thickening else ∅
      have hKp_cpt : IsCompact K_p := hKleaf_cpt.union <| isCompact_iUnion fun l => by
        split_ifs
        · exact (G.grope.childA l).stage.toThickened.isCompact_thickening
        · exact isCompact_empty
      have hS₂_sub_Ω : S₂.toThickened.thickening ⊆ Ω_G :=
        ((hChildA_th_body j₁).trans ((hChildA_body_G j₁).trans subset_union_left)).trans hG_sub_Ω
      have hKp_inter : K_p ∩ S₂.toThickened.thickening ⊆
          ⋃ j₂ : Fin S₂.toThickened.genus, range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
        rintro y ⟨hL | hPrev, hyTh⟩
        · exact hKleaf_inter_childA j₁ ⟨hL, hyTh⟩
        · exfalso
          rcases mem_iUnion.mp hPrev with ⟨l, hl⟩
          split_ifs at hl with hlt
          · have hne : l ≠ j₁ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hpw := G.grope.child_body_pw (show (Sum.inl l : Fin g₁ ⊕ Fin g₁) ≠ Sum.inl j₁ by simpa using hne)
            exact disjoint_left.mp hpw (hChildA_th_body l hl) (hChildA_th_body j₁ hyTh)
          · exact hl
      have hCm_basis : ∀ j₂ : Fin S₂.toThickened.genus,
          Disjoint (range C_m.disc.core) (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map) :=
        fun j₂ => hCm_disj.mono_right ((hBasis_childA_sub_Kleaf j₁ j₂).trans subset_union_left)
      obtain ⟨K_s, Φ_s, C_n, hKs_cpt, hKs_sub, hΦs_out, hFr_s, _, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s,
          hCn_Kp, _, hCn_base, hCn_tor⟩ :=
        routeB_clear_single_surfaceStage_full_or_cut orient S₂ (R_cut := 1) (by norm_num) le_rfl
          hΩ_open hKp_cpt hS₂_sub_Ω hΩ_obs hΩ_bdy hKp_inter C_m hG_m hCm_disj hCm_basis
      have hCn_S₂ : Disjoint (range C_n.disc.core) S₂.toThickened.thickening := by
        rw [S₂.thickening_eq, disjoint_union_right]
        refine ⟨?_, hCn_tor⟩
        have hEq1 : puncturedDiscBase S₂.toThickened.genus S₂.genus_pos ∩
            {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1} = puncturedDiscBase S₂.toThickened.genus S₂.genus_pos :=
          inter_eq_left.mpr fun p _ => mem_closedBall_zero_iff.mp p.1.2
        rwa [hEq1] at hCn_base
      refine ⟨K_m ∪ K_s, Φ_m.trans Φ_s, C_n, hKm_cpt.union hKs_cpt, union_subset hKm_sub hKs_sub,
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_out x fun h => hx (Or.inl h), hΦs_out x fun h => hx (Or.inr h)],
        by rw [hFr_s, hFr_m]; ext y; simp [SmoothDiffeo4D.trans],
        by rw [hCo_s, hCo_m]; ext y; simp [SmoothDiffeo4D.trans],
        fun u => by rw [hCopt_s, hCopt_m]; rfl, hG_s, hsi_s.trans hsi_m, hgm_s.trans hgm_m, ?_⟩
      refine Disjoint.union_right (hCn_Kp.mono_right subset_union_left) (disjoint_iUnion_right.mpr fun l => ?_)
      split_ifs with hlt
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · refine hCn_Kp.mono_right (subset_union_of_subset_right ?_ _)
          refine (subset_iUnion (fun a : Fin g₁ =>
            if a.1 < m then (G.grope.childA a).stage.toThickened.thickening else ∅) l).trans' ?_
          simp only [hlt', ↓reduceIte, Subset.rfl]
        · have hlj : l = j₁ := Fin.ext heq; rw [hlj]; exact hCn_S₂
      · exact disjoint_empty _
  obtain ⟨K_2A, Φ_2A, C_2A, hK2A_cpt, hK2A_sub, hΦ2A_out, hFr2A, hCo2A, hCopt2A, hG2A, hsi2A, hgm2A, hC2A_raw⟩ :=
    hLoopA g₁ le_rfl
  let K_stage2A : Set M := ⋃ l : Fin g₁, (G.grope.childA l).stage.toThickened.thickening
  have hK2A_set_cpt : IsCompact K_stage2A :=
    isCompact_iUnion fun l => (G.grope.childA l).stage.toThickened.isCompact_thickening
  have hC2A_disj : Disjoint (range C_2A.disc.core) (K_leaf ∪ K_stage2A) := by
    refine hC2A_raw.mono_right (union_subset subset_union_left (iUnion_subset fun l => ?_))
    refine subset_union_of_subset_right ?_ _
    refine (subset_iUnion (fun a : Fin g₁ =>
      if a.1 < g₁ then (G.grope.childA a).stage.toThickened.thickening else ∅) l).trans' ?_
    simp only [l.2, ↓reduceIte, Subset.rfl]
  -- Step 2B: Clear all Stage-2 `childB j₁` thickenings (`R_cut = 1`)!
  have hLoopB : ∀ m : ℕ, m ≤ g₁ →
      ∃ (K_m : Set M) (Φ_m : SmoothDiffeo4D M) (C_m : SmoothCap4D b_C),
        IsCompact K_m ∧ K_m ⊆ Ω_G ∧ (∀ x ∉ K_m, Φ_m x = x) ∧
        range C_m.disc.framing = Φ_m '' range C_2A.disc.framing ∧
        range C_m.disc.core = Φ_m '' range C_2A.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_m.disc u = Φ_m (discCoreMap4D C_2A.disc u)) ∧
        P1BStep2GenericCap orient C_m ∧
        discSelfInterSignSum orient C_m.disc = discSelfInterSignSum orient C_2A.disc ∧
        ((C_m.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_2A.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_m.disc.core)
          (K_leaf ∪ K_stage2A ∪ ⋃ l : Fin g₁, if l.1 < m then (G.grope.childB l).stage.toThickened.thickening else ∅) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C_2A, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl,
        hG2A, rfl, EventuallyEq.rfl, ?_⟩
      simpa using hC2A_disj
    | succ m ih =>
      intro hm
      obtain ⟨K_m, Φ_m, C_m, hKm_cpt, hKm_sub, hΦm_out, hFr_m, hCo_m, hCopt_m, hG_m, hsi_m, hgm_m, hCm_disj⟩ :=
        ih (Nat.le_of_succ_le hm)
      let j₁ : Fin g₁ := ⟨m, hm⟩
      let S₂ := (G.grope.childB j₁).stage
      let K_p : Set M := K_leaf ∪ K_stage2A ∪
        ⋃ l : Fin g₁, if l.1 < m then (G.grope.childB l).stage.toThickened.thickening else ∅
      have hKp_cpt : IsCompact K_p := (hKleaf_cpt.union hK2A_set_cpt).union <| isCompact_iUnion fun l => by
        split_ifs
        · exact (G.grope.childB l).stage.toThickened.isCompact_thickening
        · exact isCompact_empty
      have hS₂_sub_Ω : S₂.toThickened.thickening ⊆ Ω_G :=
        ((hChildB_th_body j₁).trans ((hChildB_body_G j₁).trans subset_union_left)).trans hG_sub_Ω
      have hKp_inter : K_p ∩ S₂.toThickened.thickening ⊆
          ⋃ j₂ : Fin S₂.toThickened.genus, range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
        rintro y ⟨(hL | hA) | hPrev, hyTh⟩
        · exact hKleaf_inter_childB j₁ ⟨hL, hyTh⟩
        · exfalso
          rcases mem_iUnion.mp hA with ⟨l, hl⟩
          have hpw := G.grope.child_body_pw (show (Sum.inl l : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simp)
          exact disjoint_left.mp hpw (hChildA_th_body l hl) (hChildB_th_body j₁ hyTh)
        · exfalso
          rcases mem_iUnion.mp hPrev with ⟨l, hl⟩
          split_ifs at hl with hlt
          · have hne : l ≠ j₁ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hpw := G.grope.child_body_pw (show (Sum.inr l : Fin g₁ ⊕ Fin g₁) ≠ Sum.inr j₁ by simpa using hne)
            exact disjoint_left.mp hpw (hChildB_th_body l hl) (hChildB_th_body j₁ hyTh)
          · exact hl
      have hCm_basis : ∀ j₂ : Fin S₂.toThickened.genus,
          Disjoint (range C_m.disc.core) (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map) :=
        fun j₂ => hCm_disj.mono_right ((hBasis_childB_sub_Kleaf j₁ j₂).trans (subset_union_left.trans subset_union_left))
      obtain ⟨K_s, Φ_s, C_n, hKs_cpt, hKs_sub, hΦs_out, hFr_s, _, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s,
          hCn_Kp, _, hCn_base, hCn_tor⟩ :=
        routeB_clear_single_surfaceStage_full_or_cut orient S₂ (R_cut := 1) (by norm_num) le_rfl
          hΩ_open hKp_cpt hS₂_sub_Ω hΩ_obs hΩ_bdy hKp_inter C_m hG_m hCm_disj hCm_basis
      have hCn_S₂ : Disjoint (range C_n.disc.core) S₂.toThickened.thickening := by
        rw [S₂.thickening_eq, disjoint_union_right]
        refine ⟨?_, hCn_tor⟩
        have hEq1 : puncturedDiscBase S₂.toThickened.genus S₂.genus_pos ∩
            {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1} = puncturedDiscBase S₂.toThickened.genus S₂.genus_pos :=
          inter_eq_left.mpr fun p _ => mem_closedBall_zero_iff.mp p.1.2
        rwa [hEq1] at hCn_base
      refine ⟨K_m ∪ K_s, Φ_m.trans Φ_s, C_n, hKm_cpt.union hKs_cpt, union_subset hKm_sub hKs_sub,
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_out x fun h => hx (Or.inl h), hΦs_out x fun h => hx (Or.inr h)],
        by rw [hFr_s, hFr_m]; ext y; simp [SmoothDiffeo4D.trans],
        by rw [hCo_s, hCo_m]; ext y; simp [SmoothDiffeo4D.trans],
        fun u => by rw [hCopt_s, hCopt_m]; rfl, hG_s, hsi_s.trans hsi_m, hgm_s.trans hgm_m, ?_⟩
      refine Disjoint.union_right (hCn_Kp.mono_right subset_union_left) (disjoint_iUnion_right.mpr fun l => ?_)
      split_ifs with hlt
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · refine hCn_Kp.mono_right (subset_union_of_subset_right ?_ _)
          refine (subset_iUnion (fun a : Fin g₁ =>
            if a.1 < m then (G.grope.childB a).stage.toThickened.thickening else ∅) l).trans' ?_
          simp only [hlt', ↓reduceIte, Subset.rfl]
        · have hlj : l = j₁ := Fin.ext heq; rw [hlj]; exact hCn_S₂
      · exact disjoint_empty _
  obtain ⟨K_2B, Φ_2B, C_2B, hK2B_cpt, hK2B_sub, hΦ2B_out, hFr2B, hCo2B, hCopt2B, hG2B, hsi2B, hgm2B, hC2B_raw⟩ :=
    hLoopB g₁ le_rfl
  let K_stage2 : Set M := ⋃ j₁ : Fin g₁,
    (G.grope.childA j₁).stage.toThickened.thickening ∪ (G.grope.childB j₁).stage.toThickened.thickening
  have hKs2_cpt : IsCompact K_stage2 := isCompact_iUnion fun j₁ =>
    (G.grope.childA j₁).stage.toThickened.isCompact_thickening.union
      (G.grope.childB j₁).stage.toThickened.isCompact_thickening
  have hC2B_disj : Disjoint (range C_2B.disc.core) (K_leaf ∪ K_stage2) := by
    refine hC2B_raw.mono_right (union_subset (subset_union_left.trans subset_union_left) (iUnion_subset fun l => ?_))
    refine union_subset ((subset_iUnion (fun a : Fin g₁ =>
      (G.grope.childA a).stage.toThickened.thickening) l).trans (subset_union_right.trans subset_union_left)) ?_
    refine subset_union_of_subset_right ?_ _
    refine (subset_iUnion (fun a : Fin g₁ =>
      if a.1 < g₁ then (G.grope.childB a).stage.toThickened.thickening else ∅) l).trans' ?_
    simp only [l.2, ↓reduceIte, Subset.rfl]
  -- Step 3: Clear Stage-1 surface `S₁` with `R_cut = 3 / 4` protecting `K_leaf ∪ K_stage2`!
  have hS1_sub_Ω : S₁.toThickened.thickening ⊆ Ω_G :=
    ((subset_union_left.trans subset_union_left).trans subset_union_left).trans hG_sub_Ω
  have hKp1_inter : (K_leaf ∪ K_stage2) ∩ S₁.toThickened.thickening ⊆
      ⋃ j₁ : Fin g₁, range (S₁.toThickened.basisA j₁).map ∪ range (S₁.toThickened.basisB j₁).map := by
    intro y ⟨hyP, hyS1⟩
    have hyS2 : y ∈ K_stage2 := by
      rcases hyP with hyL | hyS2
      · obtain ⟨i, hi⟩ := hKleaf_inter_body y hyL ((subset_union_left.trans subset_union_left) hyS1)
        obtain ⟨j₁, hj₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
        exact mem_iUnion.mpr ⟨j₁, hj₁ hi⟩
      · exact hyS2
    rcases mem_iUnion.mp hyS2 with ⟨j₁, hA | hB⟩
    · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) ∩ S₁.toThickened.thickening :=
        ⟨hChildA_th_body j₁ hA, hyS1⟩
      rw [G.grope.childA_inter_stage j₁] at hm
      exact mem_iUnion.mpr ⟨j₁, Or.inl hm⟩
    · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁) ∩ S₁.toThickened.thickening :=
        ⟨hChildB_th_body j₁ hB, hyS1⟩
      rw [G.grope.childB_inter_stage j₁] at hm
      exact mem_iUnion.mpr ⟨j₁, Or.inr hm⟩
  have hC2B_basis1 (j₁ : Fin g₁) :
      Disjoint (range C_2B.disc.core) (range (S₁.toThickened.basisA j₁).map ∪ range (S₁.toThickened.basisB j₁).map) := by
    refine hC2B_disj.mono_right (subset_union_of_subset_right ?_ _)
    refine (subset_iUnion (fun l : Fin g₁ =>
      (G.grope.childA l).stage.toThickened.thickening ∪ (G.grope.childB l).stage.toThickened.thickening) j₁).trans' ?_
    exact union_subset ((G.grope.childA j₁).stage.toThickened.bdry_subset.trans subset_union_left)
      ((G.grope.childB j₁).stage.toThickened.bdry_subset.trans subset_union_right)
  obtain ⟨K_3, Φ_3, C_3, hK3_cpt, hK3_sub, hΦ3_out, hFr3, _, hCo3, hCopt3, hG3, hsi3, hgm3,
      hC3_Kp, hC3_core, hC3_base, hC3_tor⟩ :=
    routeB_clear_single_surfaceStage_full_or_cut orient S₁ (R_cut := 3 / 4) (by norm_num) (by norm_num)
      hΩ_open (hKleaf_cpt.union hKs2_cpt) hS1_sub_Ω hΩ_obs hΩ_bdy hKp1_inter C_2B hG2B hC2B_disj hC2B_basis1
  -- Assemble all 6 pieces of `p1bStep3_height2Grope_guardSet G r_L`!
  have hC3_guard : Disjoint (range C_3.disc.core) (p1bStep3_height2Grope_guardSet G r_L) := by
    unfold p1bStep3_height2Grope_guardSet
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (hC3_Kp.mono_right subset_union_left)
        (hC3_Kp.mono_right subset_union_right)) hC3_tor) hC3_base) ?_
    refine hC3_core.mono_right ?_
    rw [S₁.coreSurface_eq]
    refine (image_mono (image_mono fun p hp => ?_)).trans subset_union_left
    exact ⟨outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith [hp.1]), hp.2⟩
  let K_tot : Set M := K_1 ∪ K_2A ∪ K_2B ∪ K_3
  let Φ_tot : SmoothDiffeo4D M := ((Φ_1.trans Φ_2A).trans Φ_2B).trans Φ_3
  have hKtot_sub : K_tot ⊆ Ω_G :=
    union_subset (union_subset (union_subset (hK1_sub.trans sdiff_subset) hK2A_sub) hK2B_sub) hK3_sub
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    change Φ_3 (Φ_2B (Φ_2A (Φ_1 x))) = x
    rw [hΦ1_out x fun h => hx (Or.inl (Or.inl (Or.inl h))),
      hΦ2A_out x fun h => hx (Or.inl (Or.inl (Or.inr h))),
      hΦ2B_out x fun h => hx (Or.inl (Or.inr h)),
      hΦ3_out x fun h => hx (Or.inr h)]
  have hFr_tot : range C_3.disc.framing = Φ_tot '' range C.disc.framing := by
    rw [hFr3, hFr2B, hFr2A, hFr1]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
  refine ⟨K_tot, Φ_tot, C_3, ((hK1_cpt.union hK2A_cpt).union hK2B_cpt).union hK3_cpt, hKtot_sub,
    hΦtot_out, hFr_tot, ?_,
    by rw [hCo3, hCo2B, hCo2A, hCo1]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
    fun u => by rw [hCopt3, hCopt2B, hCopt2A, hCopt1]; rfl,
    hG3, hsi3.trans (hsi2B.trans (hsi2A.trans hsi1)), hgm3.trans (hgm2B.trans (hgm2A.trans hgm1)), hC3_guard⟩
  rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
  by_cases hyK : y ∈ K_tot
  · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
  · left; rw [hΦtot_out y hyK]; exact hy

/-! ## Section 3 — Clear Any Finite Pairwise-Disjoint Family of Height-2 Guard Sets -/

/-- **Finite Pairwise-Disjoint Guard-Set Family Clearing (`routeB_clear_finset_height2Grope_guardSets`)**:
Given a `Finset α` of height-2 gropes `G a` with pairwise-disjoint open neighborhoods
`Ω a ⊇ (G a).grope.carrier` avoiding `K_obs ∪ range b_C.map`, clears ALL `a ∈ s` simultaneously
in one compactly supported ambient diffeomorphism inside `⋃ a ∈ s, Ω a`! -/
theorem routeB_clear_finset_height2Grope_guardSets
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {α : Type*} [DecidableEq α] (s : Finset α)
    {g : α → FramedCircle} {ψ : α → complexTwoSpace → M}
    (G : ∀ a, P1BStep3OutletHeight2Grope orient K_obs (g a) (ψ a))
    (r_L δ_L : ∀ a, GropeLeafCapIndex (G a).grope → ℝ)
    (hrL_lo : ∀ a i, 1 / 2 < r_L a i) (hrL_lt1 : ∀ a i, r_L a i < 1)
    (hδL_pos : ∀ a i, 0 < δ_L a i) (hδL_small : ∀ a i, 2 * δ_L a i < r_L a i - 1 / 2)
    (hCol_bij : ∀ a i (z : Euc4), r_L a i - 2 * δ_L a i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L a i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L a i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap (G a).grope i).disc.extMap z) ∘
        (gropeLeafCap (G a).grope i).disc.extMap) z))
    (hCol_inj : ∀ a i, InjOn (gropeLeafCap (G a).grope i).disc.extMap
      {z : Euc4 | r_L a i - 2 * δ_L a i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L a i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L a i})
    (hCol_disj_in : ∀ a i, Disjoint
      ((gropeLeafCap (G a).grope i).disc.extMap '' {z : Euc4 | r_L a i - δ_L a i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L a i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L a i})
      ((gropeLeafCap (G a).grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L a i - δ_L a i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (Ω : α → Set M)
    (hΩ_open : ∀ a ∈ s, IsOpen (Ω a))
    (hΩ_obs : ∀ a ∈ s, Disjoint (Ω a) K_obs)
    (hΩ_bdy : ∀ a ∈ s, Disjoint (Ω a) (range b_C.map))
    (hG_sub : ∀ a ∈ s, (G a).grope.carrier ⊆ Ω a)
    (hΩ_pw : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Ω a) (Ω b)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ ⋃ a ∈ s, Ω a ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      ∀ a ∈ s, Disjoint (range C'.disc.core) (p1bStep3_height2Grope_guardSet (G a) (r_L a)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, SmoothDiffeo4D.refl M, C, isCompact_empty, empty_subset _, fun _ _ => rfl,
      by simp [SmoothDiffeo4D.refl], by simp, by simp [SmoothDiffeo4D.refl], fun _ => rfl,
      hGen, rfl, EventuallyEq.rfl, fun a ha => absurd ha (Finset.notMem_empty _)⟩
  | @insert a₀ s ha₀ ih =>
    have hs_sub : ∀ a ∈ s, a ∈ insert a₀ s := fun _ ha => Finset.mem_insert_of_mem ha
    obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, _, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ :=
      ih (fun a ha => hΩ_open a (hs_sub a ha)) (fun a ha => hΩ_obs a (hs_sub a ha))
        (fun a ha => hΩ_bdy a (hs_sub a ha)) (fun a ha => hG_sub a (hs_sub a ha))
        (fun a ha b hb hne => hΩ_pw a (hs_sub a ha) b (hs_sub b hb) hne)
    have ha₀_mem : a₀ ∈ insert a₀ s := Finset.mem_insert_self _ _
    obtain ⟨K_a, Φ_a, C_n, hKa_cpt, hKa_sub, hΦa_out, hFr_a, _, hCo_a, hCopt_a, hG_a, hsi_a, hgm_a, hDisj_a⟩ :=
      routeB_clear_single_height2Grope_guardSet orient (G a₀) (r_L a₀) (δ_L a₀)
        (hrL_lo a₀) (hrL_lt1 a₀) (hδL_pos a₀) (hδL_small a₀)
        (hCol_bij a₀) (hCol_inj a₀) (hCol_disj_in a₀) C_s hG_s
        (hΩ_open a₀ ha₀_mem) (hΩ_obs a₀ ha₀_mem) (hΩ_bdy a₀ ha₀_mem) (hG_sub a₀ ha₀_mem)
    let K_tot : Set M := K_s ∪ K_a
    let Φ_tot : SmoothDiffeo4D M := Φ_s.trans Φ_a
    have hKtot_sub : K_tot ⊆ ⋃ a ∈ insert a₀ s, Ω a :=
      union_subset (hKs_sub.trans (biUnion_mono (fun a ha => hs_sub a ha) fun _ _ => Subset.rfl))
        (hKa_sub.trans (subset_biUnion_of_mem ha₀_mem))
    have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
      change Φ_a (Φ_s x) = x
      rw [hΦs_out x fun h => hx (Or.inl h), hΦa_out x fun h => hx (Or.inr h)]
    have hFr_tot : range C_n.disc.framing = Φ_tot '' range C.disc.framing := by
      rw [hFr_a, hFr_s]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
    refine ⟨K_tot, Φ_tot, C_n, hKs_cpt.union hKa_cpt, hKtot_sub, hΦtot_out, hFr_tot, ?_,
      by rw [hCo_a, hCo_s]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
      fun u => by rw [hCopt_a, hCopt_s]; rfl,
      hG_a, hsi_a.trans hsi_s, hgm_a.trans hgm_s, ?_⟩
    · rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
      by_cases hyK : y ∈ K_tot
      · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
      · left; rw [hΦtot_out y hyK]; exact hy
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact hDisj_a
      · have hne : a ≠ a₀ := fun h => ha₀ (h ▸ has)
        rw [hCo_a, disjoint_left]
        rintro _ ⟨y, hyC, rfl⟩ hyG
        have hyΩ : Φ_a y ∈ Ω a := hG_sub a (hs_sub a has) (p1bStep3_height2Grope_guardSet_subset_carrier (G a) (r_L a) hyG)
        have hnotK : Φ_a y ∉ K_a := fun hK =>
          disjoint_left.mp (hΩ_pw a (hs_sub a has) a₀ ha₀_mem hne) hyΩ (hKa_sub hK)
        have hy_eq : y = Φ_a y := Φ_a.injective (hΦa_out _ hnotK).symm
        exact disjoint_left.mp (hDisj_s a has) hyC (hy_eq ▸ hyG)

end RouteBGuardSetClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_clear_single_surfaceStage_full_or_cut
#print axioms Poincare4DModern.Core.routeB_clear_single_height2Grope_guardSet
#print axioms Poincare4DModern.Core.routeB_clear_finset_height2Grope_guardSets
