import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorMaster4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 3B: Core-Avoiding Exterior `T_ext` & 2-Set Lemma 18.2 Splitter
(`OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D`)

Exports the two generic 4D grope-surgery engines for Stage-3 balanced dual 2-spheres:
1. **`p1bStep3A_exterior_TMinus_coreAvoid`**:
   Strengthens `step1_exterior_TMinus_with_kept_GA` by threading an explicit closed core locus
   `Z_core` (avoided by `S.torusMap j '' K_proj` and by `(G_A.shrinkOuterCollar c).1.subGropeRot (±α) ρ`),
   guaranteeing **`Disjoint T_ext.bodyCarrier Z_core`** and **`Disjoint (Set.range D_ext.disc.framing) Z_core`**
   alongside complete disjointness from `S`, `S_B`, `K`, `A_avoid` and exact unique 4D-transverse hits
   of every normal shift `s ∈ [-1/8, 1/8]` against `S_B.toThickened.coreSurface`!
2. **`p1bStep3A_lemma18_2_split_height0_avoid_ZT`**:
   2-set `(Z_ext, Z_T)` height-2 → `N0` strictly pairwise-disjoint balanced 2-spheres splitter
   where every contracted cap `Δ0 j` avoids `Z_ext ∪ Z_T` while every embedded meridian `M0 j` avoids
   `Z_ext` and retains exact core agreement with `D_merid.subCap (α j) ρ` (so it hits `Z_T` at its
   unique transverse hit point!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators Real
open Poincare4DModern.DiffTop

/-! ## Section 1 — Core-Avoiding Exterior `T_ext` & `D_ext` Builder -/

section CoreAvoidExteriorTMinus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep3A_euc4_eq_sum_single (x : Euc4) :
    x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [EuclideanSpace.single]

private lemma p1bStep3A_bijective_clm_euc4_iff_det_ne_zero (L : Euc4 →L[ℝ] Euc4) :
    Function.Bijective L ↔
      Matrix.det (Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i) ≠ 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i
  have hAv : ∀ x : Euc4, ∀ i : Fin 4, (A.mulVec fun j => x j) i = L x i := fun x i => by
    conv_rhs => rw [p1bStep3A_euc4_eq_sum_single x]
    rw [map_sum]; simp [A, Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro hbij hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : Euc4 := WithLp.toLp 2 v
    have hLx : L x = 0 := by ext i; rw [← hAv x i]; exact congrFun hv0 i
    have hx0 : x = 0 := hbij.1 (hLx.trans (map_zero L).symm)
    exact hv_ne (funext fun i => congrArg (fun w : Euc4 => w i) hx0)
  · intro hdet
    suffices hinj : Function.Injective L from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro x₁ x₂ hEq
    have hdiff : A.mulVec (fun j => (x₁ - x₂) j) = 0 := by
      ext i; rw [hAv (x₁ - x₂) i, map_sub, hEq, sub_self]; rfl
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hzero : (fun j => (x₁ - x₂) j) = 0 := by
      have h1 := congrArg (Matrix.mulVec A⁻¹) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    ext i; exact sub_eq_zero.mp (congrFun hzero i)

private lemma p1bStep3A_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma p1bStep3A_extAffMerid_ann_bounds (p : StandardHandle) :
    1 / 2 ≤ ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ∧
    ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
    ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).2‖ ≤ 1 := by
  simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfx : ‖flipV2 (p.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ := by
    have hsq : ‖flipV2 (p.1 : Euc2)‖ ^ 2 = ‖(p.1 : Euc2)‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV2]
    nlinarith [norm_nonneg (flipV2 (p.1 : Euc2)), norm_nonneg (p.1 : Euc2)]
  have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  refine ⟨?_, ?_, mem_closedBall_zero_iff.mp p.2.2⟩
  · have h := norm_sub_norm_le torusAntiE0 ((-(1 / 4 : ℝ)) • flipV2 (p.1 : Euc2))
    have hsub : torusAntiE0 - (-(1 / 4 : ℝ)) • flipV2 (p.1 : Euc2) =
        torusAntiE0 + (1 / 4 : ℝ) • flipV2 (p.1 : Euc2) := by
      ext i; fin_cases i <;> simp
    rw [hsub, norm_torusAntiE0, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), hfx] at h
    linarith
  · calc ‖torusAntiE0 + (1 / 4 : ℝ) • flipV2 (p.1 : Euc2)‖
        ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 (p.1 : Euc2)‖ := norm_add_le _ _
      _ = 1 + (1 / 4 : ℝ) * ‖(p.1 : Euc2)‖ := by
          rw [norm_torusAntiE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hfx]
      _ ≤ 3 / 2 := by linarith

private lemma p1bStep3A_extLinkAnn_extAffMerid_invV_lt
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (q : StandardHandle) :
    ‖torusThickInvV (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)))‖ < 1 + ε := by
  have hb := p1bStep3A_extAffMerid_ann_bounds q
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 hb.1 hb.2.1 hb.2.2
  rw [extLinkingAnnulus4D, (extRadShift4D_torusInv hε0 hε8 hm.1).2.2.2.2]
  have hq1 : 3 / 4 ≤ ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1‖ ∧
      ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1‖ ≤ 5 / 4 := by
    simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfx : ‖(1 / 4 : ℝ) • flipV2 q.1.1‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2]
      nlinarith only [mem_closedBall_zero_iff.mp q.1.2]
    constructor
    · have := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 q.1.1))
      rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg] at this; linarith
    · calc _ ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 q.1.1‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_torusAntiE0]; linarith
  let z := extAffMerid (handleToEuc4 q)
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hs_bd : -1 / 2 ≤ s ∧ s ≤ 1 / 2 := ⟨by dsimp [s]; linarith only [hq1.1], by dsimp [s]; linarith only [hq1.2]⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hb.2.2
  have h1ms : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith only [hs_bd.1, hs_bd.2]
  have h1ms1 : 1 - s ^ 2 ≤ 1 := by nlinarith only [sq_nonneg s]
  have hfac : 63 / 64 ≤ 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1 ∧
      1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1 ≤ 65 / 64 := by
    constructor <;> nlinarith only [(abs_le.mp hv1).1, (abs_le.mp hv1).2, hρ0, hρ32]
  have hrad_pos : 0 < rad := by dsimp only [rad]; nlinarith only [h1ms, h1ms1, hfac.1, hfac.2]
  have hrad_lt1 : rad < 1 := by dsimp only [rad]; nlinarith only [h1ms, hfac.1]
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hq1.1]
  have hθ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne']
  have hφ1 : ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hinv := torusThickMap_wide_inv_ext hθ1 hφ1 (by rw [hv_norm]; linarith only [hrad_lt1])
  have hM_eq : modelLinkingAnnulus4D α ρ z =
      torusThickMap (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
        (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0) := rfl
  have hrad_lt : ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ < 1 := by
    rw [hM_eq, hinv.2.2.2, hv_norm]; exact hrad_lt1
  nlinarith only [hε0, hrad_lt]

private def p1bStep3A_gropeBdry {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (_ : SmoothModelGrope4D b a) : FramedDiskBoundary M K := b

set_option maxHeartbeats 3000000 in
/-- **Core-Avoiding Exterior Punctured Sphere-Like Grope `(T_ext, D_ext)`**:
Builds `(T_ext, D_ext)` completely disjoint from `S.thickening`, `S_B.thickening`, `K`, `A_avoid`,
**AND any closed `Z_core`** avoided by `S.torusMap j '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' K_ann_dom)`
and by the rotated sub-gropes `(G_A.shrinkOuterCollar c).1.subGropeRot (±α) ρ`, with exact unique
4D-transverse hits of EVERY shift `s ∈ [-1/8, 1/8]` against `S_B.toThickened.coreSurface`! -/
theorem p1bStep3A_exterior_TMinus_coreAvoid
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {δ_A Λ_A δ_B Λ_B : ℝ}
    (hδA0 : 0 < δ_A) (hδA8 : δ_A ≤ 1 / 8) (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hδB0 : 0 < δ_B) (_hδB8 : δ_B ≤ 1 / 8) (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2)
    (hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))))
    (hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p))))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
    (hSB_inter_S : S_B.toThickened.thickening ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisB j).map)
    (hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier G_A) S_B.toThickened.thickening)
    (hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_A))
    {ε_max α ρ : ℝ} (hεmax : 0 < ε_max)
    (hα0 : 0 < α) (hα : α ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier G_A))
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj_tor : Disjoint A_avoid (S.torusMap j '' modelPuncturedTorus4D))
    (Z_core : Set M) (hZcore_closed : IsClosed Z_core)
    (hZcore_disj_proj : Disjoint Z_core
      (S.torusMap j '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (a + 1))
      (hρs : ρ ≤ |Real.sin β| / 8),
      have hρ32 : ρ ≤ 1 / 32 := by
        have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (a + 1)))
        linarith
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 hρ32).1.carrier Z_core) :
    ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
      (T_ext : SmoothModelGrope4D b_ext (a + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ ε ≤ ε_max ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ δ_B / 4 ∧ ε / Λ_B ≤ δ_B' / 2 ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆
        SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core)) ∧
      SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_core ∧
      Disjoint (SmoothModelGrope4D.capsCarrier T_ext) Z_core ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S_B.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core) ∧
      Disjoint (Set.range D_ext.disc.framing) Z_core ∧
      Disjoint (Set.range D_ext.disc.framing)
        (S_B.baseMap '' (handleToEuc4 '' (puncturedDiscBase S_B.toThickened.genus S_B.genus_pos ∩
          {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'})) ∪
          ⋃ l : Fin S_B.toThickened.genus, S_B.torusMap l '' modelPuncturedTorus4D) ∧
      (∀ p : StandardHandle,
        D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
        let u_h := extMeridHitPt ε Λ_B ρ s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (p1bStep3A_norm_zero_s_le_one hs)⟩
        1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          D_ext.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
  classical
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hαabs : |α| ≤ gropeShiftBound (a + 1) := by rwa [abs_of_pos hα0]
  have hαabs16 : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  have hρ4 : ρ ≤ Real.sin α / 4 := by
    have : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi])
    linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  -- Step 1: Common injectivity domain `W_tor0 ⊇ thickening r_W0 modelPuncturedTorus4D`.
  obtain ⟨W_tor0, _, hW0_open, htor_W0, hW0_dom, hW0_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) step1_isCompact_modelPuncturedTorus4D
      (S.torus_subset_dom j) (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  obtain ⟨r_W0, hrW0_pos, hrW0_sub⟩ :=
    step1_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hW0_open htor_W0
  let δ_B' : ℝ := min (δ_B / 4) (min (1 / 32) (2 * r_W0 / Λ_B))
  have hδB'_pos : 0 < δ_B' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδB'_4 : δ_B' ≤ δ_B / 4 := min_le_left _ _
  have hδB'_32 : δ_B' ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδB'_rW0 : Λ_B * δ_B' ≤ 2 * r_W0 := by
    have h1 : δ_B' ≤ 2 * r_W0 / Λ_B := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ hΛB0).mp h1; linarith
  let δ_small : ℝ := min (δ_A / 4) (min (1 / 32) (r_W0 / (2 * Λ_A)))
  have hδs_pos : 0 < δ_small := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδs_A : δ_small ≤ δ_A / 4 := min_le_left _ _
  have hδs_32 : δ_small ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_W0 : δ_small ≤ r_W0 / (2 * Λ_A) := (min_le_right _ _).trans (min_le_right _ _)
  -- Compact inner remainders `S_B_in` and `K_rem` disjoint from `S.torusMap j '' modelPuncturedTorus4D`.
  let gB := S_B.toThickened.genus
  have hgB : 1 ≤ gB := S_B.genus_pos
  let S_B_in : Set M :=
    (S_B.baseMap '' (handleToEuc4 '' (puncturedDiscBase gB hgB ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'}))) ∪
    (⋃ l : Fin gB, S_B.torusMap l '' modelPuncturedTorus4D)
  have hSBin_cl : IsClosed S_B_in := by
    have h1 : IsCompact (handleToEuc4 '' (puncturedDiscBase gB hgB ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'})) :=
      ((isCompact_puncturedDiscBase gB hgB).inter_right
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc1 : IsCompact (S_B.baseMap '' _) :=
      h1.image_of_continuousOn (S_B.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S_B.base_subset_dom))
    have hc2 : IsCompact (⋃ l : Fin gB, S_B.torusMap l '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((S_B.contMDiffOn_torusMap l).continuousOn.mono (S_B.torus_subset_dom l))
    exact (hc1.union hc2).isClosed
  have hSBin_disj_tor : Disjoint S_B_in (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; intro y hyIn hyT
    have hySB : y ∈ S_B.toThickened.thickening := by
      rw [S_B.thickening_eq]
      rcases hyIn with ⟨_, ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩ | hy2
      · exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr hy2
    have hyS : y ∈ S.toThickened.thickening := by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
    have hyB : y ∈ Set.range (S.toThickened.basisB j).map := hSB_inter_S ▸ ⟨hySB, hyS⟩
    rcases hyIn with ⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩ | hy2
    · rcases hyB with ⟨r_att, hr⟩
      rw [← S_B.agrees_b r_att] at hr
      have hr_pb : r_att.1 ∈ puncturedDiscBase gB hgB := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hgB l hlt.le
        rw [mem_sphere_zero_iff_norm.mp r_att.2] at this; linarith
      have hpq := isEmbedding_handleToEuc4.injective (S_B.injOn_base ⟨r_att.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
      have hn1 : ‖(r_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r_att.2
      rw [show (r_att.1.1 : Euc2) = (p.1 : Euc2) from congrArg (fun q : StandardHandle => (q.1 : Euc2)) hpq] at hn1
      have hple' : ‖(p.1 : Euc2)‖ ≤ 1 - δ_B' := hple
      linarith
    · rcases mem_iUnion.mp hy2 with ⟨l, hl⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy S_B l) hl hyB
  let gA := G_A.stage.toThickened.genus
  have hgA : 1 ≤ gA := G_A.stage.genus_pos
  let K_rem : Set M :=
    (G_A.stage.baseMap '' (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_small}))) ∪
    (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) ∪
    (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childA l)) ∪
    (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childB l))
  have hKrem_cl : IsClosed K_rem := by
    have h1 : IsCompact (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_small})) :=
      ((isCompact_puncturedDiscBase gA hgA).inter_right
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc1 : IsCompact (G_A.stage.baseMap '' _) :=
      h1.image_of_continuousOn (G_A.stage.contMDiffOn_baseMap.continuousOn.mono
        ((image_mono inter_subset_left).trans G_A.stage.base_subset_dom))
    have hc2 : IsCompact (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G_A.stage.contMDiffOn_torusMap l).continuousOn.mono (G_A.stage.torus_subset_dom l))
    exact (((hc1.union hc2).union (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childA l))).union
      (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childB l))).isClosed
  have hKrem_disj_tor : Disjoint K_rem (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; intro y hyR hyT
    have hyGA : y ∈ SmoothModelGrope4D.bodyCarrier G_A := by
      rcases hyR with ((hy1 | hy2) | hy3) | hy4
      · rcases hy1 with ⟨_, ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩
        exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
      · exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inr hy2))
      · exact Or.inl (Or.inr hy3)
      · exact Or.inr hy4
    have hyS : y ∈ S.toThickened.thickening := by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
    have hyB : y ∈ Set.range (S.toThickened.basisA j).map := hGA_inter_S ▸ ⟨hyGA, hyS⟩
    rcases hyR with ((⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩ | hy2) | hy3) | hy4
    · rcases hyB with ⟨r, hr⟩
      rw [← G_A.stage.agrees_b r] at hr
      have hr_pb : r.1 ∈ puncturedDiscBase gA hgA := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hgA l hlt.le
        rw [mem_sphere_zero_iff_norm.mp r.2] at this; linarith
      have hpq := isEmbedding_handleToEuc4.injective (G_A.stage.injOn_base ⟨r.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
      have hn1 : ‖(r.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r.2
      have hple' : ‖(p.1 : Euc2)‖ ≤ 1 - δ_small := hple
      rw [hpq] at hn1; linarith
    · rcases mem_iUnion.mp hy2 with ⟨l, hl⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) hl hyB
    · rcases mem_iUnion.mp hy3 with ⟨l, hl⟩
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childA l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hl, G_A.stage.toThickened.bdry_subset hyB⟩
      rw [G_A.childA_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) (G_A.stage.basisA_subset_bdry l hmem).1 hyB
    · rcases mem_iUnion.mp hy4 with ⟨l, hl⟩
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childB l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hl, G_A.stage.toThickened.bdry_subset hyB⟩
      rw [G_A.childB_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) (G_A.stage.basisB_subset_bdry l hmem).1 hyB
  -- Step 2: Compact radial projection `K_proj ⊆ modelPuncturedTorus4D`, disjoint from `A_avoid ∪ Z_core ∪ S_B_in ∪ K_rem ∪ S_other`!
  let K_ann_dom : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann_dom := by
    have hEq : K_ann_dom = euc2ProdToEuc4 '' (({u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2}) ×ˢ ClosedD2) := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.mpr h3⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using mem_closedBall_zero_iff.mp h3⟩
    rw [hEq]
    have h1 : IsCompact {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := by
      have hEq1 : {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} = Metric.closedBall (0 : Euc2) (3 / 2) ∩ {u | 1 / 2 ≤ ‖u‖} := by
        ext u; simp [and_comm]
      rw [hEq1]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    exact (h1.prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous
  let K_proj : Set Euc4 := (extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' K_ann_dom
  have hKproj_cpt : IsCompact K_proj := by
    have hcont : ContinuousOn (extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) K_ann_dom :=
      continuousOn_extRadUnitProj.comp
        ((modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn.mono fun z hz => by
          change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1])
        fun z hz => (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hz.1 hz.2.1 hz.2.2).1
    exact hKann_cpt.image_of_continuousOn hcont
  have hKproj_props : ∀ w ∈ K_proj, w ∈ modelPuncturedTorus4D ∧
      (1 : ℝ) ≤ ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hz.1 hz.2.1 hz.2.2
    have hunit := torusThickInv_unit_norms_ext hm.1.1
    have hr_pos : 0 < ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ := by linarith [hm.2.1]
    have hv1 : ‖‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖⁻¹ • torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
    have hinv := torusThickMap_wide_inv_ext hunit.1 hunit.2 (by rw [hv1]; norm_num)
    refine ⟨?_, ?_⟩
    · refine ⟨((⟨torusThickInvTheta (modelLinkingAnnulus4D α ρ z), mem_sphere_zero_iff_norm.mpr hunit.1⟩,
        ⟨torusThickInvPhi (modelLinkingAnnulus4D α ρ z), mem_sphere_zero_iff_norm.mpr hunit.2⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hv1.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ _ + _; nlinarith [hm.2.2.2, sq_nonneg ‖torusThickInvTheta (modelLinkingAnnulus4D α ρ z) - torusBaseE0‖]
    · change (1 : ℝ) ≤ ‖torusThickInvPhi (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) - torusBaseE0‖ ^ 2
      unfold extRadUnitProj; rw [hinv.2.2.1]; exact hm.2.2.2
  let S_other : Set M :=
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∪
    (⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D)
  have hSother_cl : IsClosed S_other := by
    have hb_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
    have ht_cl : IsClosed (⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((S.contMDiffOn_torusMap j'.1).continuousOn.mono (S.torus_subset_dom j'.1))).isClosed
    exact hb_cpt.isClosed.union ht_cl
  have hSother_disj_proj : Disjoint S_other (S.torusMap j '' K_proj) := by
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun j' =>
      (S.torus_pw_disjoint j'.2).mono_right (image_mono fun w hw => (hKproj_props w hw).1))
    rw [Set.disjoint_left]; rintro _ hyB ⟨w, hw, rfl⟩
    have hmem : S.torusMap j w ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, w, (hKproj_props w hw).1, rfl⟩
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
    have hsg := S.seam_glue j r_att; rw [hps] at hsg; rw [hsg] at hEq
    have hse_mem : torusThickMap (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.1
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 q.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1, q.2), ⟨(S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2.ge, trivial⟩, rfl⟩
    have hEq_tor := S.injOn_torus j hse_mem (hKproj_props w hw).1 hEq
    have hinv_s := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.2) (mem_closedBall_zero_iff.mp q.2.2)
    have hph_eq : torusThickInvPhi w = (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 := by rw [← hEq_tor]; exact hinv_s.2.1
    have hbd : ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
        ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2
    have hge1 := (hKproj_props w hw).2; rw [hph_eq] at hge1
    nlinarith only [hbd, hge1, sq_nonneg ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1 : Euc2) - torusBaseE0‖]
  -- Step 3: Open neighborhood `W_ext ⊆ W_tor0` around `K_proj` avoiding `A_avoid ∪ Z_core ∪ S_B_in ∪ K_rem ∪ S_other`!
  let Bad_all : Set M := A_avoid ∪ Z_core ∪ S_B_in ∪ K_rem ∪ S_other
  have hBad_cl : IsClosed Bad_all :=
    (((hA_closed.union hZcore_closed).union hSBin_cl).union hKrem_cl).union hSother_cl
  let V_ext_M : Set M := V_amb \ Bad_all
  have hVextM_open : IsOpen V_ext_M := hVamb_open.sdiff hBad_cl
  let W_ext : Set Euc4 := W_tor0 ∩ (S.torusMap j) ⁻¹' V_ext_M
  have hWext_open : IsOpen W_ext :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono hW0_dom).isOpen_inter_preimage hW0_open hVextM_open
  have hKproj_Wext : K_proj ⊆ W_ext := fun w hw =>
    ⟨htor_W0 (hKproj_props w hw).1, hVamb_tor ⟨w, (hKproj_props w hw).1, rfl⟩, fun h => by
      rcases h with (((hA | hZ) | hSB) | hKr) | hSo
      · exact Set.disjoint_left.mp hA_disj_tor hA ⟨w, (hKproj_props w hw).1, rfl⟩
      · exact Set.disjoint_left.mp hZcore_disj_proj hZ ⟨w, hw, rfl⟩
      · exact Set.disjoint_left.mp hSBin_disj_tor hSB ⟨w, (hKproj_props w hw).1, rfl⟩
      · exact Set.disjoint_left.mp hKrem_disj_tor hKr ⟨w, (hKproj_props w hw).1, rfl⟩
      · exact Set.disjoint_left.mp hSother_disj_proj hSo ⟨w, hw, rfl⟩⟩
  have hWext_dom : W_ext ⊆ S.torusOpenDom j := inter_subset_left.trans hW0_dom
  have hWext_inj : Set.InjOn (S.torusMap j) W_ext := hW0_inj.mono inter_subset_left
  have hWext_Vamb : S.torusMap j '' W_ext ⊆ V_amb := by rintro _ ⟨w, hw, rfl⟩; exact hw.2.1
  have hWext_K : Disjoint (S.torusMap j '' W_ext) K := hVamb_K.mono_left hWext_Vamb
  obtain ⟨r_ext, hrext_pos, hrext_sub⟩ := hKproj_cpt.exists_thickening_subset_open hWext_open hKproj_Wext
  let ε_max' : ℝ := min ε_max (min (Λ_B * δ_B' / 2) (2 * r_W0))
  have hεmax'_pos : 0 < ε_max' := lt_min hεmax (lt_min (by positivity) (by positivity))
  let ε : ℝ := min (min ε_max' (min (1 / 8) (r_ext / 2))) (Λ_A * δ_small)
  have hε0 : 0 < ε := lt_min (lt_min hεmax'_pos (lt_min (by norm_num) (by positivity))) (by positivity)
  have hε_max' : ε ≤ ε_max' := (min_le_left _ _).trans (min_le_left _ _)
  have hε_max : ε ≤ ε_max := hε_max'.trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rext : ε ≤ r_ext / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_Λδ : ε ≤ Λ_A * δ_small := min_le_right _ _
  have hεΛB : ε / Λ_B ≤ δ_B' / 2 := (div_le_iff₀ hΛB0).mpr (by
    have := hε_max'.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith)
  have hε_rW0 : ε < 4 * r_W0 := by
    have := hε_max'.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hAnn_W : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_ext := fun z h1 h2 h3 => by
    have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 h1 h2 h3
    have hd := extRadShift4D_dist_unitProj_le hε0 hε8 hm.1 hm.2.1 hm.2.2.1
    exact hrext_sub (Metric.mem_thickening_iff.mpr ⟨extRadUnitProj (modelLinkingAnnulus4D α ρ z),
      ⟨z, ⟨h1, h2, h3⟩, rfl⟩, by
        change dist (extRadShift4D ε (modelLinkingAnnulus4D α ρ z)) _ < r_ext
        linarith only [hd, hε_rext, hrext_pos]⟩)
  have hAnn_not_S : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → S.torusMap j (extLinkingAnnulus4D ε α ρ z) ∉ S.toThickened.thickening := by
    intro z h1 h2 h3 hS
    have hw := hAnn_W z h1 h2 h3
    rw [S.thickening_eq] at hS
    rcases hS with hSb | hSt
    · exact hw.2.2 (Or.inr (Or.inl hSb))
    · rcases mem_iUnion.mp hSt with ⟨j', hSj'⟩
      by_cases hjj : j' = j
      · subst hjj; rcases hSj' with ⟨w, hwT, hEq⟩
        exact extLinkingAnnulus4D_not_mem_torus hε0 hε8 hαabs16 hρ0 hρ32 h1 h2 h3
          (hW0_inj hw.1 (htor_W0 hwT) hEq.symm ▸ hwT)
      · exact hw.2.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hSj'⟩)))
  -- Step 4: Shrink `G_A` by `c_A := ε / Λ_A`, form `G_subNeg, G_subPos` avoiding `Z_core`, and build pants `F_base`!
  let c_A : ℝ := ε / Λ_A
  have hcA0 : 0 < c_A := div_pos hε0 hΛA0
  have hcA_δs : c_A ≤ δ_small := (div_le_iff₀ hΛA0).mpr (by linarith)
  have hcA_32 : c_A ≤ 1 / 32 := hcA_δs.trans hδs_32
  let cutRes := G_A.shrinkOuterCollar hcA0 hcA_32
  let G_A_cut := cutRes.1
  have hcut_body : SmoothModelGrope4D.bodyCarrier G_A_cut ⊆
      SmoothModelGrope4D.bodyCarrier G_A \ Set.range (S.toThickened.basisA j).map := cutRes.2.1
  have hcut_caps : SmoothModelGrope4D.capsCarrier G_A_cut = SmoothModelGrope4D.capsCarrier G_A := cutRes.2.2.1
  have hcut_open : SmoothModelGrope4D.openCapsCarrier G_A_cut = SmoothModelGrope4D.openCapsCarrier G_A := cutRes.2.2.2.1
  have hbcut_eq : ∀ p : attachingRegion,
      G_A_cut.stage.baseMap (handleToEuc4 p.1) = S.torusMap j (extRadShift4D ε (torusBasisAMap p)) := fun p => by
    rw [G_A_cut.stage.agrees_b p]
    change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • p.1.1.1, p.1.2.1)) = _
    have hnu : ‖(1 - c_A) • (p.1.1 : Euc2)‖ = 1 - c_A := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    let q : StandardHandle := (⟨(1 - c_A) • p.1.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.1.2)
    have h1 := hGA_col q (by change 1 - δ_A / 4 ≤ ‖(1 - c_A) • (p.1.1 : Euc2)‖; linarith [hcA_δs, hδs_A])
    change G_A.stage.baseMap (handleToEuc4 q) = _
    rw [h1]
    change S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (euc2ProdToEuc4 ((1 - ε / Λ_A) • p.1.1.1, p.1.2.1)))) = _
    rw [extRadShift4D_torusBasisA_eq_extBasis hε0 hε8 hΛA0 (by linarith [hcA_32]) p]
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  have hr0 : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> norm_num [r]
  have hc_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith [hsq, norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [hsq, norm_nonneg pantsHolePos32]
  have hc_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hdist : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith [hsq, norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · change 1 / 6 + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; rw [hdist]; norm_num
    · change 3 / 10 + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev, hdist]; norm_num
    · exact False.elim (hne rfl)
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hp_nz : ∀ p ∈ P_base, (p.1 : Euc2) ≠ 0 := fun p hp =>
    mobiusPants2D_ne_zero_of_outside_pos32 (by have h := hp 1; change (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ at h; linarith)
  have hMp_bounds : ∀ p ∈ P_base,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
      1 / 4 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1 - torusAntiE0‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hnz := hp_nz p hp
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨(mobiusPants2D_norm_ge_half_iff hnz).mpr (hp 0),
      (mobiusPants2D_norm_le_three_halves_iff hnz).mpr (hp 1), ?_, mem_closedBall_zero_iff.mp p.2.2⟩
    rw [mobiusPants2D_dist_anti hnz]
    have hle1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hpos : 0 < ‖(p.1 : Euc2)‖ := norm_pos_iff.mpr hnz
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let F_base : Euc4 → M := S.torusMap j ∘ extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D
  let U_1 : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ (mobiusPants4D ⁻¹' {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖})
  have hU1_open : IsOpen U_1 :=
    mobiusPants4D_contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous)
      ((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous)
  have hAnnIn_cd : ContDiffOn ℝ ∞ (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) U_1 :=
    (modelLinkingAnnulus4D_contDiffOn α ρ).comp (mobiusPants4D_contDiffOn.mono inter_subset_left) fun _ hz => hz.2
  let U_2 : Set Euc4 := U_1 ∩ (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) ⁻¹' extRadShiftDom
  have hU2_open : IsOpen U_2 := hAnnIn_cd.continuousOn.isOpen_inter_preimage hU1_open isOpen_extRadShiftDom
  have hExtAnn_cd : ContDiffOn ℝ ∞ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) U_2 :=
    (contDiffOn_extRadShift4D ε).comp (hAnnIn_cd.mono inter_subset_left) fun _ hz => hz.2
  let U_base : Set Euc4 := U_2 ∩ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) ⁻¹' W_ext
  have hUbase_open : IsOpen U_base := hExtAnn_cd.continuousOn.isOpen_inter_preimage hU2_open hWext_open
  have hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base :=
    (S.contMDiffOn_torusMap j).comp (hExtAnn_cd.mono inter_subset_left).contMDiffOn fun _ hz => hWext_dom hz.2
  let detExt : Euc4 → ℝ := fun z =>
    Matrix.det (Matrix.of fun i l : Fin 4 =>
      fderiv ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) z (EuclideanSpace.single l (1 : ℝ)) i)
  have hdet_cont : ContinuousOn detExt U_base := by
    have hfd : ContinuousOn (fderiv ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D)) U_base :=
      (hExtAnn_cd.continuousOn_fderiv_of_isOpen hU2_open (by simp)).mono inter_subset_left
    exact (Continuous.matrix_det continuous_id).comp_continuousOn
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (hfd.clm_apply continuousOn_const))
  let U_base' : Set Euc4 := U_base ∩ detExt ⁻¹' {t : ℝ | t ≠ 0}
  have hUbase'_open : IsOpen U_base' := hdet_cont.isOpen_inter_preimage hUbase_open isOpen_ne
  have hFbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base' := hFbase_cd.mono inter_subset_left
  have hFbase_bij' : ∀ z ∈ U_base', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F_base z) ∘ S.torusMap j) (extLinkingAnnulus4D ε α ρ (mobiusPants4D z)) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_base z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp
        (extLinkingAnnulus4D ε α ρ (mobiusPants4D z))
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWext_dom hz.1.2)))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j)
        (extLinkingAnnulus4D ε α ρ (mobiusPants4D z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hE_diff : DifferentiableAt ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) z :=
      (hExtAnn_cd.contDiffAt (hU2_open.mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_base z) ∘ S.torusMap j) ∘ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D)) z)
    rw [fderiv_comp z hT_diff hE_diff]
    exact (S.bij_fderiv_torusMap j _ (hWext_dom hz.1.2)).comp
      ((p1bStep3A_bijective_clm_euc4_iff_det_ne_zero _).mpr hz.2)
  have hFbase_dom : handleToEuc4 '' P_base ⊆ U_base' := by
    rintro _ ⟨p, hp, rfl⟩
    have hb := hMp_bounds p hp; have hnz := hp_nz p hp
    have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hb.1 hb.2.1 hb.2.2.2).1
    have hU : handleToEuc4 p ∈ U_base :=
      ⟨⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simpa [handleToEuc4] using hnz,
         by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith [hb.1]⟩,
        hm⟩, hAnn_W _ hb.1 hb.2.1 hb.2.2.2⟩
    refine ⟨hU, (p1bStep3A_bijective_clm_euc4_iff_det_ne_zero _).mp ?_⟩
    have h1 : DifferentiableAt ℝ (extLinkingAnnulus4D ε α ρ) (mobiusPants4D (handleToEuc4 p)) :=
      (((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hm)).differentiableAt (by simp)).comp _
        (((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
          (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds
            (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith [hb.1]))).differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ mobiusPants4D (handleToEuc4 p) :=
      (mobiusPants4D_contDiffOn.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hU.1.1.1)).differentiableAt (by simp)
    rw [fderiv_comp (handleToEuc4 p) h1 h2]
    exact (extLinkingAnnulus4D_bijective_fderiv hε0 hε8 hα0 hα16 hρ0 hρ4 hb.1 hb.2.1 hb.2.2.2).comp
      (mobiusPants4D_bijective_fderiv hU.1.1.1)
  have hFbase_inj : Set.InjOn F_base (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hMp_bounds p₁ hp₁; have hb₂ := hMp_bounds p₂ hp₂
    have h1 := hWext_inj (hAnn_W _ hb₁.1 hb₁.2.1 hb₁.2.2.2) (hAnn_W _ hb₂.1 hb₂.2.1 hb₂.2.2.2) hEq
    have h2 := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4
      ⟨hb₁.1, hb₁.2.1, hb₁.2.2.2⟩ ⟨hb₂.1, hb₂.2.1, hb₂.2.2.2⟩ h1
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h2
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h2
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu : (p₁.1 : Euc2) = p₂.1.1 := by
      have := congrArg mobiusPants2DInv hfst
      rwa [mobiusPants2D_leftInv (hp_nz p₁ hp₁), mobiusPants2D_leftInv (hp_nz p₂ hp₂)] at this
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
  have hFbase_sub_ann : F_base '' (handleToEuc4 '' P_base) ⊆
      S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; have hb := hMp_bounds p hp
    exact ⟨_, ⟨mobiusPants4D (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩, rfl⟩
  have hFbase_sub_Wext : F_base '' (handleToEuc4 '' P_base) ⊆ S.torusMap j '' W_ext := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; have hb := hMp_bounds p hp
    exact ⟨_, hAnn_W _ hb.1 hb.2.1 hb.2.2.2, rfl⟩
  have hFbase_disj_S : Disjoint (F_base '' (handleToEuc4 '' P_base)) S.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyS
    have hb := hMp_bounds p hp; exact hAnn_not_S _ hb.1 hb.2.1 hb.2.2.2 hyS
  -- Step 5: Rotated/flipped/reparametrized child gropes `G0`, `G1` avoiding `Z_core`!
  have hnegα : |-α| ≤ gropeShiftBound (a + 1) := by rwa [abs_neg]
  have hnegα16 : |-α| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hsep_pm : 5 * ρ ≤ |-α - α| := by
    have hsin_le_a : Real.sin α ≤ α := Real.sin_le hα0.le
    rw [show -α - α = -(2 * α) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h01 := G_A_cut.subGropeRot_body_disjoint hnegα hαabs hρ0 hρ32 hsep_pm
  have hZ_neg := hZcore_rot_disj hcA0 hcA_32 (neg_ne_zero.mpr hα0.ne') hnegα
    (by rw [Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi]))]; exact hρ)
  have hZ_pos := hZcore_rot_disj hcA0 hcA_32 hα0.ne' hαabs
    (by rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi]))]; exact hρ)
  rcases hSN : G_A_cut.subGropeRot hnegα hρ0 hρ32 with ⟨G_subNeg, hsubNeg_body, hsubNeg_caps, hsubNeg_open, hsubNeg_inter⟩
  rcases hSP : G_A_cut.subGropeRot hαabs hρ0 hρ32 with ⟨G_subPos, hsubPos_body, hsubPos_caps, hsubPos_open, hsubPos_inter⟩
  rw [hSN, hSP] at h01
  have hGsubNeg_car_Z : Disjoint G_subNeg.carrier Z_core := by
    have h1 : (G_A_cut.subGropeRot hnegα hρ0 hρ32).1 = G_subNeg := congrArg Subtype.val hSN
    have hZ_neg' : Disjoint (G_A_cut.subGropeRot hnegα hρ0 hρ32).1.carrier Z_core := hZ_neg
    rwa [h1] at hZ_neg'
  have hGsubNeg_disj_Z : Disjoint (SmoothModelGrope4D.bodyCarrier G_subNeg) Z_core :=
    hGsubNeg_car_Z.mono_left subset_union_left
  have hGsubPos_car_Z : Disjoint G_subPos.carrier Z_core := by
    have h1 : (G_A_cut.subGropeRot hαabs hρ0 hρ32).1 = G_subPos := congrArg Subtype.val hSP
    have hZ_pos' : Disjoint (G_A_cut.subGropeRot hαabs hρ0 hρ32).1.carrier Z_core := hZ_pos
    rwa [h1] at hZ_pos'
  have hGsubPos_disj_Z : Disjoint (SmoothModelGrope4D.bodyCarrier G_subPos) Z_core :=
    hGsubPos_car_Z.mono_left subset_union_left
  obtain ⟨G_flipNeg, hflipNeg_body, hflipNeg_caps, hflipNeg_open⟩ := SmoothModelGrope4D.flipV G_subNeg
  obtain ⟨G0, hG0_body, hG0_caps, hG0_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_flipNeg DiscAuto2D.mobiusNeg
  obtain ⟨G1, hG1_body, hG1_caps, hG1_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_subPos DiscAuto2D.mobiusPos
  let b_cut : FramedDiskBoundary M K := p1bStep3A_gropeBdry G_A_cut
  let b0 := (b_cut.subDiscRot hnegα16 hρ0 hρ32).flipV.reparamDiscAuto DiscAuto2D.mobiusNeg
  let b1 := (b_cut.subDiscRot hαabs16 hρ0 hρ32).reparamDiscAuto DiscAuto2D.mobiusPos
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
  let G_k : ∀ k : Fin 2, SmoothModelGrope4D (b_k k) (a + 1) := fun k => match k with | ⟨0, _⟩ => G0 | ⟨1, _⟩ => G1
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.isValue, b_k, b0, c, r, Matrix.cons_val_zero, F_base, Function.comp_apply,
        FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.flipV, FramedDiskBoundary.subDiscRot]
      have hb_match := hbcut_eq (subDiscRotAttachingCoord hnegα16 hρ0 hρ32 (flipVAttachingCoord (DiscAuto2D.mobiusNeg.attachingCoord p)))
      rw [G_A_cut.stage.agrees_b] at hb_match
      rw [show b_cut.map (subDiscRotAttachingCoord hnegα16 hρ0 hρ32 (flipVAttachingCoord (DiscAuto2D.mobiusNeg.attachingCoord p))) = _ from hb_match]
      have hArg : mobiusPants4D (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((1 / 2 : ℝ) • (DiscAuto2D.mobiusNeg.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusNeg.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusNeg]
        rw [mobiusNeg2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, extLinkingAnnulus4D, modelLinkingAnnulus4D_neg_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusNeg.attachingCoord p)]
      congr 3
    · dsimp only [Fin.mk_one, Fin.isValue, b_k, b1, c, r, Matrix.cons_val_one, Matrix.cons_val_zero, F_base,
        Function.comp_apply, FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.subDiscRot]
      have hb_match := hbcut_eq (subDiscRotAttachingCoord hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p))
      rw [G_A_cut.stage.agrees_b] at hb_match
      rw [show b_cut.map (subDiscRotAttachingCoord hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p)) = _ from hb_match]
      have hArg : mobiusPants4D (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • (DiscAuto2D.mobiusPos.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusPos.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusPos]
        rw [mobiusPos2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, extLinkingAnnulus4D, modelLinkingAnnulus4D_pos_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p)]
  -- Step 6: `G_A_cut.bodyCarrier ∩ AnnImg ⊆ range b_cut.map`!
  have hGAcut_inter_ann : SmoothModelGrope4D.bodyCarrier G_A_cut ∩
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ '' K_ann_dom)) ⊆
      Set.range (G_A_cut.stage.baseMap ∘ fun p : attachingRegion => handleToEuc4 p.1) := by
    rintro y ⟨hyG, ⟨_, ⟨z_b, hz_b, rfl⟩, rfl⟩⟩
    have hwB_Wext : extLinkingAnnulus4D ε α ρ z_b ∈ W_ext := hAnn_W _ hz_b.1 hz_b.2.1 hz_b.2.2
    have hnot_Krem : S.torusMap j (extLinkingAnnulus4D ε α ρ z_b) ∉ K_rem := fun hk => hwB_Wext.2.2 (Or.inl (Or.inr hk))
    rcases hyG with ((hySt | hyCA) | hyCB)
    · rcases hySt with ⟨_, ⟨p_a, hp_a, rfl⟩, hEq_a⟩ | hyT
      · change G_A.stage.baseMap (collarShrink4D c_A (handleToEuc4 p_a)) = S.torusMap j (extLinkingAnnulus4D ε α ρ z_b) at hEq_a
        have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖ = collarShrink1D c_A ‖(p_a.1 : Euc2)‖ := by
          rw [collarShrink4D_norm_fst hcA0.le hcA_32, euc4ToEuc2Prod_handleToEuc4]
        have hle_cA : collarShrink1D c_A ‖(p_a.1 : Euc2)‖ ≤ 1 - c_A := by
          rw [← collarShrink1D_one c_A]
          exact (strictMono_collarShrink1D hcA0.le hcA_32).monotone (mem_closedBall_zero_iff.mp p_a.1.2)
        let q_a : StandardHandle :=
          (⟨(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1, mem_closedBall_zero_iff.mpr (by rw [hnf]; linarith)⟩, p_a.2)
        have hqa_eq : handleToEuc4 q_a = collarShrink4D c_A (handleToEuc4 p_a) := by
          have hsnd : (p_a.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).2 := by
            rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
          change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1, (p_a.2 : Euc2)) = _
          rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
        have hqa_pb : q_a ∈ puncturedDiscBase gA hgA := by
          by_cases hle2 : ‖(p_a.1 : Euc2)‖ ≤ 1 / 2
          · have : handleToEuc4 q_a = handleToEuc4 p_a :=
              hqa_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
            rwa [isEmbedding_handleToEuc4.injective this]
          · intro l; by_contra hlt; push Not at hlt
            have hlt4 := punctureBall_norm_lt_quarter hgA l hlt.le
            have hq_norm : (1 / 2 : ℝ) < ‖(q_a.1 : Euc2)‖ := by
              change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖
              rw [hnf]; have hgt := strictMono_collarShrink1D hcA0.le hcA_32 (not_le.mp hle2)
              rwa [collarShrink1D_eq_self le_rfl] at hgt
            linarith
        have hqa_gt : 1 - δ_small < ‖(q_a.1 : Euc2)‖ := by
          by_contra hle; push Not at hle
          exact hnot_Krem (Or.inl (Or.inl (Or.inl ⟨handleToEuc4 q_a, ⟨q_a, ⟨hqa_pb, hle⟩, rfl⟩, hqa_eq.symm ▸ hEq_a⟩)))
        have hqa_le_cA : ‖(q_a.1 : Euc2)‖ ≤ 1 - c_A := by
          change ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖ ≤ 1 - c_A; rw [hnf]; exact hle_cA
        have hqa_col : G_A.stage.baseMap (handleToEuc4 q_a) =
            S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a))) :=
          hGA_col q_a (by linarith [hδs_A])
        have hqa_pos : 0 < ‖(q_a.1 : Euc2)‖ := by linarith
        let u_dir : Euc2 := ‖(q_a.1 : Euc2)‖⁻¹ • q_a.1.1
        have hudir1 : ‖u_dir‖ = 1 := by
          dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqa_pos, inv_mul_cancel₀ hqa_pos.ne']
        let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hudir1.le⟩, q_a.2), mem_sphere_zero_iff_norm.mpr hudir1⟩
        let lam_A : ℝ := 1 + Λ_A * (1 - ‖(q_a.1 : Euc2)‖)
        have hcl_A : collarLinMap Λ_A (handleToEuc4 q_a) =
            euc2ProdToEuc4 ((1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖)) • u_dir, q_a.2.1) := by
          unfold collarLinMap handleToEuc4; dsimp only [u_dir]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
        have h1m_pos : 0 < 1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖) := by nlinarith
        have hnu_cl : ‖(1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖)) • u_dir‖ = 1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, hudir1, mul_one]
        have hwA_eq : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) =
            torusThickMap u_dir (rotAngle2D ((q_a.2 : Euc2) 0 / 8) torusAntiE0)
              (lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0) := by
          rw [hcl_A]; unfold extBasisModel4D; dsimp only [lam_A]
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu_cl, Bool.false_eq_true, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]; congr 1; congr 1; ring
        have hwA_W0 : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) ∈ W_tor0 := by
          have hΛδ : Λ_A * δ_small ≤ r_W0 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ_A)).mp hδs_W0; linarith only [this]
          exact hrW0_sub (extTM_collar_mem_thickening hΛA0 hΛA2 hrW0_pos q_a (by linarith)
            (by nlinarith only [hΛA0, hqa_gt, hΛδ, hrW0_pos]))
        have hEq_tor : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) = extLinkingAnnulus4D ε α ρ z_b :=
          hW0_inj hwA_W0 hwB_Wext.1 (by rw [← hqa_col, hqa_eq]; exact hEq_a)
        have hnormA : ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)))‖ = lam_A := by
          rw [hwA_eq]
          have hφ_norm : ‖rotAngle2D ((q_a.2 : Euc2) 0 / 8) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hvn : ‖lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0‖ = lam_A := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [lam_A]; nlinarith only [hΛA0, mem_closedBall_zero_iff.mp q_a.1.2]),
              norm_rotAngle2D, norm_torusBaseE0, mul_one]
          have hinv := torusThickMap_wide_inv_ext hudir1 hφ_norm
            (show ‖lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0‖ < 2 by
              rw [hvn]; dsimp [lam_A]; nlinarith only [hΛA0, hΛA2, mem_closedBall_zero_iff.mp q_a.1.2, norm_nonneg (q_a.1 : Euc2)])
          rw [hinv.2.2.2, hvn]
        have hnormB := (extLinkingAnnulus4D_norm_v_bounds hε0 hε8 hαabs16 hρ0 hρ32 hz_b.1 hz_b.2.1 hz_b.2.2).2
        rw [← hEq_tor, hnormA] at hnormB
        have hqa_eq_cA : ‖(q_a.1 : Euc2)‖ = 1 - c_A := by
          have : Λ_A * (1 - ‖(q_a.1 : Euc2)‖) ≤ Λ_A * c_A := by
            dsimp only [lam_A, c_A] at hnormB ⊢; rw [mul_div_cancel₀ _ hΛA0.ne']; linarith
          nlinarith [hqa_le_cA]
        refine ⟨r_att, ?_⟩
        change G_A_cut.stage.baseMap (handleToEuc4 r_att.1) = S.torusMap j (extLinkingAnnulus4D ε α ρ z_b)
        rw [G_A_cut.stage.agrees_b r_att]
        change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • r_att.1.1.1, r_att.1.2.1)) = _
        have harg : euc2ProdToEuc4 ((1 - c_A) • r_att.1.1.1, r_att.1.2.1) = handleToEuc4 q_a := by
          dsimp only [r_att, u_dir, handleToEuc4]; rw [← hqa_eq_cA, smul_smul, mul_inv_cancel₀ hqa_pos.ne', one_smul]
        rw [harg, hqa_eq]; exact hEq_a
      · exact (hnot_Krem (Or.inl (Or.inl (Or.inr hyT)))).elim
    · exact (hnot_Krem (Or.inl (Or.inr hyCA))).elim
    · exact (hnot_Krem (Or.inr hyCB)).elim
  have hGk_body_eq : (SmoothModelGrope4D.bodyCarrier (G_k 0) = SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
      (SmoothModelGrope4D.bodyCarrier (G_k 1) = SmoothModelGrope4D.bodyCarrier G_subPos) :=
    ⟨hG0_body.trans hflipNeg_body, hG1_body⟩
  have hGk_sub_GAcut : ∀ k : Fin 2, SmoothModelGrope4D.bodyCarrier (G_k k) ⊆ SmoothModelGrope4D.bodyCarrier G_A_cut ∧
      SmoothModelGrope4D.capsCarrier (G_k k) ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier (G_k k) ⊆ SmoothModelGrope4D.openCapsCarrier G_A := fun k => by
    fin_cases k
    · exact ⟨hGk_body_eq.1 ▸ hsubNeg_body, hcut_caps ▸ (hG0_caps.trans hflipNeg_caps) ▸ hsubNeg_caps,
        hcut_open ▸ (hG0_open.trans hflipNeg_open) ▸ hsubNeg_open⟩
    · exact ⟨hGk_body_eq.2 ▸ hsubPos_body, hcut_caps ▸ hG1_caps ▸ hsubPos_caps,
        hcut_open ▸ hG1_open ▸ hsubPos_open⟩
  have hG_pw : Pairwise fun k₁ k₂ : Fin 2 =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_k k₁)) (SmoothModelGrope4D.bodyCarrier (G_k k₂)) := by
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · rw [hGk_body_eq.1, hGk_body_eq.2]; exact h01
    · rw [hGk_body_eq.2, hGk_body_eq.1]; exact h01.symm
    · exact False.elim (hne rfl)
  have hG_inter_base : ∀ k : Fin 2,
      SmoothModelGrope4D.bodyCarrier (G_k k) ∩ (F_base '' (handleToEuc4 '' P_base)) = Set.range (b_k k).map := fun k => by
    apply Subset.antisymm
    · rintro y ⟨hyG, hyB⟩
      have hy_bcut := hGAcut_inter_ann ⟨(hGk_sub_GAcut k).1 hyG, by
        rcases hFbase_sub_ann hyB with ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩⟩
      have hy_bcut' : y ∈ Set.range b_cut.map := by
        rcases hy_bcut with ⟨p, rfl⟩; exact ⟨p, (G_A_cut.stage.agrees_b p).symm⟩
      fin_cases k
      · have hy0 := (Set.ext_iff.mp hsubNeg_inter y).mp ⟨hGk_body_eq.1 ▸ hyG, hy_bcut'⟩
        change y ∈ Set.range b0.map
        rw [FramedDiskBoundary.range_reparamDiscAuto, FramedDiskBoundary.range_flipV]; exact hy0
      · have hy1 := (Set.ext_iff.mp hsubPos_inter y).mp ⟨hGk_body_eq.2 ▸ hyG, hy_bcut'⟩
        change y ∈ Set.range b1.map
        rw [FramedDiskBoundary.range_reparamDiscAuto]; exact hy1
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_k k)) ?_
      rintro _ ⟨p, rfl⟩; rw [hb_k_eq k p]
      let u_p : Euc2 := c k + r k • p.1.1.1
      have hup_le : ‖u_p‖ ≤ 1 := by
        dsimp only [u_p]
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_le⟩, p.1.2)
      refine ⟨handleToEuc4 q, ⟨q, fun l => ?_, rfl⟩, by simp [affDisc4D, handleToEuc4, q, u_p]⟩
      by_cases hlk : l = k
      · subst hlk; change r l ≤ ‖(c l + r l • p.1.1.1) - c l‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      · have hsep := hc_disj hlk
        have htri : ‖c l - c k‖ ≤ ‖u_p - c l‖ + ‖u_p - c k‖ := by
          rw [show c l - c k = (u_p - c k) - (u_p - c l) by abel]; exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hdk : ‖u_p - c k‖ = r k := by
          dsimp [u_p]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change r l ≤ ‖u_p - c l‖; linarith
  -- Step 7: Build `D_ext` and `T_ext` with `V_seam` avoiding `S ∪ A_avoid ∪ Z_core ∪ S_B_in`!
  let b_ext := extLinkAnnMeridBdry S j hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα16 hρ0 hρ4 hAnn_W
  obtain ⟨D_ext, hD_inj, hD_range, _hD_Wext, _hD_center, hD_fr, _hD_uniq⟩ :=
    exists_extLinkAnnMeridCap S j hWext_open hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα16 hρ0 hρ4 hAnn_W
  have hAnn_Vseam : S.torusMap j '' (extLinkingAnnulus4D ε α ρ '' K_ann_dom) ⊆
      V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core ∪ S_B_in) := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    have hw := hAnn_W z h1 h2 h3
    refine ⟨hw.2.1, fun h => ?_⟩
    rcases h with ((hS | hA) | hZ) | hSB
    · exact hAnn_not_S z h1 h2 h3 hS
    · exact hw.2.2 (Or.inl (Or.inl (Or.inl (Or.inl hA))))
    · exact hw.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hZ))))
    · exact hw.2.2 (Or.inl (Or.inl (Or.inr hSB)))
  have hD_sub_full : Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core ∪ S_B_in) := by
    rw [hD_range]; rintro _ ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
    have hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      have := norm_sub_norm_le torusAntiE0 (euc4ToEuc2Prod z).1; rw [norm_torusAntiE0, norm_sub_rev] at this; linarith
    have hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := by
      have := norm_sub_norm_le (euc4ToEuc2Prod z).1 torusAntiE0; rw [norm_torusAntiE0] at this; linarith
    exact hAnn_Vseam ⟨_, ⟨z, ⟨hu1, hu2, hz2⟩, rfl⟩, rfl⟩
  have hAnnOut_disj_SB : Disjoint
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro y ⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, rfl⟩ hySB
    have hnot_in : S.torusMap j (extLinkingAnnulus4D ε α ρ z) ∉ S_B_in := fun hIn =>
      (hAnn_Vseam ⟨_, ⟨z, ⟨hu1, hu2, hv⟩, rfl⟩, rfl⟩).2 (Or.inr hIn)
    rw [S_B.thickening_eq] at hySB
    rcases hySB with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
    · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'
      · exact hnot_in (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp, hle⟩, rfl⟩, hEq⟩)
      · push Not at hle
        rw [hSB_col p (by linarith)] at hEq
        have hmem1 : extLinkingAnnulus4D ε α ρ z ∈ W_tor0 :=
          hrW0_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rW0 hu1 hu2 hv)
        have hmem2 : extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p)) ∈ W_tor0 :=
          hrW0_sub (extBasisB_collar_mem_thickening hΛB0 hΛB2 p (by linarith) (by nlinarith))
        have hEqW := hW0_inj hmem1 hmem2 hEq.symm
        have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_B (handleToEuc4 p))).1‖ = 1 - Λ_B * (1 - ‖(p.1 : Euc2)‖) := by
          rw [collarLinMap_norm_fst (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
            (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith only [hle, hδB'_32, hΛB0, hΛB2, mem_closedBall_zero_iff.mp p.1.2]),
            handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hzB_dom : collarLinMap Λ_B (handleToEuc4 p) ∈ extBasisDom :=
          extBasisDom_of_band (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
            (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
            (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        exact extLinkingAnnulus4D_disj_extBasisB_outside_merid hε0 hε8 hαabs16 hρ0 hρ32 hu1 hu2 hmer hv
          hzB_dom (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2) hEqW
    · exact hnot_in (Or.inr hyT)
  let V_seam_all : Set M := (V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core ∪ S_B_in)) ∩
    (S_B.toThickened.thickening ∪ Set.range D_ext.disc.framing)ᶜ
  have hVseam_all_open : IsOpen V_seam_all :=
    (hVamb_open.sdiff (((S.toThickened.isCompact_thickening.isClosed.union hA_closed).union hZcore_closed).union hSBin_cl)).inter
      (S_B.toThickened.isCompact_thickening.isClosed.union (isCompact_range D_ext.disc.framing.continuous).isClosed).isOpen_compl
  have hbk_sub_Vseam : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_seam_all := fun k => by
    rintro _ ⟨p, rfl⟩; rw [hb_k_eq k p]
    let z_k := mobiusPants4D (affDisc4D (c k) (r k) (handleToEuc4 p.1))
    have hzk_eq : ‖(euc4ToEuc2Prod z_k).1‖ = 1 / 2 ∨ ‖(euc4ToEuc2Prod z_k).1‖ = 3 / 2 := by
      fin_cases k
      · left
        change ‖mobiusPants2D (pantsHoleNeg + (1 / 6 : ℝ) • p.1.1.1)‖ = 1 / 2
        rw [mobiusNeg2D_pants_match (mem_sphere_zero_iff_norm.mp p.2), norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have h1 : ‖(DiscAuto2D.mobiusNeg.attachingCoord p).1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp (DiscAuto2D.mobiusNeg.attachingCoord p).2
        simpa [DiscAuto2D.attachingCoord, DiscAuto2D.mobiusNeg] using h1
      · right
        change ‖mobiusPants2D (pantsHolePos32 + (3 / 10 : ℝ) • p.1.1.1)‖ = 3 / 2
        rw [mobiusPos2D_pants_match (mem_sphere_zero_iff_norm.mp p.2), norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have h1 : ‖(DiscAuto2D.mobiusPos.attachingCoord p).1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp (DiscAuto2D.mobiusPos.attachingCoord p).2
        simpa [DiscAuto2D.attachingCoord, DiscAuto2D.mobiusPos] using h1
    have hzk_v : ‖(euc4ToEuc2Prod z_k).2‖ ≤ 1 := by
      simpa [z_k, mobiusPants4D, affDisc4D, handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2
    have hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z_k).1‖ := by rcases hzk_eq with h | h <;> linarith
    have hu2 : ‖(euc4ToEuc2Prod z_k).1‖ ≤ 3 / 2 := by rcases hzk_eq with h | h <;> linarith
    have hmer : 1 / 2 ≤ ‖(euc4ToEuc2Prod z_k).1 - torusAntiE0‖ := by
      rcases hzk_eq with h | h
      · have h1 := norm_sub_norm_le torusAntiE0 (euc4ToEuc2Prod z_k).1; rw [norm_torusAntiE0, norm_sub_rev] at h1; linarith
      · have h1 := norm_sub_norm_le (euc4ToEuc2Prod z_k).1 torusAntiE0; rw [norm_torusAntiE0] at h1; linarith
    refine ⟨hAnn_Vseam ⟨_, ⟨z_k, ⟨hu1, hu2, hzk_v⟩, rfl⟩, rfl⟩, fun hbad => ?_⟩
    rcases hbad with hSB | ⟨q, hq⟩
    · exact Set.disjoint_left.mp hAnnOut_disj_SB ⟨_, ⟨z_k, ⟨hu1, hu2, by linarith, hzk_v⟩, rfl⟩, rfl⟩ hSB
    · rw [hD_fr q] at hq
      have hb := p1bStep3A_extAffMerid_ann_bounds q
      have hEqW := hWext_inj (hAnn_W _ hb.1 hb.2.1 hb.2.2) (hAnn_W _ hu1 hu2 hzk_v) hq
      have hEqZ := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4 hb ⟨hu1, hu2, hzk_v⟩ hEqW
      have hdist : ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1 - torusAntiE0‖ ≤ 1 / 4 := by
        simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2]
        nlinarith [mem_closedBall_zero_iff.mp q.1.2]
      rw [hEqZ] at hdist; linarith
  have hFbase_K : Disjoint (F_base '' (handleToEuc4 '' P_base)) K := hWext_K.mono_left hFbase_sub_Wext
  obtain ⟨T_ext, hT_body, hT_caps, hT_open⟩ := attachHeightAGropesToBase
    (b := b_ext) (a := a) (m := 2) (by omega)
    c r hr0 hc_in hc_disj F_base U_base' hUbase'_open hFbase_cd' hFbase_bij'
    hFbase_dom hFbase_inj hFbase_K (fun _ => rfl)
    b_k hb_k_eq G_k hG_inter_base hG_pw
    (fun k => hVamb_openCaps.symm.mono (hGk_sub_GAcut k).2.2 (hFbase_sub_Wext.trans hWext_Vamb))
    (fun k₁ k₂ => (hGA_openCaps_disj.mono_right subset_union_right).mono (hGk_sub_GAcut k₁).2.2
      ((hGk_sub_GAcut k₂).1.trans (hcut_body.trans sdiff_subset)))
    V_seam_all hVseam_all_open hbk_sub_Vseam
    (hVamb_K.mono_left (inter_subset_left.trans sdiff_subset))
    (fun k => (hVamb_openCaps.mono_left (inter_subset_left.trans sdiff_subset)).mono_right (hGk_sub_GAcut k).2.2)
  let B_pm : Set M := SmoothModelGrope4D.bodyCarrier G_subNeg ∪ SmoothModelGrope4D.bodyCarrier G_subPos
  have hBpm_sub_GA : B_pm ⊆ SmoothModelGrope4D.bodyCarrier G_A :=
    union_subset (hsubNeg_body.trans (hcut_body.trans sdiff_subset)) (hsubPos_body.trans (hcut_body.trans sdiff_subset))
  have hBpm_disj_Z : Disjoint B_pm Z_core := Disjoint.union_left hGsubNeg_disj_Z hGsubPos_disj_Z
  have hT_body_sub : SmoothModelGrope4D.bodyCarrier T_ext ⊆
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
      B_pm ∪ V_seam_all := by
    refine hT_body.trans (union_subset (union_subset (hFbase_sub_ann.trans (subset_union_left.trans subset_union_left)) ?_) subset_union_right)
    refine iUnion_subset fun k => ?_; fin_cases k
    · exact hGk_body_eq.1.le.trans (subset_union_left.trans (subset_union_right.trans subset_union_left))
    · exact hGk_body_eq.2.le.trans (subset_union_right.trans (subset_union_right.trans subset_union_left))
  have hVdrop : V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core ∪ S_B_in) ⊆
      V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core) :=
    fun _ hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
  have hT_sub_amb : SmoothModelGrope4D.bodyCarrier T_ext ⊆
      SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core)) := by
    refine hT_body_sub.trans (union_subset (union_subset ?_ (hBpm_sub_GA.trans subset_union_left))
      ((inter_subset_left.trans hVdrop).trans subset_union_right))
    rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
    exact Or.inr (hVdrop (hAnn_Vseam ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩))
  have hT_disj_Z : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_core := by
    refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left ?_ hBpm_disj_Z) ?_)
    · rw [Set.disjoint_left]; rintro y ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩ hZ
      exact (hAnn_Vseam ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩).2 (Or.inl (Or.inr hZ))
    · rw [Set.disjoint_left]; rintro y hy hZ; exact hy.1.2 (Or.inl (Or.inr hZ))
  have hT_disj_S : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening := by
    refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩ hS; exact hAnn_not_S z h1 h2 h3 hS
    · exact Disjoint.union_left
        (by rw [Set.disjoint_left]; intro x hx hxS; exact (hcut_body (hsubNeg_body hx)).2 (hGA_inter_S ▸ ⟨(hcut_body (hsubNeg_body hx)).1, hxS⟩))
        (by rw [Set.disjoint_left]; intro x hx hxS; exact (hcut_body (hsubPos_body hx)).2 (hGA_inter_S ▸ ⟨(hcut_body (hsubPos_body hx)).1, hxS⟩))
    · rw [Set.disjoint_left]; rintro x hx hxS; exact hx.1.2 (Or.inl (Or.inl (Or.inl hxS)))
  have hT_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S_B.toThickened.thickening := by
    refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left hAnnOut_disj_SB
      (hGA_disj_SB.mono_left hBpm_sub_GA)) ?_)
    rw [Set.disjoint_left]; intro x hx hxB; exact hx.2 (Or.inl hxB)
  have hGcut_disj_gt : Disjoint (SmoothModelGrope4D.bodyCarrier G_A_cut)
      (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - c_A < ‖(p.1 : Euc2)‖})) :=
    G_A.shrinkOuterCollar_disj_gt hcA0 hcA_32
  have hBpm_disj_D : Disjoint B_pm (Set.range D_ext.disc.framing) := by
    rw [Set.disjoint_left]; rintro y hyB ⟨q, rfl⟩
    have hy_not_Krem : D_ext.disc.framing q ∉ K_rem := by
      rw [hD_fr q]
      have hb := p1bStep3A_extAffMerid_ann_bounds q
      exact fun hk => (hAnn_W _ hb.1 hb.2.1 hb.2.2).2.2 (Or.inl (Or.inr hk))
    have hyGA : D_ext.disc.framing q ∈ SmoothModelGrope4D.bodyCarrier G_A := hBpm_sub_GA hyB
    have hOnCol : ∃ p : StandardHandle, 1 - δ_small < ‖(p.1 : Euc2)‖ ∧ G_A.stage.baseMap (handleToEuc4 p) = D_ext.disc.framing q := by
      rcases hyGA with (hySt | hyCA) | hyCB
      · rw [G_A.stage.thickening_eq] at hySt
        rcases hySt with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
        · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ_small
          · exact absurd (Or.inl (Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp, hle⟩, rfl⟩, hEq⟩))) hy_not_Krem
          · push Not at hle; exact ⟨p, hle, hEq⟩
        · exact absurd (Or.inl (Or.inl (Or.inr hyT))) hy_not_Krem
      · exact absurd (Or.inl (Or.inr hyCA)) hy_not_Krem
      · exact absurd (Or.inr hyCB) hy_not_Krem
    obtain ⟨p, hp_gt, hp_eq⟩ := hOnCol
    have hp_le_cut : ‖(p.1 : Euc2)‖ ≤ 1 - c_A := by
      by_contra hgt; push Not at hgt
      rcases hyB with hyN | hyP
      · exact Set.disjoint_left.mp hGcut_disj_gt (hsubNeg_body hyN) ⟨handleToEuc4 p, ⟨p, hgt, rfl⟩, hp_eq⟩
      · exact Set.disjoint_left.mp hGcut_disj_gt (hsubPos_body hyP) ⟨handleToEuc4 p, ⟨p, hgt, rfl⟩, hp_eq⟩
    rw [hD_fr q, hGA_col p (by linarith [hδs_A])] at hp_eq
    have hΛδ : Λ_A * δ_small ≤ r_W0 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ_A)).mp hδs_W0; linarith only [this]
    have hmem1 : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)) ∈ W_tor0 :=
      hrW0_sub (extTM_collar_mem_thickening hΛA0 hΛA2 hrW0_pos p (by linarith) (by nlinarith only [hΛA0, hp_gt, hΛδ, hrW0_pos]))
    have hb := p1bStep3A_extAffMerid_ann_bounds q
    have hmem2 : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)) ∈ W_tor0 :=
      hrW0_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rW0 hb.1 hb.2.1 hb.2.2)
    have hEqW := hW0_inj hmem1 hmem2 hp_eq
    have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_A (handleToEuc4 p))).1‖ = 1 - Λ_A * (1 - ‖(p.1 : Euc2)‖) := by
      rw [collarLinMap_norm_fst (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith only [hp_gt, hδs_32, hΛA0, hΛA2, mem_closedBall_zero_iff.mp p.1.2]),
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hzA_dom : collarLinMap Λ_A (handleToEuc4 p) ∈ extBasisDom :=
      extBasisDom_of_band (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
        (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
        (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hnormA : 1 + ε ≤ ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)))‖ := by
      rw [(extBasisModel4D_torusInv false hzA_dom).2.2.2.2, hnu_cl]
      have hΛe : ε ≤ Λ_A * (1 - ‖(p.1 : Euc2)‖) := by
        have := (div_le_iff₀ hΛA0).mp (show ε / Λ_A ≤ 1 - ‖(p.1 : Euc2)‖ by linarith); linarith
      linarith
    have hnormD : ‖torusThickInvV (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)))‖ < 1 + ε :=
      p1bStep3A_extLinkAnn_extAffMerid_invV_lt hε0 hε8 hαabs16 hρ0 hρ32 q
    rw [hEqW] at hnormA; linarith only [hnormA, hnormD]
  have hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    apply Subset.antisymm
    · rintro y ⟨hyT, ⟨q, rfl⟩⟩
      rcases hT_body_sub hyT with (⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, hEq⟩ | hyBpm) | hyVs
      · rw [hD_fr q] at hEq
        have hb := p1bStep3A_extAffMerid_ann_bounds q
        have hEqW := hWext_inj (hAnn_W _ hu1 hu2 hv) (hAnn_W _ hb.1 hb.2.1 hb.2.2) hEq
        have hEqZ := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4 ⟨hu1, hu2, hv⟩ hb hEqW
        have hq_ge : 1 ≤ ‖(q.1 : Euc2)‖ := by
          rw [hEqZ] at hmer
          simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2] at hmer
          linarith
        have hq_eq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) hq_ge
        exact ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq_eq1⟩, (D_ext.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr hq_eq1⟩).symm⟩
      · exact absurd ⟨q, rfl⟩ (Set.disjoint_left.mp hBpm_disj_D hyBpm)
      · exact absurd ⟨q, rfl⟩ (fun h => hyVs.2 (Or.inr h))
    · rintro _ ⟨p, rfl⟩
      refine ⟨Or.inl (Or.inl ?_), ⟨p.1, D_ext.disc.agrees_boundary p⟩⟩
      rw [T_ext.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter T_ext.stage.genus_pos l hlt.le
        rw [mem_sphere_zero_iff_norm.mp p.2] at this; linarith, rfl⟩, T_ext.stage.agrees_b p⟩
  have hD_disj_SBin : Disjoint (Set.range D_ext.disc.framing) S_B_in :=
    Set.disjoint_left.mpr fun _ hyD hyIn => (hD_sub_full hyD).2 (Or.inr hyIn)
  have hD_disj_Z : Disjoint (Set.range D_ext.disc.framing) Z_core :=
    Set.disjoint_left.mpr fun _ hyD hyZ => (hD_sub_full hyD).2 (Or.inl (Or.inr hyZ))
  have hT_caps_disj_Z : Disjoint (SmoothModelGrope4D.capsCarrier T_ext) Z_core := by
    rw [hT_caps]
    refine disjoint_iUnion_left.mpr fun k => ?_
    fin_cases k
    · change Disjoint (SmoothModelGrope4D.capsCarrier G0) Z_core
      rw [hG0_caps, hflipNeg_caps]
      exact hGsubNeg_car_Z.mono_left subset_union_right
    · change Disjoint (SmoothModelGrope4D.capsCarrier G1) Z_core
      rw [hG1_caps]
      exact hGsubPos_car_Z.mono_left subset_union_right
  refine ⟨ε, δ_B', b_ext, T_ext, D_ext, hε0, hε_max, hε8, hδB'_pos, hδB'_4, hεΛB,
    hT_sub_amb, hT_caps ▸ iUnion_subset fun k => (hGk_sub_GAcut k).2.1,
    hT_open ▸ iUnion_subset fun k => (hGk_sub_GAcut k).2.2,
    hT_disj_Z, hT_caps_disj_Z, hT_disj_S, hT_disj_SB, hT_inter_D, hD_inj, hD_sub_full.trans hVdrop, hD_disj_Z, hD_disj_SBin, hD_fr, ?_⟩
  -- Step 8: Exact unique 4D-transverse hits for EVERY shift `s ∈ [-1/8, 1/8]`!
  intro s hs
  let u_h : Euc2 := extMeridHitPt ε Λ_B ρ s
  let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (p1bStep3A_norm_zero_s_le_one hs)⟩
  have hru_bd := extMeridHitRadius_bounds hε0 hΛB0 hρ0 hρ32 hs
  have hnorm_uh : ‖u_h‖ = extMeridHitRadius ε Λ_B ρ s :=
    norm_extMeridHitPt hε0 hΛB0 hρ0 hρ32 hs (by linarith)
  have huh_lo : 1 - δ_B' < ‖u_h‖ := by rw [hnorm_uh]; linarith
  have huh_hi : ‖u_h‖ < 1 := by rw [hnorm_uh]; exact hru_bd.2
  have hhit := extLinkAnn_subShift_hit_eq (α := α) hε0 hε8 hΛB0 hΛB2 hρ0 hρ32 hs (by linarith)
  have hhit_M : D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) := by
    rw [hD_fr]
    have hSB := hSB_col (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp; linarith)
    change S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))) = _
    rw [show euc2ProdToEuc4 (u_h, (0 : Euc2)) = handleToEuc4 (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
      hSB, show handleToEuc4 (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = euc2ProdToEuc4 (u_h, 0) from rfl,
      hhit.1, hhit.2]
  refine ⟨huh_lo, huh_hi, hhit_M, ?_, ?_⟩
  · intro x y hyCore hEq
    have hy_not_in : y ∉ S_B_in := fun hIn => Set.disjoint_left.mp hD_disj_SBin ⟨(x, v_s), hEq⟩ hIn
    rw [S_B.coreSurface_eq] at hyCore
    rcases hyCore with ⟨_, ⟨p, ⟨hp_pb, hp0⟩, rfl⟩, rfl⟩ | hyTor
    · have hp_gt : 1 - δ_B' < ‖(p.1 : Euc2)‖ := by
        by_contra hle; push Not at hle
        exact hy_not_in (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_pb, hle⟩, rfl⟩, rfl⟩)
      rw [hD_fr, hSB_col p (by linarith)] at hEq
      have hb := p1bStep3A_extAffMerid_ann_bounds (x, v_s)
      have hmem1 : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (x, v_s))) ∈ W_tor0 :=
        hrW0_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rW0 hb.1 hb.2.1 hb.2.2)
      have hmem2 : extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p)) ∈ W_tor0 :=
        hrW0_sub (extBasisB_collar_mem_thickening hΛB0 hΛB2 p (by linarith) (by nlinarith))
      have hEqW := hW0_inj hmem1 hmem2 hEq
      have hp_eq0 : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, 0) := by
        unfold handleToEuc4; congr 1; exact Prod.ext rfl hp0
      rw [hp_eq0] at hEqW
      have huniq := extLinkAnn_subShift_unique_hit hε0 hε8 hαabs16 hρ0 hρ32 hΛB0 hΛB2 hs (by linarith)
        (mem_closedBall_zero_iff.mp x.2) (by linarith) (mem_closedBall_zero_iff.mp p.1.2) hEqW
      exact ⟨Subtype.ext huniq.1, by rw [hp_eq0, huniq.2]⟩
    · rcases mem_iUnion.mp hyTor with ⟨l, hl⟩
      have hsub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
        rintro _ ⟨⟨θ, φ⟩, h, rfl⟩; exact ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨h, trivial⟩, rfl⟩
      exact False.elim (hy_not_in (Or.inr (mem_iUnion.mpr ⟨l, image_mono hsub hl⟩)))
  · have hdom : torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) ∈ S.torusOpenDom j := by
      have hb := p1bStep3A_extAffMerid_ann_bounds (⟨0, mem_closedBall_self zero_le_one⟩, v_s)
      have hmem := hrW0_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rW0 hb.1 hb.2.1 hb.2.2)
      have heq_w : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, v_s))) =
          torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) := hhit.1
      rw [← heq_w]; exact hW0_dom hmem
    have htr := step1_extLinkAnn_transverse_extBasisB S j hε0 hε8 hαabs16 hρ0 hρ32 hΛB0 hΛB2 hs (by linarith) hdom
    intro hEq_hit
    have htr' := htr (by dsimp only; rw [hhit.1, hhit.2])
    let r_n : ℝ := min (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)
    have hrn_pos : 0 < r_n := lt_min (by linarith) (by linarith)
    have hEv : (chartAt Euc4 (S.torusMap j (extLinkingAnnulus4D ε α ρ
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))))) ∘
        fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 u_h]
      (chartAt Euc4 (S.torusMap j (extLinkingAnnulus4D ε α ρ
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))))) ∘
        fun u : Euc2 => S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0))))) := by
      filter_upwards [Metric.ball_mem_nhds u_h hrn_pos] with u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hu_lo : 1 - δ_B' < ‖u‖ := by
        have := norm_sub_norm_le u_h u; rw [norm_sub_rev] at this
        linarith [min_le_left (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)]
      have hu_hi : ‖u‖ ≤ 1 := by
        have := norm_sub_norm_le u u_h
        linarith [min_le_right (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)]
      exact congrArg _ (hSB_col (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp; linarith))
    change LinearMap.range (fderiv ℝ _ 0).toLinearMap ⊔ LinearMap.range (fderiv ℝ _ u_h).toLinearMap = ⊤
    rw [hEv.fderiv_eq]; exact htr'

end CoreAvoidExteriorTMinus

/-! ## Section 2 — 2-Set `(Z_ext, Z_T)` Lemma 18.2 Height-2 → `N0` Balanced 2-Spheres Factory -/

section Lemma18_2TwoSetFactory

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep3A_subCap_open_and_inj
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
    Function.Injective (C.subCap hα hρ0 hρ).disc.framing := by
  have hmk : ∀ p : StandardHandle, ∃ v : ClosedD2,
      (C.subCap hα hρ0 hρ).disc.framing p = C.disc.framing (p.1, v) ∧
      v.1 0 = ρ * p.2.1 0 ∧ v.1 1 = Real.sin α + ρ * p.2.1 1 := fun p => by
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hmem : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![0, Real.sin α] + ρ • p.2.1 := by ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2) + ρ • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
        _ = |Real.sin α| + ρ * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ = |Real.sin α| := by
              have hsq : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ ^ 2 = |Real.sin α| ^ 2 := by
                rw [euc2_norm_sq_expand, sq_abs]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![0, Real.sin α] : Euc2), abs_nonneg (Real.sin α)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨⟨_, hmem⟩, ?_, by simp, by simp⟩
    rw [← (C.subCap hα hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, ⟨_, hmem⟩)]
    rfl
  constructor
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v, hv, _, _⟩ := hmk p; exact ⟨(p.1, v), hp, hv.symm⟩
  · intro p₁ p₂ hEq
    obtain ⟨v₁, hv₁, h10, h11⟩ := hmk p₁; obtain ⟨v₂, hv₂, h20, h21⟩ := hmk p₂
    rw [hv₁, hv₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv : v₁ = v₂ := (Prod.mk.inj hpair).2
    have h0 : p₁.2.1 0 = p₂.2.1 0 :=
      mul_left_cancel₀ hρ0.ne' (h10.symm.trans ((congrArg (fun w : ClosedD2 => w.1 0) hv).trans h20))
    have h1 : p₁.2.1 1 = p₂.2.1 1 :=
      mul_left_cancel₀ hρ0.ne' (by linarith [h11, h21, congrArg (fun w : ClosedD2 => w.1 1) hv])
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))

set_option maxHeartbeats 2400000 in
/-- **2-Set `(Z_ext, Z_T)` Lemma 18.2 Balanced 2-Sphere Splitter**:
Given a height-2 grope `T_minus` in `U_open \ (Z_ext ∪ Z_T)` and an embedded meridian cap `D_merid`
in `U_open \ Z_ext` (allowed to intersect `Z_T` transversely!), produces `N0` strictly
pairwise-disjoint balanced dual 2-spheres `(Δ0 j, M0 j)` such that:
- every `Δ0 j` stays inside `U_open \ (Z_ext ∪ Z_T)` (strictly avoiding the target surface `Z_T`!),
- every `M0 j` stays inside `range D_merid.framing ∩ (U_open \ Z_ext)` and agrees on the core with
  `D_merid.subCap (α j) ρ`,
- every `Δ0 j` is self-transverse, finite-DP, triple-free, and balanced (`discSelfInterSignSum = 0`)! -/
theorem p1bStep3A_lemma18_2_split_height0_avoid_ZT
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (T_minus : SmoothModelGrope4D b_link 2)
    (D_merid : SmoothCap4D b_link)
    (hM_inj : Function.Injective D_merid.disc.framing)
    (hM_open_disj_T : Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_minus.carrier)
    (hT_openCaps_disj_M : Disjoint T_minus.openCapsCarrier (Set.range D_merid.disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (Z_T : Set M) (hZT_cl : IsClosed Z_T)
    (hT_UZ : T_minus.carrier ⊆ U_open \ (Z_ext ∪ Z_T))
    (hM_UZ : Set.range D_merid.disc.framing ⊆ U_open \ Z_ext)
    (N0 : ℕ) :
    ∃ (α : Fin N0 → ℝ) (ρ : ℝ)
      (hα : ∀ j : Fin N0, |α j| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (Δ0 : ∀ j : Fin N0, SmoothCap4D (b_link.subDisc (hα j) hρ0 hρ32))
      (M0 : ∀ j : Fin N0, SmoothCap4D (b_link.subDisc (hα j) hρ0 hρ32)),
      (∀ j, Set.range (Δ0 j).disc.framing ⊆ U_open \ (Z_ext ∪ Z_T)) ∧
      (∀ j, Set.range (M0 j).disc.framing ⊆ Set.range D_merid.disc.framing ∩ (U_open \ Z_ext)) ∧
      (∀ j, Function.Injective (M0 j).disc.framing) ∧
      (∀ j (u : ClosedD2), (M0 j).disc.core u = (D_merid.subCap (hα j) hρ0 hρ32).disc.core u) ∧
      (∀ j, Disjoint ((Δ0 j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((M0 j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      Pairwise (fun j₁ j₂ : Fin N0 =>
        Disjoint (Set.range (Δ0 j₁).disc.framing ∪ Set.range (M0 j₁).disc.framing)
          (Set.range (Δ0 j₂).disc.framing ∪ Set.range (M0 j₂).disc.framing)) ∧
      (∀ j (x y : ClosedD2), x ≠ y → (Δ0 j).disc.core x = (Δ0 j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ0 j).disc) (discCoreMap4D (Δ0 j).disc) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 j).disc.core p.1 = (Δ0 j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ0 j).disc.core x = (Δ0 j).disc.core y → (Δ0 j).disc.core x ≠ (Δ0 j).disc.core z) ∧
      (∀ j, discSelfInterSignSum orient (Δ0 j).disc = 0) := by
  classical
  let B : ℝ := gropeShiftBound 2
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((N0 : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α : Fin N0 → ℝ := fun q => ((q.1 : ℝ) + 1) * step - B / 2
  have hα_gb : ∀ q : Fin N0, |α q| ≤ B := fun q => by
    dsimp only [α, step]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg q.1
    have hqN : ((q.1 : ℝ) + 1) ≤ (N0 : ℝ) + 1 := by
      have : (q.1 : ℝ) < (N0 : ℝ) := Nat.cast_lt.mpr q.2; linarith
    have hmul_le : ((q.1 : ℝ) + 1) * (B / ((N0 : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((q.1 : ℝ) + 1) * (B / ((N0 : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : ∀ q : Fin N0, |α q| ≤ 1 / 16 := fun q =>
    ((hα_gb q).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  let ρ : ℝ := min (step / 6) (1 / 32)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {q₁ q₂ : Fin N0}, q₁ ≠ q₂ → 5 * ρ ≤ |α q₁ - α q₂| := fun {q₁ q₂} hne => by
    have hneN : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α q₁ - α q₂ = ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * step := by dsimp only [α]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  let b_q (q : Fin N0) : FramedDiskBoundary M K := b_link.subDisc (hα q) hρ0 hρ32
  let T_copy (q : Fin N0) : SmoothModelGrope4D (b_q q) 2 :=
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ T_minus.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ T_minus.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.2.2.1
  have hTc_pw : Pairwise fun q₁ q₂ : Fin N0 => Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_minus (hα_gb q₁) (hα_gb q₂) hρ0 hρ32 (hsep hne)
  let M_raw (q : Fin N0) : SmoothCap4D (b_q q) := D_merid.subCap (hα q) hρ0 hρ32
  have hMraw_rng : ∀ q, Set.range (M_raw q).disc.framing ⊆ Set.range D_merid.disc.framing :=
    fun q => D_merid.subCap_range_subset (hα q) hρ0 hρ32
  have hMraw_open : ∀ q, (M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (p1bStep3A_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).1
  have hMraw_inj : ∀ q, Function.Injective (M_raw q).disc.framing :=
    fun q => (p1bStep3A_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).2
  have hMraw_pw : Pairwise fun q₁ q₂ : Fin N0 =>
      Disjoint (Set.range (M_raw q₁).disc.framing) (Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hM_inj hEq.symm
    have hy : Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1 = Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1 := by
      have := congrArg (fun p : StandardHandle => (p.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using this
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1) - Real.sin (α q₁)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw1, hρ0]
    have h2 : |(Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1) - Real.sin (α q₂)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw2, hρ0]
    exact sin_band_disjoint (hα q₁) (hα q₂) hρ0 (hsep hne) h1 (hy ▸ h2)
  -- Step 2: Sequentially contract ALL Stage-2 height-1 sub-gropes while avoiding `Z_ext ∪ Z_T`!
  let Idx2 := Σ q : Fin N0, Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus
  let e2 : Fin (Fintype.card Idx2) ≃ Idx2 := (Fintype.equivFin Idx2).symm
  let b2 (p : Idx2) : FramedDiskBoundary M K :=
    Sum.elim (T_copy p.1).stage.toThickened.basisA (T_copy p.1).stage.toThickened.basisB p.2
  let G2 (p : Idx2) : SmoothModelGrope4D (b2 p) 1 :=
    match p with | ⟨q, Sum.inl l⟩ => (T_copy q).childA l | ⟨q, Sum.inr l⟩ => (T_copy q).childB l
  have hS2_sub_Tcbody : ∀ p : Idx2, (G2 p).stage.toThickened.thickening ⊆ (T_copy p.1).bodyCarrier := by
    rintro ⟨q, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) l).trans subset_union_right)
  have hS2_pw : Pairwise fun p₁ p₂ : Idx2 =>
      Disjoint (G2 p₁).stage.toThickened.thickening (G2 p₂).stage.toThickened.thickening := by
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ hne
    by_cases hq : q₁ = q₂
    · subst hq
      have hx : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
      have h1 : (G2 ⟨q₁, x₁⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB l)) x₁ := by
        cases x₁ <;> exact subset_union_left.trans subset_union_left
      have h2 : (G2 ⟨q₁, x₂⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB l)) x₂ := by
        cases x₂ <;> exact subset_union_left.trans subset_union_left
      exact ((T_copy q₁).child_body_pw hx).mono h1 h2
    · exact (hTc_pw hq).mono (hS2_sub_Tcbody _) (hS2_sub_Tcbody _)
  have hC2_sub_Topen : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {x : StandardHandle | (x.1 : Euc2) ∈ OpenD2} ⊆ T_minus.openCapsCarrier := by
    rintro ⟨q, l | l⟩ s r
    · refine Subset.trans ?_ (hTc_open q)
      cases s
      · exact ((subset_iUnion (fun k => (((T_copy q).childA l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) l).trans subset_union_left)
      · exact ((subset_iUnion (fun k => (((T_copy q).childA l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) l).trans subset_union_left)
    · refine Subset.trans ?_ (hTc_open q)
      cases s
      · exact ((subset_iUnion (fun k => (((T_copy q).childB l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) l).trans subset_union_right)
      · exact ((subset_iUnion (fun k => (((T_copy q).childB l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) l).trans subset_union_right)
  have hTopen_disj_Tbody : Disjoint T_minus.openCapsCarrier T_minus.bodyCarrier :=
    Disjoint.union_left (disjoint_iUnion_left.mpr fun j => T_minus.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => T_minus.child_openCaps_disj_body (Sum.inr j))
  have hTopen_sub_caps : T_minus.openCapsCarrier ⊆ T_minus.capsCarrier :=
    union_subset_union
      (iUnion_mono fun _ => union_subset_union (iUnion_mono fun _ => image_subset_range _ _) (iUnion_mono fun _ => image_subset_range _ _))
      (iUnion_mono fun _ => union_subset_union (iUnion_mono fun _ => image_subset_range _ _) (iUnion_mono fun _ => image_subset_range _ _))
  let Z_all : Set M := (Z_ext ∪ Z_T) ∪ (⋃ q : Fin N0, (T_copy q).stage.toThickened.thickening) ∪
    (⋃ q : Fin N0, Set.range (M_raw q).disc.framing)
  have hZall_cl : IsClosed Z_all :=
    ((hZ_cl.union hZT_cl).union (isCompact_iUnion fun q : Fin N0 => (T_copy q).stage.toThickened.isCompact_thickening).isClosed).union
      (isCompact_iUnion fun q : Fin N0 => isCompact_range (M_raw q).disc.framing.continuous).isClosed
  have hS2_UZ : ∀ p : Idx2, (G2 p).stage.toThickened.thickening \ Set.range (b2 p).map ⊆ U_open \ Z_all := by
    rintro ⟨q, x⟩ y ⟨hyS2, hynb⟩
    have hyT : y ∈ T_minus.bodyCarrier := hTc_body q (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
    refine ⟨(hT_UZ (Or.inl hyT)).1, ?_⟩
    rintro ((hZ | hSt1) | hM)
    · exact (hT_UZ (Or.inl hyT)).2 hZ
    · rcases mem_iUnion.mp hSt1 with ⟨q', hq'⟩
      by_cases hqq' : q = q'
      · subst hqq'
        have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G2 ⟨q, x⟩) ∩ (T_copy q).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hyS2, hq'⟩
        cases x with
        | inl l => exact hynb (((T_copy q).childA_inter_stage l).subset hmem)
        | inr l => exact hynb (((T_copy q).childB_inter_stage l).subset hmem)
      · exact Set.disjoint_left.mp (hTc_pw hqq') (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
          ((subset_union_left.trans subset_union_left) hq')
    · rcases mem_iUnion.mp hM with ⟨q', ⟨u, huEq⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q' ⟨u, hu, huEq⟩) (Or.inl hyT)
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        have hSt1' : y ∈ (T_copy q').stage.toThickened.thickening :=
          (T_copy q').stage.toThickened.bdry_subset ⟨qu, ((M_raw q').disc.agrees_boundary qu).symm.trans huEq⟩
        by_cases hqq' : q = q'
        · subst hqq'
          have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G2 ⟨q, x⟩) ∩ (T_copy q).stage.toThickened.thickening :=
            ⟨(subset_union_left.trans subset_union_left) hyS2, hSt1'⟩
          cases x with
          | inl l => exact hynb (((T_copy q).childA_inter_stage l).subset hmem)
          | inr l => exact hynb (((T_copy q).childB_inter_stage l).subset hmem)
        · exact Set.disjoint_left.mp (hTc_pw hqq') (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
            ((subset_union_left.trans subset_union_left) hSt1')
  have hC2_UZ : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {x : StandardHandle | (x.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_all := by
    intro p s r y hy
    have hyO := hC2_sub_Topen p s r hy
    refine ⟨(hT_UZ (Or.inr (hTopen_sub_caps hyO))).1, ?_⟩
    rintro ((hZ | hSt1) | hM)
    · exact (hT_UZ (Or.inr (hTopen_sub_caps hyO))).2 hZ
    · rcases mem_iUnion.mp hSt1 with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hTopen_disj_Tbody hyO (hTc_body q' ((subset_union_left.trans subset_union_left) hq'))
    · rcases mem_iUnion.mp hM with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hT_openCaps_disj_M hyO (hMraw_rng q' hq')
  obtain ⟨Δ_fin, _, hΔ_UZ, hΔ_rng, _, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, _, _, _, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx2)
      (K := fun _ => K) (b := fun i => b2 (e2 i)) (S := fun i => (G2 (e2 i)).stage)
      (C_A := fun i r => (G2 (e2 i)).childA r) (C_B := fun i r => (G2 (e2 i)).childB r)
      (fun i₁ i₂ hne => hS2_pw (e2.injective.ne hne))
      (fun i r i' => hTopen_disj_Tbody.mono (hC2_sub_Topen (e2 i) false r) ((hS2_sub_Tcbody (e2 i')).trans (hTc_body (e2 i').1)))
      (fun i r i' => hTopen_disj_Tbody.mono (hC2_sub_Topen (e2 i) true r) ((hS2_sub_Tcbody (e2 i')).trans (hTc_body (e2 i').1)))
      U_open hU_open (fun _ => hU_K) Z_all hZall_cl
      (fun i => hS2_UZ (e2 i)) (fun i r => hC2_UZ (e2 i) false r) (fun i r => hC2_UZ (e2 i) true r)
      (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let Δ_idx (p : Idx2) : SmoothCap4D (b2 p) := (e2.apply_symm_apply p) ▸ Δ_fin (e2.symm p)
  have hΔ_fr : ∀ p : Idx2, (Δ_idx p).disc.framing = (Δ_fin (e2.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ_fin (e2.symm p))
  have hΔ_core : ∀ p : Idx2, (Δ_idx p).disc.core = (Δ_fin (e2.symm p)).disc.core := fun p =>
    ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hΔ_fr p)
  have hΔ_cm : ∀ p : Idx2, discCoreMap4D (Δ_idx p).disc = discCoreMap4D (Δ_fin (e2.symm p)).disc := fun p =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ_fin (e2.symm p))
  have hbody1_eq : ∀ q : Fin N0,
      (T_copy q).stage.toThickened.thickening ∪
        (⋃ l : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisB l).map) =
        (T_copy q).stage.toThickened.thickening := fun q =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (T_copy q).stage.toThickened.basisA_subset))
      (iUnion_subset (T_copy q).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G_all (q : Fin N0) : SmoothModelGrope4D (b_q q) 1 :=
    { stage := (T_copy q).stage
      childA := fun l => Δ_idx ⟨q, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨q, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((T_copy q).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((T_copy q).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨q, Sum.inl l⟩).disc.framing '' _)
            (((T_copy q).stage.toThickened.thickening ∪ ⋃ j, Set.range ((T_copy q).stage.toThickened.basisA j).map) ∪
              ⋃ j, Set.range ((T_copy q).stage.toThickened.basisB j).map)
          rw [hbody1_eq q, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS⟩)))
        · change Disjoint ((Δ_idx ⟨q, Sum.inr l⟩).disc.framing '' _)
            (((T_copy q).stage.toThickened.thickening ∪ ⋃ j, Set.range ((T_copy q).stage.toThickened.basisA j).map) ∪
              ⋃ j, Set.range ((T_copy q).stage.toThickened.basisB j).map)
          rw [hbody1_eq q, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS⟩))) }
  have hGall_body : ∀ q, (G_all q).bodyCarrier = (T_copy q).stage.toThickened.thickening := hbody1_eq
  have hGall_carrier_sub : ∀ q, (G_all q).carrier ⊆ U_open \ (Z_ext ∪ Z_T) := by
    intro q y hy
    rcases hy with hbody | hcaps
    · rw [hGall_body q] at hbody
      exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left) hbody)))
    · rcases hcaps with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        change y ∈ Set.range (Δ_idx ⟨q, Sum.inl l⟩).disc.framing at hl; rw [hΔ_fr] at hl
        rcases hΔ_rng _ hl with hUZ | hb
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
        · exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left)
            ((T_copy q).stage.toThickened.basisA_subset l (by simpa [b2, e2.apply_symm_apply] using hb)))))
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        change y ∈ Set.range (Δ_idx ⟨q, Sum.inr l⟩).disc.framing at hl; rw [hΔ_fr] at hl
        rcases hΔ_rng _ hl with hUZ | hb
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
        · exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left)
            ((T_copy q).stage.toThickened.basisB_subset l (by simpa [b2, e2.apply_symm_apply] using hb)))))
  have hGall_sub_UZ : ∀ q, (G_all q).carrier ∪ Set.range (M_raw q).disc.framing ⊆ U_open \ Z_ext := fun q =>
    union_subset ((hGall_carrier_sub q).trans fun _ hx => ⟨hx.1, fun hZ => hx.2 (Or.inl hZ)⟩)
      ((hMraw_rng q).trans hM_UZ)
  have hGall_caps_disj_other : ∀ {q₁ q₂ : Fin N0}, q₁ ≠ q₂ →
      Disjoint (G_all q₁).capsCarrier ((G_all q₂).bodyCarrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [hGall_body q₂]
    have hone : ∀ x : Fin (T_copy q₁).stage.toThickened.genus ⊕ Fin (T_copy q₁).stage.toThickened.genus,
        Disjoint (Set.range (Δ_idx ⟨q₁, x⟩).disc.framing) ((T_copy q₂).stage.toThickened.thickening ∪ Set.range (M_raw q₂).disc.framing) := by
      intro x; rw [hΔ_fr, Set.disjoint_left]; intro y hy h2
      rcases hΔ_rng _ hy with hUZ | hb
      · rcases h2 with hS2 | hM2
        · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q₂, hS2⟩)))
        · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q₂, hM2⟩))
      · have hS1 : y ∈ (T_copy q₁).stage.toThickened.thickening := by
          have hb' : y ∈ Set.range (b2 ⟨q₁, x⟩).map := by simpa [e2.apply_symm_apply] using hb
          cases x with
          | inl l => exact (T_copy q₁).stage.toThickened.basisA_subset l hb'
          | inr l => exact (T_copy q₁).stage.toThickened.basisB_subset l hb'
        rcases h2 with hS2 | hM2
        · exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hS1)
            ((subset_union_left.trans subset_union_left) hS2)
        · rcases hM2 with ⟨u, rfl⟩
          by_cases hu : (u.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
              (Or.inl (hTc_body q₁ ((subset_union_left.trans subset_union_left) hS1)))
          · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
            let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
            exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hS1)
              ((subset_union_left.trans subset_union_left) ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩))
    exact Disjoint.union_left (disjoint_iUnion_left.mpr fun l => hone (Sum.inl l))
      (disjoint_iUnion_left.mpr fun l => hone (Sum.inr l))
  have hGall_pw : Pairwise fun q₁ q₂ : Fin N0 =>
      Disjoint ((G_all q₁).carrier ∪ Set.range (M_raw q₁).disc.framing)
        ((G_all q₂).carrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne
    have hcaps_pw : Disjoint (G_all q₁).capsCarrier (G_all q₂).capsCarrier := by
      refine Disjoint.union_left
        (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (disjoint_iUnion_right.mpr fun l₂ => ?_) (disjoint_iUnion_right.mpr fun l₂ => ?_))
        (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (disjoint_iUnion_right.mpr fun l₂ => ?_) (disjoint_iUnion_right.mpr fun l₂ => ?_)) <;>
        (change Disjoint (Set.range (Δ_idx _).disc.framing) (Set.range (Δ_idx _).disc.framing); rw [hΔ_fr, hΔ_fr];
         exact hΔ_pw (e2.symm.injective.ne (fun h => hne (congrArg Sigma.fst h))))
    have hB1_M2 : Disjoint (G_all q₁).bodyCarrier (Set.range (M_raw q₂).disc.framing) := by
      rw [hGall_body q₁, Set.disjoint_left]; rintro y hy1 ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₁ ((subset_union_left.trans subset_union_left) hy1)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hy1)
          ((subset_union_left.trans subset_union_left) ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩))
    have hB2_M1 : Disjoint (Set.range (M_raw q₁).disc.framing) (G_all q₂).bodyCarrier := by
      rw [hGall_body q₂, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hy2
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₁ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₂ ((subset_union_left.trans subset_union_left) hy2)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne)
          ((subset_union_left.trans subset_union_left) ((T_copy q₁).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₁).disc.agrees_boundary qu).symm⟩))
          ((subset_union_left.trans subset_union_left) hy2)
    have hB_pw : Disjoint (G_all q₁).bodyCarrier (G_all q₂).bodyCarrier := by
      rw [hGall_body q₁, hGall_body q₂]
      exact (hTc_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact Disjoint.union_right (Disjoint.union_right hB_pw ((hGall_caps_disj_other hne.symm).mono_right subset_union_left).symm) hB1_M2
    · exact Disjoint.union_right (Disjoint.union_right ((hGall_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
        ((hGall_caps_disj_other hne).mono_right subset_union_right)
    · exact Disjoint.union_right (Disjoint.union_right hB2_M1 ((hGall_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hMraw_pw hne)
  have hMraw_open_disj_Gall : ∀ q, Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G_all q).carrier := by
    intro q; refine Disjoint.union_right ?_ ?_
    · rw [hGall_body q]
      exact hM_open_disj_T.mono (hMraw_open q) (((subset_union_left.trans subset_union_left).trans (hTc_body q)).trans subset_union_left)
    · have hone : ∀ x : Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus,
          Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (Δ_idx ⟨q, x⟩).disc.framing) := by
        intro x; rw [hΔ_fr, Set.disjoint_left]; intro y hyM hyΔ
        rcases hΔ_rng _ hyΔ with hUZ | hb
        · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q, image_subset_range _ _ hyM⟩))
        · have hS : y ∈ (T_copy q).stage.toThickened.thickening := by
            have hb' : y ∈ Set.range (b2 ⟨q, x⟩).map := by simpa [e2.apply_symm_apply] using hb
            cases x with
            | inl l => exact (T_copy q).stage.toThickened.basisA_subset l hb'
            | inr l => exact (T_copy q).stage.toThickened.basisB_subset l hb'
          exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q hyM)
            (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left) hS)))
      exact Disjoint.union_right (disjoint_iUnion_right.mpr fun l => hone (Sum.inl l))
        (disjoint_iUnion_right.mpr fun l => hone (Sum.inr l))
  -- Step 3: Separate all `N0` packages in `U_open \ Z_ext` and asymmetrically contract each avoiding `Z_T`!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_pkg (q : Fin N0) : Set M := (G_all q).carrier ∪ Set.range (M_raw q).disc.framing
  have hKpkg_cpt : ∀ q, IsCompact (K_pkg q) := fun q =>
    (((hGall_body q ▸ (T_copy q).stage.toThickened.isCompact_thickening).union
      ((isCompact_iUnion fun l => isCompact_range ((G_all q).childA l).disc.framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range ((G_all q).childB l).disc.framing.continuous))).union
      (isCompact_range (M_raw q).disc.framing.continuous))
  obtain ⟨W_pkg, hWpkg_open, hKpkg_W, hWpkg_UZ, hWpkg_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_pkg (U_open \ Z_ext) (hU_open.sdiff hZ_cl) hKpkg_cpt hGall_sub_UZ hGall_pw
  have h0_ex : ∀ q : Fin N0,
      ∃ (Δ0 : SmoothCap4D (b_q q)) (M0 : SmoothCap4D (b_q q)),
        Set.range Δ0.disc.framing ⊆ W_pkg q \ Z_T ∧
        Set.range M0.disc.framing ⊆ Set.range (M_raw q).disc.framing ∧
        Function.Injective M0.disc.framing ∧
        (∀ u : ClosedD2, M0.disc.core u = (M_raw q).disc.core u) ∧
        Disjoint (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
        (∀ x y : ClosedD2, x ≠ y → Δ0.disc.core x = Δ0.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Δ0.disc) (discCoreMap4D Δ0.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0.disc.core p.1 = Δ0.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          Δ0.disc.core x = Δ0.disc.core y → Δ0.disc.core x ≠ Δ0.disc.core z) ∧
        discSelfInterSignSum orient Δ0.disc = 0 := by
    intro q
    let V_j : Set M := W_pkg q \ (Set.range (M_raw q).disc.core ∪ Z_T)
    have hVj_open : IsOpen V_j :=
      (hWpkg_open q).sdiff ((isCompact_range (M_raw q).disc.core.continuous).isClosed.union hZT_cl)
    have hVj_tor : ∀ l, (G_all q).stage.torusMap l '' modelPuncturedTorus4D ⊆ V_j := fun l y hy => by
      have hSt : y ∈ (G_all q).stage.toThickened.thickening := by rw [(G_all q).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
      refine ⟨hKpkg_W q (Or.inl (Or.inl (hGall_body q ▸ hSt))), fun hbad => ?_⟩
      rcases hbad with ⟨u, huEq⟩ | hZT
      · by_cases hu : (u : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hMraw_open_disj_Gall q) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ (Or.inl (hGall_body q ▸ hSt))
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G_all q).stage l) hy ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm.trans huEq⟩
      · exact (hGall_carrier_sub q (Or.inl (hGall_body q ▸ hSt))).2 (Or.inr hZT)
    obtain ⟨Δ0, r_col, hrcol_lt, hΔ0_col, hΔ0_rng, hΔ0_open, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩ :=
      asymmetricContractSurfaceStageA_balanced orient (G_all q).stage (G_all q).childA
        (fun l => ((G_all q).child_openCaps_disj_body (Sum.inl l)).mono_right (subset_union_left.trans subset_union_left))
        (fun l₁ l₂ hne => by
          change Disjoint (Set.range (Δ_idx ⟨q, Sum.inl l₁⟩).disc.framing) (Set.range (Δ_idx ⟨q, Sum.inl l₂⟩).disc.framing)
          rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => hne (by cases h; rfl))))
        (fun l x y hxy hEq => by
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x = (Δ_idx ⟨q, Sum.inl l⟩).disc.core y at hEq; rw [hΔ_core] at hEq
          change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx ⟨q, Sum.inl l⟩).disc)
            (discCoreMap4D (Δ_idx ⟨q, Sum.inl l⟩).disc) x.1 y.1 ≠ 0
          rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq)
        (fun l => by
          change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (Δ_idx ⟨q, Sum.inl l⟩).disc.core p.1 = (Δ_idx ⟨q, Sum.inl l⟩).disc.core p.2}.Finite
          rw [hΔ_core]; exact hΔ_fin _)
        (fun l x y z h1 h2 h3 hEq => by
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x = (Δ_idx ⟨q, Sum.inl l⟩).disc.core y at hEq; rw [hΔ_core] at hEq
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x ≠ (Δ_idx ⟨q, Sum.inl l⟩).disc.core z
          rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq)
        V_j hVj_open hVj_tor (hU_K.mono_left (sdiff_subset.trans ((hWpkg_UZ q).trans sdiff_subset)))
    have hΔ0_in_WZT : Set.range Δ0.disc.framing ⊆ W_pkg q \ Z_T :=
      hΔ0_rng.trans (union_subset (union_subset
        (fun y hy => ⟨hKpkg_W q (Or.inl (Or.inl (hGall_body q ▸ hy))),
          fun hZT => (hGall_carrier_sub q (Or.inl (hGall_body q ▸ hy))).2 (Or.inr hZT)⟩)
        (iUnion_subset fun l y hy =>
          let hyC : y ∈ (G_all q).carrier := Or.inr (Or.inl (mem_iUnion.mpr ⟨l, hy⟩))
          ⟨hKpkg_W q (Or.inl hyC), fun hZT => (hGall_carrier_sub q hyC).2 (Or.inr hZT)⟩))
        (fun _ hy => ⟨hy.1, fun hZT => hy.2 (Or.inr hZT)⟩))
    have hΔ0_open_disj_Mcore : Disjoint (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range (M_raw q).disc.core) := by
      refine Disjoint.mono_left hΔ0_open (Disjoint.union_left (Disjoint.union_left ?_ ?_)
        (disjoint_sdiff_left.mono_right subset_union_left))
      · rw [Set.disjoint_left]; rintro y ⟨hSt, hnb⟩ ⟨u, huEq⟩
        by_cases hu : (u : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hMraw_open_disj_Gall q) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ (Or.inl (hGall_body q ▸ hSt))
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact hnb ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm.trans huEq⟩
      · refine disjoint_iUnion_left.mpr fun l => ?_
        change Disjoint ((Δ_idx ⟨q, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
        exact Set.disjoint_left.mpr fun _ hy hM => (hΔ_UZ _ hy).2 (Or.inr (mem_iUnion.mpr ⟨q, (M_raw q).disc.range_core_subset hM⟩))
    obtain ⟨M0, hM0_rng, _, hM0_core, _, hM0_inj, hΔ0_disj_M0⟩ :=
      p1bStep3_thinMerid_disjoint_of_stageCollar (G_all q).stage (M_raw q) (hMraw_inj q)
        ((hMraw_open_disj_Gall q).mono_right (hGall_body q ▸ subset_union_left))
        Δ0 hrcol_lt hΔ0_col hΔ0_open_disj_Mcore
    exact ⟨Δ0, M0, hΔ0_in_WZT, hM0_rng, hM0_inj, hM0_core, hΔ0_disj_M0, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩
  choose Δ0 M0 hΔ0_WZT hM0_rng hM0_inj hM0_core hΔ0_M0 hΔ0_sign hΔ0_fin hΔ0_nt hΔ0_bal using h0_ex
  refine ⟨α, ρ, hα, hρ0, hρ32, Δ0, M0, ?_, ?_, hM0_inj, hM0_core, hΔ0_M0, ?_, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩
  · intro q y hy
    have h1 := hΔ0_WZT q hy
    have h2 := hWpkg_UZ q h1.1
    exact ⟨h2.1, fun h => h.elim h2.2 h1.2⟩
  · intro q
    exact subset_inter ((hM0_rng q).trans (hMraw_rng q)) (((hM0_rng q).trans (hMraw_rng q)).trans hM_UZ)
  · intro q₁ q₂ hne
    exact (hWpkg_pw hne).mono
      (union_subset ((hΔ0_WZT q₁).trans sdiff_subset) ((hM0_rng q₁).trans (subset_union_right.trans (hKpkg_W q₁))))
      (union_subset ((hΔ0_WZT q₂).trans sdiff_subset) ((hM0_rng q₂).trans (subset_union_right.trans (hKpkg_W q₂))))

end Lemma18_2TwoSetFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_exterior_TMinus_coreAvoid
#print axioms Poincare4DModern.Core.p1bStep3A_lemma18_2_split_height0_avoid_ZT
