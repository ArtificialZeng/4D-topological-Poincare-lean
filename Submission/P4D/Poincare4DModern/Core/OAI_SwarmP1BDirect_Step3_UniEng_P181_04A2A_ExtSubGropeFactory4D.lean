import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorMaster4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2A:
# Core-Avoiding Exterior `T_ext` with Caller-Supplied Shifted/Contracted Sub-Gropes
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2A_ExtSubGropeFactory4D`)

Generalizes `p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`) to decouple the height `a + 1` of
the ambient Stage-2 grope `G_A` from the height `a_out + 1` of the attached shifted sub-gropes
`(G_subNeg, G_subPos)` via a caller-supplied factory `hSubClean`:
- In Prop. 18.1 Step 0 (`03C`), `G_A` has height `4` (`a = 3`, Stages 2–6 of `dec.h₁ i₁d`),
  `03A2` supplies `Z_core`-avoiding shifted height-4 sub-gropes `G_sh4(±α)`, and `03A1`'s
  `p1bStep3_contract_height4_to_height2_avoid` contracts each `G_sh4(±α)` down to height `2`
  (`a_out = 1`) before attaching them to the exterior linking annulus!
- The resulting height-2 `(T_ext, D_ext)` avoids `S`, `S_B`, `K`, `A_avoid`, AND the closed core
  `Z_core` (`T6.baseCarrier`), has `capsCarrier T_ext ⊆ E_caps_sh`, `openCapsCarrier T_ext ⊆ E_open_sh`,
  and has exact unique 4D-transverse hits of every normal shift `s ∈ [-1/8, 1/8]` against
  `S_B.toThickened.coreSurface`, ready to feed directly into
  `p1bStep3A_lemma18_2_split_height0_avoid_ZT`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators Real
open Poincare4DModern.DiffTop

section UniEngExteriorTMinusFactory

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Reducible boundary extractor for any `SmoothModelGrope4D`. -/
abbrev u04A2A_gropeBdry {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (_ : SmoothModelGrope4D b a) : FramedDiskBoundary M K := b

private lemma u04A2A_openCaps_disj_body {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b a) :
    Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G) := by
  cases a with
  | zero => exact G.open_disj_bdy
  | succ n =>
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

private lemma u04A2A_euc4_eq_sum_single (x : Euc4) :
    x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [EuclideanSpace.single]

private lemma u04A2A_bijective_clm_euc4_iff_det_ne_zero (L : Euc4 →L[ℝ] Euc4) :
    Function.Bijective L ↔
      Matrix.det (Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i) ≠ 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i
  have hAv : ∀ x : Euc4, ∀ i : Fin 4, (A.mulVec fun j => x j) i = L x i := fun x i => by
    conv_rhs => rw [u04A2A_euc4_eq_sum_single x]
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

private lemma u04A2A_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma u04A2A_extAffMerid_ann_bounds (p : StandardHandle) :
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

private lemma u04A2A_extLinkAnn_extAffMerid_invV_lt
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (q : StandardHandle) :
    ‖torusThickInvV (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)))‖ < 1 + ε := by
  have hb := u04A2A_extAffMerid_ann_bounds q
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

set_option maxHeartbeats 3000000 in
/-- **Core-Avoiding Exterior Punctured Sphere-Like Grope `(T_ext, D_ext)` with Sub-Grope Factory**:
Given `G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1)` and a caller-supplied factory
`hSubClean` turning any outer-collar cut `G_A_cut := (G_A.shrinkOuterCollar hc0 hc).1` into a pair of
height-`(a_out + 1)` rotated sub-gropes `(G_subNeg, G_subPos)` avoiding `Z_core` with caps in
`E_caps_sh` and open caps in `E_open_sh` (disjoint from `V_amb` and mutually body-disjoint),
produces height-`(a_out + 1)` `(T_ext, D_ext)` completely disjoint from `S`, `S_B`, `K`, `A_avoid`,
and `Z_core`, with exact unique 4D-transverse hits of EVERY shift `s ∈ [-1/8, 1/8]` against
`S_B.toThickened.coreSurface`! -/
theorem p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory
    {K : Set M} {b_S : FramedDiskBoundary M K} {a a_out : ℕ}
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
    {ε_max α ρ : ℝ} (hεmax : 0 < ε_max)
    (hα0 : 0 < α) (hα : α ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (E_caps_sh E_open_sh : Set M)
    (hVamb_openCaps_sh : Disjoint V_amb E_open_sh)
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj_tor : Disjoint A_avoid (S.torusMap j '' modelPuncturedTorus4D))
    (Z_core : Set M) (hZcore_closed : IsClosed Z_core)
    (hZcore_disj_proj : Disjoint Z_core
      (S.torusMap j '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hSubClean : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
      let G_A_cut := (G_A.shrinkOuterCollar hc0 hc).1
      let b_cut := u04A2A_gropeBdry G_A_cut
      have hnegα : |-α| ≤ gropeShiftBound (a + 1) := by rw [abs_neg, abs_of_pos hα0]; exact hα
      have hαabs : |α| ≤ gropeShiftBound (a + 1) := by rw [abs_of_pos hα0]; exact hα
      have hnegα16 : |-α| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      have hαabs16 : |α| ≤ 1 / 16 := (hαabs.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      have hρ32 : ρ ≤ 1 / 32 := by
        have hsin : Real.sin α ≤ 1 / 16 :=
          (Real.sin_le hα0.le).trans ((hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num))
        linarith
      ∃ (G_subNeg : SmoothModelGrope4D (b_cut.subDiscRot hnegα16 hρ0 hρ32) (a_out + 1))
        (G_subPos : SmoothModelGrope4D (b_cut.subDiscRot hαabs16 hρ0 hρ32) (a_out + 1)),
        SmoothModelGrope4D.bodyCarrier G_subNeg ⊆
          SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα hρ0 hρ32).1 ∧
        SmoothModelGrope4D.bodyCarrier G_subPos ⊆
          SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs hρ0 hρ32).1 ∧
        SmoothModelGrope4D.capsCarrier G_subNeg ⊆ E_caps_sh ∧
        SmoothModelGrope4D.capsCarrier G_subPos ⊆ E_caps_sh ∧
        SmoothModelGrope4D.openCapsCarrier G_subNeg ⊆ E_open_sh ∧
        SmoothModelGrope4D.openCapsCarrier G_subPos ⊆ E_open_sh ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier G_subNeg) (SmoothModelGrope4D.bodyCarrier G_subPos) ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier G_subPos) (SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
        Disjoint G_subNeg.carrier Z_core ∧
        Disjoint G_subPos.carrier Z_core) :
    ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
      (T_ext : SmoothModelGrope4D b_ext (a_out + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ ε ≤ ε_max ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ δ_B / 4 ∧ ε / Λ_B ≤ δ_B' / 2 ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆
        SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid ∪ Z_core)) ∧
      SmoothModelGrope4D.capsCarrier T_ext ⊆ E_caps_sh ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ E_open_sh ∧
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
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (u04A2A_norm_zero_s_le_one hs)⟩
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
  -- Step 2: Compact radial projection `K_proj ⊆ modelPuncturedTorus4D`, disjoint from `A_avoid ∪ Z_core ∪ S_B_in ∪ K_rem ∪ S_other`.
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
  -- Step 3: Open neighborhood `W_ext ⊆ W_tor0` around `K_proj` avoiding `A_avoid ∪ Z_core ∪ S_B_in ∪ K_rem ∪ S_other`.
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
  -- Step 4: Shrink `G_A` by `c_A := ε / Λ_A` and build pants `F_base`.
  let c_A : ℝ := ε / Λ_A
  have hcA0 : 0 < c_A := div_pos hε0 hΛA0
  have hcA_δs : c_A ≤ δ_small := (div_le_iff₀ hΛA0).mpr (by linarith)
  have hcA_32 : c_A ≤ 1 / 32 := hcA_δs.trans hδs_32
  let cutRes := G_A.shrinkOuterCollar hcA0 hcA_32
  let G_A_cut := cutRes.1
  have hcut_body : SmoothModelGrope4D.bodyCarrier G_A_cut ⊆
      SmoothModelGrope4D.bodyCarrier G_A \ Set.range (S.toThickened.basisA j).map := cutRes.2.1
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
      ((u04A2A_bijective_clm_euc4_iff_det_ne_zero _).mpr hz.2)
  have hFbase_dom : handleToEuc4 '' P_base ⊆ U_base' := by
    rintro _ ⟨p, hp, rfl⟩
    have hb := hMp_bounds p hp; have hnz := hp_nz p hp
    have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hb.1 hb.2.1 hb.2.2.2).1
    have hU : handleToEuc4 p ∈ U_base :=
      ⟨⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simpa [handleToEuc4] using hnz,
         by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith [hb.1]⟩,
        hm⟩, hAnn_W _ hb.1 hb.2.1 hb.2.2.2⟩
    refine ⟨hU, (u04A2A_bijective_clm_euc4_iff_det_ne_zero _).mp ?_⟩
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
  -- Step 5: Obtain caller-supplied height-`(a_out + 1)` rotated sub-gropes `G_subNeg, G_subPos`!
  have hnegα : |-α| ≤ gropeShiftBound (a + 1) := by rwa [abs_neg]
  have hnegα16 : |-α| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hsep_pm : 5 * ρ ≤ |-α - α| := by
    have hsin_le_a : Real.sin α ≤ α := Real.sin_le hα0.le
    rw [show -α - α = -(2 * α) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h01_orig := G_A_cut.subGropeRot_body_disjoint hnegα hαabs hρ0 hρ32 hsep_pm
  obtain ⟨G_subNeg, G_subPos, hsubNeg_sub, hsubPos_sub, hsubNeg_caps, hsubPos_caps,
      hsubNeg_open, hsubPos_open, hOC_neg_pos, hOC_pos_neg, hGsubNeg_car_Z, hGsubPos_car_Z⟩ :=
    hSubClean hcA0 hcA_32
  have hsubNeg0_body : SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα hρ0 hρ32).1 ⊆
      SmoothModelGrope4D.bodyCarrier G_A_cut := (G_A_cut.subGropeRot hnegα hρ0 hρ32).2.1
  have hsubPos0_body : SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs hρ0 hρ32).1 ⊆
      SmoothModelGrope4D.bodyCarrier G_A_cut := (G_A_cut.subGropeRot hαabs hρ0 hρ32).2.1
  have hsubNeg0_inter : SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα hρ0 hρ32).1 ∩
      Set.range (u04A2A_gropeBdry G_A_cut).map =
      Set.range ((u04A2A_gropeBdry G_A_cut).subDiscRot hnegα16 hρ0 hρ32).map :=
    (G_A_cut.subGropeRot hnegα hρ0 hρ32).2.2.2.2
  have hsubPos0_inter : SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs hρ0 hρ32).1 ∩
      Set.range (u04A2A_gropeBdry G_A_cut).map =
      Set.range ((u04A2A_gropeBdry G_A_cut).subDiscRot hαabs16 hρ0 hρ32).map :=
    (G_A_cut.subGropeRot hαabs hρ0 hρ32).2.2.2.2
  have hsubNeg_body : SmoothModelGrope4D.bodyCarrier G_subNeg ⊆ SmoothModelGrope4D.bodyCarrier G_A_cut :=
    hsubNeg_sub.trans hsubNeg0_body
  have hsubPos_body : SmoothModelGrope4D.bodyCarrier G_subPos ⊆ SmoothModelGrope4D.bodyCarrier G_A_cut :=
    hsubPos_sub.trans hsubPos0_body
  have h01 : Disjoint (SmoothModelGrope4D.bodyCarrier G_subNeg) (SmoothModelGrope4D.bodyCarrier G_subPos) :=
    h01_orig.mono hsubNeg_sub hsubPos_sub
  have hGsubNeg_disj_Z : Disjoint (SmoothModelGrope4D.bodyCarrier G_subNeg) Z_core :=
    hGsubNeg_car_Z.mono_left subset_union_left
  have hGsubPos_disj_Z : Disjoint (SmoothModelGrope4D.bodyCarrier G_subPos) Z_core :=
    hGsubPos_car_Z.mono_left subset_union_left
  obtain ⟨G_flipNeg, hflipNeg_body, hflipNeg_caps, hflipNeg_open⟩ := SmoothModelGrope4D.flipV G_subNeg
  obtain ⟨G0, hG0_body, hG0_caps, hG0_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_flipNeg DiscAuto2D.mobiusNeg
  obtain ⟨G1, hG1_body, hG1_caps, hG1_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_subPos DiscAuto2D.mobiusPos
  let b_cut : FramedDiskBoundary M K := u04A2A_gropeBdry G_A_cut
  let b0 := (b_cut.subDiscRot hnegα16 hρ0 hρ32).flipV.reparamDiscAuto DiscAuto2D.mobiusNeg
  let b1 := (b_cut.subDiscRot hαabs16 hρ0 hρ32).reparamDiscAuto DiscAuto2D.mobiusPos
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
  let G_k : ∀ k : Fin 2, SmoothModelGrope4D (b_k k) (a_out + 1) := fun k => match k with | ⟨0, _⟩ => G0 | ⟨1, _⟩ => G1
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
  have hGk_sub : ∀ k : Fin 2, SmoothModelGrope4D.bodyCarrier (G_k k) ⊆ SmoothModelGrope4D.bodyCarrier G_A_cut ∧
      SmoothModelGrope4D.capsCarrier (G_k k) ⊆ E_caps_sh ∧
      SmoothModelGrope4D.openCapsCarrier (G_k k) ⊆ E_open_sh := fun k => by
    fin_cases k
    · exact ⟨hGk_body_eq.1 ▸ hsubNeg_body, (hG0_caps.trans hflipNeg_caps) ▸ hsubNeg_caps,
        (hG0_open.trans hflipNeg_open) ▸ hsubNeg_open⟩
    · exact ⟨hGk_body_eq.2 ▸ hsubPos_body, hG1_caps ▸ hsubPos_caps, hG1_open ▸ hsubPos_open⟩
  have hG_pw : Pairwise fun k₁ k₂ : Fin 2 =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_k k₁)) (SmoothModelGrope4D.bodyCarrier (G_k k₂)) := by
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · rw [hGk_body_eq.1, hGk_body_eq.2]; exact h01
    · rw [hGk_body_eq.2, hGk_body_eq.1]; exact h01.symm
    · exact False.elim (hne rfl)
  have hG_oc_disj_body : ∀ k₁ k₂ : Fin 2,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_k k₁)) (SmoothModelGrope4D.bodyCarrier (G_k k₂)) := by
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂
    · exact u04A2A_openCaps_disj_body G0
    · change Disjoint (SmoothModelGrope4D.openCapsCarrier G0) (SmoothModelGrope4D.bodyCarrier G1)
      rw [hG0_open, hflipNeg_open, hG1_body]; exact hOC_neg_pos
    · change Disjoint (SmoothModelGrope4D.openCapsCarrier G1) (SmoothModelGrope4D.bodyCarrier G0)
      rw [hG1_open, hG0_body, hflipNeg_body]; exact hOC_pos_neg
    · exact u04A2A_openCaps_disj_body G1
  have hG_inter_base : ∀ k : Fin 2,
      SmoothModelGrope4D.bodyCarrier (G_k k) ∩ (F_base '' (handleToEuc4 '' P_base)) = Set.range (b_k k).map := fun k => by
    apply Subset.antisymm
    · rintro y ⟨hyG, hyB⟩
      have hy_bcut := hGAcut_inter_ann ⟨(hGk_sub k).1 hyG, by
        rcases hFbase_sub_ann hyB with ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩⟩
      have hy_bcut' : y ∈ Set.range b_cut.map := by
        rcases hy_bcut with ⟨p, rfl⟩; exact ⟨p, (G_A_cut.stage.agrees_b p).symm⟩
      fin_cases k
      · have hy0 := (Set.ext_iff.mp hsubNeg0_inter y).mp ⟨hsubNeg_sub (hGk_body_eq.1 ▸ hyG), hy_bcut'⟩
        change y ∈ Set.range b0.map
        rw [FramedDiskBoundary.range_reparamDiscAuto, FramedDiskBoundary.range_flipV]; exact hy0
      · have hy1 := (Set.ext_iff.mp hsubPos0_inter y).mp ⟨hsubPos_sub (hGk_body_eq.2 ▸ hyG), hy_bcut'⟩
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
      have hb := u04A2A_extAffMerid_ann_bounds q
      have hEqW := hWext_inj (hAnn_W _ hb.1 hb.2.1 hb.2.2) (hAnn_W _ hu1 hu2 hzk_v) hq
      have hEqZ := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4 hb ⟨hu1, hu2, hzk_v⟩ hEqW
      have hdist : ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1 - torusAntiE0‖ ≤ 1 / 4 := by
        simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2]
        nlinarith [mem_closedBall_zero_iff.mp q.1.2]
      rw [hEqZ] at hdist; linarith
  have hFbase_K : Disjoint (F_base '' (handleToEuc4 '' P_base)) K := hWext_K.mono_left hFbase_sub_Wext
  obtain ⟨T_ext, hT_body, hT_caps, hT_open⟩ := attachHeightAGropesToBase
    (b := b_ext) (a := a_out) (m := 2) (by omega)
    c r hr0 hc_in hc_disj F_base U_base' hUbase'_open hFbase_cd' hFbase_bij'
    hFbase_dom hFbase_inj hFbase_K (fun _ => rfl)
    b_k hb_k_eq G_k hG_inter_base hG_pw
    (fun k => hVamb_openCaps_sh.symm.mono (hGk_sub k).2.2 (hFbase_sub_Wext.trans hWext_Vamb))
    hG_oc_disj_body
    V_seam_all hVseam_all_open hbk_sub_Vseam
    (hVamb_K.mono_left (inter_subset_left.trans sdiff_subset))
    (fun k => (hVamb_openCaps_sh.mono_left (inter_subset_left.trans sdiff_subset)).mono_right (hGk_sub k).2.2)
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
      have hb := u04A2A_extAffMerid_ann_bounds q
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
    have hb := u04A2A_extAffMerid_ann_bounds q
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
      u04A2A_extLinkAnn_extAffMerid_invV_lt hε0 hε8 hαabs16 hρ0 hρ32 q
    rw [hEqW] at hnormA; linarith only [hnormA, hnormD]
  have hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    apply Subset.antisymm
    · rintro y ⟨hyT, ⟨q, rfl⟩⟩
      rcases hT_body_sub hyT with (⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, hEq⟩ | hyBpm) | hyVs
      · rw [hD_fr q] at hEq
        have hb := u04A2A_extAffMerid_ann_bounds q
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
    hT_sub_amb, hT_caps ▸ iUnion_subset fun k => (hGk_sub k).2.1,
    hT_open ▸ iUnion_subset fun k => (hGk_sub k).2.2,
    hT_disj_Z, hT_caps_disj_Z, hT_disj_S, hT_disj_SB, hT_inter_D, hD_inj, hD_sub_full.trans hVdrop, hD_disj_Z, hD_disj_SBin, hD_fr, ?_⟩
  -- Step 8: Exact unique 4D-transverse hits for EVERY shift `s ∈ [-1/8, 1/8]`!
  intro s hs
  let u_h : Euc2 := extMeridHitPt ε Λ_B ρ s
  let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (u04A2A_norm_zero_s_le_one hs)⟩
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
      have hb := u04A2A_extAffMerid_ann_bounds (x, v_s)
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
      have hb := u04A2A_extAffMerid_ann_bounds (⟨0, mem_closedBall_self zero_le_one⟩, v_s)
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

end UniEngExteriorTMinusFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory
