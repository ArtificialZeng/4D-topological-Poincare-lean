import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeSingle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5b): Multi-Handle Grope Base Tubing Family Orchestration
(`OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeGropes4D`)

Grope twin of `OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeCaps4D`: orchestrates
`step1_l17_5_singleHandle_necks_and_gropes` and `step1_l17_5_singleCap_tube_grope` across a
countable family of **embedded, pairwise framing-disjoint** aligned B-caps `C_B3 β`, producing
**globally pairwise body-disjoint** height-`(a + 1)` gropes `G_out β : SmoothModelGrope4D (b_B β) (a + 1)`
with exact 1-hop room containment, coreSurface & basisCore clearance, `Z_forb ∪ Z_stage` clearance,
`AllOpenCapsA` clearance, and closed interior intersection `(G_out β.bodyCarrier ∩ S_B h.thickening) \ range (b_B β).map`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Interior normal thinning of a `SmoothCap4D b` whose open core (`‖u‖ < 1`) and outer open collar
(`r_in ≤ ‖u‖ < 1`) avoid a closed set `Z`, yielding `C'` with `C' '' OpenD2` disjoint from `Z`
while preserving `disc.core`, boundary `b`, and global framing injectivity! -/
theorem step1_smoothCap_thinInterior_disj_closed
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_in : ℝ} (_hrin0 : 0 < r_in) (hrin1 : r_in < 1)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore_open : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) Z)
    (hCol_open : Disjoint (C.disc.framing '' {p : StandardHandle |
      r_in ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) Z) :
    ∃ C' : SmoothCap4D b,
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (Set.InjOn C.disc.framing Set.univ → Set.InjOn C'.disc.framing Set.univ) ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let r_mid : ℝ := (r_in + 1) / 2
  have hrm_gt : r_in < r_mid := by dsimp [r_mid]; linarith
  have hrm_lt : r_mid < 1 := by dsimp [r_mid]; linarith
  let P_in : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_mid}
  have hPin_cpt : IsCompact P_in :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
  obtain ⟨ρ, hρ0, hρ1, hρ_disj⟩ := step1_exists_normal_thin_avoid_closed hPin_cpt
    C.disc.framing.continuous hZ_cl fun p hp hp0 hZ => by
      have hcore : C.disc.framing p = C.disc.core p.1 := by
        change C.disc.framing p = C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext hp0)
      rw [hcore] at hZ
      exact Set.disjoint_left.mp hCore_open ⟨p.1, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrm_lt), rfl⟩ hZ
  let r_out : ℝ := (r_mid + 1) / 2
  let a : ℝ := r_mid ^ 2
  let d : ℝ := r_out ^ 2 - r_mid ^ 2
  have hd_pos : 0 < d := by dsimp only [d, r_out]; nlinarith [hrm_gt, hrm_lt, _hrin0]
  let s : Euc2 → ℝ := fun u => ρ + (1 - ρ) * Real.smoothTransition ((‖u‖ ^ 2 - a) / d)
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hsq_cd.sub contDiff_const).div_const d)))
  have hs_pos : ∀ u, 0 < s u := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - a) / d); dsimp only [s]; nlinarith
  have hs_le1 : ∀ u, s u ≤ 1 := fun u => by
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - a) / d); dsimp only [s]; nlinarith
  have hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1 := fun u hu => by
    have hge1 : 1 ≤ (‖u‖ ^ 2 - a) / d := by
      rw [le_div_iff₀ hd_pos, one_mul, hu]; dsimp only [a, d, r_out]; nlinarith [hrm_lt, hrm_gt, _hrin0]
    dsimp only [s]; rw [Real.smoothTransition.one_of_one_le hge1]; ring
  let C' := step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy
  refine ⟨C',
    step1_cap_scaleNormal_range_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_open_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_core C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn C s hs_cd hs_pos hs_le1 hs_bdy, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
  have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
  have hv_bd : ‖s p.1.1 • p.2.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
    nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2]
  let q : StandardHandle := (p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr hv_bd⟩)
  have hEq : C'.disc.framing p = C.disc.framing q := by
    rw [← C'.disc.extMap_eq p, step1_cap_scaleNormal_extMap, handleToEuc4,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    exact C.disc.extMap_eq q
  rw [hEq] at hZ
  by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_mid
  · have hsu : s p.1.1 = ρ := by
      have hle0 : (‖(p.1 : Euc2)‖ ^ 2 - a) / d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by dsimp only [a]; nlinarith [norm_nonneg (p.1 : Euc2)]) hd_pos.le
      dsimp only [s]; rw [Real.smoothTransition.zero_of_nonpos hle0, mul_zero, add_zero]
    refine hρ_disj q hle ?_ hZ
    change ‖s p.1.1 • p.2.1‖ ≤ ρ
    rw [hsu, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith [hρ0, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2]
  · exact Set.disjoint_left.mp hCol_open ⟨q, ⟨by linarith [not_le.mp hle], hplt⟩, rfl⟩ hZ

/-- Flat data bundle for per-cap interior thinning preserving injectivity. -/
private structure Step1ThinCapInjData {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (Z : Set M) where
  cap : SmoothCap4D b
  hrng : Set.range cap.disc.framing ⊆ Set.range C.disc.framing
  hopen : cap.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hcore : ∀ u : ClosedD2, cap.disc.core u = C.disc.core u
  hinj : Set.InjOn cap.disc.framing Set.univ
  hdisj_open : Disjoint (cap.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z

/-- Flat data bundle for per-cap hit prep preserving global injectivity. -/
private structure Step1CapHitPrepInj {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Z_core : Set M) {m : ℕ} (x_s : Fin m → ClosedD2) (O_hit : Fin m → Set M) where
  r_0 : Fin m → ℝ
  C_th : SmoothCap4D b
  hr0_pos : ∀ k, 0 < r_0 k
  hr0_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1
  hr0_disj : Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖
  hcore : ∀ u : ClosedD2, C_th.disc.core u = C.disc.core u
  hrng : Set.range C_th.disc.framing ⊆ Set.range C.disc.framing
  hopen : C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hinj_glob : Set.InjOn C_th.disc.framing Set.univ
  hO : ∀ k, C_th.disc.extMap ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ O_hit k
  hfar : Disjoint (C_th.disc.framing '' {p : StandardHandle |
    ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core

/-- Flat data bundle for per-cap 3-zone scaling (`step1_cap_multiScale_clear_core`). -/
private structure Step1CapScaledData {K : Set M} {b : FramedDiskBoundary M K} (C_th : SmoothCap4D b)
    (Z_core : Set M) {m : ℕ} (x_s : Fin m → ClosedD2) (r_0 r_k ρ_k : Fin m → ℝ) where
  C_sc : SmoothCap4D b
  hrng : Set.range C_sc.disc.framing ⊆ Set.range C_th.disc.framing
  hopen : C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hinj : Set.InjOn C_sc.disc.framing Set.univ
  hnear : ∀ k (u v : Euc2), ‖u - (x_s k : Euc2)‖ ≤ (257 / 256 : ℝ) * r_k k →
    C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C_th.disc.extMap (euc2ProdToEuc4 (u, ρ_k k • v))
  hpt : ∀ (u v : Euc2), ∃ w : Euc2, ‖w‖ ≤ ‖v‖ ∧
    (∀ k : Fin m, ‖u - (x_s k : Euc2)‖ ≤ r_0 k → ‖w‖ ≤ ρ_k k * ‖v‖) ∧
    C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C_th.disc.extMap (euc2ProdToEuc4 (u, w))
  hclear : Disjoint (C_sc.disc.framing '' {p : StandardHandle |
    ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core

/-- Flat data bundle for pairwise-disjoint closed-safe open seam neighborhoods on a single handle. -/
private structure Step1HandleSeamNbhds {m : ℕ} (Seam U_s : Fin m → Set M) where
  V_s : Fin m → Set M
  hopen : ∀ j, IsOpen (V_s j)
  hsub_seam : ∀ j, Seam j ⊆ V_s j
  hclosure_sub : ∀ j, closure (V_s j) ⊆ U_s j
  hpw : Pairwise fun j₁ j₂ => Disjoint (V_s j₁) (V_s j₂)

/-- **Stage 3 (L17.5)**: Multi-handle grope base tubing across the full countable family! -/
theorem step1_l17_5_tube_aligned_caps_to_gropes
    {K : Set M} {κ B : Type} {a : ℕ} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
    (Λ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ) (hΛB0 : ∀ k j, 0 < Λ_B k j)
    (W : κ → Set M) (hW_open : ∀ k, IsOpen (W k)) (hW_K : ∀ k, Disjoint (W k) K)
    (hW_lf : LocallyFinite W)
    (hBody_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier)
    (ε δ_B' : (Σ k : κ, Fin (G k).stage.toThickened.genus) → ℝ)
    (b_ext : (Σ k : κ, Fin (G k).stage.toThickened.genus) → FramedDiskBoundary M K)
    (T_ext : ∀ h : Σ k : κ, Fin (G k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1))
    (D_ext : ∀ h : Σ k : κ, Fin (G k).stage.toThickened.genus, SmoothCap4D (b_ext h))
    (V_ext : (Σ k : κ, Fin (G k).stage.toThickened.genus) → Set M)
    (hε0 : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), 0 < ε h)
    (hδB'32 : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), δ_B' h ≤ 1 / 32)
    (hVext_open : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), IsOpen (V_ext h))
    (hVext_sub_W : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), V_ext h ⊆ W h.1)
    (hVext_pw : Pairwise fun (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus) =>
      Disjoint (V_ext h₁) (V_ext h₂))
    (hD_sub_Vext : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Set.range (D_ext h).disc.framing ⊆ V_ext h)
    (hT_inter_D : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map)
    (hT_disj_otherD : ∀ (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus), h₁ ≠ h₂ →
      Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (Set.range (D_ext h₂).disc.framing))
    (hT_pw : Pairwise fun (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus) =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (T_ext h₂)))
    (hD_inj : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), Set.InjOn (D_ext h).disc.framing Set.univ)
    (hD_pw : Pairwise fun (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus) =>
      Disjoint (Set.range (D_ext h₁).disc.framing) (Set.range (D_ext h₂).disc.framing))
    (hT_sub_W : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.bodyCarrier (T_ext h) ⊆ W h.1)
    (hT_disj_SB : ∀ (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁))
        ((G h₂.1).childB h₂.2).stage.toThickened.thickening)
    (hD_disj_otherSB : ∀ (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus), h₁ ≠ h₂ →
      Disjoint (Set.range (D_ext h₁).disc.framing) ((G h₂.1).childB h₂.2).stage.toThickened.thickening)
    (hD_disj_tor : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
      (l : Fin ((G h.1).childB h.2).stage.toThickened.genus),
      Disjoint (Set.range (D_ext h).disc.framing)
        (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D))
    (hD_eq : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (p : StandardHandle),
      (D_ext h).disc.framing p =
        (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) (gropeShiftBound (a + 1))
          (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p))))
    (hD_hits : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
      (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
      let S_B := ((G h.1).childB h.2).stage
      let u_h := extMeridHitPt (ε h) (Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
      1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
      (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → (D_ext h).disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) (gropeShiftBound (a + 1))
          (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h)
    (O_SB : (Σ k : κ, Fin (G k).stage.toThickened.genus) → Set M)
    (hOSB_open : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), IsOpen (O_SB h))
    (hOSB_th : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      ((G h.1).childB h.2).stage.toThickened.thickening ⊆ O_SB h)
    (hOSB_sub_W : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), O_SB h ⊆ W h.1)
    (hOSB_pw : Pairwise fun (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus) =>
      Disjoint (O_SB h₁) (O_SB h₂))
    (hOSB_lf : LocallyFinite O_SB)
    (Z_forb Z_stage Z_capsA Z_openCapsA : Set M)
    (hZforb_cl : IsClosed Z_forb) (hZstage_cl : IsClosed Z_stage) (hZcapsA_cl : IsClosed Z_capsA)
    (hZstage_eq : Z_stage = ⋃ k : κ, (G k).stage.toThickened.thickening)
    (hZopen_sub_caps : Z_openCapsA ⊆ Z_capsA)
    (hZforb_disj_core : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint Z_forb ((G h.1).childB h.2).stage.toThickened.coreSurface)
    (hZcapsA_disj_SB : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint Z_capsA ((G h.1).childB h.2).stage.toThickened.thickening)
    (hD_disj_Z : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (D_ext h).disc.framing) (Z_forb ∪ Z_stage ∪ Z_capsA))
    (hT_disj_Z : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (Z_forb ∪ Z_stage))
    (hT_open_sub : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.openCapsCarrier (T_ext h) ⊆ Z_openCapsA)
    (hT_body_disj_open : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) Z_openCapsA)
    {b_B : B → FramedDiskBoundary M K} (C_B3 : ∀ β : B, SmoothCap4D (b_B β))
    (r_in : B → ℝ) (hrin0 : ∀ β, 0 < r_in β) (hrin1 : ∀ β, r_in β < 1)
    (hCB_inj : ∀ β, Function.Injective (C_B3 β).disc.framing)
    (hCB_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (C_B3 β₁).disc.framing) (Set.range (C_B3 β₂).disc.framing))
    (hCB_lf : LocallyFinite fun β : B => Set.range (C_B3 β).disc.framing)
    (hCB_col_disj_SB : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle |
        r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1})
        ((G h.1).childB h.2).stage.toThickened.thickening)
    (hCB_bdy_sub_Zforb : ∀ β, Set.range (b_B β).map ⊆ Z_forb)
    (hCB_bdy_disj_core : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (b_B β).map) ((G h.1).childB h.2).stage.toThickened.coreSurface)
    (hCB_open_disj_Z : ∀ β,
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Z_forb ∪ Z_stage))
    (hCB_disj_capsA : ∀ β, Disjoint (Set.range (C_B3 β).disc.framing) Z_capsA)
    (hCB_disj_Dext : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (C_B3 β).disc.framing) (Set.range (D_ext h).disc.framing))
    (hCB_disj_Text : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (C_B3 β).disc.framing) (SmoothModelGrope4D.bodyCarrier (T_ext h)))
    (hCB_openCore_disj_basis : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint ((C_B3 β).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (step1_surfaceBasisCoreSet ((G h.1).childB h.2).stage))
    (hCB_base : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (x : ClosedD2),
      (C_B3 β).disc.core x ∈ ((G h.1).childB h.2).stage.toThickened.coreSurface →
      ∃ u ∈ strictRootPuncturedBase ((G h.1).childB h.2).stage.toThickened.genus,
        ((G h.1).childB h.2).stage.baseMap (euc2ProdToEuc4 (u, 0)) = (C_B3 β).disc.core x)
    (hCB_tr : ∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (x : ClosedD2) (u : Euc2),
      u ∈ strictRootPuncturedBase ((G h.1).childB h.2).stage.toThickened.genus →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 β).disc)
        (fun w : Euc2 => ((G h.1).childB h.2).stage.baseMap (euc2ProdToEuc4 (w, 0))) x.1 u)
    (hCB_finHits : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      {p : B × ClosedD2 | (C_B3 p.1).disc.core p.2 ∈ ((G h.1).childB h.2).stage.toThickened.coreSurface}.Finite)
    (hCB_finH : ∀ β : B, {h : Σ k : κ, Fin (G k).stage.toThickened.genus |
      (Set.range (C_B3 β).disc.framing ∩ O_SB h).Nonempty}.Finite)
    (hCB_finB : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      {β : B | (Set.range (C_B3 β).disc.framing ∩ O_SB h).Nonempty}.Finite) :
    ∃ G_out : ∀ β : B, SmoothModelGrope4D (b_B β) (a + 1),
      (Pairwise fun β₁ β₂ : B =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β₁))
          (SmoothModelGrope4D.bodyCarrier (G_out β₂))) ∧
      (∀ β : B, SmoothModelGrope4D.bodyCarrier (G_out β) ⊆
        Set.range (C_B3 β).disc.framing ∪
          ⋃ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
            (_ : (Set.range (C_B3 β).disc.framing ∩ O_SB h).Nonempty), W h.1) ∧
      (∀ β : B, SmoothModelGrope4D.capsCarrier (G_out β) ⊆
        (C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
            (_ : (Set.range (C_B3 β).disc.framing ∩ O_SB h).Nonempty),
            SmoothModelGrope4D.capsCarrier (T_ext h)) ∧
      (∀ β : B, SmoothModelGrope4D.openCapsCarrier (G_out β) ⊆
        (C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Z_openCapsA) ∧
      (∀ (β₁ β₂ : B), Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out β₁))
        (SmoothModelGrope4D.bodyCarrier (G_out β₂))) ∧
      (∀ (β : B), Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) Z_openCapsA) ∧
      (∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β))
          ((G h.1).childB h.2).stage.toThickened.coreSurface) ∧
      (∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β) \ Set.range (b_B β).map)
          (step1_surfaceBasisCoreSet ((G h.1).childB h.2).stage)) ∧
      (∀ (β : B), Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β) \ Set.range (b_B β).map)
        (Z_forb ∪ Z_stage)) ∧
      (∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (SmoothModelGrope4D.capsCarrier (G_out β))
          ((G h.1).childB h.2).stage.toThickened.coreSurface) ∧
      (∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (SmoothModelGrope4D.capsCarrier (G_out β))
          (step1_surfaceBasisCoreSet ((G h.1).childB h.2).stage)) ∧
      (∀ (β : B) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        IsClosed ((SmoothModelGrope4D.bodyCarrier (G_out β) ∩
          ((G h.1).childB h.2).stage.toThickened.thickening) \ Set.range (b_B β).map)) := by
  classical
  let H := Σ k : κ, Fin (G k).stage.toThickened.genus
  let S_B (h : H) : SmoothModelSurfaceStage4D ((G h.1).stage.toThickened.basisB h.2) := ((G h.1).childB h.2).stage
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hH_lf_W : LocallyFinite (fun h : H => W h.1) :=
    step1_locallyFinite_sigma_of_finite hW_lf fun k => inferInstance
  let Z_core : Set M := ⋃ h : H, (S_B h).toThickened.coreSurface
  have hZcore_cl : IsClosed Z_core :=
    (hOSB_lf.subset fun (h : H) => (S_B h).toThickened.coreSurface_subset.trans (hOSB_th h)).isClosed_iUnion
      fun (h : H) => (S_B h).toThickened.isCompact_coreSurface.isClosed
  let Z_basis : Set M := ⋃ h : H, step1_surfaceBasisCoreSet (S_B h)
  have hBasis_sub_th (h : H) : step1_surfaceBasisCoreSet (S_B h) ⊆ (S_B h).toThickened.thickening :=
    iUnion_subset fun l => iUnion_subset fun side => basisCoreTransport_range_subset_thickening (S_B h) l side
  have hZbasis_cl : IsClosed Z_basis :=
    (hOSB_lf.subset fun (h : H) => (hBasis_sub_th h).trans (hOSB_th h)).isClosed_iUnion
      fun (h : H) => (step1_isCompact_surfaceBasisCoreSet (S_B h)).isClosed
  let Z_allC : Set M := ⋃ β : B, Set.range (C_B3 β).disc.framing
  have hZallC_cl : IsClosed Z_allC :=
    hCB_lf.isClosed_iUnion fun β => (isCompact_range (C_B3 β).disc.framing.continuous).isClosed
  let Z_otherSB (h : H) : Set M := ⋃ h' : H, if h' = h then ∅ else (S_B h').toThickened.thickening
  have hZotherSB_cl (h : H) : IsClosed (Z_otherSB h) :=
    (hOSB_lf.subset fun (h' : H) => by split_ifs; exact empty_subset _; exact hOSB_th h').isClosed_iUnion
      fun (h' : H) => by split_ifs; exact isClosed_empty; exact (S_B h').toThickened.isCompact_thickening.isClosed
  let Z_otherExt (h : H) : Set M :=
    ⋃ h' : H, if h' = h then ∅ else Set.range (D_ext h').disc.framing ∪ SmoothModelGrope4D.bodyCarrier (T_ext h')
  have hZotherExt_cl (h : H) : IsClosed (Z_otherExt h) :=
    (hH_lf_W.subset fun (h' : H) => by
      split_ifs; exact empty_subset _
      exact union_subset ((hD_sub_Vext h').trans (hVext_sub_W h')) (hT_sub_W h')).isClosed_iUnion
      fun (h' : H) => by
        split_ifs; exact isClosed_empty
        exact (isCompact_range (D_ext h').disc.framing.continuous).isClosed.union
          (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext h')).isClosed
  have hD_disj_basis (h₁ h₂ : H) : Disjoint (Set.range (D_ext h₁).disc.framing) (step1_surfaceBasisCoreSet (S_B h₂)) := by
    by_cases heq : h₁ = h₂
    · subst heq; exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun side =>
        (hD_disj_tor h₁ l).mono_right (basisCoreTransport_range_subset_torus (S_B h₁) l side)
    · exact (hD_disj_otherSB h₁ h₂ heq).mono_right (hBasis_sub_th h₂)
  have hSB_sdiff_disj_Zstage (h : H) :
      Disjoint ((S_B h).toThickened.thickening \ Set.range ((G h.1).stage.toThickened.basisB h.2).map) Z_stage := by
    rw [hZstage_eq]; refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y ⟨hySB, hyNotB⟩ hyS => ?_
    by_cases hk : k = h.1
    · rw [hk] at hyS
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childB h.2) ∩ (G h.1).stage.toThickened.thickening :=
        ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB, hyS⟩
      rw [(G h.1).childB_inter_stage h.2] at hmem; exact hyNotB hmem
    · exact Set.disjoint_left.mp (hBody_pw (Ne.symm hk))
        (subset_union_right (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB⟩))
        (subset_union_left (subset_union_left hyS))
  have hCB_injHits : ∀ (β₁ β₂ : B) (x₁ x₂ : ClosedD2),
      (C_B3 β₁).disc.core x₁ = (C_B3 β₂).disc.core x₂ → β₁ = β₂ ∧ x₁ = x₂ := by
    intro β₁ β₂ x₁ x₂ hEq
    have hβ : β₁ = β₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hCB_pw hne)
        ((C_B3 β₁).disc.range_core_subset ⟨x₁, rfl⟩)
        (hEq ▸ (C_B3 β₂).disc.range_core_subset ⟨x₂, rfl⟩)
    subst hβ
    have hp := hCB_inj β₁ hEq
    exact ⟨rfl, congrArg Prod.fst hp⟩
  -- Step 1: Interior-thin every `C_B3 β` off `Z_basis` (preserving `Injective`) & prepare base hits!
  have hThinB_ex : ∀ β : B, Nonempty (Step1ThinCapInjData (C_B3 β) Z_basis) := fun β => by
    obtain ⟨C', h1, h2, h3, h4, h5⟩ :=
      step1_smoothCap_thinInterior_disj_closed (C_B3 β) (hrin0 β) (hrin1 β) hZbasis_cl
        (disjoint_iUnion_right.mpr fun (h : H) => hCB_openCore_disj_basis β h)
        (disjoint_iUnion_right.mpr fun (h : H) => (hCB_col_disj_SB β h).mono_right (hBasis_sub_th h))
    exact ⟨{ cap := C', hrng := h1, hopen := h2, hcore := h3,
             hinj := h4 (fun p₁ _ p₂ _ h => hCB_inj β h), hdisj_open := h5 }⟩
  obtain ⟨ThinB⟩ : Nonempty (∀ β : B, Step1ThinCapInjData (C_B3 β) Z_basis) :=
    ⟨fun β => Classical.choice (hThinB_ex β)⟩
  have hHitPts_fin (β : B) : {x : ClosedD2 | (C_B3 β).disc.core x ∈ Z_core}.Finite := by
    refine ((hCB_finH β).biUnion fun (h : H) _ => (hCB_finHits h).image Prod.snd).subset ?_
    intro x hx; rcases mem_iUnion.mp hx with ⟨h, hh⟩
    exact mem_iUnion₂.mpr ⟨h, ⟨(C_B3 β).disc.core x, (C_B3 β).disc.range_core_subset ⟨x, rfl⟩,
      hOSB_th h ((S_B h).toThickened.coreSurface_subset hh)⟩, (β, x), hh, rfl⟩
  let m_β (β : B) : ℕ := (hHitPts_fin β).toFinset.card
  obtain ⟨eX⟩ : Nonempty (∀ β : B, Fin (m_β β) ≃ {x : ClosedD2 // x ∈ (hHitPts_fin β).toFinset}) :=
    ⟨fun β => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitPts_fin β).toFinset)).symm⟩
  let x_cap (β : B) (k : Fin (m_β β)) : ClosedD2 := (eX β k).1
  have hxcap_inj (β : B) : Function.Injective (x_cap β) := fun k₁ k₂ hEq => (eX β).injective (Subtype.ext hEq)
  let h_cap (β : B) (k : Fin (m_β β)) : H :=
    Classical.choose (mem_iUnion.mp ((hHitPts_fin β).mem_toFinset.mp (eX β k).2))
  have hhcap (β : B) (k : Fin (m_β β)) :
      (C_B3 β).disc.core (x_cap β k) ∈ (S_B (h_cap β k)).toThickened.coreSurface :=
    Classical.choose_spec (mem_iUnion.mp ((hHitPts_fin β).mem_toFinset.mp (eX β k).2))
  have hhcap_uniq (β : B) (k : Fin (m_β β)) (h : H)
      (hh : (C_B3 β).disc.core (x_cap β k) ∈ (S_B h).toThickened.coreSurface) : h_cap β k = h := by
    by_contra hne
    exact Set.disjoint_left.mp (hOSB_pw hne)
      (hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap β k)))
      (hOSB_th _ ((S_B _).toThickened.coreSurface_subset hh))
  have hxcap_open (β : B) (k : Fin (m_β β)) : ‖(x_cap β k : Euc2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (x_cap β k).2) fun h1 => ?_
    let q : attachingRegion := ⟨(x_cap β k, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp (hCB_bdy_disj_core β (h_cap β k))
      ⟨q, ((C_B3 β).disc.agrees_boundary q).symm⟩ (hhcap β k)
  have hPrepB_ex : ∀ β : B,
      Nonempty (Step1CapHitPrepInj (ThinB β).cap Z_core (x_cap β) (fun k => O_SB (h_cap β k))) := fun β => by
    obtain ⟨r_0, C_th, h1, h2, h3, h4, h5, h6, h7g, -, h8, h9⟩ :=
      step1_cap_prepare_base_hits (ThinB β).cap Z_core hZcore_cl
        (disjoint_iUnion_right.mpr fun (h : H) => hCB_bdy_disj_core β h)
        (x_cap β) (hxcap_inj β)
        (fun u hu => by
          rw [(ThinB β).hcore u] at hu
          have hm := (hHitPts_fin β).mem_toFinset.mpr hu
          exact ⟨(eX β).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX β).apply_symm_apply ⟨u, hm⟩)).symm⟩)
        (fun k => O_SB (h_cap β k)) (fun k => hOSB_open _)
        (fun k => by rw [(ThinB β).hcore]; exact hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap β k)))
        (hxcap_open β)
    exact ⟨{ r_0 := r_0, C_th := C_th, hr0_pos := h1, hr0_in := h2, hr0_disj := h3,
             hcore := h4, hrng := h5, hopen := h6, hinj_glob := h7g (ThinB β).hinj, hO := h8, hfar := h9 }⟩
  obtain ⟨PrepB⟩ : Nonempty (∀ β : B,
      Step1CapHitPrepInj (ThinB β).cap Z_core (x_cap β) (fun k => O_SB (h_cap β k))) :=
    ⟨fun β => Classical.choice (hPrepB_ex β)⟩
  have hCth_core (β : B) (u : ClosedD2) : (PrepB β).C_th.disc.core u = (C_B3 β).disc.core u :=
    ((PrepB β).hcore u).trans ((ThinB β).hcore u)
  have hCth_tr (β : B) (h : H) (x : ClosedD2) (u : Euc2)
      (hu : u ∈ strictRootPuncturedBase (S_B h).toThickened.genus) :
      IsManifoldTransverseAt 4 (discCoreMap4D (PrepB β).C_th.disc)
        (fun w : Euc2 => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    intro hEq
    have hCoreEq : (C_B3 β).disc.core x = (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) := by
      rw [← hCth_core β x]
      exact ((PrepB β).C_th.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    have hxlt : ‖(x : Euc2)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hcoreM : (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) ∈ (S_B h).toThickened.coreSurface := by
        rw [(S_B h).coreSurface_eq]
        exact Or.inl ⟨euc2ProdToEuc4 (u, 0), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hCB_bdy_disj_core β h)
        ⟨q, ((C_B3 β).disc.agrees_boundary q).symm.trans hCoreEq⟩ hcoreM
    have hEv : discCoreMap4D (PrepB β).C_th.disc =ᶠ[𝓝 x.1] discCoreMap4D (C_B3 β).disc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxlt)] with w hw
      let wD : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
      exact ((PrepB β).C_th.disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        ((hCth_core β wD).trans ((C_B3 β).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hPt : discCoreMap4D (PrepB β).C_th.disc x.1 = discCoreMap4D (C_B3 β).disc x.1 := hEv.eq_of_nhds
    have hTr := hCB_tr β h x u hu (hPt.symm.trans hEq)
    have hEvC : (chartAt Euc4 (discCoreMap4D (C_B3 β).disc x.1) ∘ discCoreMap4D (PrepB β).C_th.disc) =ᶠ[𝓝 x.1]
        (chartAt Euc4 (discCoreMap4D (C_B3 β).disc x.1) ∘ discCoreMap4D (C_B3 β).disc) :=
      hEv.mono fun w hw => congrArg (chartAt Euc4 (discCoreMap4D (C_B3 β).disc x.1)) hw
    dsimp only; rw [hPt, hEvC.fderiv_eq]; exact hTr
  -- Step 2: Build `HData h : Step1HandleGropeTubeData ...` for every handle `h : H`.
  have hHitsH_fin (h : H) : {p : (β : B) × Fin (m_β β) | h_cap p.1 p.2 = h}.Finite := by
    refine ((hCB_finB h).biUnion fun β _ => (Set.finite_univ (α := Fin (m_β β))).image (Sigma.mk β)).subset ?_
    rintro ⟨β, k⟩ hk
    exact mem_iUnion₂.mpr ⟨β, ⟨(C_B3 β).disc.core (x_cap β k), (C_B3 β).disc.range_core_subset ⟨x_cap β k, rfl⟩,
      hOSB_th h ((S_B h).toThickened.coreSurface_subset (hk ▸ hhcap β k))⟩, k, trivial, rfl⟩
  let m_h (h : H) : ℕ := (hHitsH_fin h).toFinset.card
  obtain ⟨eH⟩ : Nonempty (∀ h : H, Fin (m_h h) ≃ {p : (β : B) × Fin (m_β β) // p ∈ (hHitsH_fin h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitsH_fin h).toFinset)).symm⟩
  let hitOf (h : H) (j : Fin (m_h h)) : (β : B) × Fin (m_β β) := (eH h j).1
  have hhitOf_h (h : H) (j : Fin (m_h h)) : h_cap (hitOf h j).1 (hitOf h j).2 = h :=
    (hHitsH_fin h).mem_toFinset.mp (eH h j).2
  have hhitOf_inj (h : H) : Function.Injective (hitOf h) := fun j₁ j₂ hEq => (eH h).injective (Subtype.ext hEq)
  let N_h (h : H) : ℕ := (hCB_finB h).toFinset.card
  obtain ⟨eCap⟩ : Nonempty (∀ h : H, Fin (N_h h) ≃ {β : B // β ∈ (hCB_finB h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hCB_finB h).toFinset)).symm⟩
  let capOf (h : H) (i : Fin (N_h h)) : B := (eCap h i).1
  have hhitOf_core (h : H) (j : Fin (m_h h)) :
      (C_B3 (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2) ∈ (S_B h).toThickened.coreSurface := by
    have h' := hhcap (hitOf h j).1 (hitOf h j).2; rwa [hhitOf_h h j] at h'
  let own_h (h : H) (j : Fin (m_h h)) : Fin (N_h h) :=
    (eCap h).symm ⟨(hitOf h j).1, (hCB_finB h).mem_toFinset.mpr
      ⟨(C_B3 (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2),
        (C_B3 (hitOf h j).1).disc.range_core_subset ⟨_, rfl⟩,
        hOSB_th h ((S_B h).toThickened.coreSurface_subset (hhitOf_core h j))⟩⟩
  have hown_eq (h : H) (j : Fin (m_h h)) : capOf h (own_h h j) = (hitOf h j).1 :=
    congrArg Subtype.val ((eCap h).apply_symm_apply _)
  let u_s (h : H) (j : Fin (m_h h)) : Euc2 :=
    Classical.choose (hCB_base (hitOf h j).1 h (x_cap (hitOf h j).1 (hitOf h j).2) (hhitOf_core h j))
  have hus_spec (h : H) (j : Fin (m_h h)) :=
    Classical.choose_spec (hCB_base (hitOf h j).1 h (x_cap (hitOf h j).1 (hitOf h j).2) (hhitOf_core h j))
  have hHData_ex : ∀ h : H, Nonempty (Step1HandleGropeTubeData (S_B h) (T_ext h) (D_ext h)
      (W h.1) (V_ext h) (O_SB h) Z_core Z_forb Z_stage Z_basis Z_capsA Z_allC (Z_otherSB h) (Z_otherExt h)
      (fun i => (PrepB (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)) := fun h =>
    step1_l17_5_singleHandle_necks_and_gropes (G h.1).stage h.2 (S_B h)
      (hε0 h) (hΛB0 h.1 h.2) (hδB'32 h) (T_ext h) (D_ext h)
      (hT_inter_D h) (hD_inj h) (hD_eq h) (hD_hits h)
      (hW_open h.1) (hW_K h.1) (hVext_open h) (hVext_sub_W h)
      (hOSB_open h) (hOSB_th h) (hOSB_sub_W h)
      hZcore_cl hZforb_cl hZstage_cl hZbasis_cl hZcapsA_cl hZallC_cl (hZotherSB_cl h) (hZotherExt_cl h)
      (subset_iUnion (fun (h' : H) => (S_B h').toThickened.coreSurface) h)
      (fun y ⟨hyO, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hOSB_pw heq)
            (hOSB_th h' ((S_B h').toThickened.coreSurface_subset hh')) hyO))
      (fun y ⟨hyO, hyB⟩ => by
        rcases mem_iUnion.mp hyB with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hOSB_pw heq) (hOSB_th h' (hBasis_sub_th h' hh')) hyO))
      (hZforb_disj_core h) ((hZcapsA_disj_SB h).mono_right (S_B h).toThickened.coreSurface_subset) (hSB_sdiff_disj_Zstage h)
      (hD_sub_Vext h)
      (Disjoint.union_right
        (Disjoint.union_right
          ((hD_disj_Z h).mono_right subset_union_left)
          (disjoint_iUnion_right.mpr fun (h' : H) => hD_disj_basis h h'))
        ((hD_disj_Z h).mono_right subset_union_right))
      (disjoint_iUnion_right.mpr fun β => (hCB_disj_Dext β h).symm)
      (disjoint_iUnion_right.mpr fun (h' : H) => by
        split_ifs with heq; exact disjoint_empty _; exact hD_disj_otherSB h h' (Ne.symm heq))
      (disjoint_iUnion_right.mpr fun (h' : H) => by
        split_ifs with heq; exact disjoint_empty _
        exact Disjoint.union_right (hD_pw (Ne.symm heq)) (hT_disj_otherD h' h heq).symm)
      (fun y ⟨hyD, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hD_disj_otherSB h h' (Ne.symm heq)) hyD
            ((S_B h').toThickened.coreSurface_subset hh')))
      (hT_sub_W h)
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun (h' : H) => (hT_disj_SB h h').mono_right (S_B h').toThickened.coreSurface_subset)
        ((hT_disj_Z h).mono_right subset_union_left))
        ((hT_disj_Z h).mono_right subset_union_right))
        (disjoint_iUnion_right.mpr fun (h' : H) => (hT_disj_SB h h').mono_right (hBasis_sub_th h')))
      (disjoint_iUnion_right.mpr fun β => (hCB_disj_Text β h).symm)
      (disjoint_iUnion_right.mpr fun (h' : H) => by
        split_ifs; exact disjoint_empty _; exact hT_disj_SB h h')
      (disjoint_iUnion_right.mpr fun (h' : H) => by
        split_ifs with heq; exact disjoint_empty _
        exact Disjoint.union_right (hT_disj_otherD h h' (Ne.symm heq)) (hT_pw (Ne.symm heq)))
      ((hT_open_sub h).trans hZopen_sub_caps)
      (fun i => (PrepB (capOf h i)).C_th)
      (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2) (u_s h)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)
      (fun j => (PrepB _).hr0_pos _) (fun j => (PrepB _).hr0_in _)
      (fun j₁ j₂ hne hown => by
        have hβEq : (hitOf h j₁).1 = (hitOf h j₂).1 := by rw [← hown_eq h j₁, ← hown_eq h j₂, hown]
        rcases h1 : hitOf h j₁ with ⟨β₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨β₂, k₂⟩
        rw [h1, h2] at hβEq; dsimp only at hβEq; subst hβEq
        have hne_k : k₁ ≠ k₂ := fun hk => hne (hhitOf_inj h (by rw [h1, h2, hk]))
        have hsep := (PrepB β₁).hr0_disj hne_k
        exact hsep)
      (fun j => (hus_spec h j).1)
      (fun j₁ j₂ hEq => by
        have hc : (C_B3 (hitOf h j₁).1).disc.core (x_cap (hitOf h j₁).1 (hitOf h j₁).2) =
            (C_B3 (hitOf h j₂).1).disc.core (x_cap (hitOf h j₂).1 (hitOf h j₂).2) := by
          rw [← (hus_spec h j₁).2, ← (hus_spec h j₂).2]
          exact congrArg (fun w => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) hEq
        obtain ⟨hβ12, hx12⟩ := hCB_injHits _ _ _ _ hc
        apply hhitOf_inj h
        rcases h1 : hitOf h j₁ with ⟨β₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨β₂, k₂⟩
        rw [h1, h2] at hβ12 hx12; dsimp only at hβ12 hx12; subst hβ12
        exact congrArg (Sigma.mk β₁) (hxcap_inj β₁ hx12))
      (fun j => by rw [hown_eq h j, hCth_core, (hus_spec h j).2])
      (fun j => by rw [hown_eq h j]; exact hCth_tr _ h _ _ (hus_spec h j).1)
      (fun i x hx => by
        rw [hCth_core] at hx
        have hm := (hHitPts_fin (capOf h i)).mem_toFinset.mpr (mem_iUnion.mpr ⟨h, hx⟩)
        let k := (eX (capOf h i)).symm ⟨x, hm⟩
        have hxk : x_cap (capOf h i) k = x := congrArg Subtype.val ((eX (capOf h i)).apply_symm_apply ⟨x, hm⟩)
        let p : (β : B) × Fin (m_β β) := ⟨capOf h i, k⟩
        have hpm : p ∈ (hHitsH_fin h).toFinset :=
          (hHitsH_fin h).mem_toFinset.mpr (hhcap_uniq (capOf h i) k h (hxk.symm ▸ hx))
        let j := (eH h).symm ⟨p, hpm⟩
        have hj : hitOf h j = p := congrArg Subtype.val ((eH h).apply_symm_apply ⟨p, hpm⟩)
        refine ⟨j, (eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])), ?_⟩
        rw [hj]; exact hxk.symm)
      (fun i => by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hCore
        refine Set.disjoint_left.mp (PrepB (capOf h i)).hfar ⟨p, fun k => ?_, rfl⟩ (mem_iUnion.mpr ⟨h, hCore⟩)
        by_cases hkh : h_cap (capOf h i) k = h
        · let q : (β : B) × Fin (m_β β) := ⟨capOf h i, k⟩
          have hqm : q ∈ (hHitsH_fin h).toFinset := (hHitsH_fin h).mem_toFinset.mpr hkh
          let j := (eH h).symm ⟨q, hqm⟩
          have hj : hitOf h j = q := congrArg Subtype.val ((eH h).apply_symm_apply ⟨q, hqm⟩)
          have h1 := hp j ((eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])))
          rwa [hj] at h1
        · by_contra hlt; push Not at hlt
          have hO : (PrepB (capOf h i)).C_th.disc.framing p ∈ O_SB (h_cap (capOf h i) k) := by
            rw [← (PrepB (capOf h i)).C_th.disc.extMap_eq]
            refine (PrepB (capOf h i)).hO k ⟨handleToEuc4 p, ⟨?_, ?_⟩, rfl⟩
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hlt, (PrepB (capOf h i)).hr0_pos k]
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
          exact Set.disjoint_left.mp (hOSB_pw hkh) hO (hOSB_th h ((S_B h).toThickened.coreSurface_subset hCore)))
  obtain ⟨HData⟩ : Nonempty (∀ h : H, Step1HandleGropeTubeData (S_B h) (T_ext h) (D_ext h)
      (W h.1) (V_ext h) (O_SB h) Z_core Z_forb Z_stage Z_basis Z_capsA Z_allC (Z_otherSB h) (Z_otherExt h)
      (fun i => (PrepB (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)) :=
    ⟨fun h => Classical.choice (hHData_ex h)⟩
  -- Step 3: Build per-cap 3-zone scaled caps `ScB β` globally BEFORE choosing seam neighborhoods!
  let j_of (β : B) (k : Fin (m_β β)) : Fin (m_h (h_cap β k)) :=
    (eH (h_cap β k)).symm ⟨⟨β, k⟩, (hHitsH_fin (h_cap β k)).mem_toFinset.mpr rfl⟩
  have hj_hit (β : B) (k : Fin (m_β β)) : hitOf (h_cap β k) (j_of β k) = ⟨β, k⟩ :=
    congrArg Subtype.val ((eH (h_cap β k)).apply_symm_apply _)
  have hj_own (β : B) (k : Fin (m_β β)) : capOf (h_cap β k) (own_h (h_cap β k) (j_of β k)) = β := by
    rw [hown_eq, hj_hit β k]
  let r_k_β (β : B) (k : Fin (m_β β)) : ℝ := (HData (h_cap β k)).r_k (j_of β k)
  let ρ_k_β (β : B) (k : Fin (m_β β)) : ℝ := (HData (h_cap β k)).ρ_k (j_of β k)
  have hrk_lt_β (β : B) (k : Fin (m_β β)) : r_k_β β k < (PrepB β).r_0 k / 4 := by
    have h := (HData (h_cap β k)).hrk_lt (j_of β k); rwa [hj_hit β k] at h
  have hRec (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂)) (hh : h₁ = h₂)
      (hEq : hitOf h₁ j₁ = hitOf h₂ j₂) :
      (HData h₁).r_k j₁ = (HData h₂).r_k j₂ ∧ (HData h₁).ρ_k j₁ = (HData h₂).ρ_k j₂ := by
    subst hh; rw [hhitOf_inj h₁ hEq]; exact ⟨rfl, rfl⟩
  have hMatch (h : H) (β : B) (j' : Fin (m_h h)) (hβ' : (hitOf h j').1 = β) :
      ∃ k' : Fin (m_β β), hitOf h j' = ⟨β, k'⟩ ∧
        (HData h).r_k j' = r_k_β β k' ∧ (HData h).ρ_k j' = ρ_k_β β k' := by
    have hEq_p : hitOf h j' = ⟨β, hβ' ▸ (hitOf h j').2⟩ :=
      (show ∀ (p : (β : B) × Fin (m_β β)) (ha : p.1 = β), p = ⟨β, ha ▸ p.2⟩ from by
        rintro ⟨_, _⟩ rfl; rfl) _ hβ'
    let k' : Fin (m_β β) := hβ' ▸ (hitOf h j').2
    have hhk' : h_cap β k' = h := by have := hhitOf_h h j'; rwa [hEq_p] at this
    have hPair := hRec h (h_cap β k') j' (j_of β k') hhk'.symm (hEq_p.trans (hj_hit β k').symm)
    exact ⟨k', hEq_p, hPair.1, hPair.2⟩
  have hScB_ex : ∀ β : B, Nonempty (Step1CapScaledData (PrepB β).C_th Z_core
      (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)) := fun β => by
    obtain ⟨C_sc, -, hrng, hopen, hinj, -, hnear, hpt, -, hclear⟩ :=
      step1_cap_multiScale_clear_core (PrepB β).C_th (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)
        (PrepB β).hr0_pos (fun k => (HData _).hrk0 _) (hrk_lt_β β)
        (fun k => (HData _).hρk0 _) (fun k => (HData _).hρk1 _)
        (PrepB β).hr0_in (PrepB β).hr0_disj Z_core hZcore_cl
        (fun u hu => by
          rw [hCth_core β u] at hu; have hm := (hHitPts_fin β).mem_toFinset.mpr hu
          exact ⟨(eX β).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX β).apply_symm_apply ⟨u, hm⟩)).symm⟩)
        (PrepB β).hfar
        (fun k u v hlo hhi hv hZ => by
          rcases mem_iUnion.mp hZ with ⟨h', hh'⟩
          by_cases heq : h' = h_cap β k
          · subst heq; have h := (HData (h_cap β k)).hStart_near (j_of β k) u v
            rw [hj_own β k, hj_hit β k] at h; exact h hlo hhi hv hh'
          · have hO : (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ O_SB (h_cap β k) :=
              (PrepB β).hO k ⟨euc2ProdToEuc4 (u, v),
                ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hhi, hrk_lt_β β k, (PrepB β).hr0_pos k],
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv.trans ((HData _).hρk1 _)⟩, rfl⟩
            exact Set.disjoint_left.mp (hOSB_pw heq) (hOSB_th h' ((S_B h').toThickened.coreSurface_subset hh')) hO)
    exact ⟨{ C_sc := C_sc, hrng := hrng, hopen := hopen, hinj := hinj (PrepB β).hinj_glob,
             hnear := hnear, hpt := hpt, hclear := hclear }⟩
  obtain ⟨ScB⟩ : Nonempty (∀ β : B, Step1CapScaledData (PrepB β).C_th Z_core
      (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)) :=
    ⟨fun β => Classical.choice (hScB_ex β)⟩
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_ann_out : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeOf (h : H) (j : Fin (m_h h)) : Set M :=
    (HData h).φ_tube j '' (tubeNeck4D 1 1 ((HData h).wScale j) '' K_ann)
  have htubeOf_cpt (h : H) (j : Fin (m_h h)) : IsCompact (tubeOf h j) :=
    (step1_isCompact_K_ann.image_of_continuousOn
      ((tubeNeck4D_contDiffOn 1 1 ((HData h).wScale j)).continuousOn.mono fun z hz => by
        change (euc4ToEuc2Prod z).1 ≠ 0; intro h0
        have := hz.1; rw [h0, norm_zero] at this; norm_num at this)).image_of_continuousOn
      (((HData h).hφ_cd j).continuousOn.mono ((HData h).hUt_sub j))
  let Base (β : B) : Set M :=
    (ScB β).C_sc.disc.framing '' {p : StandardHandle | ∀ k : Fin (m_β β), r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖}
  have hBase_cpt (β : B) : IsCompact (Base β) := by
    have heq : {p : StandardHandle | ∀ k : Fin (m_β β), r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖} =
        ⋂ k : Fin (m_β β), {p : StandardHandle | r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖} := by
      ext p; simp
    change IsCompact ((ScB β).C_sc.disc.framing '' _)
    rw [heq]
    exact (isClosed_iInter fun k => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).isCompact.image
      (ScB β).C_sc.disc.framing.continuous
  have hCsc_sub_B3 (β : B) : Set.range (ScB β).C_sc.disc.framing ⊆ Set.range (C_B3 β).disc.framing :=
    ((ScB β).hrng.trans (PrepB β).hrng).trans (ThinB β).hrng
  have hCsc_open_sub_B3 (β : B) :
      (ScB β).C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    ((ScB β).hopen.trans (PrepB β).hopen).trans (ThinB β).hopen
  have hBase_disj_otherTube (h : H) (j : Fin (m_h h)) (β : B) (hne : (hitOf h j).1 ≠ β) :
      Disjoint (Base β) (tubeOf h j) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyT
    have hhit : (Set.range (C_B3 β).disc.framing ∩ O_SB h).Nonempty :=
      ⟨_, hCsc_sub_B3 β ⟨p, rfl⟩, ((HData h).hTube_sub j hyT).1.1⟩
    let i : Fin (N_h h) := (eCap h).symm ⟨β, (hCB_finB h).mem_toFinset.mpr hhit⟩
    have hi : capOf h i = β := congrArg Subtype.val ((eCap h).apply_symm_apply _)
    have hown_ne : own_h h j ≠ i := fun heq => hne (by rw [← hown_eq h j, heq, hi])
    obtain ⟨w, hw_le, hw_ρk, hEq_th⟩ := (ScB β).hpt p.1.1 p.2.1
    have hfp : (ScB β).C_sc.disc.framing p = (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) := by
      rw [← (ScB β).C_sc.disc.extMap_eq p]; exact hEq_th
    rw [hfp] at hyT
    have h1 := ((HData h).hStart_disj j i p.1.1 w (mem_closedBall_zero_iff.mp p.1.2)
      (hw_le.trans (mem_closedBall_zero_iff.mp p.2.2))
      (fun j' hown' => by
        obtain ⟨k', hEq_p, hrk', -⟩ := hMatch h β j' (by rw [← hown_eq, hown', hi])
        rw [hrk', hEq_p]; exact hp k')
      (fun j' hown' hle => by
        obtain ⟨k', hEq_p, -, hρ'⟩ := hMatch h β j' (by rw [← hown_eq, hown', hi])
        rw [hEq_p] at hle; rw [hρ']
        exact (hw_ρk k' hle).trans (by
          change ρ_k_β β k' * ‖p.2.1‖ ≤ ρ_k_β β k'
          nlinarith only [(HData (h_cap β k')).hρk0 (j_of β k'), mem_closedBall_zero_iff.mp p.2.2]))).1 hown_ne
    rw [hi] at h1; exact h1 hyT
  have hGtgt_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint (SmoothModelGrope4D.bodyCarrier ((HData h₁).G_tgt j₁))
        (SmoothModelGrope4D.bodyCarrier ((HData h₂).G_tgt j₂)) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hGtgt_pw fun hj => hne (by subst hj; rfl)
    · rw [Set.disjoint_left]; intro y hy1 hy2
      rcases (HData h₁).hGtgt_pieces j₁ hy1 with (hD1 | hT1) | hV1
      · exact Set.disjoint_left.mp ((HData h₂).hGtgt_disj_otherExt j₂) hy2
          (mem_iUnion.mpr ⟨h₁, by simp [hh, hD1]⟩)
      · exact Set.disjoint_left.mp ((HData h₂).hGtgt_disj_otherExt j₂) hy2
          (mem_iUnion.mpr ⟨h₁, by simp [hh, hT1]⟩)
      · rcases (HData h₂).hGtgt_pieces j₂ hy2 with (hD2 | hT2) | hV2
        · exact Set.disjoint_left.mp ((HData h₁).hGtgt_disj_otherExt j₁) hy1
            (mem_iUnion.mpr ⟨h₂, by simp [Ne.symm hh, hD2]⟩)
        · exact Set.disjoint_left.mp ((HData h₁).hGtgt_disj_otherExt j₁) hy1
            (mem_iUnion.mpr ⟨h₂, by simp [Ne.symm hh, hT2]⟩)
        · exact Set.disjoint_left.mp (hVext_pw hh) hV1 hV2
  -- Step 4: Per-handle pairwise-disjoint closed-safe open seam neighborhoods `V_s h j ⊆ O_SB h`!
  let Z_otherGtgt (h : H) : Set M :=
    ⋃ h' : H, if h' = h then ∅ else ⋃ j' : Fin (m_h h'), SmoothModelGrope4D.bodyCarrier ((HData h').G_tgt j')
  have hZotherGtgt_cl (h : H) : IsClosed (Z_otherGtgt h) :=
    (hH_lf_W.subset fun (h' : H) => by
      split_ifs; exact empty_subset _
      exact iUnion_subset fun j' => ((HData h').hGtgt_sub_W j').trans sdiff_subset).isClosed_iUnion
      fun (h' : H) => by
        split_ifs; exact isClosed_empty
        exact isClosed_iUnion_of_finite fun j' => (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  let U_seam_h (h : H) (j : Fin (m_h h)) : Set M :=
    O_SB h \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis ∪ Z_capsA ∪ Z_otherGtgt h ∪
      (⋃ i : Fin (N_h h), if i = own_h h j then ∅ else Base (capOf h i)) ∪
      (⋃ j' : Fin (m_h h), if j' = j then ∅ else tubeOf h j' ∪ SmoothModelGrope4D.bodyCarrier ((HData h).G_tgt j')))
  have hSeamN_ex : ∀ h : H, Nonempty (Step1HandleSeamNbhds (tubeOf h) (U_seam_h h)) := fun h => by
    have hUo (j : Fin (m_h h)) : IsOpen (U_seam_h h j) :=
      (hOSB_open h).sdiff (((((((hZcore_cl.union hZforb_cl).union hZstage_cl).union hZbasis_cl).union
        hZcapsA_cl).union (hZotherGtgt_cl h)).union
        (isClosed_iUnion_of_finite fun i => by
          split_ifs; exact isClosed_empty; exact (hBase_cpt _).isClosed)).union
        (isClosed_iUnion_of_finite fun j' => by
          split_ifs; exact isClosed_empty
          exact (htubeOf_cpt h j').isClosed.union (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed))
    have hT_sub_U (j : Fin (m_h h)) : tubeOf h j ⊆ U_seam_h h j := fun y hy => by
      obtain ⟨⟨hyO, hySB⟩, hyNot⟩ := (HData h).hTube_sub j hy
      refine ⟨hyO, ?_⟩
      rintro (((hBad | hOG) | hOB) | hOT)
      · exact hyNot hBad
      · rcases mem_iUnion.mp hOG with ⟨h', hh'⟩
        split_ifs at hh' with heq
        · exact hh'
        · rcases mem_iUnion.mp hh' with ⟨j', hj'⟩
          exact Set.disjoint_left.mp ((HData h').hGtgt_disj_otherSB j') hj'
            (mem_iUnion.mpr ⟨h, by simp [Ne.symm heq, hySB]⟩)
      · rcases mem_iUnion.mp hOB with ⟨i, hi⟩
        split_ifs at hi with heq
        · exact hi
        · exact Set.disjoint_left.mp
            (hBase_disj_otherTube h j (capOf h i) fun hEq => heq ((eCap h).injective (Subtype.ext
              (by change capOf h i = capOf h (own_h h j); rw [hown_eq, hEq])))) hi hy
      · rcases mem_iUnion.mp hOT with ⟨j', hj'⟩
        split_ifs at hj' with heq
        · exact hj'
        · rcases hj' with hT' | hG'
          · exact Set.disjoint_left.mp ((HData h).hTube_pw (Ne.symm heq)) hy hT'
          · exact Set.disjoint_left.mp ((HData h).hGtgt_disj_other_tube j' j heq) hG' hy
    obtain ⟨V0, hV0_open, hV0_sub, hV0_U, hV0_pw⟩ :=
      step1_locallyFinite_disjoint_open_nbhds (tubeOf h) (U_seam_h h)
        (htubeOf_cpt h) hUo hT_sub_U (HData h).hTube_pw (locallyFinite_of_finite _)
    have hr_ex : ∀ j : Fin (m_h h), ∃ r : ℝ, 0 < r ∧ Metric.thickening r (tubeOf h j) ⊆ V0 j :=
      fun j => (htubeOf_cpt h j).exists_thickening_subset_open (hV0_open j) (hV0_sub j)
    choose rs hrs0 hrs_sub using hr_ex
    refine ⟨{
      V_s := fun j => Metric.thickening (rs j / 2) (tubeOf h j)
      hopen := fun j => Metric.isOpen_thickening
      hsub_seam := fun j => Metric.self_subset_thickening (half_pos (hrs0 j)) _
      hclosure_sub := fun j x hx => by
        apply (hrs_sub j).trans (hV0_U j)
        obtain ⟨y, hyT, hxy⟩ := Metric.mem_closure_iff.mp hx (rs j / 2) (half_pos (hrs0 j))
        obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hyT
        exact Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_triangle x y z).trans_lt (by linarith)⟩
      hpw := fun j₁ j₂ hne => (hV0_pw hne).mono
        ((Metric.thickening_mono (half_le_self (hrs0 j₁).le) _).trans (hrs_sub j₁))
        ((Metric.thickening_mono (half_le_self (hrs0 j₂).le) _).trans (hrs_sub j₂)) }⟩
  obtain ⟨SeamN⟩ : Nonempty (∀ h : H, Step1HandleSeamNbhds (tubeOf h) (U_seam_h h)) :=
    ⟨fun h => Classical.choice (hSeamN_ex h)⟩
  let Vs_β (β : B) : Set M := ⋃ k : Fin (m_β β), (SeamN (h_cap β k)).V_s (j_of β k)
  let Tubes_β (β : B) : Set M := ⋃ k : Fin (m_β β), tubeOf (h_cap β k) (j_of β k)
  let Gtgt_β (β : B) : Set M :=
    ⋃ k : Fin (m_β β), SmoothModelGrope4D.bodyCarrier ((HData (h_cap β k)).G_tgt (j_of β k))
  have hVs_sub_U (h : H) (j : Fin (m_h h)) : (SeamN h).V_s j ⊆ U_seam_h h j :=
    subset_closure.trans ((SeamN h).hclosure_sub j)
  have htubeOf_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint (tubeOf h₁ j₁) (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hTube_pw fun hj => hne (by subst hj; rfl)
    · exact (hOSB_pw hh).mono (fun y hy => ((HData h₁).hTube_sub j₁ hy).1.1)
        (fun y hy => ((HData h₂).hTube_sub j₂ hy).1.1)
  have hGtgt_disj_tube_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint (SmoothModelGrope4D.bodyCarrier ((HData h₁).G_tgt j₁)) (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hGtgt_disj_other_tube j₁ j₂ fun hj => hne (by subst hj; rfl)
    · exact ((HData h₁).hGtgt_disj_otherSB j₁).mono_right fun y hy =>
        mem_iUnion.mpr ⟨h₂, by simp [Ne.symm hh, ((HData h₂).hTube_sub j₂ hy).1.2]⟩
  have hVs_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) ((SeamN h₂).V_s j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (SeamN h₁).hpw fun hj => hne (by subst hj; rfl)
    · exact (hOSB_pw hh).mono (fun y hy => (hVs_sub_U h₁ j₁ hy).1) (fun y hy => (hVs_sub_U h₂ j₂ hy).1)
  have hVs_disj_tube_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh
      have hne_j : j₂ ≠ j₁ := fun hj => hne (by subst hj; rfl)
      exact Set.disjoint_left.mpr fun y hyV hyT =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inr (mem_iUnion.mpr ⟨j₂, by simp [hne_j, hyT]⟩))
    · exact (hOSB_pw hh).mono (fun y hy => (hVs_sub_U h₁ j₁ hy).1)
        (fun y hy => ((HData h₂).hTube_sub j₂ hy).1.1)
  have hVs_disj_Gtgt_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) (SmoothModelGrope4D.bodyCarrier ((HData h₂).G_tgt j₂)) := by
    by_cases hh : h₁ = h₂
    · subst hh
      have hne_j : j₂ ≠ j₁ := fun hj => hne (by subst hj; rfl)
      exact Set.disjoint_left.mpr fun y hyV hyG =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inr (mem_iUnion.mpr ⟨j₂, by simp [hne_j, hyG]⟩))
    · exact Set.disjoint_left.mpr fun y hyV hyG =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h₂, by simp [Ne.symm hh]; exact ⟨j₂, hyG⟩⟩))))
  -- Step 5: Upgrade / tube each cap `β : B` via `step1_l17_5_singleCap_tube_grope`!
  have hOutB_ex : ∀ β : B, Nonempty (Step1TubedGropeOut (a := a) (b_B := b_B β)
      (Base β) (Tubes_β β) (Gtgt_β β) (Vs_β β)
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.capsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.openCapsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))) :=
    fun β => by
      have hHit_inj_k : Function.Injective (fun k : Fin (m_β β) => (⟨h_cap β k, j_of β k⟩ : Σ h : H, Fin (m_h h))) := by
        intro k₁ k₂ hEq
        have hp : hitOf (h_cap β k₁) (j_of β k₁) = hitOf (h_cap β k₂) (j_of β k₂) :=
          congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
        rw [hj_hit β k₁, hj_hit β k₂] at hp; exact eq_of_heq (Sigma.mk.inj hp).2
      have hOuter_sc (k : Fin (m_β β)) (z : Euc4) (hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1)
          (hz2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
          (HData (h_cap β k)).φ_tube (j_of β k) (tubeNeck4D 1 1 ((HData (h_cap β k)).wScale (j_of β k)) z) =
            (ScB β).C_sc.disc.extMap (affDisc4D (x_cap β k : Euc2) (r_k_β β k) z) := by
        have h := (HData (h_cap β k)).hOuter (j_of β k) z hz1 hz2
        rw [hj_own β k, hj_hit β k] at h; rw [h]; dsimp only [affDisc4D]
        have hnorm : ‖((x_cap β k : Euc2) + r_k_β β k • (euc4ToEuc2Prod z).1) - (x_cap β k : Euc2)‖ ≤
            (257 / 256 : ℝ) * r_k_β β k := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ((HData _).hrk0 _), hz1, mul_one]
          linarith only [(HData (h_cap β k)).hrk0 (j_of β k)]
        exact ((ScB β).hnear k _ _ hnorm).symm
      exact step1_l17_5_singleCap_tube_grope (ScB β).C_sc (ScB β).hinj
        (x_cap β) (r_k_β β) (fun k => (HData (h_cap β k)).wScale (j_of β k))
        (fun k => (HData _).hrk0 _)
        (fun k => by
          have h1 := hrk_lt_β β k; have h2 := (PrepB β).hr0_in k; have h3 := (PrepB β).hr0_pos k
          linarith only [h1, h2, h3])
        (fun k₁ k₂ hne => by
          have h1 := hrk_lt_β β k₁; have h2 := hrk_lt_β β k₂
          have h3 := (PrepB β).hr0_disj hne; have h4 := (PrepB β).hr0_pos k₁; have h5 := (PrepB β).hr0_pos k₂
          linarith only [h1, h2, h3, h4, h5])
        (fun k => (HData _).hw0 _) (fun k => (HData _).hwMax _)
        (fun k => (HData (h_cap β k)).U_tube (j_of β k))
        (fun k => (HData (h_cap β k)).φ_tube (j_of β k))
        (fun k => (HData _).hUt_open _) (fun k => (HData _).hUt_sub _)
        (fun k => (HData _).hφ_cd _) (fun k => (HData _).hφ_bij _) (fun k => (HData _).hφ_inj _)
        hOuter_sc
        (fun k => (HData (h_cap β k)).b_tgt (j_of β k))
        (fun k p => (HData (h_cap β k)).hInner (j_of β k) p)
        (fun k => (HData (h_cap β k)).G_tgt (j_of β k))
        (fun k => (hW_K _).mono_left (fun y hy => hOSB_sub_W _ ((HData _).hTube_sub _ hy).1.1))
        (fun k₁ k₂ hne => htubeOf_pw_glob _ _ _ _ fun heq => hne (hHit_inj_k heq))
        (fun k => Set.disjoint_left.mpr fun y hyT ⟨p, hp, hEq⟩ => by
          obtain ⟨w, hw_le, hw_ρk, hEq_th⟩ := (ScB β).hpt p.1.1 p.2.1
          have hfp : (ScB β).C_sc.disc.framing p = (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) := by
            rw [← (ScB β).C_sc.disc.extMap_eq p]; exact hEq_th
          rw [hfp] at hEq
          have h1 := ((HData (h_cap β k)).hStart_disj (j_of β k) (own_h (h_cap β k) (j_of β k))
            p.1.1 w (mem_closedBall_zero_iff.mp p.1.2)
            (hw_le.trans (mem_closedBall_zero_iff.mp p.2.2))
            (fun j' hown' => by
              obtain ⟨k', hEq_p, hrk', -⟩ := hMatch (h_cap β k) β j' (by rw [← hown_eq, hown', hj_own β k])
              rw [hrk', hEq_p]; exact hp k')
            (fun j' hown' hle => by
              obtain ⟨k', hEq_p, -, hρ'⟩ := hMatch (h_cap β k) β j' (by rw [← hown_eq, hown', hj_own β k])
              rw [hEq_p] at hle; rw [hρ']
              exact (hw_ρk k' hle).trans (by
                change ρ_k_β β k' * ‖p.2.1‖ ≤ ρ_k_β β k'
                nlinarith only [(HData (h_cap β k')).hρk0 (j_of β k'), mem_closedBall_zero_iff.mp p.2.2]))).2 rfl
          rw [hj_own β k] at h1; exact h1 (hEq ▸ hyT))
        (fun k₁ k₂ hne => hGtgt_pw_glob _ _ _ _ fun heq => hne (hHit_inj_k heq))
        (fun k => ((HData _).hGtgt_disj_allC _).mono_right
          ((hCsc_sub_B3 β).trans (subset_iUnion (fun β' : B => Set.range (C_B3 β').disc.framing) β)))
        (fun k => (HData _).hGtgt_inter_tube _)
        (fun k₁ k₂ hne => hGtgt_disj_tube_glob _ _ _ _ fun heq => hne (hHit_inj_k heq))
        (fun k => (hCB_disj_capsA β).symm.mono
          (((HData _).hGtgt_openCaps _).trans ((hT_open_sub _).trans hZopen_sub_caps))
          (hCsc_sub_B3 β))
        (fun k₁ k₂ => Set.disjoint_left.mpr fun y hyO hyT =>
          ((HData _).hTube_sub _ hyT).2 (Or.inr
            (hZopen_sub_caps (hT_open_sub _ ((HData _).hGtgt_openCaps _ hyO)))))
        (fun k₁ k₂ => Set.disjoint_left.mpr fun y hyO hyB => by
          have ho : y ∈ Z_openCapsA := hT_open_sub _ ((HData _).hGtgt_openCaps _ hyO)
          rcases (HData _).hGtgt_capsA_out _ hyB with hT | hCA
          · exact Set.disjoint_left.mp (hT_body_disj_open _) hT ho
          · exact hCA (hZopen_sub_caps ho))
        (Vs_β β) (isOpen_iUnion fun k => (SeamN _).hopen _)
        (fun k y hy => by
          rcases hy with ⟨z, ⟨hz1, hz2⟩, rfl⟩
          let u' : Euc2 := (r_k_β β k)⁻¹ • ((euc4ToEuc2Prod z).1 - (x_cap β k : Euc2))
          have hrk_pos : 0 < r_k_β β k := (HData _).hrk0 _
          have hu'1 : ‖u'‖ = 1 := by
            dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrk_pos, hz1, inv_mul_cancel₀ hrk_pos.ne']
          let w : Euc4 := euc2ProdToEuc4 (u', (euc4ToEuc2Prod z).2)
          have haff : affDisc4D (x_cap β k : Euc2) (r_k_β β k) w = z := by
            dsimp only [affDisc4D, w, u']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
              mul_inv_cancel₀ hrk_pos.ne', one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
          refine mem_iUnion.mpr ⟨k, (SeamN _).hsub_seam _ ⟨tubeNeck4D 1 1 ((HData _).wScale _) w,
            ⟨w, ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'1]; norm_num,
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'1],
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz2⟩, rfl⟩, ?_⟩⟩
          rw [hOuter_sc k w (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu'1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz2), haff])
        (fun k y hy => by
          refine mem_iUnion.mpr ⟨k, (SeamN _).hsub_seam _ ?_⟩
          rw [← (HData (h_cap β k)).hGtgt_inter_tube (j_of β k)] at hy; exact hy.2)
        (disjoint_iUnion_left.mpr fun k => (hW_K _).mono_left
          (((hVs_sub_U _ _).trans sdiff_subset).trans (hOSB_sub_W _)))
        (fun k => disjoint_iUnion_left.mpr fun k' => Set.disjoint_left.mpr fun y hyV hyO =>
          (hVs_sub_U _ _ hyV).2 (Or.inl (Or.inl (Or.inl (Or.inr
            (hZopen_sub_caps (hT_open_sub _ ((HData _).hGtgt_openCaps _ hyO))))))))
  obtain ⟨OutB⟩ : Nonempty (∀ β : B, Step1TubedGropeOut (a := a) (b_B := b_B β)
      (Base β) (Tubes_β β) (Gtgt_β β) (Vs_β β)
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.capsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.openCapsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))) :=
    ⟨fun β => Classical.choice (hOutB_ex β)⟩
  let G_out (β : B) := (OutB β).G_out
  have hHit_ne (β₁ β₂ : B) (hne : β₁ ≠ β₂) (k₁ : Fin (m_β β₁)) (k₂ : Fin (m_β β₂)) :
      (⟨h_cap β₁ k₁, j_of β₁ k₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h_cap β₂ k₂, j_of β₂ k₂⟩ := by
    intro hEq
    have hp := congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
    rw [hj_hit β₁ k₁, hj_hit β₂ k₂] at hp; exact hne (congrArg Sigma.fst hp)
  have hVs_disj_other (h₁ : H) (j₁ : Fin (m_h h₁)) (β₂ : B) (hne : (hitOf h₁ j₁).1 ≠ β₂) :
      Disjoint ((SeamN h₁).V_s j₁) (Base β₂ ∪ Tubes_β β₂ ∪ Gtgt_β β₂ ∪ Vs_β β₂) := by
    rw [Set.disjoint_left]; intro y hyV hy2
    have hU := hVs_sub_U h₁ j₁ hyV
    have hne_pair (k₂ : Fin (m_β β₂)) :
        (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h_cap β₂ k₂, j_of β₂ k₂⟩ := fun hEq => by
      have hp := congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
      dsimp only at hp; rw [hj_hit β₂ k₂] at hp; exact hne (congrArg Sigma.fst hp)
    rcases hy2 with ((hB2 | hT2) | hG2) | hV2
    · have hhit : (Set.range (C_B3 β₂).disc.framing ∩ O_SB h₁).Nonempty := by
        rcases hB2 with ⟨p, -, rfl⟩; exact ⟨_, hCsc_sub_B3 β₂ ⟨p, rfl⟩, hU.1⟩
      let i : Fin (N_h h₁) := (eCap h₁).symm ⟨β₂, (hCB_finB h₁).mem_toFinset.mpr hhit⟩
      have hi : capOf h₁ i = β₂ := congrArg Subtype.val ((eCap h₁).apply_symm_apply _)
      have hne_i : i ≠ own_h h₁ j₁ := fun heq => hne (by rw [← hown_eq h₁ j₁, ← heq, hi])
      exact hU.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by simp [hne_i, hi, hB2]⟩)))
    · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_disj_tube_glob _ _ _ _ (hne_pair k₂)) hyV hk₂
    · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_disj_Gtgt_glob _ _ _ _ (hne_pair k₂)) hyV hk₂
    · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_pw_glob _ _ _ _ (hne_pair k₂)) hyV hk₂
  have hBody_pw_out : Pairwise fun β₁ β₂ : B =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β₁))
        (SmoothModelGrope4D.bodyCarrier (G_out β₂)) := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases (OutB β₁).hbody hy1 with ((hB1 | hT1) | hG1) | hV1
    · rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB1 with ⟨p₁, -, rfl⟩; rcases hB2 with ⟨p₂, -, hEq⟩
        exact Set.disjoint_left.mp (hCB_pw hne) (hCsc_sub_B3 β₁ ⟨p₁, rfl⟩) (hEq ▸ hCsc_sub_B3 β₂ ⟨p₂, rfl⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hB1 hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩; rcases hB1 with ⟨p₁, -, rfl⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) hk₂
          (mem_iUnion.mpr ⟨β₁, hCsc_sub_B3 β₁ ⟨p₁, rfl⟩⟩)
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inl (Or.inl hB1)))
    · rcases mem_iUnion.mp hT1 with ⟨k₁, hk₁⟩
      rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₂ (by rw [hj_hit]; exact hne)) hB2 hk₁
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (htubeOf_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) hk₁ hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_disj_tube_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂).symm) hk₂ hk₁
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, hk₁⟩))))
    · rcases mem_iUnion.mp hG1 with ⟨k₁, hk₁⟩
      rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB2 with ⟨p₂, -, rfl⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) hk₁
          (mem_iUnion.mpr ⟨β₂, hCsc_sub_B3 β₂ ⟨p₂, rfl⟩⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_disj_tube_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) hk₁ hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) hk₁ hk₂
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, hk₁⟩)))
    · rcases mem_iUnion.mp hV1 with ⟨k₁, hk₁⟩
      exact Set.disjoint_left.mp (hVs_disj_other _ _ β₂ (by rw [hj_hit]; exact hne)) hk₁ ((OutB β₂).hbody hy2)
  have hBody_disj_openA (β : B) : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) Z_openCapsA := by
    rw [Set.disjoint_left]; intro y hy ho
    rcases (OutB β).hbody hy with ((⟨p, -, rfl⟩ | hT) | hG) | hV
    · exact Set.disjoint_left.mp (hCB_disj_capsA β) (hCsc_sub_B3 β ⟨p, rfl⟩) (hZopen_sub_caps ho)
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩
      exact ((HData _).hTube_sub _ hk).2 (Or.inr (hZopen_sub_caps ho))
    · rcases mem_iUnion.mp hG with ⟨k, hk⟩
      rcases (HData _).hGtgt_capsA_out _ hk with hTe | hCA
      · exact Set.disjoint_left.mp (hT_body_disj_open _) hTe ho
      · exact hCA (hZopen_sub_caps ho)
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩
      exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inr (hZopen_sub_caps ho)))))
  have hNonBdy_open (β : B) (p : StandardHandle) (hnb : (ScB β).C_sc.disc.framing p ∉ Set.range (b_B β).map) :
      (p.1 : Euc2) ∈ OpenD2 := by
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) fun h1 => ?_)
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact hnb ⟨pa, ((ScB β).C_sc.disc.agrees_boundary pa).symm⟩
  have hHit_witness (β : B) (k : Fin (m_β β)) :
      (Set.range (C_B3 β).disc.framing ∩ O_SB (h_cap β k)).Nonempty :=
    ⟨(C_B3 β).disc.core (x_cap β k), (C_B3 β).disc.range_core_subset ⟨_, rfl⟩,
      hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap β k))⟩
  have hHandleInt_sub_open : handleInterior ⊆ {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun _ hp => hp.1
  refine ⟨G_out, hBody_pw_out, ?_, ?_, ?_, ?_, hBody_disj_openA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β y hy
    rcases (OutB β).hbody hy with ((⟨p, -, rfl⟩ | hT) | hG) | hV
    · exact Or.inl (hCsc_sub_B3 β ⟨p, rfl⟩)
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_witness β k, hOSB_sub_W _ ((HData _).hTube_sub _ hk).1.1⟩)
    · rcases mem_iUnion.mp hG with ⟨k, hk⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_witness β k, ((HData _).hGtgt_sub_W _ hk).1⟩)
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_witness β k, hOSB_sub_W _ (hVs_sub_U _ _ hk).1⟩)
  · intro β y hy
    have hc := (OutB β).hcaps hy
    split_ifs at hc with hm0
    · exact Or.inl (hCsc_open_sub_B3 β (image_mono hHandleInt_sub_open hc))
    · rcases mem_iUnion.mp hc with ⟨k, hk⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_witness β k, (HData _).hGtgt_caps _ hk⟩)
  · intro β y hy
    have ho := (OutB β).hopenCaps hy
    split_ifs at ho with hm0
    · exact Or.inl (hCsc_open_sub_B3 β (image_mono hHandleInt_sub_open ho))
    · rcases mem_iUnion.mp ho with ⟨k, hk⟩
      exact Or.inr (hT_open_sub _ ((HData _).hGtgt_openCaps _ hk))
  · intro β₁ β₂
    by_cases heq : β₁ = β₂
    · subst heq; exact step1_grope_openCaps_disj_body (G_out β₁)
    · rw [Set.disjoint_left]; intro y hyO hyB
      have ho := (OutB β₁).hopenCaps hyO
      split_ifs at ho with hm0
      · have hyBase : y ∈ Base β₁ := by
          rcases ho with ⟨p, -, rfl⟩
          exact ⟨p, fun k => absurd k.isLt (by omega), rfl⟩
        rcases (OutB β₂).hbody hyB with ((⟨p₂, -, rfl⟩ | hT2) | hG2) | hV2
        · rcases hyBase with ⟨p₁, -, hEq⟩
          exact Set.disjoint_left.mp (hCB_pw heq) (hCsc_sub_B3 β₁ ⟨p₁, rfl⟩) (hEq ▸ hCsc_sub_B3 β₂ ⟨p₂, rfl⟩)
        · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
          exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₁ (by rw [hj_hit]; exact Ne.symm heq)) hyBase hk₂
        · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩; rcases hyBase with ⟨p₁, -, rfl⟩
          exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) hk₂ (mem_iUnion.mpr ⟨β₁, hCsc_sub_B3 β₁ ⟨p₁, rfl⟩⟩)
        · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
          exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact Ne.symm heq)) hk₂
            (Or.inl (Or.inl (Or.inl hyBase)))
      · rcases mem_iUnion.mp ho with ⟨k, hk⟩
        exact Set.disjoint_left.mp (hBody_disj_openA β₂) hyB (hT_open_sub _ ((HData _).hGtgt_openCaps _ hk))
  · intro β h; rw [Set.disjoint_left]; intro y hy hC
    have hZC : y ∈ Z_core := mem_iUnion.mpr ⟨h, hC⟩
    rcases (OutB β).hbody hy with ((hB | hT) | hG) | hV
    · exact Set.disjoint_left.mp (ScB β).hclear hB hZC
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩
      exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl hZC))))
    · rcases mem_iUnion.mp hG with ⟨k, hk⟩
      exact ((HData _).hGtgt_sub_W _ hk).2 (Or.inl (Or.inl (Or.inl hZC)))
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩
      exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hZC)))))))
  · intro β h; rw [Set.disjoint_left]; intro y ⟨hy, hnb⟩ hBa
    have hZB : y ∈ Z_basis := mem_iUnion.mpr ⟨h, hBa⟩
    rcases (OutB β).hbody hy with ((⟨p, -, rfl⟩ | hT) | hG) | hV
    · exact Set.disjoint_left.mp (ThinB β).hdisj_open
        ((ScB β).hopen.trans (PrepB β).hopen ⟨p, hNonBdy_open β p hnb, rfl⟩) hZB
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩
      exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inr hZB))
    · rcases mem_iUnion.mp hG with ⟨k, hk⟩
      exact ((HData _).hGtgt_sub_W _ hk).2 (Or.inr hZB)
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩
      exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hZB)))))
  · intro β; rw [Set.disjoint_left]; intro y ⟨hy, hnb⟩ hZS
    rcases (OutB β).hbody hy with ((⟨p, -, rfl⟩ | hT) | hG) | hV
    · exact Set.disjoint_left.mp (hCB_open_disj_Z β) (hCsc_open_sub_B3 β ⟨p, hNonBdy_open β p hnb, rfl⟩) hZS
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩
      rcases hZS with hZ | hS
      · exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inr hZ))))
      · exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inr hS)))
    · rcases mem_iUnion.mp hG with ⟨k, hk⟩
      rcases hZS with hZ | hS
      · exact ((HData _).hGtgt_sub_W _ hk).2 (Or.inl (Or.inl (Or.inr hZ)))
      · exact ((HData _).hGtgt_sub_W _ hk).2 (Or.inl (Or.inr hS))
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩
      rcases hZS with hZ | hS
      · exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hZ)))))))
      · exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))))
  · intro β h; rw [Set.disjoint_left]; intro y hy hC
    have hc := (OutB β).hcaps hy
    split_ifs at hc with hm0
    · rcases hc with ⟨p, -, rfl⟩
      exact Set.disjoint_left.mp (ScB β).hclear ⟨p, fun k => absurd k.isLt (by omega), rfl⟩ (mem_iUnion.mpr ⟨h, hC⟩)
    · rcases mem_iUnion.mp hc with ⟨k, hk⟩
      have hTcap := (HData _).hGtgt_caps _ hk
      rcases step1_grope_caps_sub_open_union_children (T_ext (h_cap β k)) hTcap with (ho | hA) | hB
      · exact Set.disjoint_left.mp (hZcapsA_disj_SB h) (hZopen_sub_caps (hT_open_sub _ ho))
          ((S_B h).toThickened.coreSurface_subset hC)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hT_disj_SB _ h)
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))) ((S_B h).toThickened.coreSurface_subset hC)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hT_disj_SB _ h)
          (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)) ((S_B h).toThickened.coreSurface_subset hC)
  · intro β h; rw [Set.disjoint_left]; intro y hy hBa
    have hc := (OutB β).hcaps hy
    split_ifs at hc with hm0
    · exact Set.disjoint_left.mp (ThinB β).hdisj_open
        (((ScB β).hopen.trans (PrepB β).hopen) (image_mono hHandleInt_sub_open hc)) (mem_iUnion.mpr ⟨h, hBa⟩)
    · rcases mem_iUnion.mp hc with ⟨k, hk⟩
      have hTcap := (HData _).hGtgt_caps _ hk
      rcases step1_grope_caps_sub_open_union_children (T_ext (h_cap β k)) hTcap with (ho | hA) | hB
      · exact Set.disjoint_left.mp (hZcapsA_disj_SB h) (hZopen_sub_caps (hT_open_sub _ ho)) (hBasis_sub_th h hBa)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hT_disj_SB _ h)
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))) (hBasis_sub_th h hBa)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hT_disj_SB _ h)
          (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)) (hBasis_sub_th h hBa)
  · intro β h
    let K_0 : Set M := (C_B3 β).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_in β}
    let K_all : Set M := K_0 ∪ Tubes_β β ∪ Gtgt_β β ∪
      ⋃ k : Fin (m_β β), closure ((SeamN (h_cap β k)).V_s (j_of β k))
    have hKall_cl : IsClosed K_all :=
      ((((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        (C_B3 β).disc.framing.continuous).isClosed.union
        (isClosed_iUnion_of_finite fun k => (htubeOf_cpt _ _).isClosed)).union
        (isClosed_iUnion_of_finite fun k => (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed)).union
        (isClosed_iUnion_of_finite fun k => isClosed_closure)
    have hEq : (SmoothModelGrope4D.bodyCarrier (G_out β) ∩ (S_B h).toThickened.thickening) \
          Set.range (b_B β).map =
        SmoothModelGrope4D.bodyCarrier (G_out β) ∩ (S_B h).toThickened.thickening ∩ K_all := by
      ext y; constructor
      · rintro ⟨⟨hyG, hySB⟩, hnb⟩
        refine ⟨⟨hyG, hySB⟩, ?_⟩
        rcases (OutB β).hbody hyG with ((⟨p, -, rfl⟩ | hT) | hG) | hV
        · rcases hCsc_open_sub_B3 β ⟨p, hNonBdy_open β p hnb, rfl⟩ with ⟨q, hqO, hqEq⟩
          by_cases hle : ‖(q.1 : Euc2)‖ ≤ r_in β
          · exact Or.inl (Or.inl (Or.inl ⟨q, hle, hqEq⟩))
          · exact False.elim (Set.disjoint_left.mp (hCB_col_disj_SB β h)
              ⟨q, ⟨(not_le.mp hle).le, mem_ball_zero_iff.mp hqO⟩, hqEq⟩ hySB)
        · exact Or.inl (Or.inl (Or.inr hT))
        · exact Or.inl (Or.inr hG)
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          exact Or.inr (mem_iUnion.mpr ⟨k, subset_closure hk⟩)
      · rintro ⟨⟨hyG, hySB⟩, hyK⟩
        refine ⟨⟨hyG, hySB⟩, fun hb => ?_⟩
        have hbZ : y ∈ Z_forb := hCB_bdy_sub_Zforb β hb
        rcases hyK with ((⟨q, hq_le, rfl⟩ | hT) | hG) | hV
        · rcases hb with ⟨pa, hpa⟩
          rw [← (C_B3 β).disc.agrees_boundary pa] at hpa
          have hqp := hCB_inj β hpa
          have hq_le' : ‖(q.1 : Euc2)‖ ≤ r_in β := hq_le
          have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
          rw [congrArg Prod.fst hqp] at h1; linarith only [h1, hq_le', hrin1 β]
        · rcases mem_iUnion.mp hT with ⟨k, hk⟩
          exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inr hbZ))))
        · rcases mem_iUnion.mp hG with ⟨k, hk⟩
          exact ((HData _).hGtgt_sub_W _ hk).2 (Or.inl (Or.inl (Or.inr hbZ)))
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          exact ((SeamN _).hclosure_sub _ hk).2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hbZ)))))))
    rw [hEq]
    exact ((SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed.inter
      (S_B h).toThickened.isCompact_thickening.isClosed).inter hKall_cl

end Poincare4DModern.Core
