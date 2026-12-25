import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_02A_CoreAvoidKeptGA4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A1B1:
# `thinNormal`-Preserving Local BKKPR Lemmas 17.4 & 17.5
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1B1_ThinLocalL174And1754D`)

Upgrades our local zero-hop engines `02A` (Lemma 17.4) and `02B` (Lemma 17.5) by replacing
`step1_prepare_exterior_family` (`subGrope` on `G_A`) with compiled
`Close3A_02A.close3A_exterior_TMinus_with_thinNormal_kept_GA` (`thinNormal` on `G_A`), while
preserving BOTH:
- **`Close3AStageThinOf`** on every A-side AND B-side Stage-2 child surface (preserving `genus`,
  `coreSurface`, and exact `torusNormalScale ρ` scaling of every Stage-2 torus handle!), AND
- the exact `extBasisModel4D` outer collar standardization `hA_col` / `hB_col` (zero need to ever
  re-standardize collars across multi-pass height raising!).

Exports:
1. **`SmoothModelAsymGrope4D.p1bStep3A_swapAB`**: exact `A ↔ B` side swap preserving
   `bodyCarrier`, swapping `capsACarrier ↔ capsBCarrier`, and swapping `extBasisModel4D false ↔ true`
   verbatim via `SmoothModelSurfaceStage4D.p1bStep3A_swapAB`.
2. **`p1bStep3_uniEng_thin_local_l17_4`**: local zero-hop BKKPR Lemma 17.4 preserving
   `G'.stage = G.stage`, `Close3AStageThinOf` on all `childA j` and `childB j`, and `hA_col`/`hB_col`.
3. **`p1bStep3_uniEng_thin_local_l17_5`**: local zero-hop BKKPR Lemma 17.5 preserving
   `G'.stage = G.stage`, `Close3AStageThinOf` on all `childA j` and `childB j`, and `hA_col`/`hB_col`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section ThinLocalL174And175

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — `SmoothModelAsymGrope4D.p1bStep3A_swapAB` & Shared Geometric Helpers -/

/-- Exact `A ↔ B` swap on `SmoothModelAsymGrope4D` using `SmoothModelSurfaceStage4D.p1bStep3A_swapAB`
(preserving `bodyCarrier` and swapping `extBasisModel4D false ↔ true` verbatim). -/
def SmoothModelAsymGrope4D.p1bStep3A_swapAB
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) : SmoothModelAsymGrope4D b.p1bStep3A_negV c a where
  stage := G.stage.p1bStep3A_swapAB
  childA := G.childB
  childB := G.childA
  childA_inter_stage := G.childB_inter_stage
  childB_inter_stage := G.childA_inter_stage
  child_body_pw := fun x y hne => by
    rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
    · exact @G.child_body_pw (Sum.inr j₁) (Sum.inr j₂) (fun h => hne (by cases h; rfl))
    · exact @G.child_body_pw (Sum.inr j₁) (Sum.inl j₂) (by simp)
    · exact @G.child_body_pw (Sum.inl j₁) (Sum.inr j₂) (by simp)
    · exact @G.child_body_pw (Sum.inl j₁) (Sum.inl j₂) (fun h => hne (by cases h; rfl))
  child_openCaps_disj_body := fun x => by
    have hsub : G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ⊆
        G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) := by
      rintro y ((hy | hy) | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rcases x with j | j
    · exact (G.child_openCaps_disj_body (Sum.inr j)).mono_right hsub
    · exact (G.child_openCaps_disj_body (Sum.inl j)).mono_right hsub

lemma SmoothModelAsymGrope4D.p1bStep3A_swapAB_bodyCarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) :
    G.p1bStep3A_swapAB.bodyCarrier = G.bodyCarrier := by
  unfold SmoothModelAsymGrope4D.bodyCarrier SmoothModelAsymGrope4D.p1bStep3A_swapAB
  ext p; simp only [mem_union]; tauto

lemma SmoothModelAsymGrope4D.p1bStep3A_swapAB_capsA
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) :
    G.p1bStep3A_swapAB.capsACarrier = G.capsBCarrier := rfl

lemma SmoothModelAsymGrope4D.p1bStep3A_swapAB_capsB
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) :
    G.p1bStep3A_swapAB.capsBCarrier = G.capsACarrier := rfl

lemma SmoothModelAsymGrope4D.p1bStep3A_swapAB_openCapsA
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) :
    G.p1bStep3A_swapAB.openCapsACarrier = G.openCapsBCarrier := rfl

lemma SmoothModelAsymGrope4D.p1bStep3A_swapAB_openCapsB
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    (G : SmoothModelAsymGrope4D b a c) :
    G.p1bStep3A_swapAB.openCapsBCarrier = G.openCapsACarrier := rfl

/-- Stage-equality cast for `childA` of an asymmetric grope. -/
def SmoothModelAsymGrope4D.castChildA {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G : SmoothModelAsymGrope4D b a c} {S₀ : SmoothModelSurfaceStage4D b}
    (hSt : G.stage = S₀) (j : Fin S₀.toThickened.genus) :
    SmoothModelGrope4D (S₀.toThickened.basisA j) a := by
  cases hSt; exact G.childA j

/-- Stage-equality cast for `childB` of an asymmetric grope. -/
def SmoothModelAsymGrope4D.castChildB {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G : SmoothModelAsymGrope4D b a c} {S₀ : SmoothModelSurfaceStage4D b}
    (hSt : G.stage = S₀) (j : Fin S₀.toThickened.genus) :
    SmoothModelGrope4D (S₀.toThickened.basisB j) c := by
  cases hSt; exact G.childB j

private lemma u04B1_cap_range_sub {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

private lemma u04B1_torus_sub_thickening {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
  intro y hy; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)

private lemma u04B1_torInt_sub_torus {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4DInt ⊆ S.torusMap l '' modelPuncturedTorus4D := by
  rintro _ ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩, rfl⟩
  exact ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩, rfl⟩

private lemma u04B1_torCore_sub_torus {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorusCore ⊆ S.torusMap l '' modelPuncturedTorus4D := by
  rintro _ ⟨w, ⟨⟨θ, φ⟩, hpt, rfl⟩, rfl⟩
  exact ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpt, trivial⟩, rfl⟩, rfl⟩

private lemma u04B1_torCore_sub_coreSurface {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorusCore ⊆ S.toThickened.coreSurface := by
  intro y hy; rw [S.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)

private lemma u04B1_isCompact_collarBand :
    IsCompact {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have hcl : IsClosed {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
    hz.2.1, hz.2.2]

private lemma u04B1_height_ge2_caps_disj_stage {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (H : SmoothModelGrope4D b (d + 2)) :
    Disjoint (SmoothModelGrope4D.capsCarrier H) H.stage.toThickened.thickening := by
  rw [Set.disjoint_left]
  intro y hyC hyS
  rcases hyC with hA | hB
  · rcases mem_iUnion.mp hA with ⟨l, hl⟩
    rcases l17_5_grope_caps_sub_open_union_body (H.childA l) hl with hO | hBo
    · exact Set.disjoint_left.mp (H.child_openCaps_disj_body (Sum.inl l)) hO
        (Or.inl (Or.inl hyS))
    · exact Set.disjoint_left.mp (step1_grope_caps_disj_outerBdy (H.childA l)) hl
        (H.childA_inter_stage l ▸ ⟨hBo, hyS⟩)
  · rcases mem_iUnion.mp hB with ⟨l, hl⟩
    rcases l17_5_grope_caps_sub_open_union_body (H.childB l) hl with hO | hBo
    · exact Set.disjoint_left.mp (H.child_openCaps_disj_body (Sum.inr l)) hO
        (Or.inl (Or.inl hyS))
    · exact Set.disjoint_left.mp (step1_grope_caps_disj_outerBdy (H.childB l)) hl
        (H.childB_inter_stage l ▸ ⟨hBo, hyS⟩)

/-- Local helper: normal-thins a single Stage-2 height-1 child `G_B` avoiding closed `A_cl`,
preserving `Close3AStageThinOf` AND the `extBasisModel4D` outer collar standardization `hSB_col`! -/
private theorem u04B1_thin_childB {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_B : SmoothModelGrope4D (S.toThickened.basisB j) 1)
    {δ_B Λ_B : ℝ} (hδB0 : 0 < δ_B) (hδB8 : δ_B ≤ 1 / 8)
    (hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_B.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p))))
    {A_cl Z_stage Z_Gk O_h U_open : Set M}
    (hAcl_cl : IsClosed A_cl) (hZstage_cl : IsClosed Z_stage) (hZGk_cl : IsClosed Z_Gk)
    (hOh_open : IsOpen O_h) (hOh_K : Disjoint O_h K)
    (hOh_sub_U : O_h ⊆ U_open) (hSB_sub_Oh : G_B.stage.toThickened.thickening ⊆ O_h)
    (hGB_caps_U : SmoothModelGrope4D.capsCarrier G_B ⊆ U_open)
    (hA_disj_core : Disjoint G_B.stage.toThickened.coreSurface A_cl)
    (hA_disj_bdy : Disjoint (Set.range (S.toThickened.basisB j).map) A_cl)
    (hA_disj_basis : Disjoint A_cl (step1_surfaceBasisCoreSet G_B.stage))
    (hA_disj_Ccore : ∀ (l : Fin G_B.stage.toThickened.genus) (side : Bool),
      Disjoint (Set.range (if side then (G_B.childB l).disc.core else (G_B.childA l).disc.core)) A_cl)
    (hTor_disj_stage : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_stage)
    (hTor_disj_Gk : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_Gk) :
    ∃ (δ_B_new ρ_B : ℝ) (G_thin : SmoothModelGrope4D (S.toThickened.basisB j) 1),
      0 < δ_B_new ∧ δ_B_new ≤ δ_B / 4 ∧ 0 < ρ_B ∧ ρ_B ≤ 1 / 2 ∧
      Close3AStageThinOf G_B.stage G_thin.stage ρ_B ∧
      (∀ p : StandardHandle, 1 - δ_B_new / 4 ≤ ‖(p.1 : Euc2)‖ →
        G_thin.stage.baseMap (handleToEuc4 p) =
          S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier G_thin ⊆ G_B.stage.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_thin) A_cl ∧
      Disjoint (SmoothModelGrope4D.capsCarrier G_thin) A_cl ∧
      SmoothModelGrope4D.capsCarrier G_thin ⊆ U_open ∧
      SmoothModelGrope4D.openCapsCarrier G_thin ⊆
        SmoothModelGrope4D.capsCarrier G_B ∪ (O_h \ (Z_stage ∪ Z_Gk)) := by
  classical
  let S_B := G_B.stage
  obtain ⟨δ_raw, ρ_max, hδr0, hδr8, hρmax0, hρmax_half, hThinProp⟩ :=
    step1_thinNormal_disj_closed S_B A_cl hAcl_cl hA_disj_core hA_disj_bdy
  let δ_B_new : ℝ := min δ_raw (δ_B / 4)
  have hδBn0 : 0 < δ_B_new := lt_min hδr0 (by positivity)
  have hδBn_raw : δ_B_new ≤ δ_raw := min_le_left _ _
  have hδBn_4 : δ_B_new ≤ δ_B / 4 := min_le_right _ _
  have hδBn8 : δ_B_new ≤ 1 / 8 := hδBn_raw.trans hδr8
  let ρ_B : ℝ := ρ_max
  have hρB0 : 0 < ρ_B := hρmax0
  have hρB_half : ρ_B ≤ 1 / 2 := hρmax_half
  have hρ_lt1 : ρ_B < 1 := by linarith only [hρB_half]
  obtain ⟨hSraw_disj_A, h2ρ_disj_A⟩ := hThinProp ρ_B hρB0 le_rfl
  let S_thin : SmoothModelSurfaceStage4D (S.toThickened.basisB j) :=
    S_B.thinNormal ρ_B hρB0 hρ_lt1.le
      (step1_collarFixedThinScalar δ_B_new ρ_B) (contDiff_step1_collarFixedThinScalar δ_B_new ρ_B)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).1)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).2)
      (step1_collarFixedThinScalar_bdy hδBn0 (by linarith only [hδBn8]))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδBn0 hδBn8)
  have hSthin_sub_Sraw : S_thin.toThickened.thickening ⊆
      (S_B.thinNormal ρ_B hρB0 hρ_lt1.le
        (step1_collarFixedThinScalar δ_raw ρ_B) (contDiff_step1_collarFixedThinScalar δ_raw ρ_B)
        (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).1)
        (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).2)
        (step1_collarFixedThinScalar_bdy hδr0 (by linarith only [hδr8]))
        (step1_collarFixedThinScalar_seam S_B.genus_pos hδr0 hδr8)).toThickened.thickening :=
    close3A_thinNormal_mono_delta S_B hδBn0 hδBn_raw hδr8 hρB0 hρ_lt1.le
  have hSthin_disj_A : Disjoint S_thin.toThickened.thickening A_cl :=
    hSraw_disj_A.mono_left hSthin_sub_Sraw
  have hSthin_sub : S_thin.toThickened.thickening ⊆ S_B.toThickened.thickening :=
    S_B.thinNormal_thickening_subset ρ_B hρB0 hρ_lt1.le _ _ _ _ _ _
  have hSthin_col : ∀ p : StandardHandle, 1 - δ_B_new / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_thin.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p))) := by
    intro p hp
    have h1 : step1_collarFixedThinScalar δ_B_new ρ_B p.1.1 = 1 :=
      step1_collarFixedThinScalar_eq_one hδBn0 (by linarith) (by linarith)
    change S_B.baseMap (baseNormalScale4D (step1_collarFixedThinScalar δ_B_new ρ_B) (handleToEuc4 p)) = _
    have hb : baseNormalScale4D (step1_collarFixedThinScalar δ_B_new ρ_B) (handleToEuc4 p) = handleToEuc4 p := by
      unfold baseNormalScale4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1, one_smul]
    rw [hb]; exact hSB_col p (by linarith)
  let V_clear : Set M := O_h \ (Z_stage ∪ Z_Gk)
  have hVc_open : IsOpen V_clear := hOh_open.sdiff (hZstage_cl.union hZGk_cl)
  have hTor_sub_Vc (l : Fin S_B.toThickened.genus) : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear := by
    intro y hy
    refine ⟨hSB_sub_Oh (u04B1_torus_sub_thickening S_B l hy), ?_⟩
    rintro (hSt | hGk)
    · exact Set.disjoint_left.mp (hTor_disj_stage l) hy hSt
    · exact Set.disjoint_left.mp (hTor_disj_Gk l) hy hGk
  have hExt_ex : ∀ (l : Fin S_B.toThickened.genus) (side : Bool),
      ∃ C_ext : SmoothCap4D (if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l),
        Set.range C_ext.disc.framing ⊆
          (if side then Set.range (G_B.childB l).disc.framing else Set.range (G_B.childA l).disc.framing) ∪ V_clear ∧
        Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
        Disjoint (Set.range C_ext.disc.framing) A_cl := by
    intro l side
    let C_old : SmoothCap4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l) :=
      match side with | false => G_B.childA l | true => G_B.childB l
    have hCold_disj : Disjoint (C_old.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S_B.toThickened.thickening := by
      cases side
      · exact (G_B.child_openCaps_disj_body (Sum.inl l)).mono_right (subset_union_left.trans subset_union_left)
      · exact (G_B.child_openCaps_disj_body (Sum.inr l)).mono_right (subset_union_left.trans subset_union_left)
    obtain ⟨C_ext, hRng, hOpen, hDisjA⟩ :=
      step1_extendCap_to_thinNormal S_B l side hδBn0 hδBn8 hρB0 hρB_half C_old hCold_disj
        A_cl hAcl_cl (by have h := hA_disj_Ccore l side; cases side <;> exact h) (h2ρ_disj_A l)
        (hA_disj_basis.symm.mono_left (step1_thinCollarCore_subset_surfaceBasisCoreSet S_B l side hρB0 hρ_lt1.le))
        V_clear hVc_open (hTor_sub_Vc l) (hOh_K.mono_left sdiff_subset)
    refine ⟨C_ext, fun y hy => ?_, hOpen, hDisjA⟩
    rcases hRng hy with (hC | hCol) | hV
    · left; cases side <;> exact hC
    · right
      rcases hCol with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hTor_sub_Vc l ⟨_, thinCollarModel4D_mem_torus hρB0 hρ_lt1 side hz.1 hz.2.1 hz.2.2, rfl⟩
    · exact Or.inr hV
  choose C_ext hCext_rng hCext_open hCext_A using hExt_ex
  let G_thin : SmoothModelGrope4D (S.toThickened.basisB j) 1 :=
    { stage := S_thin
      childA := fun l => C_ext l false
      childB := fun l => C_ext l true
      childA_inter_stage := fun l => Set.inter_eq_left.mpr (S_thin.toThickened.basisA_subset l)
      childB_inter_stage := fun l => Set.inter_eq_left.mpr (S_thin.toThickened.basisB_subset l)
      child_body_pw := S_thin.toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hBeq : S_thin.toThickened.thickening ∪
            (⋃ l : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisA l).map) ∪
            (⋃ l : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisB l).map) =
            S_thin.toThickened.thickening :=
          Subset.antisymm (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => S_thin.toThickened.basisA_subset l))
            (iUnion_subset fun l => S_thin.toThickened.basisB_subset l))
            (subset_union_left.trans subset_union_left)
        change Disjoint _ (S_thin.toThickened.thickening ∪
          (⋃ l : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisA l).map) ∪
          (⋃ l : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisB l).map))
        rw [hBeq]
        cases x with
        | inl l => exact hCext_open l false
        | inr l => exact hCext_open l true }
  have hBody_eq : SmoothModelGrope4D.bodyCarrier G_thin = S_thin.toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening G_thin
  have hCaps_sub : SmoothModelGrope4D.capsCarrier G_thin ⊆ SmoothModelGrope4D.capsCarrier G_B ∪ V_clear := by
    refine union_subset (iUnion_subset fun l => (hCext_rng l false).trans ?_)
      (iUnion_subset fun l => (hCext_rng l true).trans ?_)
    · exact union_subset_union_left _ ((subset_iUnion (fun l' => Set.range (G_B.childA l').disc.framing) l).trans subset_union_left)
    · exact union_subset_union_left _ ((subset_iUnion (fun l' => Set.range (G_B.childB l').disc.framing) l).trans subset_union_right)
  refine ⟨δ_B_new, ρ_B, G_thin, hδBn0, hδBn_4, hρB0, hρB_half,
    Close3AStageThinOf.of_thinNormal S_B hρB0 hρ_lt1.le
      (contDiff_step1_collarFixedThinScalar δ_B_new ρ_B)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).1)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).2)
      (step1_collarFixedThinScalar_bdy hδBn0 (by linarith only [hδBn8]))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδBn0 hδBn8),
    hSthin_col, hBody_eq.symm ▸ hSthin_sub, hBody_eq.symm ▸ hSthin_disj_A,
    Disjoint.union_left (disjoint_iUnion_left.mpr fun l => hCext_A l false)
      (disjoint_iUnion_left.mpr fun l => hCext_A l true),
    hCaps_sub.trans (union_subset hGB_caps_U (sdiff_subset.trans hOh_sub_U)),
    (step1_grope_openCaps_sub_caps G_thin).trans hCaps_sub⟩

/-! ## Section 2 — Shared `thinNormal`-Preserving Exterior Dual Factory on `Fin g` -/

set_option maxHeartbeats 2400000 in
/-- Runs `Close3A_02A.close3A_exterior_TMinus_with_thinNormal_kept_GA` simultaneously across ALL
handles `j : Fin G.stage.toThickened.genus` inside pairwise-disjoint open neighborhoods `(V_amb j, V_thin j)`
in `U_open`, returning `(G_kept j, T_ext j, D_ext j)` with `Close3AStageThinOf`, preserved `hA_col`,
and ALL pairwise disjointness properties needed by BOTH `l17_4` and `l17_5`! -/
private theorem u04B1_prepare_exterior_thinNormal
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b (a + 1) 1)
    {δ_A Λ_A δ_B Λ_B : Fin G.stage.toThickened.genus → ℝ}
    (hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2)
    (hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2)
    (hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childA j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childB j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open) :
    let g := G.stage.toThickened.genus
    let α := gropeShiftBound (a + 1)
    let ρ := Real.sin α / 8
    ∃ (ε_ext δ_B' : Fin g → ℝ) (b_ext : Fin g → FramedDiskBoundary M K)
      (δ_A_new ρ_A : Fin g → ℝ)
      (G_kept : ∀ j : Fin g, SmoothModelGrope4D (G.stage.toThickened.basisA j) (a + 1))
      (T_ext : ∀ j : Fin g, SmoothModelGrope4D (b_ext j) (a + 1))
      (D_ext : ∀ j : Fin g, SmoothCap4D (b_ext j)),
      (∀ j, 0 < ε_ext j ∧ ε_ext j ≤ 1 / 8 ∧ 0 < δ_B' j ∧ δ_B' j ≤ δ_B j / 4 ∧
        ε_ext j / Λ_B j ≤ δ_B' j / 2 ∧ 0 < δ_A_new j ∧ δ_A_new j ≤ δ_A j / 4 ∧
        0 < ρ_A j ∧ ρ_A j ≤ 1 / 2) ∧
      (∀ j, Close3AStageThinOf (G.childA j).stage (G_kept j).stage (ρ_A j)) ∧
      (∀ j (p : StandardHandle), 1 - δ_A_new j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (G_kept j).stage.baseMap (handleToEuc4 p) =
          G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))) ∧
      (∀ j, SmoothModelGrope4D.bodyCarrier (G_kept j) ⊆ U_open) ∧
      (∀ j, SmoothModelGrope4D.openCapsCarrier (G_kept j) ⊆ U_open) ∧
      (∀ j, SmoothModelGrope4D.bodyCarrier (G_kept j) ∩ G.stage.toThickened.thickening =
        Set.range (G.stage.toThickened.basisA j).map) ∧
      (Pairwise fun j₁ j₂ : Fin g =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept j₁)) (SmoothModelGrope4D.bodyCarrier (G_kept j₂))) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept j₁))
        (G.childB j₂).stage.toThickened.thickening) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_kept j₁))
        (SmoothModelGrope4D.bodyCarrier (G_kept j₂))) ∧
      (∀ j : Fin g, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_kept j)) G.stage.toThickened.thickening) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.capsCarrier (G_kept j₁))
        (G.childB j₂).stage.toThickened.thickening) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.capsCarrier (G_kept j₁))
        (SmoothModelGrope4D.bodyCarrier (T_ext j₂) ∪ Set.range (D_ext j₂).disc.framing)) ∧
      (∀ j : Fin g, Disjoint G.openCapsACarrier (SmoothModelGrope4D.bodyCarrier (G_kept j))) ∧
      (∀ j : Fin g, Disjoint G.openCapsBCarrier (SmoothModelGrope4D.bodyCarrier (G_kept j))) ∧
      (∀ j : Fin g, Disjoint G.capsACarrier G.capsBCarrier →
        Disjoint (SmoothModelGrope4D.capsCarrier (G_kept j)) G.capsBCarrier) ∧
      (∀ j, SmoothModelGrope4D.bodyCarrier (T_ext j) ⊆ U_open ∧
        SmoothModelGrope4D.capsCarrier (T_ext j) ⊆ SmoothModelGrope4D.capsCarrier (G.childA j) ∧
        SmoothModelGrope4D.openCapsCarrier (T_ext j) ⊆ SmoothModelGrope4D.openCapsCarrier (G.childA j)) ∧
      (Pairwise fun j₁ j₂ : Fin g =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j₁)) (SmoothModelGrope4D.bodyCarrier (T_ext j₂))) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j₁))
        (SmoothModelGrope4D.bodyCarrier (G_kept j₂))) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.openCapsCarrier (T_ext j₁))
        (SmoothModelGrope4D.bodyCarrier (G_kept j₂))) ∧
      (∀ j : Fin g, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j)) G.stage.toThickened.thickening) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j₁))
        (G.childB j₂).stage.toThickened.thickening) ∧
      (∀ j : Fin g, SmoothModelGrope4D.bodyCarrier (T_ext j) ∩ Set.range (D_ext j).disc.framing =
        Set.range (b_ext j).map) ∧
      (∀ j₁ j₂ : Fin g, j₁ ≠ j₂ →
        Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j₁)) (Set.range (D_ext j₂).disc.framing)) ∧
      (∀ j : Fin g, Set.InjOn (D_ext j).disc.framing Set.univ ∧
        Set.range (D_ext j).disc.framing ⊆ U_open) ∧
      (Pairwise fun j₁ j₂ : Fin g =>
        Disjoint (Set.range (D_ext j₁).disc.framing) (Set.range (D_ext j₂).disc.framing)) ∧
      (∀ j₁ j₂ : Fin g, Disjoint (Set.range (D_ext j₁).disc.framing)
        (SmoothModelGrope4D.bodyCarrier (G_kept j₂))) ∧
      (∀ j : Fin g, Disjoint (Set.range (D_ext j).disc.framing) G.stage.toThickened.thickening) ∧
      (∀ j₁ j₂ : Fin g, j₁ ≠ j₂ →
        Disjoint (Set.range (D_ext j₁).disc.framing) (G.childB j₂).stage.toThickened.thickening) ∧
      (∀ j (l : Fin (G.childB j).stage.toThickened.genus),
        Disjoint (Set.range (D_ext j).disc.framing) ((G.childB j).stage.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ j : Fin g, Disjoint (Set.range (D_ext j).disc.framing) (G.capsACarrier ∪ G.capsBCarrier)) ∧
      (∀ j : Fin g, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext j))
        (G.openCapsACarrier ∪ G.openCapsBCarrier)) ∧
      (∀ j (p : StandardHandle),
        (D_ext j).disc.framing p = G.stage.torusMap j
          (extLinkingAnnulus4D (ε_ext j) α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ j (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
        let u_h := extMeridHitPt (ε_ext j) (Λ_B j) ρ s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
        1 - δ_B' j < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        (D_ext j).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          (G.childB j).stage.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ (G.childB j).stage.toThickened.coreSurface →
          (D_ext j).disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = (G.childB j).stage.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => G.stage.torusMap j (extLinkingAnnulus4D (ε_ext j) α ρ
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => (G.childB j).stage.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
  classical
  let g := G.stage.toThickened.genus
  let α := gropeShiftBound (a + 1)
  let ρ := Real.sin α / 8
  have hα0 : 0 < α := by dsimp only [α, gropeShiftBound]; positivity
  have hα200 : α ≤ 1 / 200 := gropeShiftBound_le_200 (a + 1)
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    positivity
  let S_B (j : Fin g) := (G.childB j).stage
  have hSB_body (j : Fin g) : SmoothModelGrope4D.bodyCarrier (G.childB j) = (S_B j).toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening (G.childB j)
  have hOpen_disj_body : Disjoint (G.openCapsACarrier ∪ G.openCapsBCarrier) G.bodyCarrier :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))
  have hAllCaps_disj_stage : Disjoint (G.capsACarrier ∪ G.capsBCarrier) G.stage.toThickened.thickening :=
    step1_asymGrope_allCaps_disj_stages (κ := Unit) (fun _ => G)
      (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne) (fun _ _ => hOpen_disj_body) () ()
  have hGA_sub_U (j : Fin g) : SmoothModelGrope4D.bodyCarrier (G.childA j) ⊆ U_open := by
    intro y hy
    refine hBody_U ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)), fun hb => ?_⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
      ⟨hy, G.stage.toThickened.bdry_subset hb⟩
    rw [G.childA_inter_stage j] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) ((G.stage.basisA_subset_bdry j hm).1) hb
  -- Compact families `K_tor j` (Stage-1 handle torus) and `K_thin j` (Stage-2 A-child handle tori).
  let K_tor (j : Fin g) : Set M := G.stage.torusMap j '' modelPuncturedTorus4D
  let K_thin (j : Fin g) : Set M :=
    ⋃ l : Fin (G.childA j).stage.toThickened.genus, (G.childA j).stage.torusMap l '' modelPuncturedTorus4D
  have hKtor_cpt (j : Fin g) : IsCompact (K_tor j) :=
    step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((G.stage.contMDiffOn_torusMap j).continuousOn.mono (G.stage.torus_subset_dom j))
  have hKthin_cpt (j : Fin g) : IsCompact (K_thin j) :=
    isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((G.childA j).stage.contMDiffOn_torusMap l).continuousOn.mono ((G.childA j).stage.torus_subset_dom l))
  have hKtor_sub_S (j : Fin g) : K_tor j ⊆ G.stage.toThickened.thickening := u04B1_torus_sub_thickening G.stage j
  have hKthin_sub_GA (j : Fin g) : K_thin j ⊆ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
    iUnion_subset fun l => (u04B1_torus_sub_thickening (G.childA j).stage l).trans
      (subset_union_left.trans subset_union_left)
  have hKthin_disj_S (j : Fin g) : Disjoint (K_thin j) G.stage.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyT hyS
    rcases mem_iUnion.mp hyT with ⟨l, hl⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
      ⟨hKthin_sub_GA j (mem_iUnion.mpr ⟨l, hl⟩), hyS⟩
    rw [G.childA_inter_stage j] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G.childA j).stage l) hl hm
  -- Target open rooms `W_amb j` and `W_thin j` inside `U_open` for simultaneous separation on `Fin g ⊕ Fin g`.
  let W_amb (j : Fin g) : Set M :=
    U_open \ ((G.capsACarrier ∪ G.capsBCarrier) ∪
      ⋃ j' : {j' : Fin g // j' ≠ j},
        (SmoothModelGrope4D.bodyCarrier (G.childA j'.1) ∪ SmoothModelGrope4D.bodyCarrier (G.childB j'.1)))
  let W_thin (j : Fin g) : Set M :=
    U_open \ (G.stage.toThickened.thickening ∪
      (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G.childB j')) ∪
      (⋃ j' : {j' : Fin g // j' ≠ j}, SmoothModelGrope4D.bodyCarrier (G.childA j'.1)) ∪
      G.capsBCarrier ∪
      (⋃ j' : {j' : Fin g // j' ≠ j}, SmoothModelGrope4D.capsCarrier (G.childA j'.1)) ∪
      (if a = 0 then ∅ else SmoothModelGrope4D.capsCarrier (G.childA j)))
  have hWamb_open (j : Fin g) : IsOpen (W_amb j) :=
    hU_open.sdiff ((step1_isCompact_asymCaps G).isClosed.union
      (isClosed_iUnion_of_finite fun j' =>
        (SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j'.1)).isClosed.union
          (SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j'.1)).isClosed))
  have hWthin_open (j : Fin g) : IsOpen (W_thin j) := by
    have hc1 : IsClosed G.stage.toThickened.thickening := G.stage.toThickened.isCompact_thickening.isClosed
    have hc2 : IsClosed (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G.childB j')) :=
      isClosed_iUnion_of_finite fun j' => (SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j')).isClosed
    have hc3 : IsClosed (⋃ j' : {j' : Fin g // j' ≠ j}, SmoothModelGrope4D.bodyCarrier (G.childA j'.1)) :=
      isClosed_iUnion_of_finite fun j' => (SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j'.1)).isClosed
    have hc4 : IsClosed G.capsBCarrier :=
      (isCompact_iUnion fun j' => step1_isCompact_gropeCaps (G.childB j')).isClosed
    have hc5 : IsClosed (⋃ j' : {j' : Fin g // j' ≠ j}, SmoothModelGrope4D.capsCarrier (G.childA j'.1)) :=
      isClosed_iUnion_of_finite fun j' => (step1_isCompact_gropeCaps (G.childA j'.1)).isClosed
    have hc6 : IsClosed (if a = 0 then (∅ : Set M) else SmoothModelGrope4D.capsCarrier (G.childA j)) := by
      split_ifs
      · exact isClosed_empty
      · exact (step1_isCompact_gropeCaps (G.childA j)).isClosed
    exact hU_open.sdiff (((((hc1.union hc2).union hc3).union hc4).union hc5).union hc6)
  have hKtor_sub_Wamb (j : Fin g) : K_tor j ⊆ W_amb j := by
    intro y hy
    have hyS : y ∈ G.stage.toThickened.thickening := hKtor_sub_S j hy
    refine ⟨hBody_U ⟨Or.inl (Or.inl hyS), Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) hy⟩, ?_⟩
    rintro (hCaps | hOth)
    · exact Set.disjoint_left.mp hAllCaps_disj_stage hCaps hyS
    · rcases mem_iUnion.mp hOth with ⟨⟨j', hne⟩, hA | hB⟩
      · have hb : y ∈ Set.range (G.stage.toThickened.basisA j').map := G.childA_inter_stage j' ▸ ⟨hA, hyS⟩
        exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hne) ((G.stage.basisA_subset_bdry j' hb).1) hy
      · have hb : y ∈ Set.range (G.stage.toThickened.basisB j').map := G.childB_inter_stage j' ▸ ⟨hB, hyS⟩
        exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hne) ((G.stage.basisB_subset_bdry j' hb).1) hy
  have hKthin_sub_Wthin (j : Fin g) : K_thin j ⊆ W_thin j := by
    intro y hy
    have hyGA : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) := hKthin_sub_GA j hy
    refine ⟨hGA_sub_U j hyGA, ?_⟩
    rintro (((((hSt | hB) | hA) | hCB) | hCA) | hSelf)
    · exact Set.disjoint_left.mp (hKthin_disj_S j) hy hSt
    · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
      exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr j' from Sum.inl_ne_inr))
        hyGA hj'
    · rcases mem_iUnion.mp hA with ⟨⟨j', hne⟩, hj'⟩
      exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl j' from fun h => hne (Sum.inl.inj h).symm))
        hyGA hj'
    · rcases mem_iUnion.mp hCB with ⟨j', hj'⟩
      rcases l17_5_grope_caps_sub_open_union_body (G.childB j') hj' with hO | hBo
      · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j')) hO
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyGA⟩)))
      · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr j' from Sum.inl_ne_inr))
          hyGA hBo
    · rcases mem_iUnion.mp hCA with ⟨⟨j', hne⟩, hj'⟩
      rcases l17_5_grope_caps_sub_open_union_body (G.childA j') hj' with hO | hBo
      · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j')) hO
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyGA⟩)))
      · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl j' from fun h => hne (Sum.inl.inj h).symm))
          hyGA hBo
    · cases a with
      | zero => simp at hSelf
      | succ d =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hSelf
        rcases mem_iUnion.mp hy with ⟨l, hl⟩
        exact Set.disjoint_left.mp (u04B1_height_ge2_caps_disj_stage (G.childA j)) hSelf
          (u04B1_torus_sub_thickening (G.childA j).stage l hl)
  have hKboth_pw : Pairwise fun x y : Fin g ⊕ Fin g => Disjoint (Sum.elim K_tor K_thin x) (Sum.elim K_tor K_thin y) := by
    rintro (j₁ | j₁) (j₂ | j₂) hne
    · exact G.stage.torus_pw_disjoint (fun h => hne (congrArg Sum.inl h))
    · exact (hKthin_disj_S j₂).symm.mono_left (hKtor_sub_S j₁)
    · exact (hKthin_disj_S j₁).mono_right (hKtor_sub_S j₂)
    · exact (G.child_body_pw (show (Sum.inl j₁ : Fin g ⊕ Fin g) ≠ Sum.inl j₂ from fun h => hne (congrArg Sum.inr (Sum.inl.inj h)))).mono
        (hKthin_sub_GA j₁) (hKthin_sub_GA j₂)
  obtain ⟨V_both, hVb_open, hVb_sub_K, hVb_in_W, hVb_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (Sum.elim K_tor K_thin) (Sum.elim W_amb W_thin)
      (fun x => by cases x with | inl j => exact hKtor_cpt j | inr j => exact hKthin_cpt j)
      (fun x => by cases x with | inl j => exact hWamb_open j | inr j => exact hWthin_open j)
      (fun x => by cases x with | inl j => exact hKtor_sub_Wamb j | inr j => exact hKthin_sub_Wthin j)
      hKboth_pw (locallyFinite_of_finite _)
  let V_amb (j : Fin g) : Set M := V_both (Sum.inl j)
  let V_thin (j : Fin g) : Set M := V_both (Sum.inr j)
  have hVamb_in_W (j : Fin g) : V_amb j ⊆ W_amb j := hVb_in_W (Sum.inl j)
  have hVthin_in_W (j : Fin g) : V_thin j ⊆ W_thin j := hVb_in_W (Sum.inr j)
  have hVamb_U (j : Fin g) : V_amb j ⊆ U_open := (hVamb_in_W j).trans sdiff_subset
  have hVthin_U (j : Fin g) : V_thin j ⊆ U_open := (hVthin_in_W j).trans sdiff_subset
  -- Call `Close3A_02A.close3A_exterior_TMinus_with_thinNormal_kept_GA` on each handle `j : Fin g`!
  have hPerHandle : ∀ j : Fin g,
      ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
        (δ_A_new ρ_A : ℝ) (_ : 0 < δ_A_new) (_ : δ_A_new ≤ 1 / 8)
        (_ : 0 < ρ_A) (_ : ρ_A ≤ 1 / 2)
        (G_kept : SmoothModelGrope4D (G.stage.toThickened.basisA j) (a + 1))
        (T_ext : SmoothModelGrope4D b_ext (a + 1))
        (D_ext : SmoothCap4D b_ext),
        0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ δ_B j / 4 ∧ ε / Λ_B j ≤ δ_B' / 2 ∧
        δ_A_new ≤ δ_A j / 4 ∧
        Close3AStageThinOf (G.childA j).stage G_kept.stage ρ_A ∧
        (∀ p : StandardHandle, 1 - δ_A_new / 4 ≤ ‖(p.1 : Euc2)‖ →
          G_kept.stage.baseMap (handleToEuc4 p) =
            G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))) ∧
        SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier (G.childA j) ∪ V_thin j ∧
        (a = 0 → SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier (G.childA j)) ∧
        SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier (G.childA j) ∪ V_thin j ∧
        SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier (G.childA j) ∪ V_thin j ∧
        SmoothModelGrope4D.bodyCarrier G_kept ∩ G.stage.toThickened.thickening =
          Set.range (G.stage.toThickened.basisA j).map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) (S_B j).toThickened.thickening ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier G_kept)
          (G.stage.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_kept) ∧
        Disjoint (SmoothModelGrope4D.capsCarrier G_kept)
          (SmoothModelGrope4D.bodyCarrier T_ext ∪ Set.range D_ext.disc.framing) ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
        SmoothModelGrope4D.bodyCarrier T_ext ⊆
          SmoothModelGrope4D.bodyCarrier (G.childA j) ∪ (V_amb j \ G.stage.toThickened.thickening) ∧
        SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier (G.childA j) ∧
        SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier (G.childA j) ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) G.stage.toThickened.thickening ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (S_B j).toThickened.thickening ∧
        SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
        Set.InjOn D_ext.disc.framing Set.univ ∧
        Set.range D_ext.disc.framing ⊆ V_amb j \ G.stage.toThickened.thickening ∧
        Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
        (∀ l : Fin (S_B j).toThickened.genus,
          Disjoint (Set.range D_ext.disc.framing) ((S_B j).torusMap l '' modelPuncturedTorus4D)) ∧
        (∀ p : StandardHandle,
          D_ext.disc.framing p = G.stage.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
        (∀ (s : ℝ) (_hs : |s| ≤ 1 / 8),
          let u_h := extMeridHitPt ε (Λ_B j) ρ s
          let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
            nlinarith [(abs_le.mp _hs).1, (abs_le.mp _hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)])⟩
          1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
          D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
            (S_B j).baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
          (∀ (x : ClosedD2) (y : M), y ∈ (S_B j).toThickened.coreSurface →
            D_ext.disc.framing (x, v_s) = y →
            x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = (S_B j).baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
          IsManifoldTransverseAt 4
            (fun x : Euc2 => G.stage.torusMap j (extLinkingAnnulus4D ε α ρ
              (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
            (fun u : Euc2 => (S_B j).baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
    intro j
    obtain ⟨ε, δ_B', b_ext, δ_A_new, ρ_A, hδAn0, hδAn8, hρA0, hρA_half, G_kept, T_ext, D_ext,
        hε0, _, hε8, hδB'0, hδB'4, hεΛB, hδAn4, hThin, hCol, hGk_b, hGk_b0, hGk_c, hGk_o,
        hGk_S, hGk_SB, hGk_o_disj, hGk_c_TD, hT_o_Gk, hT_b, hT_c, hT_o, hT_Gk, hT_S, hT_SB,
        hT_D, hD_inj, hD_sub, hD_Gk, hD_SB, hD_eq, hD_hits⟩ :=
      close3A_exterior_TMinus_with_thinNormal_kept_GA G.stage j (G.childA j) (S_B j)
        (hA_bds j).1 (hA_bds j).2.1 (hA_bds j).2.2.1 (hA_bds j).2.2.2
        (hB_bds j).1 (hB_bds j).2.1 (hB_bds j).2.2.1 (hB_bds j).2.2.2
        (hGA_col j) (hSB_col j) (G.childA_inter_stage j) (hSB_body j ▸ G.childB_inter_stage j)
        ((G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr j from Sum.inl_ne_inr)).mono_right (le_of_eq (hSB_body j).symm))
        ((G.child_openCaps_disj_body (Sum.inl j)).mono_right (union_subset
          (subset_union_left.trans subset_union_left)
          ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j).trans
            (subset_union_right.trans subset_union_left))))
        (ε_max := 1 / 8) (by norm_num) hα0 le_rfl hρ0 le_rfl
        (V_amb j) (hVb_open (Sum.inl j)) (hVb_sub_K (Sum.inl j)) (hU_K.mono_left (hVamb_U j))
        ((disjoint_sdiff_left.mono_left (hVamb_in_W j)).mono_right
          (((step1_grope_openCaps_sub_caps (G.childA j)).trans
            (subset_iUnion (fun j' => SmoothModelGrope4D.capsCarrier (G.childA j')) j)).trans
              (subset_union_left.trans subset_union_left)))
        ∅ isClosed_empty (Set.empty_disjoint _)
        (V_thin j) (hVb_open (Sum.inr j))
        (fun l => ((subset_iUnion (fun l' => (G.childA j).stage.torusMap l' '' modelPuncturedTorus4D) l).trans (hVb_sub_K (Sum.inr j))))
        (hU_K.mono_left (hVthin_U j))
        ((disjoint_sdiff_left.mono_left (hVthin_in_W j)).mono_right
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        ((disjoint_sdiff_left.mono_left (hVthin_in_W j)).mono_right
          (((le_of_eq (hSB_body j).symm).trans (subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j)).trans
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
        (fun hne0 => (disjoint_sdiff_left.mono_left (hVthin_in_W j)).mono_right
          (by simpa [hne0] using (step1_grope_openCaps_sub_caps (G.childA j)).trans subset_union_right))
    refine ⟨ε, δ_B', b_ext, δ_A_new, ρ_A, hδAn0, hδAn8, hρA0, hρA_half, G_kept, T_ext, D_ext,
      hε0, hε8, hδB'0, hδB'4, hεΛB, hδAn4, hThin, hCol, hGk_b, hGk_b0, hGk_c, hGk_o,
      hGk_S, hGk_SB, hGk_o_disj, hGk_c_TD, hT_o_Gk,
      by simpa only [union_empty] using hT_b, hT_c, hT_o, hT_Gk, hT_S, hT_SB,
      hT_D, hD_inj, by simpa only [union_empty] using hD_sub, hD_Gk, hD_SB, hD_eq, fun s hs => ?_⟩
    exact hD_hits s hs
  choose ε_ext δ_B' b_ext δ_A_new ρ_A hδAn0 hδAn8 hρA0 hρA_half G_kept T_ext D_ext
    hε0 hε8 hδB'0 hδB'4 hεΛB hδAn4 hThin hCol hGk_b hGk_b0 hGk_c hGk_o
    hGk_S hGk_SB hGk_o_disj hGk_c_TD hT_o_Gk hT_b hT_c hT_o hT_Gk hT_S hT_SB
    hT_D hD_inj hD_sub hD_Gk hD_SB hD_eq hD_hits using hPerHandle
  -- Helper disjointness facts from `W_amb`, `W_thin`, and `hVb_pw`:
  have hVamb_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (V_amb j₁) (V_amb j₂) :=
    fun _ _ hne => hVb_pw (fun h => hne (Sum.inl.inj h))
  have hVthin_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (V_thin j₁) (V_thin j₂) :=
    fun _ _ hne => hVb_pw (fun h => hne (Sum.inr.inj h))
  have hVamb_disj_Vthin (j₁ j₂ : Fin g) : Disjoint (V_amb j₁) (V_thin j₂) := hVb_pw Sum.inl_ne_inr
  have hVamb_disj_caps (j : Fin g) : Disjoint (V_amb j) (G.capsACarrier ∪ G.capsBCarrier) :=
    (disjoint_sdiff_left.mono_left (hVamb_in_W j)).mono_right subset_union_left
  have hVamb_disj_otherA (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (V_amb j₁) (SmoothModelGrope4D.bodyCarrier (G.childA j₂)) :=
    (disjoint_sdiff_left.mono_left (hVamb_in_W j₁)).mono_right
      ((subset_union_left.trans (subset_iUnion (fun x : {x : Fin g // x ≠ j₁} =>
        SmoothModelGrope4D.bodyCarrier (G.childA x.1) ∪ SmoothModelGrope4D.bodyCarrier (G.childB x.1)) ⟨j₂, hne.symm⟩)).trans subset_union_right)
  have hVamb_disj_otherB (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (V_amb j₁) (S_B j₂).toThickened.thickening :=
    (disjoint_sdiff_left.mono_left (hVamb_in_W j₁)).mono_right
      ((((le_of_eq (hSB_body j₂).symm).trans subset_union_right).trans
        (subset_iUnion (fun x : {x : Fin g // x ≠ j₁} =>
          SmoothModelGrope4D.bodyCarrier (G.childA x.1) ∪ SmoothModelGrope4D.bodyCarrier (G.childB x.1)) ⟨j₂, hne.symm⟩)).trans subset_union_right)
  have hVthin_disj_SB (j₁ j₂ : Fin g) : Disjoint (V_thin j₁) (S_B j₂).toThickened.thickening :=
    (disjoint_sdiff_left.mono_left (hVthin_in_W j₁)).mono_right
      (((le_of_eq (hSB_body j₂).symm).trans (subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j₂)).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
  have hVthin_disj_otherA (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (V_thin j₁) (SmoothModelGrope4D.bodyCarrier (G.childA j₂)) :=
    (disjoint_sdiff_left.mono_left (hVthin_in_W j₁)).mono_right
      ((subset_iUnion (fun x : {x : Fin g // x ≠ j₁} => SmoothModelGrope4D.bodyCarrier (G.childA x.1)) ⟨j₂, hne.symm⟩).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  have hVthin_disj_capsB (j : Fin g) : Disjoint (V_thin j) G.capsBCarrier :=
    (disjoint_sdiff_left.mono_left (hVthin_in_W j)).mono_right
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hVthin_disj_otherCapsA (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (V_thin j₁) (SmoothModelGrope4D.capsCarrier (G.childA j₂)) :=
    (disjoint_sdiff_left.mono_left (hVthin_in_W j₁)).mono_right
      ((subset_iUnion (fun x : {x : Fin g // x ≠ j₁} => SmoothModelGrope4D.capsCarrier (G.childA x.1)) ⟨j₂, hne.symm⟩).trans
        (subset_union_right.trans subset_union_left))
  have hGA_disj_otherGA (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G.childA j₁)) (SmoothModelGrope4D.bodyCarrier (G.childA j₂)) :=
    G.child_body_pw (show (Sum.inl j₁ : Fin g ⊕ Fin g) ≠ Sum.inl j₂ from fun h => hne (Sum.inl.inj h))
  have hGA_disj_SB (j₁ j₂ : Fin g) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G.childA j₁)) (S_B j₂).toThickened.thickening :=
    (G.child_body_pw (show (Sum.inl j₁ : Fin g ⊕ Fin g) ≠ Sum.inr j₂ from Sum.inl_ne_inr)).mono_right
      (le_of_eq (hSB_body j₂).symm)
  have hCapsA_disj_otherGA (j₁ j₂ : Fin g) (hne : j₁ ≠ j₂) :
      Disjoint (SmoothModelGrope4D.capsCarrier (G.childA j₁)) (SmoothModelGrope4D.bodyCarrier (G.childA j₂)) :=
    Disjoint.mono_left (l17_5_grope_caps_sub_open_union_body (G.childA j₁))
      (Disjoint.union_left
        ((G.child_openCaps_disj_body (Sum.inl j₁)).mono_right
          ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j₂).trans
            (subset_union_right.trans subset_union_left)))
        (hGA_disj_otherGA j₁ j₂ hne))
  have hCapsA_disj_SB (j₁ j₂ : Fin g) :
      Disjoint (SmoothModelGrope4D.capsCarrier (G.childA j₁)) (S_B j₂).toThickened.thickening :=
    Disjoint.mono_left (l17_5_grope_caps_sub_open_union_body (G.childA j₁))
      (Disjoint.union_left
        ((G.child_openCaps_disj_body (Sum.inl j₁)).mono_right
          (((le_of_eq (hSB_body j₂).symm).trans (subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j₂)).trans subset_union_right))
        (hGA_disj_SB j₁ j₂))
  refine ⟨ε_ext, δ_B', b_ext, δ_A_new, ρ_A, G_kept, T_ext, D_ext,
    fun j => ⟨hε0 j, hε8 j, hδB'0 j, hδB'4 j, hεΛB j, hδAn0 j, hδAn4 j, hρA0 j, hρA_half j⟩,
    hThin, hCol,
    fun j => (hGk_b j).trans (union_subset (hGA_sub_U j) (hVthin_U j)),
    fun j => (hGk_o j).trans (union_subset
      (((subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childA j')) j).trans subset_union_left).trans hCaps_U)
      (hVthin_U j)),
    hGk_S,
    fun j₁ j₂ hne => Disjoint.mono (hGk_b j₁) (hGk_b j₂)
      (Disjoint.union_left
        (Disjoint.union_right (hGA_disj_otherGA j₁ j₂ hne) (hVthin_disj_otherA j₂ j₁ hne.symm).symm)
        (Disjoint.union_right (hVthin_disj_otherA j₁ j₂ hne) (hVthin_pw hne))),
    fun j₁ j₂ => Disjoint.mono_left (hGk_b j₁) (Disjoint.union_left (hGA_disj_SB j₁ j₂) (hVthin_disj_SB j₁ j₂)),
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact (hGk_o_disj j₁).mono_right subset_union_right
      · exact Disjoint.mono (hGk_o j₁) (hGk_b j₂) (Disjoint.union_left
          (Disjoint.union_right
            ((hCapsA_disj_otherGA j₁ j₂ heq).mono_left (step1_grope_openCaps_sub_caps (G.childA j₁)))
            ((hVthin_disj_otherCapsA j₂ j₁ (Ne.symm heq)).symm.mono_left (step1_grope_openCaps_sub_caps (G.childA j₁))))
          (Disjoint.union_right (hVthin_disj_otherA j₁ j₂ heq) (hVthin_pw heq))),
    fun j => (hGk_o_disj j).mono_right subset_union_left,
    fun j₁ j₂ => Disjoint.mono_left (hGk_c j₁) (Disjoint.union_left (hCapsA_disj_SB j₁ j₂) (hVthin_disj_SB j₁ j₂)),
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact hGk_c_TD j₁
      · exact Disjoint.mono_left (hGk_c j₁) (Disjoint.union_right
          (Disjoint.mono_right (hT_b j₂) (Disjoint.union_left
            (Disjoint.union_right (hCapsA_disj_otherGA j₁ j₂ heq)
              ((hVamb_disj_caps j₂).symm.mono ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j₁).trans subset_union_left) sdiff_subset))
            (Disjoint.union_right (hVthin_disj_otherA j₁ j₂ heq) ((hVamb_disj_Vthin j₂ j₁).symm.mono_right sdiff_subset))))
          (Disjoint.mono_right ((hD_sub j₂).trans sdiff_subset) (Disjoint.union_left
            ((hVamb_disj_caps j₂).symm.mono_left ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j₁).trans subset_union_left))
            (hVamb_disj_Vthin j₂ j₁).symm))),
    fun j => by
      by_cases ha0 : a = 0
      · exact (hOpen_disj_body.mono subset_union_left ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left))).mono_right (hGk_b0 j ha0)
      · refine Disjoint.mono_right (hGk_b j) (Disjoint.union_right
          (hOpen_disj_body.mono subset_union_left ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
            (subset_union_right.trans subset_union_left)))
          (disjoint_iUnion_left.mpr fun j' => ?_))
        by_cases hjj : j' = j
        · rw [hjj]
          exact ((disjoint_sdiff_left.mono_left (hVthin_in_W j)).mono_right
            (by simpa [ha0] using (step1_grope_openCaps_sub_caps (G.childA j)).trans subset_union_right)).symm
        · exact (hVthin_disj_otherCapsA j j' (Ne.symm hjj)).symm.mono_left (step1_grope_openCaps_sub_caps (G.childA j')),
    fun j => Disjoint.mono_right (hGk_b j) (Disjoint.union_right
      ((hOpen_disj_body.mono subset_union_right ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
        (subset_union_right.trans subset_union_left))))
      ((hVthin_disj_capsB j).symm.mono_left (iUnion_mono fun l => step1_grope_openCaps_sub_caps (G.childB l)))),
    fun j hSep => Disjoint.mono_left (hGk_c j) (Disjoint.union_left
      (hSep.mono_left (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j))
      (hVthin_disj_capsB j)),
    fun j => ⟨(hT_b j).trans (union_subset (hGA_sub_U j) (sdiff_subset.trans (hVamb_U j))), hT_c j, hT_o j⟩,
    fun j₁ j₂ hne => Disjoint.mono (hT_b j₁) (hT_b j₂)
      (Disjoint.union_left
        (Disjoint.union_right (hGA_disj_otherGA j₁ j₂ hne) ((hVamb_disj_otherA j₂ j₁ hne.symm).symm.mono_right sdiff_subset))
        (Disjoint.union_right ((hVamb_disj_otherA j₁ j₂ hne).mono_left sdiff_subset) ((hVamb_pw hne).mono sdiff_subset sdiff_subset))),
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact hT_Gk j₁
      · exact Disjoint.mono (hT_b j₁) (hGk_b j₂) (Disjoint.union_left
          (Disjoint.union_right (hGA_disj_otherGA j₁ j₂ heq) (hVthin_disj_otherA j₂ j₁ (Ne.symm heq)).symm)
          (Disjoint.union_right ((hVamb_disj_otherA j₁ j₂ heq).mono_left sdiff_subset) ((hVamb_disj_Vthin j₁ j₂).mono_left sdiff_subset))),
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact hT_o_Gk j₁
      · exact Disjoint.mono ((hT_o j₁).trans (step1_grope_openCaps_sub_caps (G.childA j₁))) (hGk_b j₂)
          (Disjoint.union_right (hCapsA_disj_otherGA j₁ j₂ heq) (hVthin_disj_otherCapsA j₂ j₁ (Ne.symm heq)).symm),
    hT_S,
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact hT_SB j₁
      · exact Disjoint.mono_left (hT_b j₁) (Disjoint.union_left (hGA_disj_SB j₁ j₂) ((hVamb_disj_otherB j₁ j₂ heq).mono_left sdiff_subset)),
    hT_D,
    fun j₁ j₂ hne => Disjoint.mono (hT_b j₁) ((hD_sub j₂).trans sdiff_subset)
      (Disjoint.union_left (hVamb_disj_otherA j₂ j₁ hne.symm).symm ((hVamb_pw hne).mono_left sdiff_subset)),
    fun j => ⟨hD_inj j, (hD_sub j).trans (sdiff_subset.trans (hVamb_U j))⟩,
    fun j₁ j₂ hne => (hVamb_pw hne).mono ((hD_sub j₁).trans sdiff_subset) ((hD_sub j₂).trans sdiff_subset),
    fun j₁ j₂ => by
      by_cases heq : j₁ = j₂
      · subst heq; exact hD_Gk j₁
      · exact Disjoint.mono ((hD_sub j₁).trans sdiff_subset) (hGk_b j₂)
          (Disjoint.union_right (hVamb_disj_otherA j₁ j₂ heq) (hVamb_disj_Vthin j₁ j₂)),
    fun j => Disjoint.mono_left (hD_sub j) disjoint_sdiff_left,
    fun j₁ j₂ hne => (hVamb_disj_otherB j₁ j₂ hne).mono_left ((hD_sub j₁).trans sdiff_subset),
    hD_SB,
    fun j => (hVamb_disj_caps j).mono_left ((hD_sub j).trans sdiff_subset),
    fun j => Disjoint.mono_left (hT_b j) (Disjoint.union_left
      (hOpen_disj_body.symm.mono_left ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
        (subset_union_right.trans subset_union_left)))
      ((hVamb_disj_caps j).mono sdiff_subset
        (union_subset_union (iUnion_mono fun l => step1_grope_openCaps_sub_caps (G.childA l))
          (iUnion_mono fun l => step1_grope_openCaps_sub_caps (G.childB l))))),
    hD_eq,
    fun j s hs hv => by
      have hh := hD_hits j s hs
      exact hh⟩

/-! ## Section 3 — `thinNormal`-Preserving Local BKKPR Lemma 17.4 (`p1bStep3_uniEng_thin_local_l17_4`) -/

set_option maxHeartbeats 3600000 in
/-- **`thinNormal`-Preserving Local BKKPR Lemma 17.4 (`p1bStep3_uniEng_thin_local_l17_4`)**:
Separates `capsACarrier` and `capsBCarrier` of any single asymmetric grope `G` of type `(a + 1, 1)`
with standardized `extBasisModel4D` collars strictly inside `U_open`, preserving `G'.stage = G.stage`,
`Close3AStageThinOf` on EVERY `childA j` and `childB j`, and standardized `extBasisModel4D` collars! -/
theorem p1bStep3_uniEng_thin_local_l17_4
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b (a + 1) 1)
    {δ_A Λ_A δ_B Λ_B : Fin G.stage.toThickened.genus → ℝ}
    (hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2)
    (hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2)
    (hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childA j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childB j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open) :
    ∃ (G' : SmoothModelAsymGrope4D b (a + 1) 1) (hSt : G'.stage = G.stage)
      (δ_A' ρ_A δ_B' ρ_B : Fin G.stage.toThickened.genus → ℝ),
      (∀ j, 0 < δ_A' j ∧ δ_A' j ≤ 1 / 8 ∧ 0 < ρ_A j ∧ ρ_A j ≤ 1 / 2 ∧
        0 < δ_B' j ∧ δ_B' j ≤ 1 / 8 ∧ 0 < ρ_B j ∧ ρ_B j ≤ 1 / 2) ∧
      (∀ j, Close3AStageThinOf (G.childA j).stage (G'.castChildA hSt j).stage (ρ_A j)) ∧
      (∀ j, Close3AStageThinOf (G.childB j).stage (G'.castChildB hSt j).stage (ρ_B j)) ∧
      (∀ j (p : StandardHandle), 1 - δ_A' j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (G'.castChildA hSt j).stage.baseMap (handleToEuc4 p) =
          G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))) ∧
      (∀ j (p : StandardHandle), 1 - δ_B' j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (G'.castChildB hSt j).stage.baseMap (handleToEuc4 p) =
          G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))) ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open ∧
      Disjoint G'.capsACarrier G'.capsBCarrier := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let g := G.stage.toThickened.genus
  let G_u : Unit → SmoothModelAsymGrope4D b (a + 1) 1 := fun _ => G
  let H := Σ u : Unit, Fin (G_u u).stage.toThickened.genus
  have : Finite H := inferInstance
  obtain ⟨ε_ext0, δ_B'0, b_ext0, δ_A_new, ρ_A, G_kept0, T_ext0, D_ext0,
      hBds0, hThinA, hColA, hGk_U0, hGk_openU0, hGk_interS0, hGk_pw0, hGk_SB0, hGk_o_Gk0, hGk_o_S0,
      hGk_c_SB0, hGk_c_TD0, _, hOpenB_Gk0, _, hT_sub0, hT_pw0, hT_Gk0, hTo_Gk0, hT_S0, hT_SB0,
      hT_D0, hT_oD0, hD_pr0, hD_pw0, hD_Gk0, hD_S0, hD_oSB0, hD_tor0, hD_caps0, hT_openG0,
      hD_eq0, hD_hits0⟩ :=
    u04B1_prepare_exterior_thinNormal G hA_bds hB_bds hGA_col hSB_col U_open hU_open hU_K hBody_U hCaps_U
  let ε_ext (h : H) := ε_ext0 h.2
  let δ_B' (h : H) := δ_B'0 h.2
  let b_ext (h : H) := b_ext0 h.2
  let G_kept (h : H) := G_kept0 h.2
  let T_ext (h : H) := T_ext0 h.2
  let D_ext (h : H) := D_ext0 h.2
  let S_B (h : H) : SmoothModelSurfaceStage4D ((G_u h.1).stage.toThickened.basisB h.2) :=
    ((G_u h.1).childB h.2).stage
  have hSB_body_eq (h : H) : SmoothModelGrope4D.bodyCarrier ((G_u h.1).childB h.2) =
      (S_B h).toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening ((G_u h.1).childB h.2)
  have hGk_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂)) := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne; exact hGk_pw0 (fun h => hne (by subst h; rfl))
  have hSB_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (S_B h₁).toThickened.thickening (S_B h₂).toThickened.thickening := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne
    exact (G.child_body_pw (show (Sum.inr j₁ : Fin g ⊕ Fin g) ≠ Sum.inr j₂ from fun h => hne (by cases Sum.inr.inj h; rfl))).mono
      (le_of_eq (hSB_body_eq ⟨(), j₁⟩).symm) (le_of_eq (hSB_body_eq ⟨(), j₂⟩).symm)
  have hGk_disj_SB (h₁ h₂ : H) : Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept h₁)) (S_B h₂).toThickened.thickening :=
    hGk_SB0 h₁.2 h₂.2
  have hGk_sub_U (h : H) : SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ U_open := hGk_U0 h.2
  have hSB_sub_U (h : H) : (S_B h).toThickened.thickening ⊆ U_open := by
    intro y hy
    have hchild : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) := hSB_body_eq h ▸ hy
    refine hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨h.2, hchild⟩), fun hb => ?_⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) ∩ G.stage.toThickened.thickening :=
      ⟨hchild, G.stage.toThickened.bdry_subset hb⟩
    rw [G.childB_inter_stage h.2] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage h.2) ((G.stage.basisB_subset_bdry h.2 hm).1) hb
  -- Step 3: Contract `T_ext h → Δ_ext h` while pushing all A-leaf caps of `G_kept` and B-caps off `Δ_ext`!
  let A_idx := Σ h : H, SmoothModelGrope4D.LeafIdx (G_kept h)
  let B_idx := Σ h : H, Fin (S_B h).toThickened.genus × Bool
  have : Finite A_idx := by
    have (h : H) : Finite (SmoothModelGrope4D.LeafIdx (G_kept h)) := SmoothModelGrope4D.finite_leafIdx (G_kept h)
    exact inferInstance
  have : Finite B_idx := inferInstance
  let b_A (α : A_idx) : FramedDiskBoundary M K := SmoothModelGrope4D.leafBdy (G_kept α.1) α.2
  let C_A0 (α : A_idx) : SmoothCap4D (b_A α) := SmoothModelGrope4D.leafCap (G_kept α.1) α.2
  let b_B (β : B_idx) : FramedDiskBoundary M K :=
    if β.2.2 then (S_B β.1).toThickened.basisB β.2.1 else (S_B β.1).toThickened.basisA β.2.1
  let C_B0 (β : B_idx) : SmoothCap4D (b_B β) :=
    match β with
    | ⟨h, l, false⟩ => ((G_u h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((G_u h.1).childB h.2).childB l
  have hbA_sub_Gk (α : A_idx) : Set.range (b_A α).map ⊆ SmoothModelGrope4D.bodyCarrier (G_kept α.1) :=
    SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G_kept α.1) α.2
  have hbB_sub_SB (β : B_idx) : Set.range (b_B β).map ⊆ (S_B β.1).toThickened.thickening := by
    rcases β with ⟨h, l, side⟩; cases side
    · exact (S_B h).toThickened.basisA_subset l
    · exact (S_B h).toThickened.basisB_subset l
  have hbA_pw : Pairwise fun α₁ α₂ : A_idx => Disjoint (Set.range (b_A α₁).map) (Set.range (b_A α₂).map) := by
    rintro ⟨h₁, ℓ₁⟩ ⟨h₂, ℓ₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh; exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (G_kept h₁) (fun h => hne (by subst h; rfl))
    · exact (hGk_pw hh).mono (hbA_sub_Gk _) (hbA_sub_Gk _)
  have hbB_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Set.range (b_B β₁).map) (Set.range (b_B β₂).map) := by
    rintro ⟨h₁, l₁, s₁⟩ ⟨h₂, l₂, s₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh
      let toSum : Fin (S_B h₁).toThickened.genus × Bool →
          Fin (S_B h₁).toThickened.genus ⊕ Fin (S_B h₁).toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq <;> subst heq <;> rfl)
      have h0 := (S_B h₁).toThickened.basis_pairwiseDisjoint hneS
      cases s₁ <;> cases s₂ <;> simpa [b_B, toSum] using h0
    · exact (hSB_pw hh).mono (hbB_sub_SB _) (hbB_sub_SB _)
  have hbAB_pw : Pairwise fun i j : A_idx ⊕ B_idx =>
      Disjoint (Set.range (Sum.elim b_A b_B i).map) (Set.range (Sum.elim b_A b_B j).map) := by
    rintro (α₁ | β₁) (α₂ | β₂) hne
    · exact hbA_pw (fun h => hne (congrArg Sum.inl h))
    · exact (hGk_disj_SB α₁.1 β₂.1).mono (hbA_sub_Gk α₁) (hbB_sub_SB β₂)
    · exact (hGk_disj_SB α₂.1 β₁.1).symm.mono (hbB_sub_SB β₁) (hbA_sub_Gk α₂)
    · exact hbB_pw (fun h => hne (congrArg Sum.inr h))
  let Z_stage : Set M := G.stage.toThickened.thickening
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (G_kept h)
  let Z_SB : Set M := ⋃ h : H, (S_B h).toThickened.thickening
  let Z_Dext : Set M := ⋃ h : H, Set.range (D_ext h).disc.framing
  let Z_avoid_T : Set M := Z_stage ∪ Z_Gk ∪ Z_SB ∪ Z_Dext
  have hZstage_cl : IsClosed Z_stage := G.stage.toThickened.isCompact_thickening.isClosed
  have hZGk_cl : IsClosed Z_Gk := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (G_kept h)).isClosed
  have hZSB_cl : IsClosed Z_SB := isClosed_iUnion_of_finite fun h => (S_B h).toThickened.isCompact_thickening.isClosed
  have hZDext_cl : IsClosed Z_Dext := isClosed_iUnion_of_finite fun h => (isCompact_range (D_ext h).disc.framing.continuous).isClosed
  have hZavoidT_cl : IsClosed Z_avoid_T := ((hZstage_cl.union hZGk_cl).union hZSB_cl).union hZDext_cl
  let Z_Text : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (T_ext h)
  have hZText_cl : IsClosed Z_Text := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext h)).isClosed
  have hCA0_open_sub (α : A_idx) :
      (C_A0 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        SmoothModelGrope4D.openCapsCarrier (G_kept α.1) := by
    rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap (G_kept α.1)]
    exact subset_iUnion (fun ℓ => ((G_kept α.1).leafCap ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) α.2
  have hCB0_open_sub (β : B_idx) :
      (C_B0 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ G.openCapsBCarrier := by
    rcases β with ⟨⟨⟨⟩, j⟩, l, side⟩
    refine Subset.trans ?_ (subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childB j')) j)
    cases side
    · exact (subset_iUnion (fun l' => ((G.childB j).childA l').disc.framing '' _) l).trans subset_union_left
    · exact (subset_iUnion (fun l' => ((G.childB j).childB l').disc.framing '' _) l).trans subset_union_right
  have hOpen_disj_Gbody : Disjoint (G.openCapsACarrier ∪ G.openCapsBCarrier) G.bodyCarrier :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))
  have hBdyD_sub_ZavoidT (i : A_idx ⊕ B_idx) : Set.range (Sum.elim b_A b_B i).map ⊆ Z_avoid_T := by
    rcases i with α | β
    · exact (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    · exact (hbB_sub_SB β).trans ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β.1).trans
        (subset_union_right.trans subset_union_left))
  have hT_open_in_UZ (h : H) : SmoothModelGrope4D.openCapsCarrier (T_ext h) ⊆ U_open \ Z_avoid_T := by
    intro y hy
    have hyA : y ∈ G.openCapsACarrier := mem_iUnion.mpr ⟨h.2, (hT_sub0 h.2).2.2 hy⟩
    refine ⟨hCaps_U (Or.inl hyA), ?_⟩
    rintro (((hSt | hGk) | hSB) | hD)
    · exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inl hyA) (Or.inl (Or.inl hSt))
    · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩
      exact Set.disjoint_left.mp (hTo_Gk0 h.2 h'.2) hy hh'
    · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩
      exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inl hyA)
        (Or.inr (mem_iUnion.mpr ⟨h'.2, hSB_body_eq h' ▸ hh'⟩))
    · rcases mem_iUnion.mp hD with ⟨h', hh'⟩
      exact Set.disjoint_left.mp (hD_caps0 h'.2) hh'
        (Or.inl (mem_iUnion.mpr ⟨h.2, step1_grope_openCaps_sub_caps (G.childA h.2) ((hT_sub0 h.2).2.2 hy)⟩))
  have hD0_open_in_V (i : A_idx ⊕ B_idx) :
      (step1_sumCap C_A0 C_B0 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        U_open \ (Z_avoid_T ∪ Z_Text) := by
    intro y hy
    cases i with
    | inl α =>
      have hyK : y ∈ SmoothModelGrope4D.openCapsCarrier (G_kept α.1) := hCA0_open_sub α hy
      have hyC : y ∈ SmoothModelGrope4D.capsCarrier (G_kept α.1) := step1_grope_openCaps_sub_caps (G_kept α.1) hyK
      refine ⟨hGk_openU0 α.1.2 hyK, ?_⟩
      rintro ((((hSt | hGk) | hSB) | hD) | hT)
      · exact Set.disjoint_left.mp (hGk_o_S0 α.1.2) hyK hSt
      · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hGk_o_Gk0 α.1.2 h'.2) hyK hh'
      · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hGk_c_SB0 α.1.2 h'.2) hyC hh'
      · rcases mem_iUnion.mp hD with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hGk_c_TD0 α.1.2 h'.2) hyC (Or.inr hh')
      · rcases mem_iUnion.mp hT with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hGk_c_TD0 α.1.2 h'.2) hyC (Or.inl hh')
    | inr β =>
      have hyB : y ∈ G.openCapsBCarrier := hCB0_open_sub β hy
      refine ⟨hCaps_U (Or.inr hyB), ?_⟩
      rintro ((((hSt | hGk) | hSB) | hD) | hT)
      · exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inr hyB) (Or.inl (Or.inl hSt))
      · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hOpenB_Gk0 h'.2) hyB hh'
      · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩
        exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inr hyB) (Or.inr (mem_iUnion.mpr ⟨h'.2, hSB_body_eq h' ▸ hh'⟩))
      · rcases mem_iUnion.mp hD with ⟨h', hh'⟩
        exact Set.disjoint_left.mp (hD_caps0 h'.2) hh' (Or.inr (by
          rcases mem_iUnion.mp hyB with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨l, step1_grope_openCaps_sub_caps (G.childB l) hl⟩))
      · rcases mem_iUnion.mp hT with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hT_openG0 h'.2) hh' (Or.inr hyB)
  let W_G (_ : H) : Set M := U_open \ Z_avoid_T
  let V_D (_ : A_idx ⊕ B_idx) : Set M := U_open \ (Z_avoid_T ∪ Z_Text)
  obtain ⟨Δ_ext, D1, hΔ_open, hΔ_rng, -, hD1_open, -, -, hD1_disj_Δ⟩ :=
    step1_multiGrope_contract_and_pushOff orient (K := K) a hZavoidT_cl
      T_ext W_G (fun _ => hU_open.sdiff hZavoidT_cl)
      (fun h y ⟨hyT, hynb⟩ => ⟨(hT_sub0 h.2).1 hyT, fun hZ => by
        rcases hZ with ((hSt | hGk) | hSB) | hD
        · exact Set.disjoint_left.mp (hT_S0 h.2) hyT hSt
        · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hT_Gk0 h.2 h'.2) hyT hh'
        · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩; exact Set.disjoint_left.mp (hT_SB0 h.2 h'.2) hyT hh'
        · rcases mem_iUnion.mp hD with ⟨h', hh'⟩
          by_cases heq : h.2 = h'.2
          · have hhh : h = h' := by rcases h with ⟨⟨⟩, j₁⟩; rcases h' with ⟨⟨⟩, j₂⟩; subst heq; rfl
            subst hhh; exact hynb ((hT_D0 h.2).subset ⟨hyT, hh'⟩)
          · exact Set.disjoint_left.mp (hT_oD0 h.2 h'.2 heq) hyT hh'⟩)
      hT_open_in_UZ
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left)
      (fun h₁ h₂ hne => hT_pw0 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h₁ h₂ => (hT_openG0 h₂.2).symm.mono_left (fun y hy => Or.inl (mem_iUnion.mpr ⟨h₁.2, (hT_sub0 h₁.2).2.2 hy⟩)))
      (step1_sumCap C_A0 C_B0) V_D
      (fun _ => hU_open.sdiff (hZavoidT_cl.union hZText_cl))
      hD0_open_in_V
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left.mono_right subset_union_left)
      (fun _ h => disjoint_sdiff_left.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (T_ext h')) h).trans subset_union_right))
      (fun _ i => disjoint_sdiff_left.mono_right (hBdyD_sub_ZavoidT i))
      (fun _ i => disjoint_sdiff_left.mono_right ((hBdyD_sub_ZavoidT i).trans subset_union_left))
      hbAB_pw
      (fun i h => by
        rcases i with α | β
        · exact (hT_Gk0 h.2 α.1.2).symm.mono_left (hbA_sub_Gk α)
        · exact (hT_SB0 h.2 β.1.2).symm.mono_left (hbB_sub_SB β))
      (locallyFinite_of_finite _) (locallyFinite_of_finite _) (fun _ => Set.toFinite _)
  have hΔ_sub_U (h : H) : Set.range (Δ_ext h).disc.framing ⊆ U_open :=
    (hΔ_rng h).trans (union_subset (hT_sub0 h.2).1 sdiff_subset)
  have hΔ_open_disj_ZavoidT (h : H) :
      Disjoint ((Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid_T :=
    disjoint_sdiff_left.mono_left (hΔ_open h)
  have hbext_sub_Dext (h : H) : Set.range (b_ext h).map ⊆ Set.range (D_ext h).disc.framing :=
    (hT_D0 h.2) ▸ inter_subset_right
  have hΔ_disj_stage (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_stage :=
    Disjoint.mono_left (u04B1_cap_range_sub (Δ_ext h)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      ((hD_S0 h.2).mono_left (hbext_sub_Dext h)))
  have hΔ_disj_Gk (h₁ h₂ : H) :
      Disjoint (Set.range (Δ_ext h₁).disc.framing) (SmoothModelGrope4D.bodyCarrier (G_kept h₂)) :=
    Disjoint.mono_left (u04B1_cap_range_sub (Δ_ext h₁)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h₁).mono_right ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) h₂).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      ((hD_Gk0 h₁.2 h₂.2).mono_left (hbext_sub_Dext h₁)))
  have hΔ_disj_SB (h₁ h₂ : H) :
      Disjoint (Set.range (Δ_ext h₁).disc.framing) (S_B h₂).toThickened.thickening :=
    Disjoint.mono_left (u04B1_cap_range_sub (Δ_ext h₁)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h₁).mono_right ((subset_iUnion (fun h => (S_B h).toThickened.thickening) h₂).trans
        (subset_union_right.trans subset_union_left)))
      (by
        by_cases heq : h₁.2 = h₂.2
        · exact (hT_SB0 h₁.2 h₂.2).mono_left ((hT_D0 h₁.2) ▸ inter_subset_left)
        · exact (hD_oSB0 h₁.2 h₂.2 heq).mono_left (hbext_sub_Dext h₁)))
  -- Step 4: Triple-free `D1 → D1t`, push `C_A1t` off `C_B1t`, triple-free `C_A2`, align & tube!
  let Z_Δext : Set M := ⋃ h : H, Set.range (Δ_ext h).disc.framing
  have hZΔext_cl : IsClosed Z_Δext := isClosed_iUnion_of_finite fun h => (isCompact_range (Δ_ext h).disc.framing.continuous).isClosed
  let V_tf : Set M := U_open \ (Z_avoid_T ∪ Z_Δext)
  have hVtf_open : IsOpen V_tf := hU_open.sdiff (hZavoidT_cl.union hZΔext_cl)
  have hD1_sub_Vtf (i : A_idx ⊕ B_idx) :
      (D1 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_tf := by
    intro y hy
    have h1 := hD1_open i hy
    have hUZ : y ∈ U_open \ Z_avoid_T := by
      rcases h1 with hV | hU
      · exact ⟨hV.1, fun hz => hV.2 (Or.inl hz)⟩
      · rcases mem_iUnion₂.mp hU with ⟨_, _, hW⟩; exact hW
    refine ⟨hUZ.1, fun hz => hz.elim hUZ.2 fun hΔ => ?_⟩
    rcases mem_iUnion.mp hΔ with ⟨h, hh⟩
    exact Set.disjoint_left.mp (hD1_disj_Δ i h) (image_subset_range _ _ hy) hh
  obtain ⟨D1t, hD1t_open, -, -, hD1t_sFin, -, hD1t_pFin, hD1t_nt⟩ :=
    step1_countable_tripleFree_caps orient (Sum.elim b_A b_B) D1 (fun _ => V_tf)
      (fun _ => hVtf_open) hD1_sub_Vtf (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ j => disjoint_sdiff_left.mono_right ((hBdyD_sub_ZavoidT j).trans subset_union_left)) hbAB_pw
  let C_A1t (α : A_idx) : SmoothCap4D (b_A α) := D1t (Sum.inl α)
  let C_B1t (β : B_idx) : SmoothCap4D (b_B β) := D1t (Sum.inr β)
  let Z_push : Set M := Z_stage ∪ Z_Dext ∪ Z_Δext
  have hZpush_cl : IsClosed Z_push := (hZstage_cl.union hZDext_cl).union hZΔext_cl
  let V_pushA (_ : A_idx) : Set M := U_open \ Z_push
  let V_pushB (_ : B_idx) : Set M := U_open \ (Z_push ∪ Z_Gk)
  have hD1t_rng_sub_A (α : A_idx) : Set.range (C_A1t α).disc.framing ⊆ U_open \ Z_push := by
    refine (u04B1_cap_range_sub (C_A1t α)).trans (union_subset ?_ ?_)
    · intro y hy; have h := hD1t_open (Sum.inl α) hy
      exact ⟨h.1, fun hz => h.2 (by rcases hz with (hSt | hD) | hΔ; exact Or.inl (Or.inl (Or.inl (Or.inl hSt))); exact Or.inl (Or.inr hD); exact Or.inr hΔ)⟩
    · intro y hy; have hG := hbA_sub_Gk α hy
      refine ⟨hGk_sub_U α.1 hG, ?_⟩
      rintro ((hSt | hD) | hΔ)
      · have hb0 : y ∈ Set.range (G.stage.toThickened.basisA α.1.2).map := (hGk_interS0 α.1.2).subset ⟨hG, hSt⟩
        have hleaf : y ∈ SmoothModelGrope4D.capsCarrier (G_kept α.1) := by
          rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G_kept α.1)]
          exact mem_iUnion.mpr ⟨α.2, by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A0 α).disc.agrees_boundary p⟩⟩
        exact Set.disjoint_left.mp (step1_grope_caps_disj_outerBdy (G_kept α.1)) hleaf hb0
      · rcases mem_iUnion.mp hD with ⟨h, hh⟩; exact Set.disjoint_left.mp (hD_Gk0 h.2 α.1.2) hh hG
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩; exact Set.disjoint_left.mp (hΔ_disj_Gk h α.1) hh hG
  have hD1t_rng_sub_B (β : B_idx) : Set.range (C_B1t β).disc.framing ⊆ U_open \ (Z_push ∪ Z_Gk) := by
    refine (u04B1_cap_range_sub (C_B1t β)).trans (union_subset ?_ ?_)
    · intro y hy; have h := hD1t_open (Sum.inr β) hy
      exact ⟨h.1, fun hz => h.2 (by rcases hz with ((hSt | hD) | hΔ) | hGk; exact Or.inl (Or.inl (Or.inl (Or.inl hSt))); exact Or.inl (Or.inr hD); exact Or.inr hΔ; exact Or.inl (Or.inl (Or.inl (Or.inr hGk))))⟩
    · intro y hy; have hS := hbB_sub_SB β hy
      refine ⟨hSB_sub_U β.1 hS, ?_⟩
      rintro (((hSt | hD) | hΔ) | hGk)
      · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB β.1.2) ∩ Z_stage := ⟨hSB_body_eq β.1 ▸ hS, hSt⟩
        have hb0 := (G.childB_inter_stage β.1.2).subset hm
        have htor : y ∈ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
          rcases β with ⟨h, l, side⟩; cases side
          · exact ((S_B h).basisA_subset_bdry l hy).1
          · exact ((S_B h).basisB_subset_bdry l hy).1
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B β.1) β.2.1) htor hb0
      · rcases mem_iUnion.mp hD with ⟨h, hh⟩
        by_cases heq : h.2 = β.1.2
        · have hhh : h = β.1 := by rcases h with ⟨⟨⟩, _⟩; rcases β with ⟨⟨⟨⟩, _⟩, _, _⟩; dsimp only at heq; subst heq; rfl
          subst hhh
          have htor : y ∈ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
            rcases β with ⟨h0, l, side⟩; cases side
            · exact ((S_B h0).basisA_subset_bdry l hy).1
            · exact ((S_B h0).basisB_subset_bdry l hy).1
          exact Set.disjoint_left.mp (hD_tor0 β.1.2 β.2.1) hh htor
        · exact Set.disjoint_left.mp (hD_oSB0 h.2 β.1.2 heq) hh hS
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩; exact Set.disjoint_left.mp (hΔ_disj_SB h β.1) hh hS
      · rcases mem_iUnion.mp hGk with ⟨h, hh⟩; exact Set.disjoint_left.mp (hGk_disj_SB h β.1) hh hS
  have hSum_eq : step1_sumCap C_A1t C_B1t = D1t := by funext i; cases i <;> rfl
  obtain ⟨C_A2_raw, hCA2r_disj_CB, -, -, hCA2r_open, hCA2r_disj_Zp, -⟩ :=
    step1_countable_push_A_off_B b_A b_B C_A1t C_B1t V_pushA V_pushB Z_push
      (fun _ => hU_open.sdiff hZpush_cl) (fun _ => hU_open.sdiff (hZpush_cl.union hZGk_cl))
      hD1t_rng_sub_A hD1t_rng_sub_B (locallyFinite_of_finite _) (locallyFinite_of_finite _)
      (fun _ => hU_K.mono_left sdiff_subset) (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left) (fun _ => disjoint_sdiff_left.mono_right subset_union_left)
      (fun i j hne => by
        rw [hSum_eq]
        exact Disjoint.mono_left (u04B1_cap_range_sub (D1t i)) (Disjoint.union_left
          (disjoint_sdiff_left.mono (hD1t_open i) ((hBdyD_sub_ZavoidT j).trans subset_union_left)) (hbAB_pw hne)))
      (fun i => by rw [hSum_eq]; exact hD1t_sFin i)
      (fun i j hne => by rw [hSum_eq]; exact hD1t_pFin i j hne)
      (fun i j k x y z h1 h2 h3 => by rw [hSum_eq]; exact hD1t_nt i j k x y z h1 h2 h3)
  let Z_CBcore : Set M := ⋃ β : B_idx, Set.range (C_B1t β).disc.core
  have hZCBcore_cl : IsClosed Z_CBcore := isClosed_iUnion_of_finite fun β => (isCompact_range (C_B1t β).disc.core.continuous).isClosed
  let Z_forb : Set M := Z_Gk ∪ Z_CBcore
  have hZforb_cl : IsClosed Z_forb := hZGk_cl.union hZCBcore_cl
  let V_tf2 : Set M := U_open \ (Z_push ∪ Z_forb)
  have hVtf2_open : IsOpen V_tf2 := hU_open.sdiff (hZpush_cl.union hZforb_cl)
  have hCA2r_open_Vtf2 (α : A_idx) :
      (C_A2_raw α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_tf2 := by
    intro y hy
    have hmem := hCA2r_open α hy
    have hU_and_Gk : y ∈ U_open ∧ y ∉ Z_Gk := by
      rcases hmem with h1 | h2
      · have h := hD1t_open (Sum.inl α) h1
        exact ⟨h.1, fun hGk => h.2 (Or.inl (Or.inl (Or.inl (Or.inr hGk))))⟩
      · rcases mem_iUnion₂.mp h2 with ⟨_, _, hV⟩
        exact ⟨hV.1, fun hGk => hV.2 (Or.inr hGk)⟩
    refine ⟨hU_and_Gk.1, fun hbad => ?_⟩
    rcases hbad with hZp | (hGk | hCB)
    · exact Set.disjoint_left.mp (hCA2r_disj_Zp α) (image_subset_range _ _ hy) hZp
    · exact hU_and_Gk.2 hGk
    · rcases mem_iUnion.mp hCB with ⟨β, hβ⟩
      exact Set.disjoint_left.mp (hCA2r_disj_CB α β) (image_subset_range _ _ hy) hβ
  obtain ⟨C_A2, hCA2_open, -, -, hCA2_sFin, -, hCA2_pFin, -⟩ :=
    step1_countable_tripleFree_caps orient b_A C_A2_raw (fun _ => V_tf2)
      (fun _ => hVtf2_open) hCA2r_open_Vtf2 (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ α' => disjoint_sdiff_left.mono_right ((hbA_sub_Gk α').trans
        ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α'.1).trans
          (subset_union_left.trans subset_union_right)))) hbA_pw
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_U, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds
      (fun h : H => (S_B h).toThickened.thickening) (fun _ => U_open)
      (fun h => (S_B h).toThickened.isCompact_thickening) (fun _ => hU_open)
      hSB_sub_U hSB_pw (locallyFinite_of_finite _)
  let Z_fix : Set M := Z_forb ∪ Z_push
  have hZfix_cl : IsClosed Z_fix := hZforb_cl.union hZpush_cl
  have hZCBcore_disj_core (h : H) : Disjoint Z_CBcore (S_B h).toThickened.coreSurface := by
    refine disjoint_iUnion_left.mpr fun β => Disjoint.mono_left
      ((C_B1t β).disc.range_core_subset.trans (u04B1_cap_range_sub (C_B1t β))) (Disjoint.union_left ?_ ?_)
    · exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr β))).mono_right
        (((S_B h).toThickened.coreSurface_subset.trans
          (subset_iUnion (fun h' => (S_B h').toThickened.thickening) h)).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    · by_cases heq : β.1 = h
      · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2
      · exact (hSB_pw heq).mono (hbB_sub_SB β) (S_B h).toThickened.coreSurface_subset
  have hZforb_disj_core (h : H) : Disjoint Z_forb (S_B h).toThickened.coreSurface :=
    Disjoint.union_left (disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right (S_B h).toThickened.coreSurface_subset)
      (hZCBcore_disj_core h)
  have hZfix_torInt (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint Z_fix ((S_B h).torusMap l '' modelPuncturedTorus4DInt) := by
    have hsub_tor := u04B1_torInt_sub_torus (S_B h) l
    have hsub_th := hsub_tor.trans (u04B1_torus_sub_thickening (S_B h) l)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right hsub_th
    · refine disjoint_iUnion_left.mpr fun β => Disjoint.mono_left
        ((C_B1t β).disc.range_core_subset.trans (u04B1_cap_range_sub (C_B1t β))) (Disjoint.union_left ?_ ?_)
      · exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr β))).mono_right
          ((hsub_th.trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) h)).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      · by_cases heq : β.1 = h
        · subst heq
          exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).1.mono_right
            (subset_iUnion (fun l' => (S_B β.1).torusMap l' '' modelPuncturedTorus4DInt) l)
        · exact (hSB_pw heq).mono (hbB_sub_SB β) hsub_th
    · rw [Set.disjoint_left]; intro y hySt hyT
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) ∩ Z_stage := ⟨hSB_body_eq h ▸ hsub_th hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) (hsub_tor hyT) ((G.childB_inter_stage h.2).subset hm)
    · refine disjoint_iUnion_left.mpr fun h' => ?_
      by_cases heq : h'.2 = h.2
      · have hhh : h' = h := by rcases h' with ⟨⟨⟩, _⟩; rcases h with ⟨⟨⟩, _⟩; subst heq; rfl
        subst hhh; exact (hD_tor0 h'.2 l).mono_right hsub_tor
      · exact (hD_oSB0 h'.2 h.2 heq).mono_right hsub_th
    · exact disjoint_iUnion_left.mpr fun h' => (hΔ_disj_SB h' h).mono_right hsub_th
  have hZfix_torCore (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint ((S_B h).torusMap l '' modelPuncturedTorusCore) Z_fix := by
    have hsub_core := u04B1_torCore_sub_coreSurface (S_B h) l
    have hsub_tor := u04B1_torCore_sub_torus (S_B h) l
    have hsub_th := hsub_tor.trans (u04B1_torus_sub_thickening (S_B h) l)
    refine Disjoint.union_right ((hZforb_disj_core h).symm.mono_left hsub_core)
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · rw [Set.disjoint_left]; intro y hyT hySt
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) ∩ Z_stage := ⟨hSB_body_eq h ▸ hsub_th hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) (hsub_tor hyT) ((G.childB_inter_stage h.2).subset hm)
    · refine disjoint_iUnion_right.mpr fun h' => ?_
      by_cases heq : h'.2 = h.2
      · have hhh : h' = h := by rcases h' with ⟨⟨⟩, _⟩; rcases h with ⟨⟨⟩, _⟩; subst heq; rfl
        subst hhh; exact (hD_tor0 h'.2 l).symm.mono_left hsub_tor
      · exact (hD_oSB0 h'.2 h.2 heq).symm.mono_left hsub_th
    · exact disjoint_iUnion_right.mpr fun h' => (hΔ_disj_SB h' h).symm.mono_left hsub_th
  have hCA2_rng_disj_Zpush (α : A_idx) : Disjoint (Set.range (C_A2 α).disc.framing) Z_push :=
    Disjoint.mono_left (u04B1_cap_range_sub (C_A2 α)) (Disjoint.union_left
      (disjoint_sdiff_left.mono (hCA2_open α) subset_union_left)
      (Set.disjoint_left.mpr fun y hy hZp => (hD1t_rng_sub_A α (by
        rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A1t α).disc.agrees_boundary p⟩)).2 hZp))
  have hCA2_rng_disj_CBcore (α : A_idx) : Disjoint (Set.range (C_A2 α).disc.framing) Z_CBcore :=
    Disjoint.mono_left (u04B1_cap_range_sub (C_A2 α)) (Disjoint.union_left
      (disjoint_sdiff_left.mono (hCA2_open α) (subset_union_right.trans subset_union_right))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hy hCB =>
        (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hCB)).2
          (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))
  obtain ⟨Φ_al, C_A3, -, hΦal_fix, hCA3_dif, hCA3_rng, -, hCA3_basis, hCA3_base, hCA3_tr, hCA3_finHits, hCA3_injHits⟩ :=
    step1_caps_align_transverse_to_SB_family S_B O_SB (fun _ => Z_fix)
      hOSB_open hOSB_th hOSB_pw (fun h => hU_K.mono_left (hOSB_U h)) (locallyFinite_of_finite _)
      (fun _ => hZfix_cl)
      (fun h => (G.stage.toThickened.basisB_subset h.2).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_right)))
      hZfix_torInt hZfix_torCore C_A2 (fun _ => Set.toFinite _)
      (fun α _ => (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (fun α h => by
        rw [Set.disjoint_left]; rintro y ⟨hyC, hyCore⟩ hZf
        rcases hZf with (hGk | hCB) | hZp
        · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩
          exact Set.disjoint_left.mp (hGk_disj_SB h' h) hh' ((S_B h).toThickened.coreSurface_subset hyCore)
        · exact Set.disjoint_left.mp (hCA2_rng_disj_CBcore α) ((C_A2 α).disc.range_core_subset hyC) hCB
        · exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ((C_A2 α).disc.range_core_subset hyC) hZp)
      (fun α h l side => (hCA2_rng_disj_CBcore α).mono (C_A2 α).disc.range_core_subset
        ((step1_basisCore_t1_subset_capCore (S_B h) l side (C_B1t ⟨h, l, side⟩)).trans
          (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨h, l, side⟩)))
      hCA2_sFin hCA2_pFin
  have hΨ_fix (α : A_idx) (x : M) (hx : x ∈ Z_fix) (Ψ : SmoothDiffeo4D M)
      (hOut : ∀ y, (∀ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty → y ∉ O_SB h) → Ψ y = y)
      (hIn : ∀ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty → ∀ y ∈ O_SB h, Ψ y = Φ_al h y) :
      Ψ x = x := by
    by_cases hex : ∃ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty ∧ x ∈ O_SB h
    · rcases hex with ⟨h, hh, hxO⟩; rw [hIn h hh x hxO, hΦal_fix h x hx]
    · push Not at hex; exact hOut x hex
  have hZstage_eq : Z_stage = ⋃ u : Unit, (G_u u).stage.toThickened.thickening := by
    ext y; simp only [Z_stage, G_u, mem_iUnion]; exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩
  obtain ⟨C_A4, hCA4_rng, -, hCA4_core, hCA4_basis, hCA4_open_Z⟩ :=
    step1_l17_4_tube_aligned_caps_off_bases G_u (fun _ j => Λ_B j) (fun _ j => (hB_bds j).2.2.1)
      (fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K)
      (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne)
      ε_ext δ_B' b_ext T_ext D_ext Δ_ext
      (fun h => (hBds0 h.2).1) (fun h => (hBds0 h.2).2.2.2.1.trans (by linarith [(hB_bds h.2).2.1]))
      (fun h => hT_D0 h.2) (fun h => (hD_pr0 h.2).1) (fun h => (hD_pr0 h.2).2)
      (fun h₁ h₂ hne => hD_oSB0 h₁.2 h₂.2 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h l => hD_tor0 h.2 l) (fun h p => hD_eq0 h.2 p) (fun h s hs hv => hD_hits0 h.2 s hs hv)
      hΔ_sub_U
      (fun h => (hΔ_open_disj_ZavoidT h).mono_right ((subset_iUnion (fun h' => Set.range (D_ext h').disc.framing) h).trans subset_union_right))
      hΔ_disj_SB O_SB hOSB_open hOSB_th hOSB_U hOSB_pw (locallyFinite_of_finite _)
      Z_forb Z_stage hZforb_cl hZstage_cl hZstage_eq hZforb_disj_core
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hD_Gk0 h.2 h'.2)
          (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyD hyCB =>
            (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hyCB)).2
              (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyD⟩))))))
        (hD_S0 h.2))
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hΔ_disj_Gk h h')
          (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyΔ hyCB =>
            (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hyCB)).2
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyΔ⟩)))))
        (hΔ_disj_stage h))
      C_A3
      (fun α => (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans subset_union_left))
      (fun α h => (hGk_disj_SB α.1 h).mono_left (hbA_sub_Gk α))
      (fun α => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hz; rw [hFr p] at hz
        have hfix : Ψ ((C_A2 α).disc.framing p) = Ψ (Ψ ((C_A2 α).disc.framing p)) :=
          (hΨ_fix α _ (hz.elim Or.inl fun hSt => Or.inr (Or.inl (Or.inl hSt))) Ψ hOut hIn).symm
        have hmem : (C_A2 α).disc.framing p ∈ Z_forb ∪ Z_stage :=
          (Ψ.toHomeomorph.injective hfix).symm ▸ hz
        exact (hCA2_open α ⟨p, hp, rfl⟩).2 (hmem.elim Or.inr fun hSt => Or.inl (Or.inl (Or.inl hSt))))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hd⟩)))) Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ⟨p, rfl⟩ (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, heq ▸ hd⟩))))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (Or.inr (Or.inr (mem_iUnion.mpr ⟨h, hd⟩))) Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ⟨p, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨h, heq ▸ hd⟩)))
      hCA3_basis hCA3_base hCA3_tr hCA3_finHits hCA3_injHits
      (fun _ => Set.toFinite _) (fun _ => Set.toFinite _)
  -- Step 8: Thin every `S_B j` preserving `Close3AStageThinOf` + `hSB_col`, and replace leaves of `G_kept j`!
  let A_cl : Set M := ⋃ α : A_idx, Set.range (C_A4 α).disc.framing
  have hAcl_cl : IsClosed A_cl := isClosed_iUnion_of_finite fun α => (isCompact_range (C_A4 α).disc.framing.continuous).isClosed
  have hCA2_rng_U (α : A_idx) : Set.range (C_A2 α).disc.framing ⊆ U_open :=
    (u04B1_cap_range_sub (C_A2 α)).trans (union_subset ((hCA2_open α).trans sdiff_subset)
      ((hbA_sub_Gk α).trans (hGk_sub_U α.1)))
  have hCA4_rng_U (α : A_idx) : Set.range (C_A4 α).disc.framing ⊆ U_open :=
    (hCA4_rng α).trans (union_subset
      ((hCA3_rng α).trans (union_subset (hCA2_rng_U α) (iUnion₂_subset fun h _ => hOSB_U h)))
      (iUnion₂_subset fun _ _ => Subset.rfl))
  have hAcl_disj_Zstage : Disjoint A_cl Z_stage := by
    refine disjoint_iUnion_left.mpr fun α => Disjoint.mono_left (u04B1_cap_range_sub (C_A4 α)) (Disjoint.union_left
      ((hCA4_open_Z α).mono_right subset_union_right)
      (Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_A α (by
        rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A1t α).disc.agrees_boundary p⟩)).2 (Or.inl (Or.inl hSt))))
  have hAcl_disj_CBcore : Disjoint A_cl Z_CBcore := by
    refine disjoint_iUnion_left.mpr fun α => Disjoint.mono_left (u04B1_cap_range_sub (C_A4 α)) (Disjoint.union_left
      ((hCA4_open_Z α).mono_right (subset_union_right.trans subset_union_left))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hy hCB =>
        (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hCB)).2
          (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))
  let G_B_pre (j : Fin g) : SmoothModelGrope4D (G.stage.toThickened.basisB j) 1 :=
    { stage := S_B ⟨(), j⟩
      childA := fun l => C_B1t ⟨⟨(), j⟩, l, false⟩
      childB := fun l => C_B1t ⟨⟨(), j⟩, l, true⟩
      childA_inter_stage := fun l => Set.inter_eq_left.mpr ((S_B ⟨(), j⟩).toThickened.basisA_subset l)
      childB_inter_stage := fun l => Set.inter_eq_left.mpr ((S_B ⟨(), j⟩).toThickened.basisB_subset l)
      child_body_pw := (S_B ⟨(), j⟩).toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hBeq : (S_B ⟨(), j⟩).toThickened.thickening ∪
            (⋃ l : Fin (S_B ⟨(), j⟩).toThickened.genus, Set.range ((S_B ⟨(), j⟩).toThickened.basisA l).map) ∪
            (⋃ l : Fin (S_B ⟨(), j⟩).toThickened.genus, Set.range ((S_B ⟨(), j⟩).toThickened.basisB l).map) =
            (S_B ⟨(), j⟩).toThickened.thickening :=
          Subset.antisymm (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => (S_B ⟨(), j⟩).toThickened.basisA_subset l))
            (iUnion_subset fun l => (S_B ⟨(), j⟩).toThickened.basisB_subset l))
            (subset_union_left.trans subset_union_left)
        change Disjoint _ ((S_B ⟨(), j⟩).toThickened.thickening ∪
          (⋃ l : Fin (S_B ⟨(), j⟩).toThickened.genus, Set.range ((S_B ⟨(), j⟩).toThickened.basisA l).map) ∪
          (⋃ l : Fin (S_B ⟨(), j⟩).toThickened.genus, Set.range ((S_B ⟨(), j⟩).toThickened.basisB l).map))
        rw [hBeq]
        cases x with
        | inl l =>
          exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, false⟩))).mono_right
            ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j⟩).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left)))
        | inr l =>
          exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, true⟩))).mono_right
            ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j⟩).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left))) }
  have hThinB_ex : ∀ j : Fin g,
      ∃ (δ_B_new ρ_B : ℝ) (G_thin : SmoothModelGrope4D (G.stage.toThickened.basisB j) 1),
        0 < δ_B_new ∧ δ_B_new ≤ δ_B j / 4 ∧ 0 < ρ_B ∧ ρ_B ≤ 1 / 2 ∧
        Close3AStageThinOf (G.childB j).stage G_thin.stage ρ_B ∧
        (∀ p : StandardHandle, 1 - δ_B_new / 4 ≤ ‖(p.1 : Euc2)‖ →
          G_thin.stage.baseMap (handleToEuc4 p) =
            G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))) ∧
        SmoothModelGrope4D.bodyCarrier G_thin ⊆ (S_B ⟨(), j⟩).toThickened.thickening ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_thin) A_cl ∧
        Disjoint (SmoothModelGrope4D.capsCarrier G_thin) A_cl ∧
        SmoothModelGrope4D.capsCarrier G_thin ⊆ U_open ∧
        SmoothModelGrope4D.openCapsCarrier G_thin ⊆
          SmoothModelGrope4D.capsCarrier (G_B_pre j) ∪ (O_SB ⟨(), j⟩ \ (Z_stage ∪ Z_Gk)) := fun j =>
    u04B1_thin_childB G.stage j (G_B_pre j) (hB_bds j).1 (hB_bds j).2.1 (hSB_col j)
      hAcl_cl hZstage_cl hZGk_cl (hOSB_open ⟨(), j⟩) (hU_K.mono_left (hOSB_U ⟨(), j⟩))
      (hOSB_U ⟨(), j⟩) (hOSB_th ⟨(), j⟩)
      (union_subset (iUnion_subset fun l => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, false⟩).trans sdiff_subset)
        (iUnion_subset fun l => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, true⟩).trans sdiff_subset))
      (disjoint_iUnion_right.mpr fun α => (hCA4_core α ⟨(), j⟩).symm)
      (hAcl_disj_Zstage.symm.mono_left (G.stage.toThickened.basisB_subset j))
      (disjoint_iUnion_left.mpr fun α => hCA4_basis α ⟨(), j⟩)
      (fun l side => by
        cases side
        · exact hAcl_disj_CBcore.symm.mono_left (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨⟨(), j⟩, l, false⟩)
        · exact hAcl_disj_CBcore.symm.mono_left (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨⟨(), j⟩, l, true⟩))
      (fun l => by
        rw [Set.disjoint_left]; intro y hyT hySt
        have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ Z_stage :=
          ⟨hSB_body_eq ⟨(), j⟩ ▸ u04B1_torus_sub_thickening (S_B ⟨(), j⟩) l hyT, hySt⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B ⟨(), j⟩) l) hyT ((G.childB_inter_stage j).subset hm))
      (fun l => disjoint_iUnion_right.mpr fun h' =>
        (hGk_disj_SB h' ⟨(), j⟩).symm.mono_left (u04B1_torus_sub_thickening (S_B ⟨(), j⟩) l))
  choose δ_B_new ρ_B G_B_new hδBn0 hδBn4 hρB0 hρB_half hThinB hColB hGBn_body hGBn_bodyA hGBn_capsA hGBn_capsU hGBn_open using hThinB_ex
  let G_A_new_sub (j : Fin g) :=
    SmoothModelGrope4D.replaceLeaves (G_kept ⟨(), j⟩) (fun ℓ => C_A4 ⟨⟨(), j⟩, ℓ⟩)
      (fun ℓ => (hCA4_open_Z ⟨⟨(), j⟩, ℓ⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j⟩).trans
          (subset_union_left.trans subset_union_left)))
  let G_A_new (j : Fin g) : SmoothModelGrope4D (G.stage.toThickened.basisA j) (a + 1) :=
    (G_A_new_sub j).1
  have hGAn_stage (j : Fin g) : (G_A_new j).stage = (G_kept ⟨(), j⟩).stage :=
    SmoothModelGrope4D.replaceLeaves_stage (G_kept ⟨(), j⟩) _ _
  have hGAn_body (j : Fin g) : SmoothModelGrope4D.bodyCarrier (G_A_new j) = SmoothModelGrope4D.bodyCarrier (G_kept ⟨(), j⟩) :=
    (G_A_new_sub j).2.1
  have hGAn_caps (j : Fin g) : SmoothModelGrope4D.capsCarrier (G_A_new j) =
      ⋃ ℓ : SmoothModelGrope4D.LeafIdx (G_kept ⟨(), j⟩), Set.range (C_A4 ⟨⟨(), j⟩, ℓ⟩).disc.framing :=
    (G_A_new_sub j).2.2.1
  have hGAn_open (j : Fin g) : SmoothModelGrope4D.openCapsCarrier (G_A_new j) =
      ⋃ ℓ : SmoothModelGrope4D.LeafIdx (G_kept ⟨(), j⟩), (C_A4 ⟨⟨(), j⟩, ℓ⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (G_A_new_sub j).2.2.2
  let G' : SmoothModelAsymGrope4D b (a + 1) 1 :=
    { stage := G.stage
      childA := G_A_new
      childB := G_B_new
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G_A_new j) ∩ G.stage.toThickened.thickening = _
        rw [hGAn_body j]; exact hGk_interS0 j
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ ((hGBn_body j).trans (le_of_eq (hSB_body_eq ⟨(), j⟩).symm))).trans
            (G.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B_new j)) (G.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne <;> dsimp only [Sum.elim]
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_A_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_A_new j₂))
          rw [hGAn_body, hGAn_body]; exact hGk_pw0 (fun h => hne (by subst h; rfl))
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_A_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_B_new j₂))
          rw [hGAn_body]; exact (hGk_SB0 j₁ j₂).mono_right (hGBn_body j₂)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_A_new j₂))
          rw [hGAn_body]; exact (hGk_SB0 j₂ j₁).symm.mono_left (hGBn_body j₁)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_B_new j₂))
          exact (hSB_pw (show (⟨(), j₁⟩ : H) ≠ ⟨(), j₂⟩ from fun h => hne (by cases h; rfl))).mono (hGBn_body j₁) (hGBn_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G_A_new j))
            (Z_stage ∪ (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_A_new j')) ∪
              (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_B_new j')))
          rw [hGAn_open j]
          refine disjoint_iUnion_left.mpr fun ℓ => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
          · exact (hCA4_open_Z ⟨⟨(), j⟩, ℓ⟩).mono_right subset_union_right
          · exact disjoint_iUnion_right.mpr fun j' => by
              rw [hGAn_body j']
              exact (hCA4_open_Z ⟨⟨(), j⟩, ℓ⟩).mono_right
                ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans
                  (subset_union_left.trans subset_union_left))
          · exact disjoint_iUnion_right.mpr fun j' =>
              (hGBn_bodyA j').symm.mono_left ((image_subset_range _ _).trans
                (subset_iUnion (fun α : A_idx => Set.range (C_A4 α).disc.framing) ⟨⟨(), j⟩, ℓ⟩))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G_B_new j))
            (Z_stage ∪ (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_A_new j')) ∪
              (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_B_new j')))
          refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
          · refine Disjoint.mono_left (hGBn_open j) (Disjoint.union_left ?_ (disjoint_sdiff_left.mono_right subset_union_left))
            refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
            · exact Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, false⟩ hy).2 (Or.inl (Or.inl (Or.inl hSt)))
            · exact Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, true⟩ hy).2 (Or.inl (Or.inl (Or.inl hSt)))
          · refine disjoint_iUnion_right.mpr fun j' => by
              rw [hGAn_body j']
              refine Disjoint.mono_left (hGBn_open j) (Disjoint.union_left ?_
                (disjoint_sdiff_left.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans subset_union_right)))
              refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
              · exact Set.disjoint_left.mpr fun y hy hGk => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, false⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨(), j'⟩, hGk⟩))
              · exact Set.disjoint_left.mpr fun y hy hGk => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, true⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨(), j'⟩, hGk⟩))
          · refine disjoint_iUnion_right.mpr fun j' => ?_
            by_cases hjj : j = j'
            · subst hjj; exact step1_grope_openCaps_disj_body (G_B_new j)
            · refine Disjoint.mono_left (hGBn_open j) (Disjoint.union_left ?_
                ((hOSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono sdiff_subset
                  ((hGBn_body j').trans (hOSB_th ⟨(), j'⟩))))
              refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
              · exact Disjoint.mono_left (u04B1_cap_range_sub (C_B1t ⟨⟨(), j⟩, l, false⟩)) (Disjoint.union_left
                  ((disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, false⟩))).mono_right
                    (((hGBn_body j').trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j'⟩)).trans
                      (subset_union_right.trans (subset_union_left.trans subset_union_left))))
                  ((hSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono
                    (hbB_sub_SB ⟨⟨(), j⟩, l, false⟩) (hGBn_body j')))
              · exact Disjoint.mono_left (u04B1_cap_range_sub (C_B1t ⟨⟨(), j⟩, l, true⟩)) (Disjoint.union_left
                  ((disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, true⟩))).mono_right
                    (((hGBn_body j').trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j'⟩)).trans
                      (subset_union_right.trans (subset_union_left.trans subset_union_left))))
                  ((hSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono
                    (hbB_sub_SB ⟨⟨(), j⟩, l, true⟩) (hGBn_body j'))) }
  refine ⟨G', rfl, δ_A_new, ρ_A, δ_B_new, ρ_B,
    fun j => ⟨(hBds0 j).2.2.2.2.2.1, (hBds0 j).2.2.2.2.2.2.1.trans (by linarith [(hA_bds j).2.1]),
      (hBds0 j).2.2.2.2.2.2.2.1, (hBds0 j).2.2.2.2.2.2.2.2,
      hδBn0 j, (hδBn4 j).trans (by linarith [(hB_bds j).2.1]), hρB0 j, hρB_half j⟩,
    fun j => by change Close3AStageThinOf (G.childA j).stage (G_A_new j).stage (ρ_A j); rw [hGAn_stage j]; exact hThinA j,
    hThinB,
    fun j p hp => by change (G_A_new j).stage.baseMap _ = _; rw [hGAn_stage j]; exact hColA j p hp,
    hColB, ?_, ?_, ?_⟩
  · rintro y ⟨((hyS | hyA) | hyB), hynb⟩
    · exact hBody_U ⟨Or.inl (Or.inl hyS), hynb⟩
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      change y ∈ SmoothModelGrope4D.bodyCarrier (G_A_new j) at hj
      rw [hGAn_body j] at hj; exact hGk_U0 j hj
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact hSB_sub_U ⟨(), j⟩ (hGBn_body j hj)
  · refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · change SmoothModelGrope4D.openCapsCarrier (G_A_new j) ⊆ U_open
      rw [hGAn_open j]; exact iUnion_subset fun ℓ => (image_subset_range _ _).trans (hCA4_rng_U ⟨⟨(), j⟩, ℓ⟩)
    · exact (step1_grope_openCaps_sub_caps (G_B_new j)).trans (hGBn_capsU j)
  · refine disjoint_iUnion_left.mpr fun j₁ => disjoint_iUnion_right.mpr fun j₂ => ?_
    change Disjoint (SmoothModelGrope4D.capsCarrier (G_A_new j₁)) (SmoothModelGrope4D.capsCarrier (G_B_new j₂))
    rw [hGAn_caps j₁]
    exact (hGBn_capsA j₂).symm.mono_left
      (iUnion_subset fun ℓ => subset_iUnion (fun α : A_idx => Set.range (C_A4 α).disc.framing) ⟨⟨(), j₁⟩, ℓ⟩)

/-! ## Section 4 — `thinNormal`-Preserving Local BKKPR Lemma 17.5 (`p1bStep3_uniEng_thin_local_l17_5`) -/

set_option maxHeartbeats 3600000 in
/-- **`thinNormal`-Preserving Local BKKPR Lemma 17.5 (`p1bStep3_uniEng_thin_local_l17_5`)**:
Raises every B-side child of a separated asymmetric grope `G` of type `(a + 1, 1)` to height `a + 2`
strictly inside `U_open`, preserving `G'.stage = G.stage`, `Close3AStageThinOf` on EVERY `childA j`
and `childB j`, and standardized `extBasisModel4D` collars! -/
theorem p1bStep3_uniEng_thin_local_l17_5
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b (a + 1) 1)
    {δ_A Λ_A δ_B Λ_B : Fin G.stage.toThickened.genus → ℝ}
    (hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2)
    (hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2)
    (hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childA j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G.childB j).stage.baseMap (handleToEuc4 p) =
        G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open)
    (hSep : Disjoint G.capsACarrier G.capsBCarrier) :
    ∃ (G' : SmoothModelAsymGrope4D b (a + 1) (a + 2)) (hSt : G'.stage = G.stage)
      (δ_A' ρ_A δ_B' ρ_B : Fin G.stage.toThickened.genus → ℝ),
      (∀ j, 0 < δ_A' j ∧ δ_A' j ≤ 1 / 8 ∧ 0 < ρ_A j ∧ ρ_A j ≤ 1 / 2 ∧
        0 < δ_B' j ∧ δ_B' j ≤ 1 / 8 ∧ 0 < ρ_B j ∧ ρ_B j ≤ 1 / 2) ∧
      (∀ j, Close3AStageThinOf (G.childA j).stage (G'.castChildA hSt j).stage (ρ_A j)) ∧
      (∀ j, Close3AStageThinOf (G.childB j).stage (G'.castChildB hSt j).stage (ρ_B j)) ∧
      (∀ j (p : StandardHandle), 1 - δ_A' j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (G'.castChildA hSt j).stage.baseMap (handleToEuc4 p) =
          G.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))) ∧
      (∀ j (p : StandardHandle), 1 - δ_B' j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (G'.castChildB hSt j).stage.baseMap (handleToEuc4 p) =
          G.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))) ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let g := G.stage.toThickened.genus
  let G_u : Unit → SmoothModelAsymGrope4D b (a + 1) 1 := fun _ => G
  let H := Σ u : Unit, Fin (G_u u).stage.toThickened.genus
  have : Finite H := inferInstance
  obtain ⟨ε_ext0, δ_B'0, b_ext0, δ_A_new, ρ_A, G_kept0, T_ext0, D_ext0,
      hBds0, hThinA, hColA, hGk_U0, hGk_openU0, hGk_interS0, hGk_pw0, hGk_SB0, hGk_o_Gk0, hGk_o_S0,
      hGk_c_SB0, hGk_c_TD0, hOpenA_Gk0, hOpenB_Gk0, hGk_c_capsB0, hT_sub0, hT_pw0, hT_Gk0, _, hT_S0, hT_SB0,
      hT_D0, hT_oD0, hD_pr0, hD_pw0, hD_Gk0, hD_S0, hD_oSB0, hD_tor0, hD_caps0, hT_openG0,
      hD_eq0, hD_hits0⟩ :=
    u04B1_prepare_exterior_thinNormal G hA_bds hB_bds hGA_col hSB_col U_open hU_open hU_K hBody_U hCaps_U
  let ε_ext (h : H) := ε_ext0 h.2
  let δ_B' (h : H) := δ_B'0 h.2
  let b_ext (h : H) := b_ext0 h.2
  let G_kept (h : H) := G_kept0 h.2
  let T_ext (h : H) := T_ext0 h.2
  let D_ext (h : H) := D_ext0 h.2
  let S_B (h : H) : SmoothModelSurfaceStage4D ((G_u h.1).stage.toThickened.basisB h.2) :=
    ((G_u h.1).childB h.2).stage
  have hSB_body_eq (h : H) : SmoothModelGrope4D.bodyCarrier ((G_u h.1).childB h.2) =
      (S_B h).toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening ((G_u h.1).childB h.2)
  have hSB_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (S_B h₁).toThickened.thickening (S_B h₂).toThickened.thickening := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne
    exact (G.child_body_pw (show (Sum.inr j₁ : Fin g ⊕ Fin g) ≠ Sum.inr j₂ from fun h => hne (by cases Sum.inr.inj h; rfl))).mono
      (le_of_eq (hSB_body_eq ⟨(), j₁⟩).symm) (le_of_eq (hSB_body_eq ⟨(), j₂⟩).symm)
  have hSB_sub_U (h : H) : (S_B h).toThickened.thickening ⊆ U_open := by
    intro y hy
    have hchild : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) := hSB_body_eq h ▸ hy
    refine hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨h.2, hchild⟩), fun hb => ?_⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) ∩ G.stage.toThickened.thickening :=
      ⟨hchild, G.stage.toThickened.bdry_subset hb⟩
    rw [G.childB_inter_stage h.2] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage h.2) ((G.stage.basisB_subset_bdry h.2 hm).1) hb
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_U, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun h : H => (S_B h).toThickened.thickening) (fun _ => U_open)
      (fun h => (S_B h).toThickened.isCompact_thickening) (fun _ => hU_open)
      hSB_sub_U hSB_pw (locallyFinite_of_finite _)
  obtain ⟨V_ext, hVext_open, hVext_D, hVext_U, hVext_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun h : H => Set.range (D_ext h).disc.framing) (fun _ => U_open)
      (fun h => isCompact_range (D_ext h).disc.framing.continuous) (fun _ => hU_open)
      (fun h => (hD_pr0 h.2).2)
      (fun h₁ h₂ hne => hD_pw0 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (locallyFinite_of_finite _)
  -- Step 3: Triple-free prep + unembed + align all B-caps `C_B0 → C_B0t → C_B1 → C_B3`!
  let B_idx := Σ h : H, Fin (S_B h).toThickened.genus × Bool
  have : Finite B_idx := inferInstance
  let b_orig (β : B_idx) : FramedDiskBoundary M K :=
    if β.2.2 then (S_B β.1).toThickened.basisB β.2.1 else (S_B β.1).toThickened.basisA β.2.1
  let C_B0 (β : B_idx) : SmoothCap4D (b_orig β) :=
    match β with
    | ⟨h, l, false⟩ => ((G_u h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((G_u h.1).childB h.2).childB l
  have hbOrig_sub_tor (β : B_idx) : Set.range (b_orig β).map ⊆ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
    rcases β with ⟨h, l, side⟩; cases side
    · exact fun _ hy => ((S_B h).basisA_subset_bdry l hy).1
    · exact fun _ hy => ((S_B h).basisB_subset_bdry l hy).1
  have hbOrig_sub_SB (β : B_idx) : Set.range (b_orig β).map ⊆ (S_B β.1).toThickened.thickening :=
    (hbOrig_sub_tor β).trans (u04B1_torus_sub_thickening (S_B β.1) β.2.1)
  have hbOrig_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Set.range (b_orig β₁).map) (Set.range (b_orig β₂).map) := by
    rintro ⟨h₁, l₁, s₁⟩ ⟨h₂, l₂, s₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh
      let toSum : Fin (S_B h₁).toThickened.genus × Bool →
          Fin (S_B h₁).toThickened.genus ⊕ Fin (S_B h₁).toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq <;> subst heq <;> rfl)
      have h0 := (S_B h₁).toThickened.basis_pairwiseDisjoint hneS
      cases s₁ <;> cases s₂ <;> simpa [b_orig, toSum] using h0
    · exact (hSB_pw hh).mono (hbOrig_sub_SB _) (hbOrig_sub_SB _)
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (G_kept h)
  let Z_stage : Set M := G.stage.toThickened.thickening
  let Z_capsAk : Set M := ⋃ h : H, SmoothModelGrope4D.capsCarrier (G_kept h)
  let Z_capsA : Set M := G.capsACarrier ∪ Z_capsAk
  let Z_openCapsA : Set M := G.openCapsACarrier ∪ ⋃ h : H, SmoothModelGrope4D.openCapsCarrier (G_kept h)
  let Z_Dext : Set M := ⋃ h : H, Set.range (D_ext h).disc.framing
  let Z_Text : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (T_ext h)
  let Z_SB : Set M := ⋃ h : H, (S_B h).toThickened.thickening
  let Z_base : Set M := Z_Gk ∪ Z_stage ∪ Z_capsA ∪ Z_Dext ∪ Z_Text
  have hZGk_cl : IsClosed Z_Gk := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (G_kept h)).isClosed
  have hZstage_cl : IsClosed Z_stage := G.stage.toThickened.isCompact_thickening.isClosed
  have hZcapsAk_cl : IsClosed Z_capsAk := isClosed_iUnion_of_finite fun h => (step1_isCompact_gropeCaps (G_kept h)).isClosed
  have hZcapsA_cl : IsClosed Z_capsA :=
    (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G.childA j)).isClosed.union hZcapsAk_cl
  have hZDext_cl : IsClosed Z_Dext := isClosed_iUnion_of_finite fun h => (isCompact_range (D_ext h).disc.framing.continuous).isClosed
  have hZText_cl : IsClosed Z_Text := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext h)).isClosed
  have hZSB_cl : IsClosed Z_SB := isClosed_iUnion_of_finite fun h => (S_B h).toThickened.isCompact_thickening.isClosed
  have hZbase_cl : IsClosed Z_base := (((hZGk_cl.union hZstage_cl).union hZcapsA_cl).union hZDext_cl).union hZText_cl
  have hOpen_disj_Gbody : Disjoint (G.openCapsACarrier ∪ G.openCapsBCarrier) G.bodyCarrier :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))
  have hZcapsA_disj_SB (h : H) : Disjoint Z_capsA (S_B h).toThickened.thickening := by
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun h' => hGk_c_SB0 h'.2 h.2)
    refine disjoint_iUnion_left.mpr fun j => Disjoint.mono_left (l17_5_grope_caps_sub_open_union_body (G.childA j)) ?_
    refine Disjoint.union_left ?_ ?_
    · exact hOpen_disj_Gbody.mono
        (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, hy⟩))
        (fun _ hy => Or.inr (mem_iUnion.mpr ⟨h.2, hSB_body_eq h ▸ hy⟩))
    · exact (G.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr h.2 from Sum.inl_ne_inr)).mono_right
        (le_of_eq (hSB_body_eq h).symm)
  have hZbase_disj_tor (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint Z_base ((S_B h).torusMap l '' modelPuncturedTorus4D) := by
    have hsub := u04B1_torus_sub_thickening (S_B h) l
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun h' => (hGk_SB0 h'.2 h.2).mono_right hsub
    · rw [Set.disjoint_left]; intro y hySt hyT
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB h.2) ∩ Z_stage := ⟨hSB_body_eq h ▸ hsub hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) hyT ((G.childB_inter_stage h.2).subset hm)
    · exact (hZcapsA_disj_SB h).mono_right hsub
    · refine disjoint_iUnion_left.mpr fun h' => ?_
      by_cases heq : h'.2 = h.2
      · have hhh : h' = h := by rcases h' with ⟨⟨⟩, _⟩; rcases h with ⟨⟨⟩, _⟩; subst heq; rfl
        subst hhh; exact hD_tor0 h'.2 l
      · exact (hD_oSB0 h'.2 h.2 heq).mono_right hsub
    · exact disjoint_iUnion_left.mpr fun h' => (hT_SB0 h'.2 h.2).mono_right hsub
  have hCB0_open_Vtf (β : B_idx) :
      (C_B0 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ (Z_base ∪ Z_SB) := by
    intro y hy
    have hyO : y ∈ G.openCapsBCarrier := by
      rcases β with ⟨⟨⟨⟩, j⟩, l, side⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      cases side
      · exact Or.inl (mem_iUnion.mpr ⟨l, hy⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
    have hyC : y ∈ G.capsBCarrier := by
      rcases mem_iUnion.mp hyO with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps (G.childB j) hj⟩
    refine ⟨hCaps_U (Or.inr hyO), ?_⟩
    rintro (((((hGk | hSt) | (hCA | hCAk)) | hD) | hT) | hSB)
    · rcases mem_iUnion.mp hGk with ⟨h, hh⟩; exact Set.disjoint_left.mp (hOpenB_Gk0 h.2) hyO hh
    · exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inr hyO) (Or.inl (Or.inl hSt))
    · exact Set.disjoint_left.mp hSep hCA hyC
    · rcases mem_iUnion.mp hCAk with ⟨h, hh⟩; exact Set.disjoint_left.mp (hGk_c_capsB0 h.2 hSep) hh hyC
    · rcases mem_iUnion.mp hD with ⟨h, hh⟩; exact Set.disjoint_left.mp (hD_caps0 h.2) hh (Or.inr hyC)
    · rcases mem_iUnion.mp hT with ⟨h, hh⟩; exact Set.disjoint_left.mp (hT_openG0 h.2) hh (Or.inr hyO)
    · rcases mem_iUnion.mp hSB with ⟨h, hh⟩
      exact Set.disjoint_left.mp hOpen_disj_Gbody (Or.inr hyO) (Or.inr (mem_iUnion.mpr ⟨h.2, hSB_body_eq h ▸ hh⟩))
  obtain ⟨C_B0t, hCB0t_open, -, -, hCB0t_sFin, -, hCB0t_pFin, hCB0t_nt⟩ :=
    step1_countable_tripleFree_caps orient b_orig C_B0 (fun _ => U_open \ (Z_base ∪ Z_SB))
      (fun _ => hU_open.sdiff (hZbase_cl.union hZSB_cl)) hCB0_open_Vtf
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ β => disjoint_sdiff_left.mono_right ((hbOrig_sub_SB β).trans
        ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β.1).trans subset_union_right)))
      hbOrig_pw
  have hCB0t_sub_Ubase (β : B_idx) : Set.range (C_B0t β).disc.framing ⊆ U_open \ Z_base := by
    refine (u04B1_cap_range_sub (C_B0t β)).trans (union_subset ?_ ?_)
    · exact (hCB0t_open β).trans (sdiff_subset_sdiff_right subset_union_left)
    · exact fun y hy => ⟨hSB_sub_U β.1 (hbOrig_sub_SB β hy),
        Set.disjoint_left.mp (hZbase_disj_tor β.1 β.2.1).symm (hbOrig_sub_tor β hy)⟩
  obtain ⟨η, hη0, hη32, C_B1, hCB1_inj, hCB1_pw, hCB1_rng, hCB1_col_ex, hCB1_disj_Zb, -⟩ :=
    step1_countable_unembed_caps_to_embedded_disjoint b_orig C_B0t (fun _ => U_open \ Z_base) Z_base
      (fun _ => hU_open.sdiff hZbase_cl) hCB0t_sub_Ubase (locallyFinite_of_finite _)
      (fun _ => hU_K.mono_left sdiff_subset) (fun _ => disjoint_sdiff_left)
      (fun β₁ β₂ hne => Disjoint.mono_left (u04B1_cap_range_sub (C_B0t β₁)) (Disjoint.union_left
        ((disjoint_sdiff_left.mono_left (hCB0t_open β₁)).mono_right ((hbOrig_sub_SB β₂).trans
          ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β₂.1).trans subset_union_right)))
        (hbOrig_pw hne)))
      hCB0t_sFin hCB0t_pFin hCB0t_nt
  choose r_in hrin0 hrin1 hCB1_col_sub using hCB1_col_ex
  have hCB1_sub_U (β : B_idx) : Set.range (C_B1 β).disc.framing ⊆ U_open :=
    (hCB1_rng β).trans (union_subset ((hCB0t_sub_Ubase β).trans sdiff_subset)
      (iUnion₂_subset fun _ _ => sdiff_subset))
  obtain ⟨-, C_B3, -, -, hCB3_inj, hCB3_pw, -, hCB3_col_eq, hCB3_rng, hCB3_disj_Zb,
      hCB3_basis, hCB3_base, hCB3_tr, hCB3_finHits⟩ :=
    step1_l17_5_align_embedded_B_caps S_B O_SB hOSB_open hOSB_th hOSB_pw
      (fun h => hU_K.mono_left (hOSB_U h)) (locallyFinite_of_finite _)
      Z_base hZbase_cl
      (fun h => (G.stage.toThickened.basisB_subset h.2).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (fun h l => (hZbase_disj_tor h l).mono_right (u04B1_torInt_sub_torus (S_B h) l))
      (fun h l => (hZbase_disj_tor h l).symm.mono_left (u04B1_torCore_sub_torus (S_B h) l))
      η hη0 hη32 C_B1 r_in hrin0 hrin1 hCB1_inj hCB1_pw (locallyFinite_of_finite _)
      (fun β h => ((disjoint_sdiff_left.mono_left (hCB0t_open β)).mono_right
        ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans subset_union_right)).mono_left (hCB1_col_sub β))
      hCB1_disj_Zb (fun _ => Set.toFinite _)
  have hCB3_sub_U (β : B_idx) : Set.range (C_B3 β).disc.framing ⊆ U_open :=
    (hCB3_rng β).trans (union_subset (hCB1_sub_U β) (iUnion₂_subset fun h _ => hOSB_U h))
  -- Step 4: Tube `C_B3` into height-`(a + 1)` gropes `G_out` via `step1_l17_5_tube_aligned_caps_to_gropes`!
  let b_sub (β : B_idx) : FramedDiskBoundary M K := (b_orig β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β)
  have hbSub_sub_orig (β : B_idx) : Set.range (b_sub β).map ⊆ Set.range (b_orig β).map :=
    Set.range_comp_subset_range _ (b_orig β).map
  let Z_bsub : Set M := ⋃ β : B_idx, Set.range (b_sub β).map
  have hZbsub_cl : IsClosed Z_bsub := isClosed_iUnion_of_finite fun β => isCompact_range (b_sub β).isEmbedding.continuous |>.isClosed
  let Z_forb : Set M := Z_Gk ∪ Z_bsub
  have hZforb_cl : IsClosed Z_forb := hZGk_cl.union hZbsub_cl
  have hZstage_eq : Z_stage = ⋃ u : Unit, (G_u u).stage.toThickened.thickening := by
    ext y; simp only [Z_stage, G_u, mem_iUnion]; exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩
  have hZopen_sub_caps : Z_openCapsA ⊆ Z_capsA :=
    union_subset_union
      (iUnion_mono fun j => step1_grope_openCaps_sub_caps (G.childA j))
      (iUnion_mono fun h => step1_grope_openCaps_sub_caps (G_kept h))
  obtain ⟨G_out, hGout_pw, hGout_body, hGout_caps, hGout_open, hGout_open_body,
      hGout_body_openA, hGout_body_core, hGout_sdiff_basis, hGout_sdiff_Z,
      hGout_caps_core, hGout_caps_basis, hGout_Kinner_cl⟩ :=
    step1_l17_5_tube_aligned_caps_to_gropes G_u (fun _ j => Λ_B j) (fun _ j => (hB_bds j).2.2.1)
      (fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K) (locallyFinite_of_finite _)
      (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne)
      ε_ext δ_B' b_ext T_ext D_ext V_ext
      (fun h => (hBds0 h.2).1) (fun h => (hBds0 h.2).2.2.2.1.trans (by linarith [(hB_bds h.2).2.1]))
      hVext_open hVext_U hVext_pw hVext_D
      (fun h => hT_D0 h.2)
      (fun h₁ h₂ hne => hT_oD0 h₁.2 h₂.2 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h₁ h₂ hne => hT_pw0 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h => (hD_pr0 h.2).1)
      (fun h₁ h₂ hne => hD_pw0 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h => (hT_sub0 h.2).1)
      (fun h₁ h₂ => hT_SB0 h₁.2 h₂.2)
      (fun h₁ h₂ hne => hD_oSB0 h₁.2 h₂.2 (fun h => hne (by rcases h₁ with ⟨⟨⟩, _⟩; rcases h₂ with ⟨⟨⟩, _⟩; subst h; rfl)))
      (fun h l => hD_tor0 h.2 l)
      (fun h p => hD_eq0 h.2 p) (fun h s hs hv => hD_hits0 h.2 s hs hv)
      O_SB hOSB_open hOSB_th hOSB_U hOSB_pw (locallyFinite_of_finite _)
      Z_forb Z_stage Z_capsA Z_openCapsA hZforb_cl hZstage_cl hZcapsA_cl hZstage_eq hZopen_sub_caps
      (fun h => Disjoint.union_left
        (disjoint_iUnion_left.mpr fun h' => (hGk_SB0 h'.2 h.2).mono_right (S_B h).toThickened.coreSurface_subset)
        (disjoint_iUnion_left.mpr fun β => by
          by_cases heq : β.1 = h
          · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2.mono_left (hbSub_sub_orig β)
          · exact (hSB_pw heq).mono ((hbSub_sub_orig β).trans (hbOrig_sub_SB β)) (S_B h).toThickened.coreSurface_subset))
      hZcapsA_disj_SB
      (fun h => Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hD_Gk0 h.2 h'.2)
          (disjoint_iUnion_right.mpr fun β => by
            by_cases heq : h = β.1
            · subst heq; exact (hD_tor0 β.1.2 β.2.1).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_tor β))
            · exact (hD_oSB0 h.2 β.1.2 (fun he => heq (by rcases h with ⟨⟨⟩, _⟩; rcases β with ⟨⟨⟨⟩, _⟩, _, _⟩; dsimp only at he; subst he; rfl))).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_SB β))))
        (hD_S0 h.2))
        (Disjoint.union_right ((hD_caps0 h.2).mono_right subset_union_left)
          (disjoint_iUnion_right.mpr fun h' => (hGk_c_TD0 h'.2 h.2).symm.mono_left subset_union_right)))
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hT_Gk0 h.2 h'.2)
          (disjoint_iUnion_right.mpr fun β => (hT_SB0 h.2 β.1.2).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_SB β))))
        (hT_S0 h.2))
      (fun h => ((hT_sub0 h.2).2.2.trans (subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier (G.childA j)) h.2)).trans subset_union_left)
      (fun h => Disjoint.union_right ((hT_openG0 h.2).mono_right subset_union_left)
        (disjoint_iUnion_right.mpr fun h' =>
          (hGk_c_TD0 h'.2 h.2).symm.mono subset_union_left (step1_grope_openCaps_sub_caps (G_kept h'))))
      C_B3 r_in hrin0 hrin1 hCB3_inj hCB3_pw (locallyFinite_of_finite _)
      (fun β h => by
        have hEq : (C_B3 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} =
            (C_B1 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} := by
          ext y; constructor <;> rintro ⟨p, hp, rfl⟩
          · exact ⟨p, hp, (hCB3_col_eq β p hp.1).symm⟩
          · exact ⟨p, hp, hCB3_col_eq β p hp.1⟩
        rw [hEq]
        exact ((disjoint_sdiff_left.mono_left (hCB0t_open β)).mono_right
          ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans subset_union_right)).mono_left (hCB1_col_sub β))
      (fun β => (subset_iUnion (fun γ : B_idx => Set.range (b_sub γ).map) β).trans subset_union_right)
      (fun β h => by
        by_cases heq : β.1 = h
        · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2.mono_left (hbSub_sub_orig β)
        · exact (hSB_pw heq).mono ((hbSub_sub_orig β).trans (hbOrig_sub_SB β)) (S_B h).toThickened.coreSurface_subset)
      (fun β => Disjoint.union_right
        (Disjoint.union_right
          ((hCB3_disj_Zb β).mono (image_subset_range _ _)
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
          (disjoint_iUnion_right.mpr fun γ => by
            by_cases heq : γ = β
            · subst heq; exact (C_B3 γ).open_disj_bdy
            · exact (hCB3_pw (Ne.symm heq)).mono (image_subset_range _ _)
                (fun _ h => by rcases h with ⟨p, hp⟩; exact ⟨p.1, ((C_B3 γ).disc.agrees_boundary p).trans hp⟩)))
        ((hCB3_disj_Zb β).mono (image_subset_range _ _)
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (fun β => (hCB3_disj_Zb β).mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (fun β h => (hCB3_disj_Zb β).mono_right ((subset_iUnion (fun h' => Set.range (D_ext h').disc.framing) h).trans
        (subset_union_right.trans subset_union_left)))
      (fun β h => (hCB3_disj_Zb β).mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (T_ext h')) h).trans subset_union_right))
      hCB3_basis hCB3_base hCB3_tr hCB3_finHits (fun _ => Set.toFinite _) (fun _ => Set.toFinite _)
  have hGout_body_U (β : B_idx) : SmoothModelGrope4D.bodyCarrier (G_out β) ⊆ U_open :=
    (hGout_body β).trans (union_subset (hCB3_sub_U β) (iUnion₂_subset fun _ _ => Subset.rfl))
  have hGout_open_U (β : B_idx) : SmoothModelGrope4D.openCapsCarrier (G_out β) ⊆ U_open :=
    (hGout_open β).trans (union_subset ((image_subset_range _ _).trans (hCB3_sub_U β))
      (union_subset (subset_union_left.trans hCaps_U) (iUnion_subset fun h => hGk_openU0 h.2)))
  -- Step 5: Thin every `S_B h` preserving `Close3AStageThinOf` + `hSB_col`, extend every `G_out β`, assemble `G'`!
  let Z_glob : Set M := Z_Gk ∪ Z_stage ∪ Z_capsAk
  have hZglob_cl : IsClosed Z_glob := (hZGk_cl.union hZstage_cl).union hZcapsAk_cl
  have hZglob_sub_Zbase : Z_glob ⊆ Z_base := by
    rintro y ((hG | hSt) | hCAk)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hG)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hSt)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hCAk)))
  have hGout_body_disj_Zglob (β : B_idx) : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) Z_glob := by
    have hdisj_GkSt : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (Z_Gk ∪ Z_stage) := by
      rw [Set.disjoint_left]; intro y hyG hyZ
      by_cases hb : y ∈ Set.range (b_sub β).map
      · exact Set.disjoint_left.mp ((hZbase_disj_tor β.1 β.2.1).mono_left
          (union_subset (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
          hyZ (hbOrig_sub_tor β (hbSub_sub_orig β hb))
      · exact Set.disjoint_left.mp (hGout_sdiff_Z β) ⟨hyG, hb⟩ (hyZ.elim (Or.inl ∘ Or.inl) Or.inr)
    refine Disjoint.union_right hdisj_GkSt (disjoint_iUnion_right.mpr fun h => ?_)
    refine Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (G_kept h)) (Disjoint.union_right ?_ ?_)
    · exact (hGout_body_openA β).mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.openCapsCarrier (G_kept h')) h).trans subset_union_right)
    · exact hdisj_GkSt.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) h).trans subset_union_left)
  have hGout_caps_disj_stage (β : B_idx) : Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) Z_stage := by
    refine Disjoint.mono_left (hGout_caps β) (Disjoint.union_left ?_ (disjoint_iUnion₂_left.mpr fun h _ => ?_))
    · exact (hCB3_disj_Zb β).mono (image_subset_range _ _)
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    · exact (step1_asymGrope_allCaps_disj_stages G_u (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne)
        (fun _ _ => hOpen_disj_Gbody) () ()).mono_left
        (((hT_sub0 h.2).2.1.trans (subset_iUnion (fun j => SmoothModelGrope4D.capsCarrier (G.childA j)) h.2)).trans subset_union_left)
  let K_inner (β : B_idx) : Set M :=
    (SmoothModelGrope4D.bodyCarrier (G_out β) ∩ (S_B β.1).toThickened.thickening) \ Set.range (b_sub β).map
  let A_cl (h : H) : Set M :=
    (⋃ β : B_idx, if β.1 = h then K_inner β else SmoothModelGrope4D.bodyCarrier (G_out β)) ∪
    (⋃ β : B_idx, SmoothModelGrope4D.capsCarrier (G_out β))
  have hThin_ex : ∀ h : H,
      ∃ (δ_raw ρ_max : ℝ) (hδ0 : 0 < δ_raw) (hδ8 : δ_raw ≤ 1 / 8)
        (_hρmax0 : 0 < ρ_max) (hρmax_half : ρ_max ≤ 1 / 2),
        ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_max),
          let S_thin := (S_B h).thinNormal ρ hρ0 (by linarith)
            (step1_collarFixedThinScalar δ_raw ρ) (contDiff_step1_collarFixedThinScalar δ_raw ρ)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
            (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
            (step1_collarFixedThinScalar_seam (S_B h).genus_pos hδ0 hδ8)
          Disjoint S_thin.toThickened.thickening (A_cl h) ∧
          (∀ l : Fin (S_B h).toThickened.genus,
            Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) (A_cl h)) := fun h => by
    have hAcl_cl : IsClosed (A_cl h) :=
      (isClosed_iUnion_of_finite fun β => by
        by_cases hbh : β.1 = h
        · simp only [hbh, ↓reduceIte]; exact hGout_Kinner_cl β β.1
        · simp only [hbh, ↓reduceIte]; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_out β)).isClosed).union
        (isClosed_iUnion_of_finite fun β => (step1_isCompact_gropeCaps (G_out β)).isClosed)
    have hAcl_core : Disjoint (S_B h).toThickened.coreSurface (A_cl h) :=
      Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          by_cases hbh : β.1 = h
          · simp only [hbh, ↓reduceIte]; exact (hGout_body_core β h).symm.mono_right (sdiff_subset.trans inter_subset_left)
          · simp only [hbh, ↓reduceIte]; exact (hGout_body_core β h).symm)
        (disjoint_iUnion_right.mpr fun β => (hGout_caps_core β h).symm)
    have hAcl_bdy : Disjoint (Set.range (G.stage.toThickened.basisB h.2).map) (A_cl h) := by
      have hb_st : Set.range (G.stage.toThickened.basisB h.2).map ⊆ Z_stage := G.stage.toThickened.basisB_subset h.2
      refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          by_cases hbh : β.1 = h
          · simp only [hbh, ↓reduceIte]
            exact (hGout_body_disj_Zglob β).symm.mono (hb_st.trans (subset_union_right.trans subset_union_left))
              (sdiff_subset.trans inter_subset_left)
          · simp only [hbh, ↓reduceIte]
            exact (hGout_body_disj_Zglob β).symm.mono_left (hb_st.trans (subset_union_right.trans subset_union_left)))
        (disjoint_iUnion_right.mpr fun β => (hGout_caps_disj_stage β).symm.mono_left hb_st)
    exact step1_thinNormal_disj_closed (S_B h) (A_cl h) hAcl_cl hAcl_core hAcl_bdy
  choose δ_raw ρ_max hδr0 hδr8 hρmax0 hρmax_half hThinProp using hThin_ex
  let δ_col (h : H) : ℝ := min (δ_raw h) (δ_B h.2 / 4)
  have hδ0 (h : H) : 0 < δ_col h := lt_min (hδr0 h) (by positivity [(hB_bds h.2).1])
  have hδ_raw_le (h : H) : δ_col h ≤ δ_raw h := min_le_left _ _
  have hδ_B4_le (h : H) : δ_col h ≤ δ_B h.2 / 4 := min_le_right _ _
  have hδ8 (h : H) : δ_col h ≤ 1 / 8 := (hδ_raw_le h).trans (hδr8 h)
  let ρ (h : H) : ℝ := ρ_max h / 2
  have hρ0 (h : H) : 0 < ρ h := half_pos (hρmax0 h)
  have hρ_le (h : H) : ρ h ≤ ρ_max h := half_le_self (hρmax0 h).le
  have hρ_half (h : H) : ρ h ≤ 1 / 2 := (hρ_le h).trans (hρmax_half h)
  have hρ_lt1 (h : H) : ρ h < 1 := by linarith [hρ_half h]
  have h2ρ_lt1 (h : H) : 2 * ρ h < 1 := by
    have : 2 * ρ h = ρ_max h := by dsimp only [ρ]; ring
    linarith [hρmax_half h]
  let S_thin (h : H) : SmoothModelSurfaceStage4D ((G_u h.1).stage.toThickened.basisB h.2) :=
    (S_B h).thinNormal (ρ h) (hρ0 h) (by linarith [hρ_half h])
      (step1_collarFixedThinScalar (δ_col h) (ρ h)) (contDiff_step1_collarFixedThinScalar (δ_col h) (ρ h))
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half h]) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half h]) u).2)
      (step1_collarFixedThinScalar_bdy (hδ0 h) (by linarith [hδ8 h]))
      (step1_collarFixedThinScalar_seam (S_B h).genus_pos (hδ0 h) (hδ8 h))
  have hSthin_disj_A (h : H) : Disjoint (S_thin h).toThickened.thickening (A_cl h) :=
    (hThinProp h (ρ h) (hρ0 h) (hρ_le h)).1.mono_left
      (close3A_thinNormal_mono_delta (S_B h) (hδ0 h) (hδ_raw_le h) (hδr8 h) (hρ0 h) (by linarith [hρ_half h]))
  have h2ρ_disj_A (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ h}) (A_cl h) :=
    (hThinProp h (ρ h) (hρ0 h) (hρ_le h)).2 l
  have hSthin_sub_SB (h : H) : (S_thin h).toThickened.thickening ⊆ (S_B h).toThickened.thickening :=
    (S_B h).thinNormal_thickening_subset (ρ h) (hρ0 h) (by linarith [hρ_half h]) _ _ _ _ _ _
  have hSthin_col (h : H) : ∀ p : StandardHandle, 1 - δ_col h / 4 ≤ ‖(p.1 : Euc2)‖ →
      (S_thin h).baseMap (handleToEuc4 p) =
        G.stage.torusMap h.2 (extBasisModel4D true (collarLinMap (Λ_B h.2) (handleToEuc4 p))) := by
    intro p hp
    have h1 : step1_collarFixedThinScalar (δ_col h) (ρ h) p.1.1 = 1 :=
      step1_collarFixedThinScalar_eq_one (hδ0 h) (by linarith [hδ8 h]) (by linarith [hδ0 h, hp])
    change (S_B h).baseMap (baseNormalScale4D (step1_collarFixedThinScalar (δ_col h) (ρ h)) (handleToEuc4 p)) = _
    have hb : baseNormalScale4D (step1_collarFixedThinScalar (δ_col h) (ρ h)) (handleToEuc4 p) = handleToEuc4 p := by
      unfold baseNormalScale4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1, one_smul]
    rw [hb]; exact hSB_col h.2 p (by linarith [hδ_B4_le h, (hB_bds h.2).1, hp])
  let Band : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let Col (β : B_idx) : Set M := (S_B β.1).torusMap β.2.1 '' (thinCollarModel4D (ρ β.1) β.2.2 '' Band)
  have hCol_sub_tor (β : B_idx) : Col β ⊆ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2, rfl⟩
  have hCol_sub_SB (β : B_idx) : Col β ⊆ (S_B β.1).toThickened.thickening :=
    (hCol_sub_tor β).trans (u04B1_torus_sub_thickening (S_B β.1) β.2.1)
  have hCol_cpt (β : B_idx) : IsCompact (Col β) := by
    have hBand_dom : Band ⊆ thinCollarDom (ρ β.1) := fun _ hz =>
      thinCollarDom_of_band (hρ0 β.1) (hρ_lt1 β.1) hz.1 hz.2.1 hz.2.2
    have hMid_cpt : IsCompact (thinCollarModel4D (ρ β.1) β.2.2 '' Band) :=
      u04B1_isCompact_collarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn (ρ β.1) β.2.2).continuousOn.mono hBand_dom)
    exact hMid_cpt.image_of_continuousOn
      (((S_B β.1).contMDiffOn_torusMap β.2.1).continuousOn.mono fun _ ⟨z, hz, hEq⟩ =>
        hEq ▸ (S_B β.1).torus_subset_dom β.2.1
          (thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2))
  have hCol_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Col β₁) (Col β₂) := by
    intro β₁ β₂ hne
    by_cases hh : β₁.1 = β₂.1
    · rcases β₁ with ⟨h, l₁, s₁⟩; rcases β₂ with ⟨h₂, l₂, s₂⟩; dsimp only at hh; subst hh
      by_cases hl : l₁ = l₂
      · subst hl
        have hs : s₁ ≠ s₂ := fun heq => hne (by subst heq; rfl)
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hm1 := thinCollarModel4D_mem_torus (hρ0 h) (hρ_lt1 h) s₁ hz₁.1 hz₁.2.1 hz₁.2.2
        have hm2 := thinCollarModel4D_mem_torus (hρ0 h) (hρ_lt1 h) s₂ hz₂.1 hz₂.2.1 hz₂.2.2
        have hzw := (S_B h).injOn_torus l₁ hm2 hm1 hEq
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj (hρ0 h) (hρ_lt1 h))
            ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzw⟩
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj (hρ0 h) (hρ_lt1 h))
            ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, hzw.symm⟩
        · exact hs rfl
      · exact ((S_B h).torus_pw_disjoint hl).mono (hCol_sub_tor ⟨h, l₁, s₁⟩) (hCol_sub_tor ⟨h, l₂, s₂⟩)
    · exact (hSB_pw hh).mono (hCol_sub_SB β₁) (hCol_sub_SB β₂)
  obtain ⟨V_clear, hVclear_open, hVclear_col, hVclear_sub, hVclear_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Col (fun β => O_SB β.1 \ Z_glob) hCol_cpt
      (fun β => (hOSB_open β.1).sdiff hZglob_cl)
      (fun β y hy => ⟨hOSB_th β.1 (hCol_sub_SB β hy),
        Set.disjoint_left.mp ((hZbase_disj_tor β.1 β.2.1).symm.mono_right hZglob_sub_Zbase)
          (hCol_sub_tor β hy)⟩)
      hCol_pw (locallyFinite_of_finite _)
  let A_ext (β : B_idx) : Set M :=
    (⋃ β' : B_idx, if β' = β then ∅
      else SmoothModelGrope4D.bodyCarrier (G_out β') ∪ SmoothModelGrope4D.capsCarrier (G_out β')) ∪ Z_glob
  have hGext_ex : ∀ β : B_idx,
      ∃ G_ext : SmoothModelGrope4D (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
          else (S_thin β.1).toThickened.basisA β.2.1) (a + 1),
        SmoothModelGrope4D.bodyCarrier G_ext ⊆ SmoothModelGrope4D.bodyCarrier (G_out β) ∪ V_clear β ∧
        SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier (G_out β) ∧
        SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier (G_out β) ∧
        SmoothModelGrope4D.bodyCarrier G_ext ∩ (S_thin β.1).toThickened.thickening =
          Set.range (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
            else (S_thin β.1).toThickened.basisA β.2.1).map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) (A_ext β) := by
    intro β
    let h := β.1; let l := β.2.1; let side := β.2.2
    have hAext_cl : IsClosed (A_ext β) :=
      (isClosed_iUnion_of_finite fun β' => by
        by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact isClosed_empty
        · simp only [hEq, ↓reduceIte]
          exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_out β')).isClosed.union
            (step1_isCompact_gropeCaps (G_out β')).isClosed).union hZglob_cl
    have hAext_disj_G : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) (hGout_body_disj_Zglob β)
      by_cases hEq : β' = β
      · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
      · simp only [hEq, ↓reduceIte]
        refine Disjoint.union_right (hGout_pw (Ne.symm hEq)) ?_
        exact Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (G_out β'))
          (Disjoint.union_right (hGout_open_body β' β).symm (hGout_pw (Ne.symm hEq)))
    have hAext_2ρ : Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ h})
        (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
        · simp only [hEq, ↓reduceIte]
          refine Disjoint.union_right ?_ ((h2ρ_disj_A h l).mono_right
            (subset_union_right.trans' (subset_iUnion (fun γ => SmoothModelGrope4D.capsCarrier (G_out γ)) β')))
          by_cases hh' : β'.1 = h
          · rw [Set.disjoint_left]; intro y hy2ρ hyG
            by_cases hb : y ∈ Set.range (b_sub β').map
            · rcases β' with ⟨h', l', s'⟩; dsimp only at hh'; subst hh'
              exact Set.disjoint_left.mp
                (step1_l17_5_basis_disj_shell_lt1 (S_B h) l' l s' (h2ρ_lt1 h))
                (hbSub_sub_orig ⟨h, l', s'⟩ hb) hy2ρ
            · have hySB : y ∈ (S_B β'.1).toThickened.thickening := by
                rw [hh', (S_B h).thickening_eq]
                rcases hy2ρ with ⟨z, ⟨hzM, _⟩, rfl⟩
                exact Or.inr (mem_iUnion.mpr ⟨l, z, hzM, rfl⟩)
              exact Set.disjoint_left.mp (h2ρ_disj_A h l) hy2ρ
                (Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact ⟨⟨hyG, hySB⟩, hb⟩⟩))
          · exact (h2ρ_disj_A h l).mono_right fun y hy =>
              Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact hy⟩)
      · exact ((hZbase_disj_tor h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (image_mono (by exact fun _ hz => hz.1))
    let ColCore : Set M := (S_B h).torusMap l '' (thinCollarModel4D (ρ h) side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})
    have hCC_sub_Col : ColCore ⊆ Col β :=
      image_mono (image_mono (by exact fun _ hz => ⟨hz.1, hz.2.1, by rw [hz.2.2, norm_zero]; norm_num⟩))
    have hCC_sub_basis : ColCore ⊆ step1_surfaceBasisCoreSet (S_B h) :=
      step1_thinCollarCore_subset_surfaceBasisCoreSet (S_B h) l side (hρ0 h) (hρ_lt1 h).le
    have hAext_colCore : Disjoint ColCore (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
        · simp only [hEq, ↓reduceIte]
          refine Disjoint.union_right ?_ ((hGout_caps_basis β' h).symm.mono_left hCC_sub_basis)
          rw [Set.disjoint_left]; intro y hyCC hyG
          by_cases hb : y ∈ Set.range (b_sub β').map
          · by_cases hh' : β'.1 = h
            · rcases β with ⟨h0, l0, s0⟩; rcases β' with ⟨h', l', s'⟩
              dsimp only [h, l, side] at hh' hEq hyCC ⊢; subst hh'
              by_cases hl' : l' = l0
              · subst hl'
                have hs' : s' = !s0 := by cases s0 <;> cases s' <;> simp_all
                have hdisj := l17_5_thinCollar_disj_otherBasis (S_B h') l' s0 (hρ0 h') (hρ_lt1 h')
                have hmem : y ∈ Set.range (if !s0 then (S_B h').toThickened.basisB l'
                    else (S_B h').toThickened.basisA l').map := by
                  rw [← hs']; exact hbSub_sub_orig ⟨h', l', s'⟩ hb
                exact Set.disjoint_left.mp hdisj (hCC_sub_Col hyCC) hmem
              · exact Set.disjoint_left.mp ((S_B h').torus_pw_disjoint hl')
                  (hbOrig_sub_tor ⟨h', l', s'⟩ (hbSub_sub_orig ⟨h', l', s'⟩ hb))
                  (hCol_sub_tor ⟨h', l0, s0⟩ (hCC_sub_Col hyCC))
            · exact Set.disjoint_left.mp (hSB_pw hh')
                (hbOrig_sub_SB β' (hbSub_sub_orig β' hb)) (hCol_sub_SB β (hCC_sub_Col hyCC))
          · exact Set.disjoint_left.mp (hGout_sdiff_basis β' h) ⟨hyG, hb⟩ (hCC_sub_basis hyCC)
      · exact ((hZbase_disj_tor h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (hCC_sub_Col.trans (hCol_sub_tor β))
    exact step1_l17_5_extendGropeSubDisc_to_thinNormal (S_B h) l side
      (hδ0 h) (hδ8 h) (hρ0 h) (hρ_half h) (hη0 β) (hη32 β) (G_out β)
      (hGout_Kinner_cl β h)
      ((hSthin_disj_A h).mono_right fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [h, ↓reduceIte]; exact hy⟩))
      ((h2ρ_disj_A h l).mono_right fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [h, ↓reduceIte]; exact hy⟩))
      ((hGout_sdiff_basis β h).symm.mono hCC_sub_basis (sdiff_subset_sdiff_left inter_subset_left))
      ((h2ρ_disj_A h l).mono_right fun y hy => Or.inr (mem_iUnion.mpr ⟨β, hy⟩))
      ((hGout_caps_basis β h).symm.mono_left hCC_sub_basis)
      (A_ext β) hAext_cl hAext_disj_G hAext_2ρ hAext_colCore
      (V_clear β) (hVclear_open β) (hVclear_col β)
      (hU_K.mono_left (((hVclear_sub β).trans sdiff_subset).trans (hOSB_U h)))
  choose G_ext hGext_body hGext_caps hGext_open hGext_inter hGext_disjA using hGext_ex
  have hGext_pw : Pairwise fun β₁ β₂ : B_idx =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases hGext_body β₁ hy1 with hG1 | hV1
    · exact Set.disjoint_left.mp (hGext_disjA β₂) hy2
        (Or.inl (mem_iUnion.mpr ⟨β₁, by simp only [hne, ↓reduceIte]; exact Or.inl hG1⟩))
    · rcases hGext_body β₂ hy2 with hG2 | hV2
      · exact Set.disjoint_left.mp (hGext_disjA β₁) hy1
          (Or.inl (mem_iUnion.mpr ⟨β₂, by simp only [hne.symm, ↓reduceIte]; exact Or.inl hG2⟩))
      · exact Set.disjoint_left.mp (hVclear_pw hne) hV1 hV2
  have hGext_disj_otherSthin (β : B_idx) (h : H) (hne : β.1 ≠ h) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β)) (S_thin h).toThickened.thickening :=
    Disjoint.mono_left (hGext_body β) (Disjoint.union_left
      ((hSthin_disj_A h).symm.mono_left fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [hne, ↓reduceIte]; exact hy⟩))
      ((hOSB_pw hne).mono ((hVclear_sub β).trans sdiff_subset) ((hSthin_sub_SB h).trans (hOSB_th h))))
  have hGext_open_disj_Gext (β₁ β₂ : B_idx) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    by_cases hEq : β₁ = β₂
    · subst hEq; exact step1_grope_openCaps_disj_body (G_ext β₁)
    · exact (hGext_disjA β₂).symm.mono_left fun y hy =>
        Or.inl (mem_iUnion.mpr ⟨β₁, by simp only [hEq, ↓reduceIte]; exact Or.inr (step1_grope_openCaps_sub_caps (G_out β₁) (hGext_open β₁ hy))⟩)
  have hGext_open_disj_Sthin (β : B_idx) (h : H) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β)) (S_thin h).toThickened.thickening :=
    (hSthin_disj_A h).symm.mono_left fun y hy =>
      Or.inr (mem_iUnion.mpr ⟨β, step1_grope_openCaps_sub_caps (G_out β) (hGext_open β hy)⟩)
  have hGext_body_U (β : B_idx) : SmoothModelGrope4D.bodyCarrier (G_ext β) ⊆ U_open :=
    (hGext_body β).trans (union_subset (hGout_body_U β) (((hVclear_sub β).trans sdiff_subset).trans (hOSB_U β.1)))
  let G_B_new (j : Fin g) : SmoothModelGrope4D (G.stage.toThickened.basisB j) (a + 2) :=
    { stage := S_thin ⟨(), j⟩
      childA := fun l => G_ext ⟨⟨(), j⟩, l, false⟩
      childB := fun l => G_ext ⟨⟨(), j⟩, l, true⟩
      childA_inter_stage := fun l => hGext_inter ⟨⟨(), j⟩, l, false⟩
      childB_inter_stage := fun l => hGext_inter ⟨⟨(), j⟩, l, true⟩
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact hGext_pw (fun heq => hne (by cases heq; rfl))
        · exact hGext_pw (fun heq => by cases heq)
        · exact hGext_pw (fun heq => by cases heq)
        · exact hGext_pw (fun heq => hne (by cases heq; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · refine Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, false⟩ ⟨(), j⟩) ?_) ?_
          · exact disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j⟩, l', false⟩
          · exact disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j⟩, l', true⟩
        · refine Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, true⟩ ⟨(), j⟩) ?_) ?_
          · exact disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j⟩, l', false⟩
          · exact disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j⟩, l', true⟩ }
  have hGBn_disj_Gk (j₁ j₂ : Fin g) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_kept ⟨(), j₂⟩)) :=
    Disjoint.union_left (Disjoint.union_left
      ((hGk_SB0 j₂ j₁).symm.mono_left (hSthin_sub_SB ⟨(), j₁⟩))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨⟨(), j₁⟩, l, false⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j₂⟩).trans
          (subset_union_left.trans (subset_union_left.trans subset_union_right)))))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨⟨(), j₁⟩, l, true⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j₂⟩).trans
          (subset_union_left.trans (subset_union_left.trans subset_union_right))))
  have hGBn_disj_openGk (j₁ j₂ : Fin g) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_kept ⟨(), j₁⟩)) (SmoothModelGrope4D.bodyCarrier (G_B_new j₂)) :=
    Disjoint.union_right (Disjoint.union_right
      ((hGk_c_SB0 j₁ j₂).mono (step1_grope_openCaps_sub_caps (G_kept ⟨(), j₁⟩)) (hSthin_sub_SB ⟨(), j₂⟩))
      (disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨(), j₂⟩, l, false⟩).symm.mono_left
        (((step1_grope_openCaps_sub_caps (G_kept ⟨(), j₁⟩)).trans
          (subset_iUnion (fun h' => SmoothModelGrope4D.capsCarrier (G_kept h')) ⟨(), j₁⟩)).trans
            (subset_union_right.trans subset_union_right))))
      (disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨(), j₂⟩, l, true⟩).symm.mono_left
        (((step1_grope_openCaps_sub_caps (G_kept ⟨(), j₁⟩)).trans
          (subset_iUnion (fun h' => SmoothModelGrope4D.capsCarrier (G_kept h')) ⟨(), j₁⟩)).trans
            (subset_union_right.trans subset_union_right)))
  have hGBn_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new j₁)) (SmoothModelGrope4D.bodyCarrier (G_B_new j₂)) := fun j₁ j₂ hne => by
    have hneH : (⟨(), j₁⟩ : H) ≠ ⟨(), j₂⟩ := fun h => hne (by cases h; rfl)
    exact Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_right (Disjoint.union_right
        ((hSB_pw hneH).mono (hSthin_sub_SB ⟨(), j₁⟩) (hSthin_sub_SB ⟨(), j₂⟩))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨⟨(), j₂⟩, l, false⟩ ⟨(), j₁⟩ hneH.symm).symm))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨⟨(), j₂⟩, l, true⟩ ⟨(), j₁⟩ hneH.symm).symm))
      (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨⟨(), j₁⟩, l₁, false⟩ ⟨(), j₂⟩ hneH)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hneH (congrArg Sigma.fst heq))))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hneH (congrArg Sigma.fst heq)))))
      (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨⟨(), j₁⟩, l₁, true⟩ ⟨(), j₂⟩ hneH)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hneH (congrArg Sigma.fst heq))))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hneH (congrArg Sigma.fst heq))))
  have hGout_open_disj_Gk (β : B_idx) (j' : Fin g) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out β)) (SmoothModelGrope4D.bodyCarrier (G_kept ⟨(), j'⟩)) :=
    Disjoint.mono_left (hGout_open β) (Disjoint.union_left
      ((hCB3_disj_Zb β).mono (image_subset_range _ _)
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (Disjoint.union_left (hOpenA_Gk0 j') (disjoint_iUnion_left.mpr fun h => hGk_o_Gk0 h.2 j')))
  let G' : SmoothModelAsymGrope4D b (a + 1) (a + 2) :=
    { stage := G.stage
      childA := fun j => G_kept ⟨(), j⟩
      childB := G_B_new
      childA_inter_stage := fun j => hGk_interS0 j
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨((hyS | hyA) | hyB), hySt⟩
          · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ Z_stage :=
              ⟨hSB_body_eq ⟨(), j⟩ ▸ hSthin_sub_SB ⟨(), j⟩ hyS, hySt⟩
            exact (G.childB_inter_stage j).subset hm
          · rcases mem_iUnion.mp hyA with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨(), j⟩, l, false⟩) hl
              (Or.inr (Or.inl (Or.inr hySt))))
          · rcases mem_iUnion.mp hyB with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨(), j⟩, l, true⟩) hl
              (Or.inr (Or.inl (Or.inr hySt))))
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B_new j))
            (G.stage.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact hGk_pw0 (fun h => hne (by subst h; rfl))
        · exact (hGBn_disj_Gk j₂ j₁).symm
        · exact hGBn_disj_Gk j₁ j₂
        · exact hGBn_pw (fun h => hne (by subst h; rfl))
      child_openCaps_disj_body := by
        rintro (j | j)
        · refine Disjoint.union_right (Disjoint.union_right (hGk_o_S0 j)
            (disjoint_iUnion_right.mpr fun j' => hGk_o_Gk0 j j'))
            (disjoint_iUnion_right.mpr fun j' => hGBn_disj_openGk j j')
        · refine Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
            (disjoint_iUnion_left.mpr fun l => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
          · exact (hGout_caps_disj_stage ⟨⟨(), j⟩, l, false⟩).mono_left
              ((hGext_open ⟨⟨(), j⟩, l, false⟩).trans (step1_grope_openCaps_sub_caps (G_out ⟨⟨(), j⟩, l, false⟩)))
          · exact disjoint_iUnion_right.mpr fun j' =>
              (hGout_open_disj_Gk ⟨⟨(), j⟩, l, false⟩ j').mono_left (hGext_open ⟨⟨(), j⟩, l, false⟩)
          · exact disjoint_iUnion_right.mpr fun j' => Disjoint.union_right (Disjoint.union_right
              (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, false⟩ ⟨(), j'⟩)
              (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j'⟩, l', false⟩))
              (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j'⟩, l', true⟩)
          · exact (hGout_caps_disj_stage ⟨⟨(), j⟩, l, true⟩).mono_left
              ((hGext_open ⟨⟨(), j⟩, l, true⟩).trans (step1_grope_openCaps_sub_caps (G_out ⟨⟨(), j⟩, l, true⟩)))
          · exact disjoint_iUnion_right.mpr fun j' =>
              (hGout_open_disj_Gk ⟨⟨(), j⟩, l, true⟩ j').mono_left (hGext_open ⟨⟨(), j⟩, l, true⟩)
          · exact disjoint_iUnion_right.mpr fun j' => Disjoint.union_right (Disjoint.union_right
              (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, true⟩ ⟨(), j'⟩)
              (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j'⟩, l', false⟩))
              (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j'⟩, l', true⟩) }
  refine ⟨G', rfl, δ_A_new, ρ_A, fun j => δ_col ⟨(), j⟩, fun j => ρ ⟨(), j⟩,
    fun j => ⟨(hBds0 j).2.2.2.2.2.1, (hBds0 j).2.2.2.2.2.2.1.trans (by linarith [(hA_bds j).2.1]),
      (hBds0 j).2.2.2.2.2.2.2.1, (hBds0 j).2.2.2.2.2.2.2.2,
      hδ0 ⟨(), j⟩, hδ8 ⟨(), j⟩, hρ0 ⟨(), j⟩, hρ_half ⟨(), j⟩⟩,
    hThinA,
    fun j => Close3AStageThinOf.of_thinNormal (S_B ⟨(), j⟩) (hρ0 ⟨(), j⟩) (by linarith [hρ_half ⟨(), j⟩])
      (contDiff_step1_collarFixedThinScalar (δ_col ⟨(), j⟩) (ρ ⟨(), j⟩))
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half ⟨(), j⟩]) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half ⟨(), j⟩]) u).2)
      (step1_collarFixedThinScalar_bdy (hδ0 ⟨(), j⟩) (by linarith [hδ8 ⟨(), j⟩]))
      (step1_collarFixedThinScalar_seam (S_B ⟨(), j⟩).genus_pos (hδ0 ⟨(), j⟩) (hδ8 ⟨(), j⟩)),
    hColA,
    fun j => hSthin_col ⟨(), j⟩, ?_, ?_⟩
  · rintro y ⟨((hyS | hyA) | hyB), hynb⟩
    · exact hBody_U ⟨Or.inl (Or.inl hyS), hynb⟩
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩; exact hGk_U0 j hj
    · rcases mem_iUnion.mp hyB with ⟨j, ((hySt | hyEA) | hyEB)⟩
      · exact hSB_sub_U ⟨(), j⟩ (hSthin_sub_SB ⟨(), j⟩ hySt)
      · rcases mem_iUnion.mp hyEA with ⟨l, hl⟩; exact hGext_body_U ⟨⟨(), j⟩, l, false⟩ hl
      · rcases mem_iUnion.mp hyEB with ⟨l, hl⟩; exact hGext_body_U ⟨⟨(), j⟩, l, true⟩ hl
  · refine union_subset (iUnion_subset fun j => hGk_openU0 j) (iUnion_subset fun j => ?_)
    refine union_subset (iUnion_subset fun l => (hGext_open ⟨⟨(), j⟩, l, false⟩).trans (hGout_open_U _))
      (iUnion_subset fun l => (hGext_open ⟨⟨(), j⟩, l, true⟩).trans (hGout_open_U _))

end ThinLocalL174And175

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelAsymGrope4D.p1bStep3A_swapAB
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_thin_local_l17_4
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_thin_local_l17_5
